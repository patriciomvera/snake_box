import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1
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
private def s2176902 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3539287) (lf 286739) (lf 286739)) (lf 127005338443943) (lf 1646665) (lf 15772475619)) (node (node (lf 1302663) (lf 15301640197) (lf 1302663) (lf 1302663)) (lf 11745452199) (lf 13893198023) (lf 16980484325)) (node (node (lf 963853893275631750) (lf 1917073) (lf 963853893275631750) (lf 963853893275631750)) (lf 66524279021593) (lf 119311441764505) (lf 1702429936700833850)) (node (node (lf 14966595743) (lf 139651399532616) (lf 14966595743) (lf 14966595743)) (lf 139650796044446) (lf 9298154428528259072156) (lf 3178773))) (node (node (node (lf 303109) (lf 3309935) (lf 303109) (lf 303109)) (lf 101716705222821) (lf 936859236700815496) (lf 6912794663)) (node (node (lf 1204243) (lf 11275395112) (lf 1204243) (lf 1204243)) (lf 12148170915) (lf 15101206729) (lf 16040943823)) (node (node (lf 7969714099905612644488) (lf 126454038577176) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 105015911276699) (lf 136903761928345) (lf 141304358887647)) (node (node (lf 123705863938201) (lf 138552827412566) (lf 123705863938201) (lf 123705863938201)) (lf 14161600707) (lf 140202833862875) (lf 3211559))) (node (node (node (lf 40134926082057) (lf 3391869) (lf 40134926082057) (lf 40134926082057)) (lf 129205167022243) (lf 1053955576194228418) (lf 8121016361)) (node (node (lf 46732801122323) (lf 15436144742) (lf 46732801122323) (lf 46732801122323)) (lf 99517816152213) (lf 1531274456545656852) (lf 16040960209)) (node (node (lf 120407194820755) (lf 102266661453876) (lf 120407194820755) (lf 120407194820755)) (lf 8389107765) (lf 999920078253801626) (lf 141304224751841)) (node (node (lf 29139809902627) (lf 15705342052) (lf 29139809902627) (lf 29139809902627)) (lf 125907840311491) (lf 9371954918371161194654) (lf 3408183))) (node (node (node (lf 1286277) (lf 10201636888) (lf 1286277) (lf 1286277)) (lf 15906250925) (lf 15906480325) (lf 1071986469458493610)) (node (node (lf 117110136348821) (lf 12483436602) (lf 117110136348821) (lf 117110136348821)) (lf 3825639449) (lf 188022797295686) (lf 15168323762)) (node (node (lf 10805813397) (lf 123157785346106) (lf 10805813397) (lf 10805813397)) (lf 1135011022027194524) (lf 139103322218715) (lf 3178761)) (node (lf 125906229502117) (lf 56630687883331) (lf 123709890961617) (lf 3260743)))) (node (node (node (node (lf 1335429) (lf 3342685) (lf 1335429) (lf 1335429)) (lf 1035923583082487942) (lf 12101424440460528091144) (lf 15772442787)) (node (node (lf 1695903) (lf 1916933) (lf 1695903) (lf 1695903)) (lf 16040452263) (lf 16040714439) (lf 16980484269)) (node (node (lf 18143619768341) (lf 16912621692) (lf 18143619768341) (lf 18143619768341)) (lf 136901614182553) (lf 136903762043081) (lf 141304224653501)) (node (node (lf 12819095703) (lf 125358553464916) (lf 12819095703) (lf 12819095703)) (lf 11806195463340117327904) (lf 53332690034767) (lf 3211543))) (node (node (node (lf 1351813) (lf 3375481) (lf 1351813) (lf 1351813)) (lf 792726454291169416) (lf 1663051) (lf 131407143526567)) (node (node (lf 10134659219) (lf 13422878792) (lf 10134659219) (lf 10134659219)) (lf 837768498751226002) (lf 14295916739) (lf 16040911023)) (node (node (lf 7969822190145161560200) (lf 139648178307096) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 855787295844221082) (lf 9150593986187843141784) (lf 140754603065566)) (node (node (lf 1008894837687255184) (lf 126458467762266) (lf 1008894837687255184) (lf 1008894837687255184)) (lf 8338874188302428700867) (lf 123710025162911) (lf 3457321))) (node (node (node (lf 6198790635083801870468) (lf 3539325) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 1417261) (lf 6241787981) (lf 6778593321)) (node (node (lf 46732801187861) (lf 16644104312) (lf 46732801187861) (lf 46732801187861)) (lf 846777897163571364) (lf 121510599237829) (lf 17248919729)) (node (node (lf 981871590655615122) (lf 119858847760436) (lf 981871590655615122) (lf 981871590655615122)) (lf 68723570810909) (lf 53332555817045) (lf 3162371)) (node (node (lf 55528894308389) (lf 15705358438) (lf 55528894308389) (lf 55528894308389)) (lf 125908377215173) (lf 1843297) (lf 3391803))) (node (node (node (lf 1679517) (lf 12080685108) (lf 1679517) (lf 1679517)) (lf 8707709976289488486564) (lf 5436465227) (lf 68726792429645)) (node (node (lf 1237015) (lf 14228267092) (lf 1237015) (lf 1237015)) (lf 991289) (lf 119311441748167) (lf 17181909208)) (node (node (lf 14832345237) (lf 136351925076026) (lf 14832345237) (lf 14832345237)) (lf 4228341791) (lf 121510733455517) (lf 3195149)) (node (lf 8412526040113556504708) (lf 118210990497987) (lf 141302345474209) (lf 3178833)))) (node (node (node (node (lf 1597575) (lf 3440993) (lf 1597575) (lf 1597575)) (lf 26940786663433) (lf 119311039013063) (lf 125909316706469)) (node (node (lf 139273) (lf 16912449541) (lf 139273) (lf 139273)) (lf 3288719401) (lf 53331750412361) (lf 1957999)) (node (node (lf 10330428900450345582600) (lf 98966247473176) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 136351858360472) (lf 136904298930389) (lf 140754468831420)) (node (node (lf 1318945) (lf 138552693194836) (lf 1318945) (lf 1318945)) (lf 1441184869865881632) (lf 53332690001951) (lf 3408153))) (node (node (node (lf 188423) (lf 3473785) (lf 188423) (lf 188423)) (lf 102816082665643) (lf 120410282221763) (lf 1071983720075411622)) (node (node (lf 10403111059) (lf 14362402902) (lf 10403111059) (lf 10403111059)) (lf 1387141674337476628) (lf 14430134419) (lf 131407411994831)) (node (node (lf 10404369013426501156891) (lf 117659019165736) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 1548349) (lf 122610379350227) (lf 140203706269886)) (node (node (lf 11476967587) (lf 139652607492186) (lf 11476967587) (lf 11476967587)) (lf 46734412128323) (lf 140202699612375) (lf 3260721))) (node (node (node (lf 368657) (lf 3539327) (lf 368657) (lf 368657)) (lf 4094009381) (lf 14027432139) (lf 130307900334251)) (node (node (lf 99516071190675) (lf 17046757502) (lf 99516071190675) (lf 99516071190675)) (lf 846777897163456660) (lf 990910679573217476) (lf 140753462198448)) (node (node (lf 6241394717) (lf 15704948788) (lf 6241394717) (lf 6241394717)) (lf 139100906021037) (lf 53332555767885) (lf 3227907)) (node (node (lf 99517145063587) (lf 16644915320) (lf 99517145063587) (lf 99517145063587)) (lf 8412670170696942895236) (lf 1585320401457348640) (lf 3440961))) (node (node (node (lf 385041) (lf 14227767301) (lf 385041) (lf 385041)) (lf 7449485359) (lf 6375989319) (lf 16980484331)) (node (node (lf 5838659603) (lf 14630920282) (lf 5838659603) (lf 5838659603)) (lf 3825639449) (lf 999917878962176198) (lf 140754200232120)) (node (node (lf 2214846487) (lf 117661166649416) (lf 2214846487) (lf 2214846487)) (lf 1040447) (lf 139103322218701) (lf 3326221)) (node (lf 3154452519) (lf 127008023060679) (lf 9445746397716005191840) (lf 3391829)))) (node (node (node (node (lf 873787397950718084) (lf 3195245) (lf 873787397950718084) (lf 873787397950718084)) (lf 101716168335525) (lf 119310502109321) (lf 125909249589412)) (node (node (lf 1187977) (lf 1187847) (lf 1187977) (lf 1187977)) (lf 11879702697) (lf 14027448521) (lf 1648378493358686254)) (node (node (lf 119307280490633) (lf 117657945423896) (lf 119307280490633) (lf 119307280490633)) (lf 105016045559979) (lf 136903762026649) (lf 2089087)) (node (node (lf 6509830173) (lf 125358687682646) (lf 6509830173) (lf 6509830173)) (lf 13624713411) (lf 69825364418639) (lf 3162395))) (node (node (node (lf 1237127) (lf 3187075) (lf 1237127) (lf 1237127)) (lf 129205167038635) (lf 129206509461699) (lf 8121016421)) (node (node (lf 14161240211) (lf 15033491552) (lf 14161240211) (lf 14161240211)) (lf 101716973740197) (lf 1744981) (lf 140203773452495)) (node (node (lf 102814874558611) (lf 15704850472) (lf 102814874558611) (lf 102814874558611)) (lf 33539064504349) (lf 121510733373595) (lf 17249067257)) (node (node (lf 12013887651) (lf 136354475212896) (lf 12013887651) (lf 12013887651)) (lf 55531042086981) (lf 140202699579599) (lf 3424565))) (node (node (node (lf 9887797121271134814212) (lf 1187845) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 12684992683) (lf 14027432133) (lf 131407411765419)) (node (node (lf 117110136283283) (lf 11275477032) (lf 117110136283283) (lf 117110136283283)) (lf 170428060712982) (lf 990909030104334484) (lf 140753327751344)) (node (node (lf 10805813403) (lf 109963645616186) (lf 10805813403) (lf 10805813403)) (lf 851282596235411612) (lf 68725987057693) (lf 3482023)) (node (node (lf 125906229436579) (lf 139654620758136) (lf 125906229436579) (lf 125906229436579)) (lf 47833655337027) (lf 141302345490653) (lf 3547567))) (node (node (node (lf 9961593105864873607174) (lf 14630469637) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 11879702699) (lf 14027448523) (lf 130307900350669)) (node (node (lf 118207768879251) (lf 15302008932) (lf 118207768879251) (lf 118207768879251)) (lf 66524279119897) (lf 999917328870719638) (lf 1024059)) (node (node (lf 6375858207) (lf 126457259802696) (lf 6375858207) (lf 6375858207)) (lf 140200551866543) (lf 9298167940976811344076) (lf 3260687)) (node (lf 6912598055) (lf 7896134315035445444742) (lf 15504023779) (lf 3359063))))) (node (node (node (node (node (lf 548883) (lf 3359067) (lf 548883) (lf 548883)) (lf 127005338427555) (lf 44535120453701) (lf 15504007363)) (node (node (lf 1433735) (lf 15301910628) (lf 1433735) (lf 1433735)) (lf 12819226795) (lf 14966972619) (lf 15906676941)) (node (node (lf 963857191877664902) (lf 16643981329) (lf 963857191877664902) (lf 963857191877664902)) (lf 101716973658265) (lf 123709622509769) (lf 2072701)) (node (node (lf 10671579287) (lf 117661971955796) (lf 10671579287) (lf 10671579287)) (lf 139650795946142) (lf 9298167940976408625308) (lf 3195157))) (node (node (node (lf 565253) (lf 3342703) (lf 565253) (lf 565253)) (lf 97318121808009) (lf 972888033719779464) (lf 61029808136231)) (node (node (lf 1543675923) (lf 12080701492) (lf 1543675923) (lf 1543675923)) (lf 12148170899) (lf 8265082710607389065360) (lf 16040943791)) (node (node (lf 7969822190145161576596) (lf 15704719384) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 105015911211163) (lf 9150593986187843240136) (lf 141304358887615)) (node (node (lf 725166411895472272) (lf 139652339056726) (lf 725166411895472272) (lf 725166411895472272)) (lf 15235342531) (lf 123710025195679) (lf 3227943))) (node (node (node (lf 79790579942186610048679940) (lf 3416479) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 837765199746654370) (lf 1679437) (lf 6912811049)) (node (node (lf 29139004497941) (lf 1916935) (lf 29139004497941) (lf 29139004497941)) (lf 103916265447589) (lf 119311307530437) (lf 16040960177)) (node (node (lf 120409073901723) (lf 109963242962996) (lf 120409073901723) (lf 120409073901723)) (lf 8389107757) (lf 990912328639266970) (lf 17249050849)) (node (node (lf 29140078338083) (lf 136354743648356) (lf 29140078338083) (lf 29140078338083)) (lf 125908377182403) (lf 9371954918371161129118) (lf 3424567))) (node (node (node (lf 1417349) (lf 11274616837) (lf 1417349) (lf 1417349)) (lf 12684992677) (lf 15906611405) (lf 1062978719843958954)) (node (node (lf 6641530511650192507012) (lf 13422362641) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 8120639541) (lf 188022797295638) (lf 2039929)) (node (node (lf 12684894365) (lf 125356808634426) (lf 12684894365) (lf 12684894365)) (lf 1564735) (lf 123709890977949) (lf 3211529)) (node (lf 6641602578041397330052) (lf 56630687948871) (lf 141302345474265) (lf 3457353)))) (node (node (node (node (lf 1597573) (lf 3318163) (lf 1597573) (lf 1597573)) (lf 1035923583015338118) (lf 114912455614661) (lf 8634112179769926238370)) (node (node (lf 1695919) (lf 1917061) (lf 1695919) (lf 1695919)) (lf 16040583343) (lf 16040845519) (lf 139104127590605)) (node (node (lf 10330428900450345598996) (lf 17046683665) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 101716906541208) (lf 119311441666201) (lf 141304224522429)) (node (node (lf 14966579351) (lf 126458065109076) (lf 14966579351) (lf 14966579351)) (lf 1441185969646010416) (lf 69825498701915) (lf 3227927))) (node (node (node (lf 1613957) (lf 3408249) (lf 1613957) (lf 1613957)) (lf 828755251310133384) (lf 1486230763086635074) (lf 131407143297191)) (node (node (lf 10403094675) (lf 14227767303) (lf 10403094675) (lf 10403094675)) (lf 1482805) (lf 14295916691) (lf 17114718415)) (node (node (lf 1269787) (lf 98967321215016) (lf 1269787) (lf 1269787)) (lf 855787295844155546) (lf 9150593986187708924056) (lf 140754603065534)) (node (node (lf 1335331) (lf 15705260122) (lf 1335331) (lf 1335331)) (lf 1613893) (lf 140202833862863) (lf 3178801))) (node (node (node (lf 7379382255801213173892) (lf 3359103) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 3288703019) (lf 7315529805) (lf 8120770601)) (node (node (lf 83417800140907063963435012) (lf 16912449543) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 846777897163571348) (lf 121510599237781) (lf 15906513073)) (node (node (lf 981886983818403986) (lf 123157382692916) (lf 981886983818403986) (lf 981886983818403986)) (lf 103916399665325) (lf 53332555817037) (lf 3187075)) (node (node (lf 55528894341157) (lf 136354877866086) (lf 55528894341157) (lf 55528894341157)) (lf 125908377247941) (lf 53332690051105) (lf 3350935))) (node (node (node (lf 1679533) (lf 12482723845) (lf 1679533) (lf 1679533)) (lf 1433647) (lf 5436465223) (lf 68726792429613)) (node (node (lf 1677910035) (lf 14362001425) (lf 1677910035) (lf 1677910035)) (lf 8120639529) (lf 122610110881991) (lf 17181909176)) (node (node (lf 14832607389) (lf 138550948364346) (lf 14832607389) (lf 14832607389)) (lf 8523341883) (lf 139103053766861) (lf 3244301)) (node (lf 8412526040113757855876) (lf 127007083520195) (lf 123709622460577) (lf 3211601)))) (node (node (node (node (lf 1335443) (lf 3490145) (lf 1335443) (lf 1335443)) (lf 3288670247) (lf 119310502125705) (lf 130307497435301)) (node (node (lf 270353) (lf 16912523388) (lf 270353) (lf 270353)) (lf 3288703017) (lf 53331750395977) (lf 69826438291535)) (node (node (lf 101715631349911) (lf 102264782405656) (lf 101715631349911) (lf 101715631349911)) (lf 1531963) (lf 123709622493337) (lf 140754468700348)) (node (node (lf 53328528793625) (lf 139652204838996) (lf 53328528793625) (lf 53328528793625)) (lf 4765294659) (lf 69825498701903) (lf 3424537))) (node (node (node (lf 319495) (lf 3506553) (lf 319495) (lf 319495)) (lf 129204361732267) (lf 129206375243971) (lf 127008761233574)) (node (node (lf 12013723795) (lf 14630469639) (lf 12013723795) (lf 12013723795)) (lf 1387139475112755220) (lf 14698569923) (lf 131407411994799)) (node (node (lf 87421711769747) (lf 119858042454056) (lf 87421711769747) (lf 87421711769747)) (lf 4094124085) (lf 122610379350219) (lf 141304359002361)) (node (node (lf 12013838499) (lf 125359358771296) (lf 12013838499) (lf 12013838499)) (lf 55531042021443) (lf 122610245099679) (lf 3309873))) (node (node (node (lf 630801) (lf 1105925) (lf 630801) (lf 630801)) (lf 7315234853) (lf 13758980293) (lf 130307900137643)) (node (node (lf 117108257235091) (lf 10200743953) (lf 117108257235091) (lf 117108257235091)) (lf 4228177943) (lf 8117540287063797563540) (lf 130857723101360)) (node (node (lf 4093878293) (lf 136351522422836) (lf 4093878293) (lf 4093878293)) (lf 139100906021021) (lf 68725987057749) (lf 3350935)) (node (node (lf 125905424130211) (lf 16913350780) (lf 125905424130211) (lf 125905424130211)) (lf 8412670172895966150788) (lf 1585320401457250336) (lf 3473729))) (node (node (node (lf 647185) (lf 14228168788) (lf 647185) (lf 647185)) (lf 4228243495) (lf 7449731143) (lf 15906726093)) (node (node (lf 5838725143) (lf 15033171985) (lf 5838725143) (lf 5838725143)) (lf 8120639541) (lf 999917878962176150) (lf 140754200232120)) (node (node (lf 4228128799) (lf 119860189937736) (lf 4228128799) (lf 4228128799)) (lf 8523341871) (lf 139103322218653) (lf 3162383)) (node (lf 6912548903) (lf 127007486173379) (lf 9445746397716005126304) (lf 3424597)))) (node (node (node (node (lf 1089541) (lf 3309933) (lf 1089541) (lf 1089541)) (lf 92919941079177) (lf 119311039013001) (lf 1062975421309026468)) (node (node (lf 1319057) (lf 1105937) (lf 1319057) (lf 1319057)) (lf 11879686313) (lf 15101206735) (lf 1648386740299874350)) (node (node (lf 119309428007061) (lf 119856968712216) (lf 119309428007061) (lf 119309428007061)) (lf 103916399648923) (lf 136904298930377) (lf 8523735103)) (node (node (lf 6509830169) (lf 126458199326806) (lf 6509830169) (lf 6509830169)) (lf 14161584323) (lf 69825364418591) (lf 3195163))) (node (node (node (lf 1368199) (lf 3219847) (lf 1368199) (lf 1368199)) (lf 102816082649251) (lf 129207314800843) (lf 6913040457)) (node (node (lf 7748434236364146507923) (lf 15301640199) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 101716973740181) (lf 186923151433796) (lf 140203773452463)) (node (node (lf 120407060603027) (lf 136350717116456) (lf 120407060603027) (lf 120407060603027)) (lf 68723570860085) (lf 122610245001371) (lf 141304358969569)) (node (node (lf 15235113123) (lf 138553498501216) (lf 15235113123) (lf 15235113123)) (lf 117111478853827) (lf 140202699579551) (lf 3506485))) (node (node (node (lf 1286289) (lf 1089553) (lf 1286289) (lf 1286289)) (lf 15906218155) (lf 14832771277) (lf 129207851638955)) (node (node (lf 99516339658901) (lf 12080021521) (lf 99516339658901) (lf 99516339658901)) (lf 1396149973103722518) (lf 990910679573102740) (lf 1859795)) (node (node (lf 10537361557) (lf 116560715481146) (lf 10537361557) (lf 10537361557)) (lf 1135011022429913260) (lf 105181121517887267174711324) (lf 3514795)) (node (node (lf 99517413531813) (lf 139654889193596) (lf 99517413531813) (lf 99517413531813)) (lf 47834058006599) (lf 123710025179345) (lf 3359043))) (node (node (node (lf 1302673) (lf 14630821978) (lf 1302673) (lf 1302673)) (lf 11879702695) (lf 14027448519) (lf 130307900350637)) (node (node (lf 118208171548823) (lf 15435874321) (lf 118208171548823) (lf 118208171548823)) (lf 3825541145) (lf 123709622509781) (lf 1040475)) (node (node (lf 10805829787) (lf 15705112648) (lf 10805829787) (lf 10805829787)) (lf 140200551866527) (lf 8265136760400524181660) (lf 3293455)) (node (lf 88859811084653856798556166) (lf 8486430125394151096454) (lf 15772459235) (lf 3408215))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3391835) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 783718705347707014) (lf 40136939708425) (lf 15504007331)) (node (node (lf 1695879) (lf 15435874309) (lf 1695879) (lf 1695879)) (lf 16040452267) (lf 16040714443) (lf 15906676909)) (node (node (lf 963857191810515078) (lf 16644186232) (lf 963857191810515078) (lf 963857191810515078)) (lf 136901614280873) (lf 136904298930391) (lf 1711436585126035516)) (node (node (lf 12819095707) (lf 119860995244116) (lf 12819095707) (lf 12819095707)) (lf 4228358177) (lf 1826911) (lf 3227925))) (node (node (node (lf 1122437) (lf 3482023) (lf 1122437) (lf 1122437)) (lf 6789194545579406164104) (lf 972891882211819656) (lf 1612349146650951718)) (node (node (lf 1812127763) (lf 12482723847) (lf 1812127763) (lf 1812127763)) (lf 12550824099) (lf 14430150867) (lf 17114718439)) (node (node (lf 7969822186296669536392) (lf 136349643374616) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 102816351084699) (lf 8265118743802991411352) (lf 141304358756543)) (node (node (lf 1008894837821505680) (lf 123159932829786) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 14161633475) (lf 123710025162959) (lf 3309863))) (node (node (node (lf 79791760605864921497911300) (lf 3441021) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 1053937981860438178) (lf 5167996997) (lf 8121000009)) (node (node (lf 46731190542357) (lf 1917063) (lf 46731190542357) (lf 46731190542357)) (lf 103916265447573) (lf 119311307530389) (lf 17248936145)) (node (node (lf 120409073868947) (lf 116560312827956) (lf 120409073868947) (lf 120409073868947)) (lf 8389107741) (lf 999919527894007962) (lf 17249018081)) (node (node (lf 55528894275619) (lf 138553766936676) (lf 55528894275619) (lf 55528894275619)) (lf 117111747322053) (lf 9371954918370892693662) (lf 3506487))) (node (node (node (lf 1679493) (lf 11275378728) (lf 1679493) (lf 1679493)) (lf 15906218149) (lf 8707854109071898132676) (lf 1071985919098699946)) (node (node (lf 7822122132367603810436) (lf 13422960712) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 466985) (lf 188022327394326) (lf 25233924152)) (node (node (lf 14832378013) (lf 126456320278586) (lf 14832378013) (lf 14832378013)) (lf 516155) (lf 121510733455565) (lf 3260681)) (node (lf 8412490009117514285188) (lf 98531217785703672605851654) (lf 123709890961569) (lf 3195211)))) (node (node (node (node (lf 1204359) (lf 3375457) (lf 1204359) (lf 1204359)) (lf 1384489) (lf 119310502125765) (lf 1876069)) (node (node (lf 927837191354318982) (lf 16643981317) (lf 927837191354318982) (lf 927837191354318982)) (lf 8781505959783715651750) (lf 8781650092566125297862) (lf 139104127590573)) (node (node (lf 10330428896601853558792) (lf 17046839422) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 136351858458792) (lf 136903762043033) (lf 139104127525053)) (node (node (lf 14966841503) (lf 15705210964) (lf 14966841503) (lf 14966841503)) (lf 1441185969646010400) (lf 53332690001999) (lf 3277079))) (node (node (node (lf 1105927) (lf 3424633) (lf 1105927) (lf 1105927)) (lf 828759099802173576) (lf 120410416455883) (lf 130857387704518)) (node (node (lf 12013707411) (lf 14228185172) (lf 12013707411) (lf 12013707411)) (lf 33538661720085) (lf 14698602707) (lf 17114718383)) (node (node (lf 10404224882845128286226) (lf 102265856147496) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 846779546229620890) (lf 1794139) (lf 140754602934462)) (node (node (lf 2617548835) (lf 136354072559706) (lf 2617548835) (lf 2617548835)) (lf 46734143692867) (lf 140202833862815) (lf 3211569))) (node (node (node (lf 7379454313395251101828) (lf 3383707) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 3288703013) (lf 6241755205) (lf 131407546245323)) (node (node (lf 83418980732527781374738436) (lf 16912539772) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 828761849185206420) (lf 119311307415701) (lf 17248690353)) (node (node (lf 1286173) (lf 125356405981236) (lf 1286173) (lf 1286173)) (lf 103916399665309) (lf 68725987057755) (lf 3195139)) (node (node (lf 88255274378863047984037892) (lf 138553901154406) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 7822338331541218279556) (lf 1585320401457348688) (lf 3375425))) (node (node (node (lf 918828892453732484) (lf 12483338298) (lf 918828892453732484) (lf 918828892453732484)) (lf 3288719399) (lf 6376005711) (lf 1639370194458083372)) (node (node (lf 2080579607) (lf 14362484822) (lf 2080579607) (lf 2080579607)) (lf 8120639513) (lf 122610110881943) (lf 140754200232120)) (node (node (lf 8117414157133615939732) (lf 139650460008506) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 516143) (lf 139103053766813) (lf 3260685)) (node (lf 1368103) (lf 118211393167559) (lf 9445746397716005191888) (lf 3342673)))) (node (node (node (node (lf 1597587) (lf 3514795) (lf 1597587) (lf 1597587)) (lf 89462576903014139050622984) (lf 119311039013061) (lf 129757741859012)) (node (node (lf 401425) (lf 17046683653) (lf 401425) (lf 401425)) (lf 11215841098488869093392) (lf 12396576851988690042896) (lf 69826438291503)) (node (node (lf 119307280507017) (lf 109961363914776) (lf 119307280507017) (lf 119307280507017)) (lf 11584834534455803985946) (lf 136903762026697) (lf 139104060407996)) (node (node (lf 6509830175) (lf 119861129461846) (lf 6509830175) (lf 6509830175)) (lf 1450199766641705027) (lf 69825498701855) (lf 3490073))) (node (node (node (lf 581639) (lf 3539321) (lf 581639) (lf 581639)) (lf 102815948431523) (lf 129207314784459) (lf 130857387475110)) (node (node (lf 14161207443) (lf 14630838362) (lf 14161207443) (lf 14161207443)) (lf 11363464596172608667668) (lf 14698569875) (lf 140203773485263)) (node (node (lf 102815008792731) (lf 125355600674856) (lf 102815008792731) (lf 102815008792731)) (lf 4094124077) (lf 122610379350171) (lf 17249067261)) (node (node (lf 11476983971) (lf 126458870415456) (lf 11476983971) (lf 11476983971)) (lf 46734412161093) (lf 140202699612367) (lf 3375413))) (node (node (node (lf 368669) (lf 1089543) (lf 368669) (lf 368669)) (lf 11879686315) (lf 14832738507) (lf 131407411962059)) (node (node (lf 99516339626131) (lf 10201735192) (lf 99516339626131) (lf 99516339626131)) (lf 170428463513638) (lf 990910679573217428) (lf 1153052362329948336)) (node (node (lf 6241361941) (lf 138550545711156) (lf 6241361941) (lf 6241361941)) (lf 139100905971885) (lf 53332555767837) (lf 3416479)) (node (node (lf 99517413499043) (lf 17047568510) (lf 99517413499043) (lf 99517413499043)) (lf 8412670172896167501956) (lf 1585320401323032608) (lf 3506497))) (node (node (node (lf 385055) (lf 14362001413) (lf 385055) (lf 385055)) (lf 7449468967) (lf 7449862223) (lf 15906726061)) (node (node (lf 84023517438318590189256710) (lf 15033573472) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 31339638497305) (lf 972895731106496662) (lf 1040509)) (node (node (lf 2080595991) (lf 123158724870216) (lf 2080595991) (lf 2080595991)) (lf 8523341883) (lf 139103053717709) (lf 3211535)) (node (lf 3154436131) (lf 127008023044291) (lf 9445746397715736690848) (lf 3490133)))) (node (node (node (node (lf 73733) (lf 3211631) (lf 73733) (lf 73733)) (lf 101716705222823) (lf 972891882211819716) (lf 129757741613220)) (node (node (lf 1450129) (lf 1187975) (lf 1450129) (lf 1450129)) (lf 797232803100295312) (lf 14027432137) (lf 16040943847)) (node (node (lf 119309428072601) (lf 123155503644696) (lf 119309428072601) (lf 119309428072601)) (lf 103916399583387) (lf 123709622395033) (lf 8523604031)) (node (node (lf 123705863954589) (lf 15705227350) (lf 123705863954589) (lf 123705863954589)) (lf 15235326147) (lf 123710025195735) (lf 3277083))) (node (node (node (lf 1630343) (lf 3309947) (lf 1630343) (lf 1630343)) (lf 129204361715875) (lf 129207314768067) (lf 6913040425)) (node (node (lf 1220629) (lf 15301927012) (lf 1220629) (lf 1220629)) (lf 103915996995749) (lf 186923151433748) (lf 9372022478413690945710)) (node (node (lf 120409073885339) (lf 138549740404776) (lf 120409073885339) (lf 120409073885339)) (lf 4094074925) (lf 999920078253867210) (lf 17249067233)) (node (node (lf 8338730055520019054755) (lf 139653010145376) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 125907571876035) (lf 9371954918371161194702) (lf 3522869))) (node (node (node (lf 1417361) (lf 1187973) (lf 1417361) (lf 1417361)) (lf 11879686309) (lf 15906513101) (lf 1071986469458690250)) (node (node (lf 117108525703317) (lf 12080783412) (lf 117108525703317) (lf 117108525703317)) (lf 1515577) (lf 1761367) (lf 1859763)) (node (node (lf 12684861595) (lf 117660227125306) (lf 12684861595) (lf 12684861595)) (lf 1135011022429913244) (lf 123709890978005) (lf 3547567)) (node (lf 125905692598437) (lf 56630687899719) (lf 123710025179297) (lf 3391811))) (node (node (node (lf 1433745) (lf 15033171973) (lf 1433745) (lf 1433745)) (lf 12819243183) (lf 14966989007) (lf 139104127639757)) (node (node (lf 118208171532435) (lf 15436226662) (lf 118208171532435) (lf 118208171532435)) (lf 8120639529) (lf 119311441764553) (lf 1040443)) (node (node (lf 10805829783) (lf 136352864600136) (lf 10805829783) (lf 10805829783)) (lf 105015844126878) (lf 9298167940976811344028) (lf 3326223)) (node (lf 96218610196643) (lf 8486466157489772093574) (lf 15369789635) (lf 3424599))))) (node (node (node (node (node (lf 1204357) (lf 3277149) (lf 1204357) (lf 1204357)) (lf 1035920284480454790) (lf 5436416009) (lf 15772442819)) (node (node (lf 1433759) (lf 15436128358) (lf 1433759) (lf 1433759)) (lf 12819226791) (lf 14966972615) (lf 16980484301)) (node (node (lf 1253401) (lf 16912449553) (lf 1253401) (lf 1253401)) (lf 136901614280857) (lf 123709622509721) (lf 141304224653533)) (node (node (lf 14966579355) (lf 123159530176596) (lf 14966579355) (lf 14966579355)) (lf 4094042145) (lf 53332690034775) (lf 3277077))) (node (node (node (lf 1220741) (lf 3252619) (lf 1220741) (lf 1220741)) (lf 828759099802173604) (lf 972891882211803272) (lf 131407143526599)) (node (node (lf 1234000593027235859) (lf 12483354682) (lf 1234000593027235859) (lf 1234000593027235859)) (lf 12550824083) (lf 14698586323) (lf 16040911055)) (node (node (lf 7969822190145161576584) (lf 138548666662936) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 855787295844221098) (lf 9150593986187843240088) (lf 140203773386943)) (node (node (lf 1008894837821472912) (lf 125358956118106) (lf 1008894837821472912) (lf 1008894837821472912)) (lf 15235375299) (lf 140202833862871) (lf 3424553))) (node (node (node (lf 110512261243017) (lf 3506557) (lf 110512261243017) (lf 110512261243017)) (lf 1053944579064430763) (lf 5436448837) (lf 8120999977)) (node (node (lf 46732801155093) (lf 16643981319) (lf 46732801155093) (lf 46732801155093)) (lf 103915996881045) (lf 121510330785941) (lf 17248936113)) (node (node (lf 837756402579759250) (lf 117659824472116) (lf 837756402579759250) (lf 837756402579759250)) (lf 68723570810925) (lf 1810525) (lf 1157564759124410592)) (node (node (lf 29140078370853) (lf 139653278580836) (lf 29140078370853) (lf 29140078370853)) (lf 125907840344261) (lf 9371950412022486253726) (lf 3522871))) (node (node (node (lf 1417373) (lf 12080021509) (lf 1417373) (lf 1417373)) (lf 15906349229) (lf 1695823) (lf 1941613)) (node (node (lf 7822230220957683957892) (lf 14227767313) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 466969) (lf 1540282755446259734) (lf 141303956054201)) (node (node (lf 12684861589) (lf 15704997946) (lf 12684861589) (lf 12684861589)) (lf 4228341807) (lf 139103053766869) (lf 3178765)) (node (lf 8412526037914533249156) (lf 98531217821735768159698950) (lf 141302345474257) (lf 3440975)))) (node (node (node (node (lf 1335431) (lf 3408225) (lf 1335431) (lf 1335431)) (lf 26940786663461) (lf 110514274869385) (lf 130307497681093)) (node (node (lf 1187857) (lf 16644087928) (lf 1187857) (lf 1187857)) (lf 1450033) (lf 1712209) (lf 9298226494919463764140)) (node (node (lf 10330428900450345598984) (lf 92369177608216) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 136351858458776) (lf 123709622493385) (lf 140754468831452)) (node (node (lf 8191210140627843104918) (lf 136353669906516) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 1441185969377509408) (lf 69825498701911) (lf 3375385))) (node (node (node (lf 73735) (lf 3449251) (lf 73735) (lf 73735)) (lf 828759099802157192) (lf 129206509478091) (lf 130857387704486)) (node (node (lf 14161191059) (lf 14362001415) (lf 14161191059) (lf 14161191059)) (lf 1387141674337476644) (lf 14430134467) (lf 140203773485287)) (node (node (lf 10404368998033204142098) (lf 109962437656616) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 855786745484361882) (lf 12765570287955624935450) (lf 1153061708313116862)) (node (node (lf 11208532131) (lf 138553095848026) (lf 11208532131) (lf 11208532131)) (lf 55530236715075) (lf 122610245099727) (lf 3244337))) (node (node (node (lf 237585) (lf 3441023) (lf 237585) (lf 237585)) (lf 4094042157) (lf 7315497029) (lf 131407546245291)) (node (node (lf 86321931657363) (lf 17046683655) (lf 86321931657363) (lf 86321931657363)) (lf 846776247694688404) (lf 121510330671253) (lf 140753462198480)) (node (node (lf 2214830101) (lf 126455917625396) (lf 2214830101) (lf 2214830101)) (lf 139100906021045) (lf 68725718605909) (lf 3219847)) (node (node (lf 95119098552483) (lf 139653412798566) (lf 95119098552483) (lf 95119098552483)) (lf 8412634141899923931268) (lf 12986944728738600452128) (lf 3408193))) (node (node (node (lf 253969) (lf 13422862408) (lf 253969) (lf 253969)) (lf 4228259887) (lf 7449747535) (lf 15906726117)) (node (node (lf 5838675991) (lf 14630469649) (lf 5838675991) (lf 5838675991)) (lf 3825639465) (lf 122609976533143) (lf 16711876792)) (node (node (lf 1302559) (lf 116561655005256) (lf 1302559) (lf 1302559)) (lf 516127) (lf 139103322218709) (lf 3293453)) (node (lf 2751782947) (lf 127007486189767) (lf 8302034753247350751392) (lf 3375445)))) (node (node (node (node (lf 1597603) (lf 3457383) (lf 1597603) (lf 1597603)) (lf 97318121824421) (lf 114912455598217) (lf 129757741858980)) (node (node (lf 663569) (lf 17046741118) (lf 663569) (lf 663569)) (lf 11879702701) (lf 14027448525) (lf 1648386740300070958)) (node (node (lf 119309428007063) (lf 116558433779736) (lf 119309428007063) (lf 119309428007063)) (lf 105016045559987) (lf 119311307448473) (lf 1153060608667254972)) (node (node (lf 2214830105) (lf 123159664394326) (lf 2214830105) (lf 2214830105)) (lf 13356277955) (lf 69825364451415) (lf 3522841))) (node (node (node (lf 1122439) (lf 3162491) (lf 1122439) (lf 1122439)) (lf 129204227498147) (lf 120410416439491) (lf 1071983720075411622)) (node (node (lf 12013756563) (lf 15033171975) (lf 12013756563) (lf 12013756563)) (lf 103916265447603) (lf 8043744303020015894674) (lf 140203773485231)) (node (node (lf 120407194837147) (lf 126455112319016) (lf 120407194837147) (lf 120407194837147)) (lf 8389107771) (lf 121510733439179) (lf 141304359002337)) (node (node (lf 12013854883) (lf 15705309280) (lf 12013854883) (lf 12013854883)) (lf 55531042054213) (lf 140202699612319) (lf 3391797))) (node (node (node (lf 630829) (lf 1106053) (lf 630829) (lf 630829)) (lf 11611234469) (lf 15906480331) (lf 131407411962027)) (node (node (lf 117108525670547) (lf 11274616849) (lf 117108525670547) (lf 117108525670547)) (lf 170428463513622) (lf 972894631594852500) (lf 140753461969072)) (node (node (lf 6241624093) (lf 139650057355316) (lf 6241624093) (lf 6241624093)) (lf 139100905971869) (lf 68725987057741) (lf 3449251)) (node (node (lf 125905692565667) (lf 138555109113976) (lf 125905692565667) (lf 125905692565667)) (lf 1630279) (lf 123710025212121) (lf 3522881))) (node (node (node (lf 647199) (lf 14362386518) (lf 647199) (lf 647199)) (lf 7449600047) (lf 100949364644900102929465414) (lf 139104127639781)) (node (node (lf 87421443301523) (lf 15301640209) (lf 87421443301523) (lf 87421443301523)) (lf 66524279119913) (lf 999917878962077846) (lf 1024091)) (node (node (lf 4228112407) (lf 125357748158536) (lf 4228112407) (lf 4228112407)) (lf 8523341871) (lf 139103053717661) (lf 3244303)) (node (lf 6912532515) (lf 127008023109831) (lf 9445746396616225063072) (lf 3539285)))) (node (node (node (node (lf 172037) (lf 3285391) (lf 172037) (lf 172037)) (lf 97318121824393) (lf 7969930299079227113608) (lf 1892455)) (node (node (lf 1712273) (lf 10201653272) (lf 1712273) (lf 1712273)) (lf 12550840499) (lf 15101206733) (lf 17114718443)) (node (node (lf 6789122479188201341064) (lf 125354526933016) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 105015911276715) (lf 136904298930329) (lf 1720444884026638398)) (node (node (lf 123705863954585) (lf 136353804124246) (lf 123705863954585) (lf 123705863954585)) (lf 13624729795) (lf 123710025195727) (lf 3227941))) (node (node (node (lf 1122313) (lf 3342715) (lf 1122313) (lf 1122313)) (lf 129205167055019) (lf 981897982156300482) (lf 8121016393)) (node (node (lf 29138736029715) (lf 15435874311) (lf 29138736029715) (lf 29138736029715)) (lf 103915996995733) (lf 186922681532436) (lf 17248936173)) (node (node (lf 102815008776339) (lf 139649252048936) (lf 102815008776339) (lf 102815008776339)) (lf 4094074909) (lf 999920078253867162) (lf 17249050873)) (node (node (lf 1351717) (lf 126459138850916) (lf 1351717) (lf 1351717)) (lf 117111747289283) (lf 8265145767599913156766) (lf 3359031))) (node (node (node (lf 1679505) (lf 10200743941) (lf 1679505) (lf 1679505)) (lf 12685025453) (lf 14832738501) (lf 1071986469458690218)) (node (node (lf 117110136316053) (lf 12482723857) (lf 117110136316053) (lf 117110136316053)) (lf 466997) (lf 52232641372183) (lf 1728691)) (node (node (lf 14832345243) (lf 119859250413626) (lf 14832345243) (lf 14832345243)) (lf 1135011022429847708) (lf 123709890977997) (lf 3383707)) (node (lf 125906229469349) (lf 47834057990211) (lf 141302345490641) (lf 3227975))) (node (node (node (lf 1695889) (lf 15033475168) (lf 1695889) (lf 1695889)) (lf 16040468655) (lf 16040730831) (lf 139104127639725)) (node (node (lf 711652314142883974) (lf 1916945) (lf 711652314142883974) (lf 711652314142883974)) (lf 8120639513) (lf 136903762043093) (lf 745531)) (node (node (lf 12819112095) (lf 138551887888456) (lf 12819112095) (lf 12819112095)) (lf 139650796044462) (lf 9298167940976811278492) (lf 3522835)) (node (lf 127004935774371) (lf 8486466157489704943750) (lf 15369789603) (lf 3490135))))))
set_option maxRecDepth 524288 in
private def p2176902 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x13e2540c73b0e82225437a88908f47209c3d14a7f8042007c1594a7d87e229ca53dc3c9084d29e633b871094ef14543744a758ffa20bc42747df904e1f7a539c4a509fa13d2538c6a50dad292652487b694df1414536c7450dd129ae1f885090c661b6c27a4a6986760aba533c73b0a3e1bb2529c45514a5299625284ff09e5298e30c861708c21a140364a618c32185c23083cc94b3122452c4a5f8d7612240464a5d8482199252dc69d0cc92966145808c94af1ce43944a558c0a0062095c12b136d294e22b870e86371b7c18d853e94a308c41954a4f86f60de40464a4d89760f5c1d583a894971aac5214a49908620aa523c0f301e227ba40bc825102d290605e84bc825704ac52089bc948b12ec51dc3ab0c291dd605986e08ca30dec2dd8730875f12ac370412b947626ec328812b047e090411c88f5117221fc37d8775134a10f421d8435075e0064046806d028a0a9c2b68a3c948328ec4dd812b0ca2196411f88f5117229041bd808d0906290e39a8728948304ac3288a3b1376196451fc7350e5528ee328812b047e090411c88f5117221fc37a86f7137a269421e843b086a0ebc00c808d00da28ec0a282a706f605ac1944a3d8652063429f4a3b8ca204ac11f824111ea22e443f86f50dee26f44d2843d14520064401c1450a7d19460958241117221fc32886db075e269437b89bb100628ba51cc0ef05ad28de1db84ba946b07cc16a4a33923a28b60778a21818e285e27184bd1423285c3fc480390fe22e409582410ca20ebc5104651825608fc11c88f5117221fc3288803137a1bd437d89bb134a050c0a2813d011a281c4fc806d0cba15ac245853c90071944095823f047223d445c887f100626ec37b89a50286051409e8a291422281c036853d116f118c32e4803916e28ac32888f510fe057c4fc88b714611946516812b116e200c2a289a50df626f437b89bb0ca228cc3838728946722dc4018545134a1bec4de86f7137628c639a8710945b200c2a28a21934a1bec34f89bc8ca3194438a864f0e61194618f87150ca21b82401c12b0472090411f8803134a1bdc4dd88b70df626f45108a2d145f19c432e4a2d8c9e1c843884a218dba194438887250651200e47a88b910fe150c51489bd0dea26ec401856d00d922de095823f048223d445c887f063a22dc4de8a2113761bdc4d283af0a8a28a62db85b50119288645b89bd02560c645104a258eaa1edc1584a238c021b82510c735143f1a7c3954a1b818212f250bc75f0fdd28563af87f909c1280e00281cb140522de095831d048208e447a88b910fe1bd437d89bb134a0d4c03688038ad6150c1d7c4b509660062095c8f510fe04ac1d786db0dba0cb440188b7137a1bd437d89bb134a0d4c1a88543142715ac03648b7900604ac1d786dd065a0cbc36d88f5117221fc1bd8379142202343308a0b13761bdc4d285b50a89200e09583af0dba0cb419788f5117221fc3ba89bd06f60de4046842f0876200a1d7c12b11ea22e443f83af137a284c5088665116e0cb419582a5054e289400c48b7917223d41d789bd14262844332865f025621fc50588b713761bdc4d2843b011a0de43ed832e94270ebc4de812b11ea22e443f837b06560cbc36f82a5054e006445b8663141626ec37b89a50b6e1512505c35313f122de47a887f087a10cc401c9a50dee26ec1a9835100d90ebe09588f5117221fc37a86fb137626941d7843d0eea0cb43edc2a5054e00623bac6f513760d4c50b43af8cc627e41a9856d065a1b7c2a1412b91ea22e443f812b02ba0ebc0a18145140e1d3c50889bd0dea285c4dd89f914291d3e32f866504ce115c03643af8256057447a887f134a286c37b8a0a825704ac47a88b910fe23cc45b887d142602840a280b1054e02e409c80ab027e269419386fb0dee0d8c51089bd13760de44fc808d142a197c233842f0902120c21485fb0c0213e438a8711136626d44cb85470af61ccc4dc82e913c220a43af87bf0fb6200c16a82d70a5e07dc0fc80f301de137c03c891d0eea1d3c3a68005072a0ebc1d58a2912e9284e47a88b910fe281c50f8143027a284c00c82a5064e288432f866513f210ec4dd808d0dea288a50fca1f0292057c4d286f7137628ae3388714943f269437b89bb0df626f443f88b9140e23d409a89f9143d28a628b84d6942723d445c887f028604f4504843d13f219944dd86f51425289e14381bc944b23d445c843d0872269404686fb14470de44de4a21830a23d445c887f0516023435a8485137a285437a86fb1376269409e89f89437269437b89bb142a23d443f815d06a201b422a8a1a943f1a7c32f4a1d83da06fc0de4a1b934a1bdc4dd86fb137a286639a870e942f23d443f86f50df626ec4d28351086a01b250ac8f5117221fc33186610c0e182400c8145027e269437d8a13937a284635b86b50119283e3ba8a0d80b21da63a78768941727e44dd47498e920012504c607087a198a503c6070c120062502c005140701643a488390ecd280616a89ff905227f642687be93f71dcc41c87e893f319fc33e806c93ef10ec2da853c93eb0fc427849f3886e0ea24f8c639136527be0fb81f913db001403c874d10761dd24f5c77500f127a61ce83990cb9279e25784b1003127960ff863293c7037c26b49e185d21b924efc1df0c3127760a3800700d9) (ReplayFast.packedGroup 6 0x66c2718a178ff21d7c40685d08eb7066c2e8453191d216142a3807f00f6227402f805b0a6217142c18a17120a1ccc3ad8102942f23b40748a1709c602f43fc8b990ebe23744148b288a6303a447488ed0b0a151c04d80990a622374510890509c6285c3fc80bd018e1d7c46a8829170e04a2510c8e90a8e16142ec853111ba03a4476875b144223523adc0e911da026c04c807b113a041400980a9016202cc09482dd061223645cf87c50eb61ffc2714b9f80fa017416c82d703e60d8c1b8836511fa2434470872b065e1abc12245318136026403d889d0a622e644828103060e04a25ccc0e911da027c04d809900f6227427187f90ebe1fbc25d83ab020604a418188d90c96109c472453181d223b405e8a1681cf23b42a3807f00f6227402f805b0a6216042e3857b17321cdc2eb8ba3174a2e7c073441f951220a2073c8e90dbe2e9c04f809b0132227442e8bad11aa048405780e700321ea418183a10736241446c841f0c9623925d6c8e90dbe2e9c2c28bad0652238416e8baf97421ffc07783650eb61f1416b4bad85ba16141b18bab97421ffc3ad87c514712e9e04d80990dda049c48288d505fe2e9c5d4ca9d09792e9e05e80c7059623725d2c53100be016c2bd858100f601fc2e387370e1a2d825d1c07b00b602e40a44ba181de138a5cdc75f01d22e6a5cfc0b50209039e02d885d015e039a5cec7ef01de1d7c5cdc7f909c52e465c882b09733005c009853100be016c2bd85a7096d2e5e1d3843e972b0d3c1be4b93813e027434f86710da92e4654487b4971f0cc438a4b8d860a1baa0c9c1930ba52d5e04f80990c922d5a5c5c5610e252e2622085448faf182c370475d8eba1f5a5c3c2dd0dc92e1616a820f07152e0e0778b8186ca0b5a4ffc9ff05ad2dfe15082a300312df639f86ea96f71efc426878e880b1394202810c832f065c061810a96f300143d0874d90761d325bbc199141f283c03c4b7581de13925b9c09f013a017c02e86a516c62dc634786d284a30944126839096df0c141174b6d81860ac25b5c0c7097d2da60cd85d296cf0ccc1c64b6585e60ccc1574b63813e027439a8a708ecf1d9c02c4b61813e027436c4b5f8a4223545aec0c709791d2e1eb83ab08411d263a5874896b70f742704b59818e0ac25abc42111c92afe2568abe86bb0e6422983d286b70d74033835a96ab129c29f4b538e261c442bb8ae095ef127c57b4b51816603fa5a7c45d08b218525a6c6a91697080c3174b4994a610fa590c3f716412d1e231806d0ae61a3a5a2c45f07992d0e00b83f50c5a18cc354820492eb2d0c4ba850512e12d0e284851b132d2d0622f83d2967f1aa436b4b3d8136027c47688f50a0a17d259dc039007a13e44584b3980ba017c04f868f0db12cde4c08649138d2cd6014802b10de190c599c649110e220c598c5f90c312cbe4d184ff13252cb659689790c9224da596c63b0c7a24ba509c56d14252cae1f7862c96530bcc3724b2784fe1b3a592c82b13c12c8e3aa880f0ba120962fc89de8fc720943f14b218d4e18b258fc29f14452c760f6863696370f5c31b4b198d4a18ba58bc62f06ca07b416a4b0384e20e3a3abc26300d9008e446802305ba2c0c3754023911a1d5c42f8b0300451ea618386ec8047008c010801f162a219c15987bb0eb61ba43fa87a8962b0c1c37547a98a321ea2589c6010c592c0e4468739112a1bd45814b11951a1302587c69f14ad29d653a84e0961b20bc3fe4b0b94221382544c84d0ff121f6183850d0ddd1d5e077875690eb129c37047958bf61b823abc757111a0bb40748757111a1e5443a487181b2051405d47958dca008c00f801d105620cc3aa875b0fe21e5425f811110e2066c544887c9613008400f8a9a95c7077c540c5fb0efb19bc30b475380f21d4c3be475781de1d5a3dbc6dd0cbd1d5e074887505ce1edc3ab887d0a0a1ba2431c4ad15c51ede3ab8a8110f91d5e42980230042007c00e801b033604443c887930eaa1d5c3db87f110220acc25f886710e2129427f8a6509ea16142e8854709a213541cb80d900320a8437086050bfe22144408a8b0c7a218a575caeb09812c1e3f88843101d2c161cb83fa96071cfc4484b01869e1c5257fc145065d2bf6341806c95f719bc36947a7905e1e9a57cc3c90c292bde34186d895c31a1c5704af589121b5a579c5b915e31ae43944aef87e218b254fc72b153e1cb2576c28701192bae3f985d515d31d5c4084ae78f9e2b9642187b695c716742794ae18d1201b256fc83315bb20543ca4adb8792186256cc3c509a12b5e3df8ad5909a1f32569c75710591e6641c879895a320b441787d0959f06341c14acd853e0ca23cdc83b0f352b2e28a86ee95930d3c1944ac7858e186a562c023003e12fa561c1df0c2d2b061e5806c8f5312fc43847598eb21ea255fc5af0876151255ec68d00d92aee352872a9573210c4204ab789fe1ba255ac5090dd12ace2828ab18e761ba2557c2d5155b2aa43df4aa3894e2a8a555ca99055d2aa63af8aa790521b92552c43d0a892a8e2ae853e95431d743de4a9f8b761ab40464a9d952e1fc254dc2b315331edc54bc75510561b92543ca870dc92a563ad87f495270acc548c7f5151f20543dd4a8d90861fc2545c3050ddd2a2625284fb09e6169c2ce88950df621e2543c829150b21344254a838b62)) (q (ReplayFast.packedGroup 6 0x30be02d805f0b0630b461588fc985b18e431f88f911ca13f46084c2b81ce01f403d86a518531cc4394872306f9309e32d832e984b18044804c2380f6016c610c0b7028d307e00a83f501fe13e260ec85d113a2dfc3704b9997321b82603c7350d4a1ca2222cc0711e211145b18c049553027c04c889d00fe109421383bb07fd1116222890511fa2aa45d24c1b87f6005400b83a318330aa43704445983211143744b9f813e027403e807f17aa2e7c36c4c198e7e301a60bc09f013a199c60186d295532aa46034c118c7e304260ac7450be9304e14f8794982329ec4724c0f83be237253dc09f013229ea554caa9120201fc02f86770bf6197421f8c0d87321852600c12911a92eb615186e095531114073809f0136016c02f868112021a742fd88fd167a24145d68aa90af52eb63a185f4967b1a0404f809d0e7e1b62554c63f0c2a0f244724581894a13c2222c0e700b6017c5d685c90bc611144768b3d09f6140c482858118022392547c7f5109b2a3c1584445975a23c402d805f0a8e111448285110a3e146c474858111aa239455488f9076e12ec3f7884d0ff22ed4486859717412ede07782e717420dc45df82d6955323c46028bad0bc6017c02d8445120a14442c080e70e5a0d8c28f88d511d2151c55488e105ce2edc46e8c0b869e1a043884c098026005c25b4bb781de031c25e82d713fa1fba554c0e70e5a01f403d831306f9291e16b8a4705a91dde3bb8078888b23c42228597121a2eb42f18bf2888b23c45548c04885711142154aa985d22eb43728c07176e14745544bb7905221343fc8bb6980f23c437b8908975b23c402d805f175a15fa600c09f013a1b64340864511f12eb60738bad120a3004602c6fb1219300e34e89008ffb204441787fd174130063998bfc97ff1a045184bb1813e02745d84bad8df62eb44864bfd97e21ca25fdc58717412eb639a809f013a2eb45ea4aa9955223925fcc2f90dc92f863578900955318fc5b188fc940f145c4fac63f11c921063fc82e91551204e55682d68f7f2054409472380be016c391873d0afd1d7e25289f48e471cf45f780e7113a017c02d885d0b06129c39186e10fb60c84420472397de1c8c1b180e714ae241417486e505d2016c02f8583120220a43af87bf0dba129c073889d00ba016c42e8a07028a151432d832d06c203645f080ba97ef00540a28b8897eb0abc0df861897df039c4808be98d3e1cc25f0c0e905ad2f6e1e186149083151421e89008eab196422045d981360264183851917d1039e5f7890917b62f8447680e70b0a151c03f807d00f6227402e885d17ea176439287210e7223d42df8905094e14cc29a8ae911aa0ba4372882910561d7c3aa87f910822fdc06f86f911c20a7c19786e10376091450384e301d202ea5fbc90900ba016c46e836106821c1437c86671202238432e86dd06512fd65ed8bf397e2027c04e86d6952f2a5c4204bf18d3e24025f7cbe101ce01fc03d85670ade16fa5f0cbe117b72f6c5f6c90917d71bd44864be981be04a25f3c6e5120929763048a5c97cb0d8c3954be381b20b3a5f0c05b00be169c2d8857f17bf1cd45c94bdd861a037c18845c797821b82073c05f00b6039c2e385a70b6215ea2e3c5c717b716144868901109719c404f809d01322f54348869d0db223f439f890517ae212c3af88290dca18e432082dd05e623e446c88dd17b3077c1174bd786e21c7a5eac09f013a1b5c38386d297a7027c04e873f0dad2f462fd8614979f027c04c83f10a1210925e6c5090ddd2f2606382b297771ba448247c3905e1f0a5cfc6710d792d7e0638ba8949b180432e474b8ce224022e3c0e700be016c2c1859d0b01039e03f807b01ce24342e285c70ac214c637a890881cf017c02d80e70b0616842c040e780f601fc29885bf0a6623a44768b9f01ce16142a3889d10ba2eec36e8b5f120a148c5e4874b054600644f0882910561d7c3aa87f90fe22934270474b920a237417185850a8e1d2a5e4c531173e23a4482852311da16142a382a111ba0b8c3a5c6e5013e0264414882b0ebe1d543fc87f109c21d2c25d4b5f8a8e1ccc5af8bc58e661baa5afc6dd11d223b403e889d16be148458a830911ca2ebc5e28205179223e45e5c6810c2d2f265de83b711fa12ec31987ef178f0f5c50a4bc591ca1b7447688e900fe227442e8017036e0fe4530863311f22ef447e4baf80ba21740d981e296bf0b7447488ed11aa14945af88dd053e2ebc4704b5f973a2d7a5dfc7ff102a1f125ddc0e70dc22efc5dd85fb12012f0e08d811701752eee47e88e911da16142a38bba9783004c00a860a977f288c4804b2396461fc25ddc8f9177a2eec4724bbd87ba0edc2708a1109752eee04f809917720e8c1ce84209773027c04c807f113a017c42e83ff07a610825dac73317272e4c4804b99940e240252ac89d10ba180c52a453191d223b42c28547013602642eb8531173224145da86e5105220ac3af87550ff21fc425e80bd02422ede5d088d4976b026c04c8bb385ba0bfc09388d497631b5c5d6c6d90d4a1a045d3c8fd174b18e447c4ba385da1b925cfc8e91732241429885850a8e23d404d809915d22354093812105ba02f45d44ae985fe066c37285d115d220b25cccb990bb21ba2585cb0b09792e6603f807b00be016c2e28583170f1ccc3744a2181de) (q (ReplayFast.packedGroup 6 0x129c2b3871316aa2b5629e826702ba294c036438183120634532437f8702021c1bf47f985ce066c5d0838d15aa1fe261fc3f908f612243694c1b8aee15d40364bb58ae215cc0364b958b162ba2559c58d0ba611ac2704a9f80d201ac1ac4a61859a0b240b380e4949f29844f3c02b0c31213622e84a28f7b1ef442680810106228c4f38b95146219c446249e7909a1ce4395869f11892776172896f86ca0b52426c84d176a1ce454f884d0e722ad45da896f0d5a09f439485a7188525be5da884d188a1ce455a808d0b7606243948ab3187e25bc25783fb09ee14344ee87390f7a279c4268bb5011a16ec58786eb0616312c52749e78db61bac1828869129a279c3408b3b83a6185a4eec84d176a02342dd8739161e1ef44ee86eb060a2542527ca310db20d5414e496f8e7216ec0c48b0f176a21345278c45156a306c27c83fb07461b844b78a31056e1baa4b7c6810dd60c143facb2d13811ef6622884d0e722ad45da84dd05561ef42d884ad0e5a1ca459d8a4f0d5a02340c48c1a8f7b0aac6228739156a25bc3fa8c4d001e004442b88bd0d021bac374870f146213fc282816b168a1ef41a8857b0c3a116c0f182210db131364268bb50e722a7c622896f0fea213439c8ab5176a293c3de8a3118971a044e04c45909a2ed439c86a5180e1ba439585bb09d618d4576c03b15d925be4268bb50e7219c434f8a310e56311418c8a4f0cc200445a447f58e722adc4268739176a1fd44b78c498d5a28a61bc872a92df231451447f58e722ad45f887bd0a1a1c4c2a386eb05ba1fd2426c5b914951fd64b7897b076e18ec25d896512421fd40638333109925be4b7863b131530ae14c86ad0dad27765f88739156a2cb43528c070e5613ac31686350c0a00ec143820492eb009c01584d68f7b311435686ab0d3e2ed439c84dd0f7a25d42d884ad0ad61cb459d808d030a06242a284f9073e11024bac7bd02d61ce45da8c450d561ab434f897500d6231404685bb0e5a06245598a650af525d63de816b05560d623dec739176a311426e8a1904ce1a0434386eb0dd20b7428685050f7a16c4256872d0a7e06140ae89dc8f7b1b8c3818c2b0d3e1ef44e086a506620edc4ba89a9136a24842a480c7151e12ea623c25f06b130fe3608c3e988b2ed439c87290e56169c2dc85bb0dd214241be827d18871b4436b86870945310625284ff09a930fe251845b0e1d28a60468a4f0b761cb24bac7350dd60b74374863b0f7b286434383310d5a1aac34f886f12ea22a448a8ae1018e05741588a290f7a25cc3ec85490fee12f2617c8c90119306e60d84f898571a7c6178c2b131928a651483a58a7e15041d28440987b05742a14c2b8d4a1a7c50c8c331856136c4e489d10a2a18ec4bd4c2b8d4a1a7c50c8687185600ac5708353187a18ec61f86e913a11dce41c8772987f25ec28a89d0987b00ac15589cb0dd2145426183cf002a005c1ce8c18987718ec4d44c398732110261bc9ad0a2a25ca619c02702ce2b82617c69f138130ae39a873913ad30a6013802b09b1300e47e8c03121a2e946154c038a622e965d28c0311f92e963ed8ba512092e7e2c78bd6972703a408f88d490971ccc39447db90961cfc5c9884b0e7e1f6c5cf484b81ce24244258bea97e31ce4374484b97e2295a3f8c66f12011f6e48080e718521fc44808c290fb623d42ec890d0b1e212a5bfc85d113a2dfa614c90918562faa612c69d0c592bee480809f013a1a7457d4bbb8a2a29ea3edc901088a039c2b089090fb62faa3f9c82f0fe612ea5ccc82f0fe5295619286e08fb71cec3ed47f18e661f6e35787288bb3111447687f1120a2e6428684ad0fb61b8444e80e70bb213e403d8b508fb72404073844511da12b43f889050bb213e43ed88fd1732142447285fb0c7623e23edc07f00be29543008c308bb323b43f889051732142444e807f0bb20e8c61283fa8bb3176422288ed095a039c42e889d0dc22eec2a28c23064a1f6c480867114112eee47685d90fe224145cc8509113a01fc1cf8c2f07f51e4e417879297331fc448285d90e7e1fc45dd45d98bb21fc448288ed00b6017c27f85050b05176648485d917322fbe37c88e09733111407388ed095a13c442e889d0fb60e7c2a2832117de2faa2ecc4450fe2241407388ed095a13cc2ec885d113a30a407c8b98985312b4279809d013201f403d805d10ba227403f805f01fe12b427980130dc230c42fd860103d2082c1148bfd86161bba2ecc44517fa157447a87f1120a039c47684ad09e601f403d889d00fe017c2ec88d501fe2d440588c33121a1b8461885450caa30a2619c4ad09e602c403f805f186e0d8c1ba8c3311c130de25684f3016203a4484871900fa01ec03f805f0706066c1738c3311c20cdc61ac38d15ae0b5a619cbf7065e1b8460ac65b0a892ff607387f1120a027c04d805b00be30542c147f191da1fc45fe475f89fa1d7a5fecbfd17d92f563e182d68fe323b45fe890d088a12b407387f109f203a41b882e910251f1e3ec87c68fe32ff461788fd088a159c474807d00fe151c5ea86bd0ce20ba4372882b10861fc425d863907562f4447c4c2f888a12b4073807d00ba217444e807f00be0fd461786e10fb6308c2a284410ce21a7432f81b9048530be3138bd49807300c5ea4bfd97be30bc073873d17f930c600a80b11711) (ReplayFast.packedGroup 6 0x343e24483f89a1b17e43164d0b8d021852684c5f90c29341e4538a4916513416338870e9a071e143b54d01812e024c2e948f191e20044006800f0ffd33fe323893699fb14843744cfb8dfa1bfc4d8478b8f161dda67cc551077212ea67bc63d139533d6323893299e725242c3894699df20ac6774cf1925a191c4b14cef8dca33b617582e31255229e19988a699d71bf437d895e99d333a467589a50b2e265a675c58b0b1e2652674c9bd1346161c4d84ce784661982672c4d7072e13d2671c47d090e1092670c365066e0e2a66fc24115f9337620a86d299b703bc2734cd9830e052266bc9c70c8e24fa66ac3cb0c35334e101863699a30904644865e999f322432e4ccd8116120c665c665113a090a664c6f912cd331e01e803909e933160c581029987121c1ff4cc18dee26aa65fc187028d279e01489e6997b021c2e24cbb8052009c1664cb98c12170615086e08b7b170404485bc996f021404085c4996b1be437a896c9967138c658cbbf05b132be0c581049957180c316404b8132012a635c2e505ce243a60fc00700120aa25a1c0ef1235234600b81b9087e1992466c4d702d213421d7c2a3075d22d607385651169232637b88c58df2257a460c7ff0a9a20fa458c013054622c245ec029004e0b4245cc03d007618da44dc1b1113522d62998569113a01b2458c0d9115b0b34165826303c922a6253843d086a14cc1e784d0914f0bbc451c1c9055d22862fd84a70786227e21e83a8913b197412d866485f7066c17d83909137095c0f1489395ae0e2a43dc6031685215e2578c1e803321dc00c485390e6214a421c893108520fe43f883e907b223c41e483b912e20ea41cc88b107120de4378836904f21a4413481f90c2207a40cc88710312056441881490172194405480590da20123ffc87b0ffd023642e808c8fcf21743f347e590b61f9201bc025006d00b642a802c8f97006c3e5404d805231aa025c025009901260128048808b0094025402f812200ba021c091008900be0178042808b00bc022408d90ae0232008c0110119003e007808c801b0034046401991620062429c8ad0031210e4668018907f22e400c483d9192006241dc8d1003120e64628018906f22a400c48279146006240fc89f003120664608018902b22f400c480b91420062402c8a700311ffe45a80188fcf227400c47e591360062041c083003102060408018807b00f400c403b8076006201bc037003100b601680188f97214c00c4085810a006201cc039003101663e5805880f3202c03c476d903e1db23a8c81f0ea11f8640f87e08f63207c3d84765903e1d92002c82700091e7e413879e8f17209c3c54785904e1e123eec83b10311f6641d87e48f0720ec3c1470190721c021cac84307291f2642188048f2f210c3e440a78fb2029a3bfc7d90f2d1dee40a87fe8e0320dc3804779907e1c023b8c83d0e0111de3f38476872b1f741ca40a78efe029a03cc77b00f11db63bc807880b31dc402c476b8ed601623a8c76d00b100163a88004987f0bb46554b4380222d0a4f7c03313dd02e601e8c3e816f02dc05c4c31896a30c260fc011183d2fde25a8bf6991b17ec646419785e2065a59cc09d16711bc618486f098cb0c246324ac9853e2b225d8c73517612d363028b4c96130b8c5844a5f807a297a07ac03101e9296e3008a5a852b025414a40cd803e03320e6c021039907ee01981fa87cf00d41f343e5806a0f92656c60513c9010e00e8042892b025c24a4045803a0112065c01f019531ae12b8c6a909b027c4264b05807a2c125a2c02b16892d060158b4096a300e45a843ff807a0ffa1fcc03d07f10ff601e83fc87f700f41fd43d180560f42026c0370099128e04f84a281c7009c07140e5804e039214ec09d0539068e04d81a2834f026c0d34049806e01220d4c09b0351012e01b804a94b300f452c40ff807203fa081c0390205040601c8100841300ec104420580760812082c03902090f3601583cc83d700a40f541a581360692103c03b040d082e01d820a87a700ac1e943cf80560f3a1eac02b07a907a601481e883cb00a40f241e78052079a0f1c02903c530e62298c3886bb00ac1ae4cab81de204a654c19b05e20e32653c16b0b0632960358360994710ec29e4ca18ce21c4264fc43b0cb93276368847f0db1326e21d86010d62197264cc6010c6d325e25684f0992b0b8451c421b84361082649c047025120be41a86e48f7320bc3dc482d905e20b43724c918bf2323e0ee8616991b19e432e84530c29322e0c38328991319cc33a806c990f27e43884c8584720c9a3b9c77300f1320e217865c9903096c1224c7f8b4e1cb263ec62305a90d2613b827505a9030e0618349056131ee629861c8edf0164405876e98f31b7c1944c778a9a261263ac6d108ba1b5a639c0ef05c20b645df84e698e32ae43fd474d8e9a00123b4c0590ed21eb23dbc7b7064d31be137826d05a931b605786e08de314843784c6b836207a2634c047023d319e1eb862c98cb011c290812698c7151c2e84c6181de245a62fc5210ddd3176357873098b71a4439849fb93f601e262cc241064d315e1f484f498ab0a7c1934c53837e0aba628c3e909e1313e2d88730989b12b43704c4b8f1e043a622c3c70c292bf6197832702ba1d3a2e3c68515f902e605c85c68f5701e43b987aa9887)))) (q (q (ReplayFast.packedGroup 6 0x1ba408bc117023a38da715c5530016002400380ef033638b43fb8b5d0df238aa721c6dd13cd3906003800900160c5c4218e3f8dea1ce444b4e3d8c36220a71dc6fd10d90c5e18b889710ee21fc2c78bb710c201840058009000e1bec3ff8e391c6e1b7c6578105030614fa71cc6df034a05ec711853e9c5f120c2a143178e661c4c43b887f0dbe30a44398061001600240038e2f1c620c5c3968caf1c4638dc40f80ef03362e8471688009c6f009c012800b0012001c71ac121023e1484719c309166a202a718cc1f056e2f12717c7330e261b7c0058009000e16142c3884b0e5a1ffc18b828b0a7e06141be4e2d85ce002c00480070efe1f1c08582d7018e0d94715c869053e2012714c6df09fe25d2713c7c50ef62e82712c1a90346177470fc17f0e59299e39986ed004e00940038a671c3e1434657811f1c4706040d24e21860e19ac1ab834f0ad61f6c2b0806d000e0094013886d0dda143437e88971c3e32bc2db81a5023d387e425872d05160df40c4817f023d19ae45e87130fb6284a1a1c66b06861c126e3c4fb1b8d19e633d867900d9387606f82ca9c3701a4033868e9c330cc41674e1787c20f8c4f64e1586aa0d5c03647578e221c3c30b816b0ead384e3f787f713fa1dfc16b83850215384609e85429c1f19bc3674e0d818e2a3c25f4e0b89421092704c39707fd381e31e893e9c0b03bc4944e0382be0cb2700c2d7144b28943e04dff86ca25b26fec32904b20cba640cacd065a0a0c6404dfb85ae37941b78772915322a42a14df982561bfc4b04df78df237d609589609be723d4007800d107d280e0e28a02984b18046124df1806a28346f44def8676153c6a04ded830603fa6f5c6030c0a20e26f4c4711bcf05e44f54de585ae09cc16c4de387b213926f0c0bf05612b0626a84d702d62b026efc0470845332e36e8cca9bbb0f146d74ddb801e004401c4dd98d3a18ba6ebc0270056136a6eac4f5090e2c126e9c3cb0c2935863a1871290bf031c5fc8a490561008e271841f0dc9007600f801d004629fc6b0885e9ba3043c6e7c77f1001206e3b7881a96b30bc45ac4dcd894e157426a4dcb873e12041fc4dc58e821ba22d4c51b0dd116962d485a51a5d2af63458abc8bef17dc6e24dc9804e00ac439856f09b517de04d809f01ce17da6e3c4a509a9371604d809f0be9370e01a803109c9370602c87ec85eb0bd46ac4dbf875612ea6dec8230d3136ee2688db98732114c1e74db78a7e363426c42f585ea0c4c65a4b858bfe075c30b42f58dfa0bd44ed873f170936d60df8d4713a92e1637e893f13b20bdc19986e510562b945b28365170936ce0cc81550ba136c61e48daf894a13f42684dad814603d26d5c50109a936a6253856709a9369e27e84d49b4b12942538ce89b470f2426b481b903619b26a1c2f11a85368619882b09b3f31046c68b549b23364429e4d9d8cde18526cdc785019936660b882d6979717e45e54d97866632a26cac6090dc1364e0c380ba9b23061c2a14d8f8ba611242e84d8d82b602ac0714d899b121b926c5c6890e29362641987bf1a01361e33b87149b0b34a44f54b6d8cee186a19cc33916d90bd61898cb505e9360e06b816c9b03112c5074d7f85ca24aa6bec451094535ee19b8d7983360e3246ec8dd001a004400788269aef19044a74c778aa631da0bac5f915f104be25284d6814b05d4052812e9aeb1a746b9c643139d35c60bc858d13d535be31e89ce9adb2a641584d6b801e202a6b4c00f1079348e2ab8d229acf028c2714d658922174a6b1c3c90c3935863dd8add0219357e300862e940b0f2426841c1838228126aec3c309a1356e23984e09aa71dcc6a989ea85eb0bd46acc6fd12ad355e38987110d1a284a6aac0a305ad354e3b383b10e9935462fd89b685eb0bd46a7c6fd13b535366948b5c9a971dcc4f58777000a1d9c69483b0987b06d412142f5987a33ec37e893f13aa352c49482f5018e35343dd8a9516ba151c6824d4d85620acc19881c914f2271a6a5c6fd13aa24fc6a589d9062633f444b890d0972260432489c714f219dc2fd8a9f0e1e284c12c826314120f3430d4d4b8dfa275449f82f70dca20ac57288a716ca271c6a4c1bf1a8f19dc6a2c5fb0c2d350e1998d369a832a3c25e4d3f8a160fc427a4d3d8dca20ac54687730eee27ac3b38d290762001469dc0c117510ec61d884ba970b20a441a89fd0eba2e123c5c2d706921e2c07a4b9b9736047a69cc8830cee222a69bc0c719522b9e57382b09a6b182411b865e9a670ccc0ca838c9a6303241584c3d99f60c4c37e890d127e276c4c989d50ace30f438789d90cee191c4e34d2f8022003401d477d8bf21df2696c5fb0cf6186a621c5f90c2d2b56389870f15aa14fa61ec5670e261c3c13384a71852310c61e86770d1601b40ae81670a86136465fc483187130f62b387130e1e099c2538c29188630f40b3806d14a6150c0558cbe987b099c25385671852135426c851508c20f3c0368399187934ae68289b69a5315542a88a0c9527031c5498b5c9a4f154469148bf91f622fc5074d258c9625da2a5c54b1a47124c2e64d21837e187268fc6190c2a09940f14b4f969e128a68ec1c7055d2f1e5e386e4942b28544144bc7978e20a268dc16b0af534661028d17802e06bc5274d15818e152425e4d138922283a688c7810199) (ReplayFast.packedGroup 6 0x20f417984ed10be207a276c009000e002c45e88271c7e225c08e883d05e601840138025186a177400c850709da047c70fce231c3e0692276c4ed01f6392439445dd986a002c0048007023a20f40308027004a1b94414883513fa2a243ae85dd023e03a427185850e5a0d8c16b45dd83220e341b185dd0e5930d60038061004e0094094812502fa06940828c7f06c630d271fc00b0012001c08e883d05e6217c430800b0012001c08e883d004e00941b886e5105220d44fe875d05ae0e3471bc0e90322047a61ac027004a30d245ec29f117a38ec44b4c35825204940c880e9186922f671b800b0012001c08e883d117a0cc40308027004a38fc72585a710fe388c1748e4f10c2047c27688a29c9f002c0048007023a20f40cd838d0fa22b4c5d14e3f9c7e392e72687289c7f21dc71b8061004e00940038caf1c7e2184092811f0bbb17747114e498d5a392271fc00b0012001c08e8c3f107938de14f886d06c60dd444b84c19c9a1caa08ec4c110d20a7c08e88bd1c6e018c030873f06bd38de08e86ea95d729ac59a411d898221a408e800b0012001c182880b15d6142459a4e338c5a38a631986a904092bae37484c110d20a7c0058009000e1cfc39c8cb51085228e0308027004a04a409280fb034913060058009000e228c421873f000e002400588a31086047471488730dba279c37486eb11061424286850505ba21bc40f887f076e031c0cd87bd112e0dc469b83310e26151c2608aeb0fee101c3bf81109c5b1c44338888a9a731434376c3090dd9228e08e800b0012001c45182dd0dde1434170881e9147047445185091c7e1ba25e2c63d1015228e36e89e711060474714887310de0edc45187bb152a2f1459a88651a721bbc28284c10aa621fa69cc11d1c5221cc36f800b0012001c18484c10a8e153c2a987ff10fe167429f85051bda13ca5e2c11d1c5221cc0058009000e031c430850d1c661bba451c6dd13ce220c08e8e2910e6002c00480070cd6031c430850d0dde0c244058341114519ae1a082b0823b002c0048007023a19ac4218bc51c5a21cc69c88271c6e207c72188830e8a1ba428d886f076e39061a08e0c9c6f047428f86e90e8a047269cc66b1a7238dc4304d39823a1d1469c4e2d8dbe14444ba4d3990ee03bc5e2829f10da1bac1b282d70f8a1dec18284e507ae1ba40058009000e202c08e86dd0a3621bc3218887107218b431986b304092f16335806300c20b745e28869053e38b25e2c2dd023a0b84430851f0ddd19ae08e88770016002400387410cd634e4376851f103e1c4c7208869053e21b45e28e458dfa225a720c2e706621b7c61488730016002400382ab17220aa42c2831b1c961ffc2cb88969a7304743a0866b0e260cc436f8c2910e621dc0058009000e0b7415b88271a7216145c88e3190c238ae28f86e89723031c5c88ba09a73001c004811d0e8219ac38982b70552002c69c831b0ffd34e60048007023a1d043358713056e0aa472586fb112d19ae08e874100160024003866b0b5220da335c11d0ade21cc43b8741000e002c00485610ffe19ac69c888305ba151c1db84bb0fde27f454486e90a3e175c40f8ba10b2e225c3968e2186c628e269cc6dd1a7119ae43b811d0ade21cc003800b001215843ff85470e821b7401486ed0a3e146c40f886f1c4219ac4414e219c42165c5e288969c430edc5ce84ba862f04a4092817d0349047608e80070012002c7208b7d1085047643b8317112e001c004800b1c8204744214c7383da31ca08ec73f02392c8e0cd8b2316b9047643f8e2b00160024003811d176e207a69cc0290cd7183469c8616862f21dc43f80070012002c72088431c560c5c2a386dd00c2009c01280650e66393c335829f104e32bc71088730af628b42da85b710c202341bc8e230e56048435d85211032279c4378bbd1105388671082dd10ee001c004800b1c82210c727873310fe38ac36f86dd12ea145428c886f103e279c0778ba1110620043e382d905ae07b41b1872b09160fe43198e449c43001c004800b1c822f14421466b800e00240058e4110861ccc335872b0d4a001c004800b1c82210c43b83171c9e21fc71586df00c2019440c8e210b6e15ec4ba85150a3221bc40f8b5b10021f1c60f8bc501de0b7418282d903e6202a710c00b000e002472088431c9e1ccc335872b0916333604686b7111519ae43b8317000e00240058e411086393c399887f1c56018c1b1818d199a16fc60f8e311c4219ac40f82dd1755333639386dd001233344454e4f9096393634f888a9c971ccc396884b05160dec724c08d0d6a222a715c00b0012001c2c2858f0b0e225c71587fe9c830c5c43f887700c20194381857f1c8216142c788971c571ce47154e41862e018403287030afe1b7c2c189750a2a002c00380090a32207c4378e4311063904722c63b103139060058009000e390434e88389c8321dc36f86dd00c2002c00480070c5e18b40f683d707f2022424384810a8a051c14f8c73104d38ae36f800b00ca295c587872d0d5a1aac220808d030a151218bc6df185221cc003800900160c5c421887f0aa621dc36e802b0052390471588611c6e209c16f83411c8a391e30c88829c8b002c00480070dd61ba41848521101621bc0e483b7055e2a4654884ba9c6f018c030829f060e38b61af88bc823b)) (q (ReplayFast.packedGroup 6 0x50c4f58e431071318e0cd885b10aa006c57487050baa11b46c0415785be002c004800702ae21fc63188431be239641b888531c5a225a72cc341018e154c6a04e2d9be20dbc1b680070012002c63188430682055c43f819b05be15fc72d851510ee21bc716881113ce17442c28e57961e20e26b2c58d1ac938b6077885b10aa006c3dc87c3161a378415782d91bc606b43a68d7113d60f6c66d4df1800e00240058c6310860d040ab887f03360b7c69b838d10a61f4472d87c3147221da631c0070016002463180191be2055c43f8e5b10e60b7c69b83310e7e38b2709c73f0dd137c6075806100160024003836306ca0dc440288970e661cac39685b10b7216ec6e6ccd9011a0a141974c6382ae21fc0cd82df01d6018c030800b0012001c26e80ef0f22214c73387ff0b0e2edc271889710022c3439987c710220b5c1b183650e5a1cac402848b19b216fc1978087048a193c631870e8f2303bc0cd82df10b6006c063810b0f221e3c5468ae513fa2a245ae82b105ae379427184e50aa215542f8c33d1be1055e16f800b0012001c72b887701de37343a08e59018e055c5c88a8f056210142c285470f7620dc56e851b021606442f841579cae21dc6e68e59018e03bc16f8e6b1c26055a6e6ce5710ee03bc16f800b0012001c42183411b9a144428d887310de10160638e0d05621ed43dd8a8915ba10126e6c0070012002c421834105be009c7368547151e214c6e68c1e951f031c5478b5c9cdb0d0472b887701de0b7c015802709b621cc0638b91056216143da87bb13fa2b7416b810b06e2064444b873b0be139ae0058009000e0cc41a088430e821c4a72bc0070012002c73588430a0a1ba439d8e569cd714146e2457f80c200ac013806509ae375c253857e9a8b202c3238883005600a43208d449c87119c721441f8dca107c27249e780160024003887f13ce2302734c6451ca7220c729802b00521872733c02b004e159c732c4a709b1398e01580251ca22cd24f6c3d913d93986003800b0012214c2898dc89cbf165c7134e5b89fe25d625289749cb3002c004800710a614446e449e780160024003855313ce129c4294e45847e222a721c23f011938f63ef83e49c732d6c40c4def81e6138a6a2cb31110d34ce00580650c9a110245ec0c71bdd209e29e88c08f5f0da4699444985f2217a0abc5470979054e2238449097505460a9838d02a2053c25e415382ae054c25e47ad8a1613ca2eec22910c913062d0872c823b1aec04640eb80160024003811d107a01840138025098222f444b8e5910861d0c43f8e3d0dca20ac4148a8d13fa17744398e451c86220c1b882d701d21eb472d87af01e2028c0758019097e2ea443083b70a9220dc3ff850b1c7204823d6ce4311061774439800b0012001c08e883d09823964421874310fe38f4372882b15ca2a3445e889710b6006c1d984bb0dfa351440287ad053e34a472e88268f5f215400d80050f5e3516722800b0012001c08e883d1cb2210c71e86e5106a1d7441489fd10562b9445e889700521bf441c88050ce2351414f87151106209c198837105aa0abc1c581cb041e31bc14a4e458bba21cc0058009000e047441e84c11cb2210c71e86e510562b9454686dd10b62154015801b0052151c383861b11063914402829f104e286c5d484bb01920ee41d98e5b000a1dac72ec1cb067a0aba72dc00b000e002436e811d107a38f437288bd112e20e41b8882913fa0b540f681f71bb2221a722c8bd1c8917760058009000e396442188bd112e1b7c01580270bba136272cc8bd1caf1bd444b4e3d80160024003811d05d220f245ec4c10dbe002c00480070e6a210c45e882b157238f437c8725100a1bdc1bd832106f21ffc41c85450876023245ec00b0012001c08e883d05d222f271ec4c10e7a21fc003800900161cd44218e3d0dba1be440286f7053e1ffc41c88270d3e0d0439887050b6e16d4333808d1c9b08fc32f4e3d8dbe279e0058009000e151c2a98c2910a5130672689e7112e001c004800b105213044218e3d0e561ca40c68e570b6a023462486f910d9395e00380090016210c60fc6f70ffd13062608e3d13ce225c3958729031a16140058009000e047441e86df00c2019472b85a70b6216e443f808d1892307c15b87130a8e15ec57489750a02218272bc4c11c7a279c44b872b05ba0d8c4fe82d503da0b5c54487290b0a002c00480070dba216c42a801b10ee03c407984e107ae18dc40c81f903ee385a4f3c4c105ba38f4726882913fa002c0048007023a20f436e89e7110618e4443862f03da39561b882d49c9b130416e88bc9c7b002c00480071c9a225c37a88431116002c0048007023a20f436e802b00521a7440c86710c7238f2725c64710152e6e34e8aee917b002c0048007023a13b6372883c8983002c004800709da214c260889700160024003802b004e1b7c26c86f5108617762b385d78df61ffa260c8bd0982177472588bd0056009c36f800700160024276885309b2151c4ba811d107a209c03080250d561ca42c285d70b7221fc711887716522ba44148b9b10c1394e337888a9ca3128421344ed8016002400388bd104e13b419883411c5a210a727c18d030e0caa725c08d1892307a71fc5ab149530d60138025033e062408f45dd86f6307a276c009000e002c45e8827023a) (q (ReplayFast.packedGroup 6 0x3a4090850d107a1b9441489fd04260b52283c11300c2069426e887f0186218416f82ab10b6018c00580090036001c4218361068205f4283850d0a16140441e886f10e627842a9882b105220d469d8a8d15722b944fe875d0e0a0abc60f82d7071a094c0ca84bb01ea0ed450687888a0f030c43082df004e00940058009000e04840748507102620f2283c00b0012001c72b411d8d7204720bec0eb00c6002c004800706c60d94402832718c61cc2089c007001600240be80190a26225c2d381131086030c430850710ba1bdc3ff84ad10c613c407d873d0e52296463f4513800e00240058d310227001c005800902fa006408988970a2616742eb45138e86044c44b837101862184003800b001205f400c850705be144c07482d70f8e20d437484ec8a27030c4308007001600240be80190a0e13cc36d800700160024061886102fa0064283802b00521ba441e85131c8d17d63d181fa84231d745af419f85160e0a089c0c310c2001c005800902fa006428385a70e6e1ca4396828b1852067c08980fb042217d20cfc50710ba009c012812109ee067c52c4c298186218461a8e4882fb030c430817d0a3e30a455888969b0303ac030800b0012001c1b183650e5a1cac40285ab0b5a16846e64d61850a0232699c23f06f20cba614c00b0012001c6148d318dea210a614c17d0e82030c7184ad18242041465781890e5905f6061886100160024003883d02fa147456841c785be0dbc07982d68383216c42a801b038e070260fc33f1a612b46734886e8b33215400d82d3035a30a2109c28f03da009401482130bb9165e3728ad1071912de2cc847f87b613820bec17d00160024003883d09ba030c43082df0556009c012802902ae0c3423f84b70b2e225c1b886e5105220d44fe875d05ae0b5407481ed024206445d5cbab071d165e15580eb00c601840058009000e16842cb836306ca1cb439888050e6e0d8419483270286318a2cbc0c310c20b7c155806300c2009c012800b0012001c2cb87370dca210c1b08829106a0d044fe875d071a217c5b3c1910241165e061886105be009c012800b0012001c3728829106a27f43ae82d701d204840c8838d06620d045c5884288ff0aac061886109ba055c186800b0012001c41e820d02fa21cc26e80c310c20b7c42d8855004e009400d80070dca20ac414883515ca27f4544875d0b2e11fc09080e9020a217c6f282d909c613940b7833108e20ac41578777018206b43d18e1703f511fe0058009000e06445af847f10092d7e16f836516cd11fe0618861033e064416f80eb00c60184004800716be0cc41c6836306e2225c39b847f02920cbc60f872f18c70a1404686b50489307e2d5808d050a1caa23fc7370ac21684387853d0bda1cbc23f8d3296bf030c430819f03220b7c012802916be0b541c781ed17570a3c1144b5f81d60184003836306e20ca444b81490e6e2e2a2cbc2df0dca20d43ae882913fa030c43082ab00c60184013802500160024003884306c20d0442f85970241217e26e82df01d6002c004800701d204140c182d703120d942f4c3291009165e061886105be03ac0318061001600240038191033e0e341b1836506e2201444b8329064e05242d087310e5a0a142f4824519460232289c00b0012001c322883700560094728417d818621840058009000e12e42898e611086375c2ae8c1e82af009c0128007024a04a40be81048187030c43f85970a8e001c005800905be055c41e885f10862eac4298b5f10ee03bc1a0885b10aa006c5fc882b10522b944fe8a891bc20abc16b8de505b206b46eb84e51742143c6f4886f1853378c3a64b5f8056009c27d84a509a5217e003800b00120b7c0ab883d018621fc2cb854710be0cc46b0485f90b62154013800b0012006c003885f10a6375c6e3850f10ee2fe443780ef105620a457289fd1512378415782d71bca0b642728de3174206b43a68de88b2f001c004800b05be055c41e859716be21ca5d5c34110bd165e061887f00160024003802b004e165c3ff84a70aba13623aac3610651165e2cb8371112e001c005800906ca20141b180c310fe041c15587550a5a030c43f800701d601842d585ad19b20234722832e8b2f030c43f82df0b2e1bec44b8c290b4e2eac43b4597818621fc0058009000e161461488970b2e006427d89749853030c43f800b0012001c08382ab0eab1d5437b88428eab12e403180610ade372439b87130e520d64712872d0be60de41bd821188fe0232061c00b0012001c0ab883d0556041c18782df004a00a40cd8bf9105220cc41a89fd15122b743ae80c310861d5416a838f03da0a3c112880b042207cc0888887018e214c7338c290ffe151c57485850b16301c44b4755800e002400580c31086055c41e836306e2225c3aa8ae90b0a1e4639a872c8eab001c004800b0186210c1b2880506e2225c1b7836d06c6055c41e8bf910522a2416f80eb10b6215400d80650a8e30a4439879110be15242a8855500320cc419e87ff141a16c419384ad13d614f439884670ea930a60058009000e399c61487ff094a2fec43b40c3801600240038157107a2fe441a875d10661efc4158ae51572066c2e482df055603ac42d885500c6018400d87030682030c1b082af195209441b1836506da0dbc40283270652318c2ab88c1141a) (ReplayFast.packedGroup 6 0x139a0e0c2ab041a0c34003800b001205f4402800506c612e40178877022621fc41e82df0dca20cc3df882b15ca030c43080eb00c6018401380250f060f6407481c1023e0cfc0d2817b05620ca46d984ed86c2161c73387fe87b3001c0058009000a0d8c0178877107a0b7c3728829151227f416c81f3110e138c2c286a50e610706017887702260b7c372882b15ca001c005800902fa2014061886101d60184013802501d203c408f80cd034a05ec158833106510016089887f00160024003883d05be070400243b1832206940bf81f582f60e1a0e0c33f0332165a002c02f10ee0b7c089887f0dca20a44fe82d701e20b540e388330f7e2a2442d88550016002400d800703820d0419e88431cce1ffc2c3854b09c228343b583db07b227ac0fa800483830b7c1d8417d8186218416f800b0012001c1b2833302fa214c0e08519107a0ec63728829106a27f43ae82d50427084c1c541c1800e002c004817d10a60eb40e0883c875b00bc08980c310c201840138025000e15fc3998e1f15a105f60058009000e05f437c884282fb05f40e08b87111d0706155806300c20c4c1ac833306ca00bc43b80c310c20b7c01380250dca165c414819113fa217c090417d8556018c030831306b20ccc061886105be002c004800702fa2ca4447852110de0ec43e08a8d15ca307c15782b101821be44218a670e660c24389880b0a8e12ec1da83ad03810ec6061886102fa2ca4447852110de0d9418982df00c200ac0058009000e00a416a86f91086299c184880b039b07cc599417d85be0ccc4158ae5055e0d9441489fd05aa07b441a875d004a00a41c5828f041e1772017c0c310c20b7c0058009000e0734286883d0dca20d43ae802f10da0d9419986fd16be1be444b81910f46210a017c00b0012001c0618861039a143441e811310fe05f41d8887305be1b944158a8d0a1621bc04382ab00c60184015802909da06140c3817b02861ffc2a484bb076e220c0178371112e1cb4398850706c21c2430e450781d6018c0048507064d00be0058009000e030c43081cd0a1a20f4089817d01f60ec443982df10fe34ec1558027004a047c186820d0dca20ac5728c1f106a1d7441987bf105227f441887e3151a142c437816f09ba0b5c01782d489db0b7c0618861022605f407d83b110e6002c0048007039a143441e887f0dca20ac5728c1f106a1d7441987bf105227f441887e3151a142c437816f09ba0aac013802509da0d8c0c6837b02fe0b5c16a8897023e0c3437d820d0ffe12b429f85471a7600be289833d005d13b60be82ab01d6018c030832906620d842768371112e16ec3c844ed8186218416f800b0012001c0e6850d107a1b9441a875d105227f41c382d70322144a0e6c0c310c2044c0be80fb010e018401380250016002400381210322388c0bf817b039a225c39884ed16be175c40244ed82fa030c43080fb004a009c090817f00c2044c71181cd112e1cb43988007001600240bd808705be1f4456985d710da1be4421873309d9175e075806300120cbc283c69f04890e1e16f80eb00160024003838d16be0cc42f441cd81862184089817d01f6001c005800900c2009401381211c4613cc25685d6825f1404097417d818621840058009000e05f41d8885282fb05f444b811301862184075800b0012001c37d87ff107212b40e6850d0dc21e54451860111060c245e28818839b141c0be889706e2044c43f8061034a1374061886105be0aac013802500160024003883d1a762ea437280c9105620c44148833106a2a343f189fd0f7e1d7416b82d50a2603a419e8121023e0734285830d070e21bc10685d10b2a00ba283c007001600240be88970df61ffc256883906e2044c03081a50186218416f8027004a1e2c451812101d20b5c3e3883509da03ac0058009000e0c2437087950a0e202a3c5c0070012002c0be889706e2044c43f8061034a030c43082df0556216c42a8027004a006c286883d0dca20a441a8a8513fa1d7416b80e9023e0c343c5871f0b2a172c2c9838d071e0cf46378d848f170dc416f882913fa0b540f688350eba002c00480071072044c43f84dd004a00a43cf878b032a2eaa3cfc6910d26357c443478b85be20a44fe834910562b941b8811310fe030c42d885500361e2c4f580c11a520cf41584765867a34a2283c601110618f440c447186521026399836082fb001c005800902fa16c43ff85b9011a018466c80eb0dfe2014699888a82fb030c43085070762044c03081a510ba0194614833102fa1024447850d0e66212c396871314b2325c2bd4409867e0cf40618861076221cc16f82ab004e009401486e3039a1b94147882913fa0b5c16a80e903da047c1f3c22906190ec62808974839b1b8c26e811310fe030c43082df0556216c013802500361b944158831105220cc41a8a8d15ca1f8c4fe87bf0eba0b5c16a838f01d20654090811f0a160c34437820d005e00040608d3b097e0acc2a883b70ed61e7c0e6402f90b6215400d80f50f121e346948a0d0eca1f842498d27076a0ec4017874d081207dc23883e69853141c0898061034a1e8c1b187908f47030c43082df004e00940058009000e1e8c16b80e90242143441e86e5106a1d7428947a38016002400387c7106a1ef4276451385be0e2c0618861004e00940058009000e))))) (q (q (q (ReplayFast.packedGroup 6 0x1560178877022621fc01588970b1e0dc4061886105be002c004800703da0b543e287c30f8e1dec42788350e3e2ca4348888f09c220e418483d71626081a002c02b112e0dc4061886105be009c012800b0012001c02a8087031205fc08f800503da081416a83090f8e20bc41e400580aa05fc0618861004a009c0c4811f010e044c01788770056225c1b8887f0b1e0b7c031800b0012001c002829d0612019641e86e510522a144fe8a890e3e0b5427086910c460f5c41c8c99110d001602a817f01862184012802703120484002811e80ab044c017802b018621840308027004a001c0d281050706048408f827d050e001602a800510dd0156061886105560094014852107cd0016015889706e200bc08980c310c2100402a886506120014291405588022cd2015c02f0226030c43082ab004e00940058009000e05f44028055014e0194015837b020a38d2032c0550186218428c83ac805700ac1558113000e002c004817d100a015405380c310c2009c012811d0242019408f411d8056021c003800b001205f4402802f195e060c2eb873080cb03ac03180610dce1cac3968065030e1d52015c02b0f8a1dec1558113000e002c004817d100a0154053802f10ee030c4308027004a0414090811f0a421b9c437872b0e5a04742c28e3880570aac0898007001600240be880500aa029c061886105be03ac01380250262048408f85210dce0c24437880b038200ac395872d06520c9c24581871ac100ae0158029038507061558113000e002c004817d100a01540538027018621840128131023e04842908309101621bc28c86e705be018c030802b00520d840e081c386c6073416a41c18e561cb42458ccd00cb03ac03180610012019404385b7030e15ec197870f0c9e0912098c055000e00bc43b82ab00c601840828caf0312217c204872c814f03ac0318061034a05fc0bd84711c3d0156003800b001205f4402802f10ee044c43f80c310c20b7c15580eb00c601840138025107a1b944148833106a27f43df875d00aa07bc1b180a710a6375c2a38131024206440d2817b0ba213b4194413180aa001c0058009014e214c6eb883d005e21dc16f86e5105227f441a875d03de0d8c155806300c232bc42f83610e161cb2053c007001600240be811310fe20f4017887705be1b9441489fd106a1d7402a81ef03862a244158ae5151a216c42a801b183e04c416c84e309ca029c6b881c107b2030425d8599076a17c41574131805e21dc003800b001205f4402811310fe20f416f86e5105227f441a875d00aa07bc1b181c3038e20cc3df8a8910562b94061886101d6216c42a8061004e009400d80e905a604840988191034a05ec55985d1065227ac19883851a5107be08980c310c20b7c0308027004a0b5c07483b10241070e061886105be009c012836d18de37941c780e916cd01560178877022621fc0058009000e20f416f86e510661efc4148a8913fa030c43082ab00aa21cc0e1820d061a10ac0f7836d03e20b520f7c2df005e21dc089887f0dca20ac57283e5183e20a44fe81c710661efc5468007001600240be880510b6215400d89eb1a7a34a450681ef02a60b5416c81310b9910ae01380250b1a2acc71b84e287cb0cf468e41c3805e044c02a852310e621dc0058009000e20f416f86e5106a1d7441987bf10522a244fe886503860db463782d5071607e41f241c390ca0b7c0178877022621fc0058009000e20f4372882b15ca01544398c1f0a4620a44fe81c7106a1d7441987bf1512070c16b82d501e2093421581ad03ee0abc1f2c8870682210c1f28585180d0f9627083d707c910ae37288291512216c42a801b1a7a16342708e1707be2de40fd424d867a0abc126838a838700bc08980550a46100416f887710fe002c0048007107a1b944158ae510e6307c41489fd038e20cc3df8a8902fa201442d88550036029c07882d3026213841eb83e51032385c1f189eb0ea61e6c3ec87dd025a21fc0058009000e20f4372882b10522a2427083e107c61f245728ab9151a10ac42183410aa60abc38284bb038a070c227866c88571c6438187790a9214bc21584ba87cb21fc0158025001600240038421091e17342a9854910861ffc60385b70b6a04740468393840218d2098c3630dca20c440b80eb00c6002c00480070b0a161c26f87ff0262221c398811d0d761abc0a18245065d04c662d8624814f0b7c0178877022621fc372882b15ca307c41489fd038e20d43ae8a89151a216c42a801b05b2138c27285871ae216343cd877702621f7c05383d909760e4c4f783e487b3216c00d85cb1a520cf41c2c251055d070642d801b05621d9425e40a78182029a02ac02f10ee044c43f800b0012001c41e82df0dca20a44fe81c71512030c430885b10aa145c437800506da070402a800101e20b6427184e50b1a0f742fa877680ab1b9441a875d10661efc4148a8910562b9442d885500aa35c423f89ea80ab12e442d88550f060e146b287ab00a90e160cc8385019a0ac202ac7830972216c00580090036001c02a80cd05620d0419e8843141a399c24987ff0b0e174a02ac055067e0a541c841c1800e002c004800506da00bc43b811310fe20f416f86e5105227f40e388330f7e2a2406188610556216c42a8027004a083418681c11ae227ac1ed8d651c6e) (ReplayFast.packedGroup 6 0x264114417d839605f2002c0051c29169600285a48f1700146ed4783800a2af233cc0050cf11de60028c868eaf00143ab4777800a2b023b2c00515a91d8e0028d568eab0014697474f800a3342336c00519bd020e00280828c9f001465b4631800a333a315c0051169020600280808073001401c4085800a021201dc005007518960028cc6807b001401e45f5800a22e22f8c0051835171e00285c68bd300145da45dd800a2bf22ebc005191116660028a608aff00145a9454b800a2d1a289c00515c1141e0028a128a070014531406d800a01b2276c0050e9d12de00289f888ff00145054131818e066c09881111a9a1d8c02144718dbe150c073854488570e7c2e480e700f601fc36f83f50b7e150c611832514b62402204c461079d0f9e28b80e287b3145c09043b1800a1b7c1d843b588a610fa1d8c4ff198d0eb641687d0870f05740a34385909e0ba4416434784ae090a16dc15f02910b4e2368de684e70b2c167830503c909b62c785cc84270d04382420787720ecc50141f1800a00ec01e863903e107d60d185f283e320640f7c6010d3a18c20e6c0ef0215070e30086b31c990706357872a82fb0d1c55541578d8217ca098c33d03960ad208ec3dd0227161c27040eb8b6613ca046c3fb09f101962b0870e80c7123c21040618336042a02ac58709c500ae2a984ba805314f4245865c804f1ad42da8730804b18ac27c400984e60022005c1ad055d0026136838a800f17ec5b640059ca6002c004800700aa20f40318061000a21a401280290dca20a441a89fd0eba009c1c5838d051e023441b802b10ee044c075822f03da0c0c03241138016002400380551c9620f2015c02b00160024003850b0a06207c0cd887e81d700940148228804f001443480eb004e00a470c40c38baa11b424a408d800e002400580550c8a20f2031c88b06e2225c1b1869f0e561cf4003800b00120d944028371112e001443480c300aa20f442189e110562ae41b180eb004e00a416789e70119015602a8897000a21a4075802700520b3c003800900161bd4421834f1c75015601580eb004e00a40028869059a1b9c031800b0012001c02a836306ca20143958c490e5a392434f8245030e0cba02ac00b000e0024002886901d6009c01482cd060e207c16783310056018408980190a0a1ef443f8843033601541c641138016001c00481131032001443480eb004e00a41668305101600ac08e887f0a36190c437411d8016001c00481131032001443480eb004e00a41668305101607cc0308307103e03bc16d87c30239044e00580070012001443480eb004e00a41668305101600ac089887f0a362cd2089c061005603ac0138029000a21a4166811310ee002c0038009060e207c07786e7022e2f5408ec7d1059e0cc46bc411786c62aea089c00b000e0024002886901d6009c01482cd060e207c167833100561b9c03085050f7a21fc421819b00aa2aec1b1838c818703ac0138029014f0d3c1674065903e03bc16d402b800a21a4075802700160024003802900560d8c1b28371100a225c03282cf069e210c4f3808d00ca00144348007001600240158365100a03ac0138029059e0d3c42189e710fe0b341b8889706c60184422884715a61efc372888f060e207c0cd85d10b0a1ce4396408d866203ac0058009000e1c1437b866710721ffc34f87310b6e16d40468d33047e14ec330406580560dc444b873d00560dc46c08896805700ac030c00510d203ac16e8cba8057001443480eb004e002c0048007005200ac3e187c70fa220d4372888f059a0b3c18283070662202c40f838d0336398c43f402b80160024003802b0fa22b4c030883d000a21a40758027001600240038029059a2e8c43083031a89018616a81ed05ae03a4002886901d6009c0058009000e00a41668305060e202c40f81f301de221c575801880ab21fc3ea87bf0016002400389e70ba21bd42c28e57112d00be1dc8d03019500ae16a800510d203ac0138029059e0cc4109401b8a9e12f2002c02b112e0dc402a8005003621443ae81ee803701540618861004a009c017887705be00ac44b8371000a0b5c07481210322071c0ab811310fe163c42d88550016002400d80070e3e1bd437d834903de210c3ff87d10faa399c3dc8b0d15a61efc4398b29111e2acc2e8830913d6202c1f28d28800b0154002802f10ee044c43f802b112e163c1b880c310c2018401380250f8a1f0c3bd87d109c603a4032812080ab00bc43b811310fe00ac44b858f06e2030c43082df10b621540138025003601540538b29111e1464290887310de045c3e087c50f862a34572877b0f7e1f44427815109c612dc693824d0e3e03a40798a0d023e27ac0c88b02822f044c061886100aa00ac44b800506e20b7c0308027004a0b5c074811f032206940bd811710a21d741c341178226018402a802701862184012802f10ee0b7c015889706e20b5c074811f034a05ec0c880f105aa071c43f80a71652223c290886f000a163c075885b10aa002c004801b000e1bf438f880506920ca41c383310fa21ee458682af096e13840d689ec814f0014015889706e2044c061886105be01840138025105220d44fe875d05ae03a408f8065832207d40d24055805e21dc089887f0056225c2c7837105be002c004800700aa0194061811710c1)) (q (ReplayFast.packedGroup 6 0xbc47c809d0132074c4434b6f80ba01fc25584a50fce0fe44f24a9b95a62fe253dc1df16dd29a61718a9a899b00bc47c807f0fb6133426c83c30fce0fe465644cd805e23e402d8a690a32133441280e294d3016c3778a8b0612038a4f6c519174d0bb625f802f11f2017403e807b00fe2eec53d83c913da241428b8619104a0fac46a81bf03a6237417687e717f212ac4158ae514d223845d8c2a70dc12bee57d88fc897f23645d888fd005e12fa5d9c3710fb12ec601788f90c82190c4828bbb11c92eae0db82048fd706dc37045f7835e0812017c7eb121a00bc39c85f6974f0c243774ba5860e1bba2fbc5f70fd62f7c4864b73836e082a293c1b103c90d1628b84d48253090432f402f920a149c46a87eb121a18343a588f500ba023c42c86390c8a2ec432388fd11ca242446c8c1716e6309458c83f107d607fc17488ed03e21b9409480a11056145c5468ab911d2154c3828343042612f425d8345005d2e1e06f82ce96f312b45414b718606145c06f8c9296db01745b186e096cf0d946bd4b63853e2fba59cc38d072209bc14a4a1580fe01f403d88dd017a19aa293c7eb121a2f7c3f5890d0a4e1ce42fbc7eb121a183404f809d0dae1a7c59c45278a4e285447e43ff87ae1d2c47a807d00f601fc47683ff09c20e841cf85f694e312c425787e68a4f2dc44728b670fd6243402e89010d5e149c4828bcf11da18b417380ef05b22efc5b645278fd6243448086af14e22dc447281070c1a1b8c3a5805d013e026402f862d15de0fac29383d3084d29c6538890516e223945b382e716c62ab416c4a718fd629c44864b718fd62434322890514e31ce45384b6d87ae0fc427288ec96cf07b402e87eb121a2f843174b6381d203bc53e88ec96af00540714b358ba2152459a4b538a321bba5a3c24f05292a1e1788e58940706bc0f247eb813e02743f58691150e241450186d6966b23c4599c6e1164b12d425987e6963b08bc11681af03d12a1e3f586910e321b8c543890096270e7c1fd4a878e96027c04e86d70da619c43a347eb962624141748a8706e201f403d874b11ea183402e807f0dea1c7c37e86fb121216142c7890111c223c45d2867111da12b429e853f087a05143f382410cbe1a743f54b138fb6240437a89090e7e3412583c0ad0dc11da63b4829496070a7c3704afd828a2d52570c013028d1d2e3a5890915c22faa575c24d141d2b8639e8bf28fe31fc447c4a71813e02745384ad195a2237256ac4b30dc12b4617380c706822894531447588ea356a401c4b510052b0625a84b301ca1f9c0ec82ce957b017429f86e1053e308a559cbd911b1299e14f82ce8e971d0c3a54a6386e228e2530c43d0a791d2e3a5870f0ac21112513c9fd1471285631c890494270e8c1fd4a0b87460ffa4fcc363195127b604f80990792108244bc1450659223e3c280ca86770cec15847eb8c7223f202ec90100ba241430085fb174d053e0a786299b821252313c7eb0929017602e88968bef16142c3888e80bb18344fc805f0bee145447288b50c76017447e45f78c1a27e404f809900be27b402e88fd0c7623942848a0a80bb18344fc809d01321804302805d0c52189c5ab88d90bee1b9c116405d813e027402e805f17a62dc2505cbb907461082501c73f0a6127e6374873f0e722fb24f6c39d07a5279e0a28542916b0e741e74897920217ec47c479f873a10222fbc05d171a07a43cf40b5816a1dd2094c129121a2d8c37184dd116a225c186809b013201ec2fb89f913ce037c1518105024117de094890d0e7a17da4f3c4dd13f2279c4f649f99212137445a82dd11ea1b944148a8900b6017c474858309ba22d416e809b013201f403d807f0aa62ea405e812101d204142718055016a02c42c2853f11e127b604d809900f6037c09084d5016a04124f3c61f00b6017c60184450b0617e443a49758a8e2ea244bc07f00fa01ec26e88b50606237416e8129121a026c04c889701d2048405e8b6312120d046b648b995ca2c9245ac09b013201ec093489785ba107c48083d7184904a609488e5112e23f42f7c645097f2bec47c4129912e12fc60185ef09ba027c04c842507ae04a4451ca150dc917be04f809b0b0a163c2f788f48253026c04c807b05ba0bb446a8127824e04a40548104897f027c04d809914f6109421388e907ae0eac45187fb0ef62a3441984bf0dca02f416e82ed1801228e04f809b0132138427285850b1e03a447a85ef0a8e12ec546882b17661b9244bc4dd0c3e027c04c807f0c7e220c472488f8a7a23c2445c0df09a9221e0ff822891071094704842690ff0d3c62a444f95722a342a984bb14360324227870490ef09043314869859a0b240b3886890e70a7c164886f86960d34036486d854217fc16682c90c2e18640b3846110d3099c03648238ea6208a432c6090c9a099451385dc90c30c14183804890bf129427f84d090bb118c0b5806c90b70a7c70e4855906215cc2f4851310a30d4438848318e261c3c1a98512905f12dc1ab8712905b128428785ec9037080431748178ebe29f40c580fe87630a8415183b08fc70a8c30082a10bea0a7c665839f0c59113e1298207089e206a3f0c2d50d222c723efc4a71c5e2d523d5c0c90f562c1c25e47dd91aa003c008800d103d1f6616f82d48f5706642aa85d08f47059c071479f813a) (q (ReplayFast.packedGroup 6 0x2cac03dc02f001a004400785f480bf034c05d405d805e2bb202dc00f0ea900be02d890900fe01f403d805f11ba00bc47c805d05be026448286e510562a34572829111d20a4c1d584bb0a8e11c403f807d00f6017c46e802f11f206fc30984cc813b1dfc3fb4099813e016e03f807d00f6017c46e802f11f21d2c47a805d00b60d0433380990c2e1854474809b837e0eac2a98a9105d9026604d88e5005e23e402e8af8811f0f2426c405f811e2414073805f01ce0b7401788f9013a02645ec4531953a12ea04fc09f1211039e04789050a62039c4844531811e241401788f900ba0a4447486e510562a3414983ab0976151c238802f11f2184c38a834f11c21bf450c890c81cf1b944158a8d00b6199c04d88e5005e23e402e86150e420f24474408f805e23e404d88e50fb62eec474808f11da14c462f88d50bde027c0ec890901ce2e74390453191da1d2c47a830711aa066c01788f9013623945dd88e90fb6017404f890900b61c843338a8d0c2e203c0ec82b90a61027e0178b3d11f1023e01788f90136239402e809f013201f403d807f0a121ba421383bd16fe023c6268733180a23c2047c02f11f2026c472809f0132142421383bd16fe0174484805b0cce023c30b4291805e23e404d88e507920a42390c02f11f21d2c47a805d00b6154c3338a448bdf00bc47c805d08e114c63a588f500ba01f403d807f01ce2cd217cc34105db0b7c157409b85f2241404d8b610e7224341768530899b2e3c15742ed805e23e459e82ed1209130e15286e0897f06545bb44718136185a222c4a50dc110ae17182b085f730e429e42f9805e23e4176c63f15f50b4e179834115550b0e58a852485830fe43194293805e23e4148c05d013618520dbc4d905821b82073c74b11ea01f403d807f0b0a161c4788b251579026e01787f0811f076404d405f85d6236202dc2f9085621145698be7005e23e40db80e70e9623d4474855300be0be421588451732211c3df88490eba016c0ec805d011e23b404dca710dc1023e01788f9036e039c3a588f511d2154c02f82f9085621145cc8b0d108e1efc424875d00b6076403e807b00fe12f405e808f05960c1c46a80ef00aa23c45928b6c811f00bc47c81d90e9623d402e809b013201f403d807f05861b8459288f10b0e01545d08b9280b70bb446c88e90e9623d444c808f10b2016c1988445059a0c1c46a819b05f612f425d85d50ba20e341488293018a111c50682d2888b2904474405b80ba016c16482cf060e31b4072442b85f21d2c47a81b700be039c474855300b600bc47c805d00fa01ec03f86f70e0a23c41988445085624141838ac10dc110ae198874b11ea154c01788f900ba2ea405e842b059d111601788f900ba0b24215c1d916650be60db82dd005e23e404e809908560be4482442b85da0b9446c41b780fa01ec03f88dd05be06dc03f807d00f6237407388e90e9623d42a98b9907fd06de03f807d00f6237407388e90e9623d42a981b707ff211410941b781ce23a43a588f50aa61ee425d83ab00fe01f403d88dd005e23e402e834117e9017e07388e90e9623d42a9805f00b61c0c2c1805d00fa01ec03f86df036e24145b188dd0df2238415282a70fce0b8c372882b10522a3454486f70dea23c448684bb120210f429e83ab075216c421583fe85f30bac55941b7836e0a9c5f741b796c601fc03e807b11ba039c474874b11ea154c10988451732039c0db8baf11d21d2c47a8553005e23e402e8dbf0c3106de07388e90e96017c02d87030b0606dc17c87e6864b0b845e442f980fe01f403d82ed11ba1b7c3a588f50aa6017437a86f70df2243448088f111c210f4238853d064a16142d8866511da1c8451686eb06122352073c02f11f201f403d805b00fe12fc07389050fb60bb44f686f70df2240447888e1094e1e5415282a70fce038c1e184d8836f00bc47c809d0132074c0db822885db00bc47c809d013229ea073c07d00f601fc26188dd05da23545fc82f910562b9450a874b05da00bc47c80e700fe01f403d84c311ba235426686f711e2129c26c83c90dc613542948b05088a03fc5418bea888b01ec03e807f0e960bb446a84c311ba1bdc478802f11f2133437184ab09b213541e485290dea1be448688e10b622bf2176c2ed097e00bc47c85ef03a61f9c25580d305d211122f7c0e711fa12fc04e80990bde08bc01788f9023630422f7c0e711fa026c04c807b0bde0b7422284ab094a041431f83d911c9111654b807f00fa01ec26188dd01ce23f401788f9088a13641e489f48bdf12fc04e8099045d176606f83030599130e01788f901ce23f460882ed00ba17642618c1c8bb300bc47c84bf03be017430c42ed81ce23f4616802f11f20f0c25f805d13be00bc47c83c309520bb426c84d1002a039c47e805b140e038a176c02f11f20f0c07384bf00ba0bb430c8aa90a2e235460784cd888a2a6c42244458a8e084a176c44501ce00bc47c807f07fa228448040e7897e00bc47c870300ba0bb45f588870bb200541e184a9104a13342f780e70dc20aa435287230e5117be482807f00fa01ec01788f9104a237402e8619037e136405e8a68899b1f6c42f84cc8bb32fac176805d00fe17641fc8be10c59176625f82ed110e1f9c5b7805d09ba176458385ef12092c1e5838c408bdf0bb42f788e4910f) (ReplayFast.packedGroup 6 0x20e26ebc9d50dfa259a6b5c0ab1ad5374e66489d29b9b12cc25a80829b9325ac4aa88a71279371e1a0894c9b8313ac1fc4dbf854a0a1c6c9c23b037936161bc837b001d35c66a28d709b0332d437e896a9af30a2c141865e9ae3357c4ed4d6d831a06142a04d6b82b6051a123c067048d35a63f586369ac32d6c4ce4d5f8dea274a6adc9c5139a18f449e4d5793b626842c789ba9a9b18143704d458dea2752698c9bd0056264a697c35300d934a620a8459079927be4f782d49a4f01b421a86309a3b0a7c32f86730bae27d643789f49a1f0a1c1c14d03830602c40824cff8ad23102672c2a7065d29862598a6094271b6c2fc84f509e6121c5094c6d801e31b266fc3550d121c42053c29f014d1f7e25387df1872150a66cc4d9017a35b247cc1d111f133562878ca099a71b8415082a30079334636e82cc999f2b6c280888a999b17e43174cc787e218d265bc5bb196d32ee39a8c02996f16e402d4cad8bf201f2650c5f91409326627e8a04947f1ab451f49df89fa277a64bc4d7119a038a645c43d0cb932261fa803c990f004441c4c8586820e3263fc57d0c6531de1fa863698db0034008883a98c7122c0c6828b001d316e25884af1075315635386a90f1530f636b86cf04c20a7261ac163034530ce008800d001e0062617c6b50e6130b63028603007111ee23d83f89853076416641258096148c0924a158b462852611c6a305321b4a121c6610cba06ec1214c1b983614fa60ec4a716aa306e29e813d086a01b260bc6db0cca22741a34c11896612d440c4c0f89fe1602602c3511909300e2bf8bc517e9300628a8bf097eb1c44387857500092fce389870f178b1a1c0024bbb8c5e343c3194adb894a2eec4cd86db15b62f14317423d847a003a5f7c6df03aa0d541674bed8d761caa5eccbed06aa0d5c5ec4bed8dbe0b3c5f584c70f061c520a4c32d030a05225f5c6df01c20b3a5f3c71517c30d4c5efc35100d92f76389870f06a61e0a5ecc6db00da1e0c66a4bd58e6a2f3c2bf8bd386a217c250eca1d05a92f3e39a883097930b245ee82ce90ab1d0c42a4bc58d3a267256dc4a51776266c25584a900321b6c0d781ff1262191c325899915b625c25ddc4a5095612a400c86db0c7e190431c8971126226645dcc1d315b52ed60a4806d030a0d4411a832694f70c8c53d4baf8d421a8c0064b9d81a60d125c9cb93126a19044df4b938c7233fa42ec9c50c8e24f2017c02f10b92186017886090e700bc4394855805e2152418c02f106121b6017886c800b00bc00245a5805e16923c1c02f0f0519e601786788ef300bc3bc4757805e1d5a3bbc02f0eed1d9601787648ec700bc3b1474f805e1d3a336c02f0cd918c60178630801f00bc007400d805e0032008c02f002117c601785f08b8f00bc2e345e9805e17a22eec02f0bb9175e01785d6972300bc619457f805e15fa2a5c02f0a95144e01785128a0f00bc2834a5f805e297a281c02f0a0501260178048808b00bc0224a59805e2962036c02f00d913b601784ec896f00bc25b447f805e11fa16dc32d064e061416d4b8f805e016c0068011001e00f431a4b7f8ce219825bbc02f0ad215940364b6181be2d825b7c26303d12db601780050e222d9e13282ce96c700bc0088d6890d300bc2da85b7185d118601781df15861864230886890df00bc4374b619c3a0b34131816b06bd18a62e68db30c512cf601784b70cbd2cd627884f90a1603fa0abc6bf02ad2cce01780111ad52c9624284ad0a8a2de429e8b1382be22fa583c18d19152c1636e863319560a241024afd8aca150a57dcab3096a12cc576c8430dea20ea560c58f176d2ace55989db157b1bdc4d84ab38dea2aa637d89ae8e1b19c43864a9d8cc6197414282428e1b00bc3868711069e20bc5388ceb12da0d54002845502d62a4254dc02f001e00340088804950719745418660952f0d94523c2e9148d1c36017882f14e20c4c67d8ca106aa05ac386800508aa2a46017869f0c6219843958a838c1229ee141824294e300bc2b5856d000a1de2417c02f105e1c3a534c1690595281601783c9140a185430c88cd08c609940364a638dba1b6c0c58d92948312041cf843e944b005c21c8244942b00bc21a806d0ac604dc29f4a078d761cc245fc183117d27d609e832c93bf0fb4278490d8d561ca2484c189017524161848c92920311e46be48fd8da2095414e48f983fe08aa47ac263064d2196017843d086a04f40a2806d10ca020a476c455088123a62c385cc91cb0b7c5c048e192c6072449648d983120df246ac5450a7a057c0a348d180ce160a45fc0b1028d2286488894111330b9c5b3478b805e00343c5488798ee261c2a789a486bb0d742a2853d02be117c2c14885818e0bc4030487782ce0d8242fc69f13a521662dc86b50e51212616f80ef018e066c51c8b7b0215211e5128a388fe300bc0078011001a210a1e9c423084a11641e947e79a86249a2bec28900b700bc02d4207855a081a2bcc2e714c5113e2bc80690af9081e00f844e8043008410347db806a385a3cfc2e117211d5636e88d08e9712a46724723910a22fa1f2c2ef07c91c863418dd28c1f1aa440d45ef8c0a334a266c60910ed11c63578c98868f0a0461e429389022c4a148c60f0f3d039e0d88346813f02c46f640998c0237aa03fc02f001e0034008881880fb)))) (q (q (ReplayFast.packedGroup 6 0x249a6bec6d51afa1982445c51711153d8e3398f629daf0a9476b4f798bae3daa7bbc2a506593dd614183289be708c41934b918ace15fc682870f0a262e440ae87df1cc9339e0088df29783175c3518ce696232c444154bb197822ec27b9c09701261752645c66d094e322c41e86750bae10f45bb8e109ee31bf44a04f5b8cea3d6a7b7c34b03b60a7c1644f6d810a11027b5c6091e36003c3518e909ed3073c11b82689ecf181c21e889c9ecb1be44ac4f63886a1332790c43502d201b241fc8530aa620fa484c2a71e4224240064f618c0e10f478d8e4d1e153d7e036886f02d20b42534ca6900d93d7609e854493eb0a7c4fa806c9e93127c7a44f5b86960a6c11c81db04d1322e336883d0c0e322a7acc4ad028a0a9c7908abf065e16cc11f800c8cdb1824152866c9eaf0a9c790419380b228343f689eb092a064a60ecb7718393d563398435093a0f142b284649ea7024c04a838e9e9b0034599414f8a8e141c25e85d10b9a09240a74d2f893a1192602cf4d180a34ba7a8c0050e293d3e437829f1e9b0ca4193813d1e9537d637e8df4913f181c44f4f4b847201b27a4c673086a157c2324f478a0e306a7a2c43508c9149e12b85269e8705ec7a0c159034520b62ae882c949329245b24f3f81b2399279ecf3d03c2141c6c34f3d84c619dc2fd81d9000a10d454e4f3b8112168c1d249e38a2e129c4f14f27894e03847934f399836150436f865306593cde17189549e6b2ddc5aa4f318b6e16d47984b6386f60de40068b629e6711044f34f318106321a797c13d06c13896712880296c70de41bd8b629e2b3c546f34b6380fe2d8c3208b329e5b1f0c3ec4f2b8b6a2432794c2a5065e0a340a1800e912f0a9c44b4e47960207842834d619c8e3582793cb7709b13c3e14f81451e1e200a792cea509ad3c8e259853f0a7a04f4218806c9e4305144018dfd065215145bb8e6302d611542c14f1f801a2d8a78ec6df065d39363518e4c9cc7157c73148f591ea078a046c0110f16023278dc43b0d42197278cc4d109b2037c2944f179bfa2dda78ac43701093c4e21b801091a301ac4684f118bfa17fc41c4f0f8a8a11544378f0d959a0cb414182449033098c1b0480b903220f4320880a9e1712cc00881430a893c260af854486eb0dd46ff4ead80963ab2783c86f053e3b12776ce31053e095c7764f058d3e27a2781c03d007213da780c2590cc53bfe37c89609dfb0d445284efb854a08d41974ebd8e8a3af277cc5af0b66004273bc4ff1ced3bde2cf85a300213bd64bf893d0c922712779c9c112f6192449c4ef18b6a3ba40084e89870e3a225efc36512c50efe38a83bf17bd3bbe6b088289ddb21bc1934eeb88fa122c36a4029896636440148ea100213ba639c8c488f3f26743cf89229dcf18943274a5594aa198a613c6dd0a76309a62cc2a518b13b960b380ba863b0c743314ed1854a3b42771c5b7054e05146998e249dc307f41464edf8a7a14fc229813d00d93b760a1832e9db70d4438a4ed98c0a130a6c9c2a50c0a364c101800e9daf08d40de4ed59c0e271a769c93f0c862602768c241065d3b3e0a185a30a81364e6c9800e9cfb050c73e4ecd92c624b431e8964997b022c65e4ecb894e3a3426a4ec9894e3a343ef8c391d8f02246b54ec5859e0b2418380e489831cec26049dd83e62772761c96b12c2154c4ad4ec18dfa3afe37a896a9d7b168c2a0817b0be500a621d80289d7725842c7895c9d732a6c37e8c6c9d6f10ec2cf853c844b011418782249d6b266c5d089209d67196411b8541026e01b2758c00d02763abe74e806c9d5b0c3408f4eab9a0223ca754c07b0bde17d2753c1f901e21f6a752c0a900713a8e18888ac9d4319741428662885710ac4a64b6b932225545b589269d3f06941ec4e9d8d6e08cc32f41418282020274dc63913993a663988e950a793a5e0ed82c88b3b16742c04e95890a30e2749c259059d3a46304823d0cbd3a3e30482370cc53a2e09b81411d1601b2746c53d1d0a150a745cd3501013a266b582ce9d0f26844e68b5b12fd3a160c38d6a9d0713ec4314e819b720f3c22f853c86d70dac4b54e7f801a051a450c8a1129539f600788389cef129c6078e7709e939ee141827d04d1394e1ce83990966198c6bc89e9064615140c68e529cf308e43314e778b5e1e2a73ac3831c8706347214e738dc239c615382a50c49394636e86091ca139be4d08955192a249a718c29f1c6139b60c4878a9cd71be44b44e37896638da734c6e119720a8c0404e37802a10f471b4e67937a264c4ab8b231251398e2b1806c9cc30a8415186249cb705a40b582ce9cb3257407789129caf30842a24e5389160042728c0bb0101392e4e689d70c8224f2724c6f912c538e622f83d5094e36e471c83ce9c8f26dc722c58f1339376e008800f1bb5390e04481851872151271dc005183138e600a8e378a8a057c0c281469c6b361c1a88353063201b422986629c6321bc1674ca3896a328c0064e2f830a020425a853e9bd3200c6f48e2d9006385670a853c9c4b003424189e7896a279a5f1c2a317c5387e229839907993876321892c9c330bd44b64e1781160df270acc3907320212704c8e1128137c617189569bdb0e5c1fc4deb86060b2a6b0ca8912f635844e44de9896620e26f3c5b50a7a378e25984b5010937860088ddb801a) (q (ReplayFast.packedGroup 6 0xda40ca8596a0db024c04a8390a0d703242aa8d40a0c316440ca85d086e70dcc34a871ea09f273c31c89c6a05b1bf44ec502982ae2742169c20705a53eb63378fac848f091c4c85019932625b481689bca02b17ec33b8615209e185a7ffc33305d91fae80a89c682af3ffc0ab820b8e7e34142b0901d19fa1cfc68286710e22141c8078561203a097c36886a30db2098c37586e90616106c114820b0a6e18243f541579ffe403c39f81570ac22e2c3878a9f2032144a3b2c73f0ec61a047fb870f0bfa141c131825f0c3a34a436c41579ffe1cfc0ab876519fa40723b2c73f0e1e1d9438985130d0e12cc0ae86eb0a820e941848fed011611e461e501d8ad615b428385130e2238ee12f8c1882af3ffc807873f02ae12b455a86eb0eca0c2c2b5856d0a0e0a6c2898c198db2327425141579ffe055c60c8375201e40a260cc96112ba25b4560891282af3ffc42587330e5a0a2c1be8c1902fe15840ab8a1898333ffc8078fcf0f7a1ccc37486eb10961cb4145836306fa061460c86db1fee407471d9029931a254419990611339407618485211de53fde7c486810ead38ee4ad896112ba2504424891298c331844c14c199e563f3c3b28545183215ac2b6901d0882144c00b83a71c7628c2046c08d0dd135ee4de89291bfe24fc7fb8d7aa00740a465a896b20062642046c7290e5a3cac356808ca0d312b427985fb0cde1b8430b80b303663c0a814d0291325419e39c86eaa053255c4ed90291379419622b8614a0c7117c30a50619246211e06382e1108d24162908904a0bf147c376505d83be0c14436c86d20b708bc115829904151ea628f87a8a0b3147c5d34f418be63d042a050578dea264a82ac7450b51414e2fd866f0c2a185c70f81e103b22a72161cbf10e720b0a828c3ab0055413e70f904d9d42039c331504b86121baa824c30718bd411e70b8730848f0d9448b82e7208d082639c872d0dd6295c35586ad161e2e3410490490db61b7c25a84b3010207642818247037941260c28e430a7e151422a84410bfa1b8415c8618983314fc2a284550882406c60c5047930e260c48b90459af6410e56b8b8385ce2e0a820c937137e19244bc4f9792d625544dd8f9713213ffe8128b0f1ba502362568509011a06140c48fff0a8940fe37a89bc9d7f0bd475f503da052255a81dc26300d940e6055815b01c940de6fb89baa06b14345d35009a012271a819c63b12fd40c637c8954a0532a1c49447e7a052256a1b5c9db06d61f9a817cbbd12fd40b66ff902b9252350c4ab4bb7976e249a814c6f91321409e4b286f913993afe75f896ca04b32d46c0cd8113b5408e231845b0db140865968977203f190c49a4a8f951e247280ec0b72037005425a8fed0a8940660ae8163074a150423c85f2a02f1d8c7c48004a02b2604324893ea02734144b350118c7a24b2807c73f19be141c5f94bc5978a1c4a449c8930fb140360068814a01718ec4ac50098c762602803c287041540164b5899113b6400e4dd892712aa40061b58d429fff0a4c27c4fe39fc6249a2e0c5ff0b813ff6253855d0a2213427fdc3b713013fe612e825f059d3f260068fc89fef2b5c4ee4ff592f63fce32189389fe325fc321893c9f131a2c7c44b138a7a2c4c2a245378a0e14dc33f8e8e828329840a0853e9f2f0d946a14e0181923e5a060c0f1018238027f7c68d03ae186a7f6c48508812b1e56387149833005c2fe8c189f7725844ae8fbb12253fae0448015086e051c2a24fe99ea210d432e4fe78db6141c29b889c9c2f022470b4c9f8d6a327a758ce63142a14f2592c489164930c60588c310a8a115429f4e919d223ac40414d2d8ad22ddc33c8d2d04ae197a7f2c43b11390d7e276825906bd22de21a88b69fc726445ae89549fc30dec0408f57896a3d5a7efc6850b8e04f479a4fad8bf63c6a548c69f0cde2a447d686ce9cff05ec0ac8e7e9fbb07845bb8f189fb711542a24fd9801e321a7eac69f0cde3f527ebcb551cca06146b54fd58bf635e432f80e70c353b8e283868910a1322e43486ad06f2322c7718fd3854e3c5a784c43b1f9a3c244fb4f8188763e027e8c28316fe14cc6824fcf8e6a3eaa7e6c5d71e353f2e2a385429f93003c00888149f8f2f3c283868906a228c278bc5351e2d3f1600a84409f8726ec4d08fbb124d3ef67de899c9f83022404586ab06fa1cba7dfc015002e0e9c60c4b899cfe00445c44fbd936e248c7ddc19b03993ee619982f319b13ede1bc866d01053ed667886f91c953ece37c895910522a244b28b5b12b92cce0068b330c8e20527d8c4a71f5f14fc6b584d89f4700340088fa29f5b3eac2da84a2952301a40358a909f571a7c39440298c0e10f40144c158db6051460a88969f53197c36e832e9e4f019c7934fa39f46210a7d3c5b10e512a46548806c913f12cc44f4fa593421be44ae4fa38df220127d0c37b1b0a004400688529f3f3d944bf4f9d932e26846bd895c9f3703e401c4a91886a2a4253dc72514f615121a2c0dd06893e6611c8f93141220ea7cbc0c100413e5625b856d08fe1c4a7c9c239112d3e462b58be10e213e3e0a280849f1b129c7c5c51709a13e262b5870e868b129c1a24f87886a2f827c2c4b70e293e0e179894e94e329c44174f81913a30727bfc1bf15553df617182d69cc309040de4c5198a239827bdc9130df2) (ReplayFast.packedGroup 6 0x3e443874fa186f63a9a771ce071d4e3f24424c849054e05146994ea782863b445754e0786f236141bd801120192bae04385b71fc22b5621e8f0a90931adc11f8fb70c0e10f433241ab86f23e82001c6e30c52000c0a9c73f1dc620c2001c8490356054c045808910921b8c3148ad513b627344c889c51abe10ec3508a5d15f6000c2a38e250a86021409e86071f99000e6ab8907119622444dd89db00062682334c43b0d42241452e808482a721240d586e30c5221240a985c5030e062c0c685850cd226844ed89bb139a264444888cb120e27146af80031da2151c57d8d91087a193c3d5c2a7160e37f443b80ba82a721240a981ab92aa1bd44ab415390921b8c3148ad51342276c4dd89cd132227146ab8d5f0f56241c465889106e20b7c00185470aa2200c53088430356182412081530fa2213c1b9871f0d221a4c3a7865f00ce04f479c833101820e3483a81950f6a2baa50dc24d0ecd054e16f87c3161a071c3ec82d71d4e1382001c2df06e22ef450d8811109e173483083730e3e1a4c3b987e9092a054c3f789fd20ea000c4f74a1b97321f0c5868a1b038e1f6427081f920652b5642486698dea19a2482c60715a919a64e789c7132626f454389290682154c48588cf112a268c16f8d4120d63bc4408884520c21c141a189050cd21d9c2c6877303f20db43ec87c115ca081c1574905817a2ef44c085d1032224147034ef1932626f42a98d411216233c5cc87b91a62277670082ae90931b8c3148ee90e723cac4ee85850b6e3bc446e87f1001a01fc378800f1866205441f8bbd109240a43cf4f5d88763d747e64fd18dea1fc26cec087028614fc2a28455194e23442c1832d02d224246ac8441002e09126acc43d04820202632d0571321277639c8ee911071cb45878d8506f63782430c9dd1282055c441859f10c2414c4b3488382ae167c4b28963201621863a2851b09421bcc430888293bb2774807902102ad27760ab85a11ab118a64ee89690c5240b2436c1df10d918a64ee862912a6319466f89d699c7066c1738b8316f6073266fc73519be141c5e2cbc5143131964ee8e6a94e317ec6ce401f88d6007a4eec62913ba25946328965129e1be44e6873314e227224eec62913ba25044ae896102ae1614807896b1d8628844898cb50b6a16dc39c8ce31535277631489dc9c4f2e845df8b8293bb27746a7900f1ab127760ab85b50b6e1ce44ee900f11ba2a3c3568fd112a1277681882c302ae1ce45c6858520521be44d0893d124e389c4ee5077a05a25a283ac9fd1512071c3ec84e1206707dc3ed4629803a25a4314902d0df2275c43486ad0e6a2744809cfd1147d0076314801d0b4240cc4b68ec10ac21d0480950338c5200742d09075206516a63a085a8a0eb1d042b0870f208319c46eb50338c520074810c5a11a9f1be46a74ecd85321b4270ec6771a8e039c32f4ce38d5a2a3c13e8cfd109b1b5c42686d09093339c3ee8a870fe10076314801d12ca2124632c6fd139d21264cd85b70b6a01fc4b289b50df227344c58a8f06c62124490876520de40a48204be596ba24a254acba112511bc600680110de12a3e39c86ad0e55243e70e8958830314840238ce30b8a062c0c08c648f3f0034008800f106d1bc60078852803b18a4378801d12ba25ac4ad89610eca1e7c4b585b50b6e2a6c51f83631092244c8378ecc86d717ec3378d78803b18a483a86f10556007417a836b20de353a1b5c36b0f3f082c6eb436b86d626ea00ec62920ea1bc42da85b70e7200743b28bf10dd62f9429083091fe1007631486f120ea0074814814f20de40820a7d0331389007639c85b70b6a16145f28333029e00742928bf0829f265c6198919147e0d8c69b401d8e721bac16e801d08021e7c0a789b3123e2c8c2a38d051381053e199890f0f6a1eec5448a950f7e138475583e320ee151c5478cf9029d41de682863d1271243e1998b59114e243a3cfc73906661e7c68286710d3e141c14d86d097cb26ec49387f1066634dc3568be4a0eb1bc483a89908ecb1cfc3b286e8a0eb082c4c6506f8e7e412a814c52117e1404600a801705511bc638186f912ba256c7618cb512c2161459189130e72259c378902912c51bc65de89590de24042814ccfd15213e9e131861c8283298441e84b5028115560648555097918a60ab89690df2055c4eb815712d240b47e79028803f007c3144e9f808e3a7a71ac6771c692ed60098bb49ca3181c7284af38d5e3e9c30081c115e61ca42dd906ea0e71d0c66f85e917e541c6357873b0e52168430085ab0e560634837c05d0c6e01ec14186651af2115c52049ef85ae03cc07889ee82630bc409841939a02064a314cd010c513f762538fdc921305144844d3785e234da449c2df11252ed65da814aa03b158480e4f0d853e3c326b4c6051ad12196329886496db01ac5b647ab8aaa1eaa640c29f190134b62fd8d2c9e1316d47844fc18e6a3f027f7c56d10613bb60358eec9d93133c7644e2f831a38ba728c6db1ca12c1600b8b0491d315244744c518dbe31421a2c56906892f060338bc09f6f1adc7db459d89f6167271bce3714c12e762558b9c999f1374667405f8956017a57ec4a715f91d3e304874e86eb0c4c1ba4dc18bfe3fba614c4871b8128961508c288e43022c51245978bf21c821dac399076900be133802e86d3))) (q (ReplayFast.packedGroup 6 0x141c3c18c8e912712b427884f3073e21ce04f854483d709940f5483784ce0d82407cf951f210f063858be1086a279a138c2711cf109de1e0861481ab10ec6f1854280071b8c31480d504ee000a34ac84515d630ca13bcee90e723cac8168c32800703544d18003201e09d206ac0d50dc618a413b8ee90e72125e79582c3a05a376a13bc003201e03546b8426d8e722e3208aced5139d035606a86e30c52000c14f900f0446045442490210e722c3c34f89051e561cac2c285b71c0e00343f88ce700fe20fc5de8a21106e40a482b4223853e18241208a691a3a1a840078143065a3d8c43741158006403c3718629053e29ec4498223197a1b8c3148003053e403c53d8115112609b45d78223028a0e0c0068e251bfa0ca423e802f053a1b4a136c2230b0a051436d829f02de2b24583818d14c621bc61380bd0886279c2a38c6504da2c2c25e83dd0fde2a2475a4223828a1b6c60a82c30a89045653d86db0006403c3718629053e3d6c4498145022a32f411f8545086a27d208ac6e30c52000c14f80d5201e29ec4498145060a1bbc30386db04ee2ebc1c1800d1c4a3d3c7ab83290a8e2d040178443092e161466186d318ca088c82d8cd1022a011405e8401097a09b43f78a891bdd088e11184210d2a1bd44e789c7177a260234ac9cd205e271220cc6f51f9909de371862900060a7c8078a7b1126051418286ef1eb61b6c044816f159209dc576852520b621cc05e8401093a106401f84430ce610d47a285450a8e1614136899318c2245c1b882e7144e1e3c086426d976e2c2c25e803508e61fbc5468a89101e2a547558eb50d2a1dcc3f4849504da04aa53dc0030dc618a414f8a7b096a1b825dbc4bd0fde2a145448fcd0dea2a525ccc145070600347128329005e3c6a13bc145096a0a7c0448ac915da0b1c44b8b0704ed2bb60a284b5017633144844ac981a203dc05d4a7b8dc618a4001829f201e224a534c6a3047e34724f4c19b1251224e48286691076020c0408fd0908b21240078d851d4d1a6e583838289bf149c0f28263112d0b0e21a886e84ef051425a829f18363d5c2a28319086a29a208ac0d1022a02ea06ac6e30c52000c14f827701aa3ba439c82c31e561a6c26f85fd0bfe208c0068f10904716dc7f044df853e1b8431084b30ec6137c036844103b2003c72d813d0b6e15023b1c68318891a6e39c8bf1120a29c434f8d291c1d19ee2a98a208c43019c0f0850289bf21bc036813d1e19035637186290006035413b8d7088df127421040d58dc618a40018277053e17ec7d68a710cde393430b81d903c211bc7a7886f00da394c1c18b07010212d406a890888df10d41e0845f13ce2bb2230c30508c109de14f9017069e1d8c04d82770e0e15b42838e471d8a12d40a28897159208c473a861c84ef0d3c58087830d161a3409e89f51592320411d8383031a02241d2409b8bf619dc723861680071b8c3148003013609dc3b1899d0bf62124237837b186616d464f843b0d6a1ca433d862088df21240138ea7186509de04d89a3210209d637a89a084e314e4195409b80061b8c314809b04e21d8c4e485fb109209d41bd807f0b6a1ad47f2843b0e52199452e8c1114f509d642480271d4e01fa138c9cf0eca060637a89cc8137000c371862901361d940c086911aa226dc3378fad0c2e393432e865f19ce095c0a18d591a4e12d41538d9d160e062c77241818dc618a4001809b0eca1a447c4818109be40c41a0827108de161452b427184e209dc13a889288df154c16f869108de1f0c58684e10c460b541b187390e5511be38c8691102241842e6848f08de230c39c8e0e88df34042e6846f10461a6a26fc6911dd21ce452b8f2b0b6e1fc20c0cf8900061d940c086f512ae137c4228b9900560eac3c9ca711ae1060637186290006026c3b2869113b6355c4e98c8d0bf629c43378fad1c9a185c4f4865d0cbe1fc41e6889b1ab212d41538d9d03022eda310ca5d0cca378c53d409b81361b8c095862885e337f4122409b8dc618a431090310dc618a400186210ec641f43c988451f120bc483d85530426199c04d85fb1fea415a83fc30b0dd518863c9884f20fe3e243c9884f108a000c31090818eca000a83ed07d0dc618a4818907d0f26213c83fcb9f12ad41f60018793109e21147c486e30c5241f4178903320ad026e1a086170136185283ec7650c433f3426fc3410aa6084c3338d450bf629c404d861685e3066c17880c701de0734805878f13fa2a24272862109be0b6283cd01d10613f364ed8d5717ad1e4e00187931f9a255c3b2903f8dea25527e6c7931f12000c81f8b99158a3f3281fd03f173200ac1d58a711a891e4e7c480030dc618a43b190310f2641ec83c8ee90e723cac8168ce6a0f724f439c86430dd625fc814830aa0f32e648188a8700560eac82b8a711feb40a47fa50579dd21ce4795902d0fb91e4e3c990338e72412a7e6c765161a1f0c48389db1aae3f32818cee90e723cac46e902d8b6e0dec39647938f721e4c8188341205a2d6448e5031924e031c1788fc2a05b2e64543802b075629c44914f8980061b8c81686288ec71ccc3b18f8917c140b63b2899120ae408677487391e5606ac37885b70e5940360ca85d2a01722146e784e28327066c6c781929f9b13841f183e106e20b7c4f74fb797321e4c3dc81309f23) (q (ReplayFast.packedGroup 6 0x2b34193813d028a149c76241a381160ff400187450dae1b3c13c81a30fe9157e80f89be87ab1d143b241a38ce6175c1ea813d19ca19b444f808281cb06f40fa8003034603921e8c2651e0d068e2cf85a315ed03960de81f5000621543a28b4101ca0e0c044814303461af4449822307a238bc0408f491cc621bc7c941a3853e30f424f886f065a23f412d8e631e721a3a072c0030e8a2d043d4829f037a07d442a8f57164e2dcc2af8c650936327435081a31c36398c0728eec96e70a7c63a86d110de3d3c3478e1b04ca3b125a0c1bd00061d145a0907e964f0a7412a825f064d2bde7a68fc90c7a01fa2afc08911761af20dec00310aa1d1482f8045037a167c2d18af70532157c18286f3045a176c14486d68abf000c42a874520be06f42cf85a315ee0a6402281f50abe067c3b2c7650dad157e14c85a30b3e21543a286e90bb61b5c36c857d0abe08a4152826503d12bde3f885e58dea31b20dec0030e8a417c0228855037a021c14c85e5060a08b41178d0f03fa076c7ab808314a3398c79145e5837a0a6404380030e8a417c02281f510aa29441b1819f1a1e3b3463a822904ca398c036868f027a1792528c1bd00061d1482f804510aa1ba4528813d15ee175c6b84af780061d147668ad18d4635c2528cad115ee398c0178a5095ef327c78e853e95a30a643a28ecd0db20a142af85e106360caa2afc08701160a142be832f064e08a409e8818837b000c3a28b8d00061d1482f804510aa06f41c18ad10936068c2b18e630536327412d8265106e08a45b98326837b000c3a280890286157c0bf81bd0d7a29b457b85f30d9e1b5c1308e6295ef127c2f08f3a8bd7096c41b832c837b000c2af836302861d1482f8855037a19d473185e58bca3ce20dec0030abe224c001874520be07d442a86e90dd617ac14d8221043a398c75888031d9e38bc36d86df1ab206f22f5c00311260f447a4836302861d1436886d90bc214fc7178eb30dbe0cb42f2c3310bca264c4d18b9912ad179637a89a11322255442389268abf050c044874520be21547ab88bb02021af40c786e90bca17ac75e8f3b08ae1b3a0fac0030e8a07d42cf85a30abe2d046328c4d164e067c13e828315ee1b4434289f4964f305409e90390b8e3bb4036849f164e2bda60ac29f159a0cbc437827915ed2ef613e86d6968331140014881802e347a2afc00310aa07d43a2905f008a41742d1859f15a2157c42a8d708ecb176c374455f8cde17ec72641f5800621543a2888103ea022c24d83831eae1d9462281a30abe158c7318b4120fd1d9624d874520be068c2b18e630b8e0a6c64e41a38be63d0c0d1853f02c631e20fac00311022ef442a8c15188a315c63281f50abe158c7318bf7168107d63a2880303ea1d940ec81e1191d327e401823b0462323e791808283eb21bc1a6849f03e931963cf807f0c863d3262bcc45189b1d1483f4c458e8a38aa60ac003177a1d1482f804520ba2b4414c8af7182a158c09e83a4982b0a642e3806d1d9a07742be822895a31fc461986f118da2b443ee4bbd8e8a29c43378e1f1ec22d141e6849f0bda147c7a04881800621543a28089010e1ba45de88810d7a158c2f085c70d9d2ef653888931176387c5a28d6c9733211c4944b8b941e185422b806c968307847834b0b9cc6306a52ac34112ad283e30c82650c29230e7f889cc9177224c0a18f571da20202449c08701122b52440c1431d9e14fc79d8e1f0db64192046c7410ac22e2c7c8835317c2117452985f30bda3b3c28f81a28007000c0a785b10e720232436c889118623fc50742a9910222ec47b8a0e841700f401c84f8829f053c001820b201e21b415488931bad0aa643e90270552142437782dd1b023b046bd896c912712b42fd866f20a61b8430b850905721bba436c20b201e000c0a78a8b206a0c14284804510da0aa676081808417000c0a781570b5e224c39f820b156a407425687130e1e2a7c289815d0a86110400a8017074e0aa46264893a00640d475f4765853e3b1409e8192829f054c0a78d70898717fc26141939eea0cb20a7c0030326053c0a984ad16161d9408a480f8db21b3c13f829c8327053c0018193127e260432489c714aa27520c9c1531ae2064c0018a55029e1d9637a8d5a83271cfc407414f8006053c0c98993137a14245459035156a1cfc81e89da8327064c001814f156a1cfc6b841938eca000c0a785091516100410684ad206a304455a873f16821bd40c943738c4a03fc62b419393222734448892712aa271448388cb06e23edc69b8811109e0cc419e833f112616141b9871f0d26064a449c4ad09e6224c78180fd1eb20a9c60a8b990506225a0a7c765029e060680489ce829f1d945de8181177a1bd40a74c11854a36525dec73f20f121ce3f684948ecb000c3b2903510e6264c4de89db207a2ede545905d0a120112439c0030eca12b44398b0b1ae12ebe0f681bf045129ee25684f109e6224c1f68a7a961714245388795077a39c2439c003206a011482e8872852712b414948738eca000c52a8b0b16810a4e27884f3052621ca52ac4ad0bf629c43378e1f1c9a29542a285431df22d125a0c6f513752c2e3b2898d12a2274c543892295db0ccc5ac4aeb92da37fc8158992959309141954a7b813e23b62a288ed0a7d29a616f8d7e94c70b7c16b49058ada) (ReplayFast.packedGroup 6 0x2e92548c5151515226682188988507227c79f8082841308245c88f2b18022adc34f8b0f0e5616dc2d08363050609b45f886eb109a146416e82990fba1fc46198ce711ba243e0cd80ef05f50a0e1048b0f0b6e300479582831dd23192141c209161e16846008a910d3e1cac55b8f2b1722129c5fb828304fa35f433a8b7717da134426c80bd0a32230c5f286f9121d2fb66dc82910cc9082679582088ddb146437642c3860a3dba104cab7041214645f8420997da0b0c10442fb85ae2b5c642420997222fb417d84a717ee082413686eb05ba1c9c39685b70fba339c3f88c3315360d94822472786fa1c9c0c285451f7e23b2104cbed17ee300460286eb0616082439685b718c908261be87270411301660081a297ef295c39585b706f92fb617d8c010d5a2a3c4d9c27d109926664d9891f12c6338c4cc4be5924226d44cd8ce312c90bee253855d1ffa168417d4bbf8f460caa40dc5b515e11ace359881a95930fe43d443cd949e347c0f1806b079915f6244839f0f5113062a2853d02be3faa160c01d011a2efc04485b706f6050c8168c5d09821ccc7ab8823002e18141528d4d06520cbc256857d036a0d3447e90490581208e0a1837b0b6e021c044882305e212cc14f853f0afa23445644bbf811a007439c8ee91e562ef63528b8e8bdf005c00783f90d7617ba5cfc05b007a294623888388feb1814152800f1b0a1aec3fa4a0786f22fb2427c6bb01060fac65543d586f2281a0a9c6b907e618b2046c01d011a0f5430186050c02054c0a1818d0bd913ae01786d282a72e7c0a9801d07aa180430286030dba1b6c0468099028a294404586a9197a064c5d984eb0c6a017442744eb89de13ac05d82c50ddd2ece1ff8ca71e652e7e00e808d050a1d142cf855f173e00340728279167d2e7e00e809907a92d062838ca694a30e0c178484f850203922f6c08701020a9c17845db969a003a20cc52706590f56046801d02a607ac1ea8b4d001e050c0c68ed11ae10f5600e808d03d6054c2c28a5916060f5434e8c25165a18bc1eb8d2703da04f420c85a30b6617b4568843d1b2219742a386670bb6268c4ab89db09c231c410945db8dea0dc45a044199212176c5c743d5803a29645818153011a0f5404385a3028617b45688419073e36444688ca7048a393a20cc01d011a0f542d9815314b22c0c2d1862d0c661a440f689d50832213c3e18d450f572ecc4aa43d583d624241ea8ad1001a098407243d583d6005400887ab0d5209fc1ea47ab8b8a32243d445ed831606343d542f185e20cba2edc6b3047e1994072843d007909fe13f827b0c5d0a162ed85df0dd1098614082850c5d07ae243848b0c59023600e81eb04c2180430286030db6294404685ec94a3166404c45ed8112022c04283831ead09860f5801d14a21d14353849b09121b5c36782611cc617cc2f685410a3e3d0a5ccc94d16e7266464a891e964f268c4ab8c9512512c2e5f2899294a300740f58a51011a35c2528c7450d3a30945968b0b14a212b45934b2d847219d432f4b278dd2146c1fc4af7836a18ba0f5c01d02a607ac36d86050c0202640a288030b321514468808b085a2cb22ccc14515ee200a0f5c15303d635c22becca7074a0ffe0348ca483d716641528153003a15f41b182230d3a3094120874f164e18bc1eb865f027a07b40ff86670cde0cb40f58331095a2dcc4c989bd12ae276c4e38a690aa63bc41ff4b738dea2d064d08d5712aa13845df87d88b33054c2be8d7102a616646f18f5c8b3300742cc8908965b160c122816b112d2c9e21d86b114b92c16045808907052bfe11a832c95ef3f6c5fb41eb854a00745818af7001e364c0f581c295ef2c0c6ce4a59896612d456845998286224c04084b50b3124263d4805d14b218ba2ccc01d160614fc2a28ca708aa10f42c18ad102d20a9c0c989088afb00740a98f570b3212b44fa8b211db215f22ccc1531eae007404c85990d4e18b41f980850cda35c22ccc1531eae00742be8017054a2d343fa800f0d3a050c6fe8329065e06c40da863307f21664034816b074916661b08599060e23f608081a9031d166662f85988afb054c7ab801d11fa2b442598af70afa0e7c78585450d5204f4317858304f6118c22d86d295ef14f429f81430f520e7c01e48fd9eae22ec47e869d0bae01ec2fa813d1b9a2a922bec15311a20074319862d00761aa42be84b3048a050c5818ca7065527ce1f989f295a300ec01e863294eb0044007820a93eb180c302820a91fb3d5c45d81c30022003c01e8c7f1d5121861f58b048feb18bc10181b51dba2e3a138c56b17c2141c2b684b7047209c218ec58f0fe90c6e18d86df180a19f421a8715063a150218dc6e11e8e0c6c33f87148feb29d45cf47a98c6615f43164489890a120431641578c5e1224319401d800600742d081570e7613041bd83791e562c3c6c28de08ecb18ec03f43218a8a051419081bd0dc11af6240841c803b000c537801c8d1f0a947948327065e097c797401d8006415400e455f833e2ef41c143fd84b6225a1e8c193112e0a9404141f58bfa17fc04141bd8bfa17fc04240e5854e2bfa00ec0030dc6039400e886083472cb42af897681cb000c42a80e515a2000c3a281f5037a2d0407281a304fa0a0c63a86d110de27d444b806707a1068e00183fd10de127c0d143fd853e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2efe0728bbe9a8b21bc1244d29853e3c5a5dfc4a709a2399428b8d8d177d2d2e4bc8b4a889b0e7c6614447889a111c2e64ccb8b9a26ea5efc3eb07512dce5ef8b7298af01a41e283e692f3180c302808289a7034c28b84d287cf129c26883e71cc924de1748cee816308240588d45126e3f3c4eb8e6b016224dc6a28209183a212452f897d0c6f3e8478f40b1926e3514058869f0e7a1ca2260cb2d183902c649b8d450d3e315c4bc84c1016217ec3378fad14e2188464686170cbe3c1479a8e9101cd13062538089169e15a45bb85650bae34d425186d304aa097c12e8a0917c60202058c97918ae351434f89371af615a45bb85d7016234d4253808b087613040428661199603640738e928163315c0588d290c6d2d3e530853d0a7e10d409b85d71d1525e66a2869f18ae25e42fd866f1f5a2d3c30b865f0da6039c14c889a92f325dc4bc4d299a8a1a7c49b8d290e6135ee2538a611d023ec2694c4a71c6e09f47408fd70ad215942eb8d7a92f302c44bc8645137d315e05882091a8a24dc34f8c1d14be01ac33a84a30da60a6c5b1873094bf1ad421d8a5d18ad272e2538db692fb159c33f8eda926f08246a285b50b421a7c058893710d2272c4be86430c7624ec4e182990bf619bc5a786d2926f351452f8937125f25dc31f86410bf619bc561892e926f297c6a280b112f2192c322893715c626fa52fcd4501622b542d8858514be3654694863f1ec936564a789cd1f662ca22f7c5ef0cc135fe4a78fb912c935f654d8fb911b9297e2db85b51092297a6a2c20913a202c44e4863f12f534a631f897e9a270a6c0ed822e99e305142cc901b0a8a11e4369825504be225a4bbc63912ed33be372883315ba3ef2500c6e506ca2802652c78300da1c54131861695472a8c647c63913912a8e4df89778c7e25da52fc07f0c7e1e7a42bc9c9107318e44e046379f9215f631c807e89d70a6c11782650da50926152800f047636141934225801e13aa0a9c9d112ce3ee44a840b182a616c40588c5d044a38dc2be82491faa1324834457d82a602c45798601094e3c2439e85b118ba089471b86af1d0215f42b48b770aca175c251865f0bdf0954369459d937625ac6cb89548afb3f5c62e424998ba180425389f70a7e061448442258d5e18042d883d51f0219445c740b182a616c425380b10bf21a946278b210bde2422058c1530b62129c35285ef02a616c412486a5189e15f471c856516ee2b540588209094e18dc5c7805d0946167413e860313ea1b4c47680ab04ca099c0978be3044a329231bc5b1191d1676627805d0ad216c4253863707ea23b461084448afb09240a986a5189e16c4253853d1b723f5a124c1530d4a16c425383d50ca22e3c1fb84f909e2140442b809f01fe3cd400983fc830725ec32289c0816316c42538e8315461674058818307ee0fd452f803d117e36146274153894e09240a9855d0b422a8c4fb8a6118ba06141fc805d08e1054e12486af0c02054c253857d18ba38dc7848c9c8afb0924357860102a608242db807b0c56183c2be8d2884931a941248153094e17bc3988c8f1072180c4844ca593a2322467748398e620df4647828707f218d22f7c0891949124e3018605010110ae5c189a0849320e456a86a5041216842db85b50b0a054c5c7826b13e610ac2a38b770492124c2f7897d1386192449d45ef9aa21b941758934885716dc2da86a5171e08242d08ad513e617bc0a9857d07f218d413d842b079e102422c86d28afb012c25380150c0615f46558e8d0a860e5c26981471a063c64186852902b2047a249c8330f7e3e7c6648eab1122232c4dd89a10ba2173483081990926344a644cae5199237244e24c7f8df233c256ac735172127ce35d82010c5e322431a48398b6a16dc2f785f91a8a0f0c694415395aa054a03dc5b50b6e01ea40dc60313e600423fac3791fa6020a275cc651071054e2538153103613ac3fa481b8bf20f0c2618d7d0dc11fd61ea8e811b7231fa275c1530b6a16dc65f87f51bda1ea430185f91036279c7984153894e13ac1ea86a50e620dec5c781531afe14f44018a289aff2e3c2538b771db20ff604281450a8a11e42408635040a0a6c369826707f9054e30181529afb0a9c5684a298912181478a44eb841216d42db85a10fea35143528a29171e1cd439284eb085535ee25186d28857129c78c8e6509a202f429480d30106180c30789d105d21b944158ae51aa227146e3842a9aa31914323892e89d72ddc2b2853504620a5c25184eb065535162d085b70b6a08242fc8a0f0c3234a43d48fdd03c6319452f8201199908266008208917f2c4c22088ed00d222fa56ac4a714461abc3008c1110920a9c62b85f518ca2b52694c5b50b6e2b2263fc60302a63c2a40dc565116a1ea2104c2091a521ce43528bf110361ca439585b706fa0a1c63f89089a53082439c8f2b0d4a40b45144d0f83320e32680c0d9013128a65148b8e99cb0a7c718834b04ae0cb2652c731030a23b42a28c9f873e32aa64ec3f90c59323e35c90469913180c1fc4c7f8c6a180c6144c798d4a295a63ac4a7002a0a9c0a28fe10206200c26580ba98e30dec0a188fc98cb16d42db801098af129c2da86b508763e042a286071f1d31360068011006d30560d2816102ca1352104c739041130162fd8a0497ef034c26b4ba58a32) (ReplayFast.packedGroup 6 0x104c05b81050ad201f476480b1077600fc10484a70e62390c2538e17117e08ea082c03f094e02dc29e8c3900fa385c74c407d816202dc1dd803f094e01f474a86ad0d5615142cc8e7c80fb02c405b83c507760f24104803f046a15a45bb84cf0d7a041411d842b0e620d8c1bc807d091a274203ec0b1094e01f45c7860507f9041656a80b1094e10941bc878b13be340c08282a70bd633c2212cf57189e041211ac03f016202dc1e4820915aa129c29e853f100630e42408a290932277c2128d8d046a0d8c24689b912a6275c4cf892505be243a246c9e1105227f46478b98846b129c76f8e2d046a0a94058832704ce097c66e84d4884b145c21280470ec5051e3728f83028e18e44a6441395aa0824113c03f07cd075e6ce8544816f2b5405b8dd2828f18e45fc891e816f00fc05b82090162129c7ef89cb02ea187457c8b770aca07740eb85fd19e2202a05bc147007e1a3c05b85690856089411386ab18e23f62113c209016200fc05b82250d1e051c56a86bd044d089656a80b1094e31d41124227861e2ddc2b484a71fb212642098227192d104e024860b0841089e24c829b09d61b4c209883704ca096c24682270a723c4c7bb803a8d1f00fc05884a70a2e0894347814306f61af42a2872d1b3a1b1420e42258b32051411285448d1f02c410481470d1d1af61bd87308d1f145c7ec8499084e1074023860b87de1d8a112c4990d79051e1048ad5007e02c4253808b010e02dc2b48225028e005461888ed1ad608ec1f3c3e7085702c427e8a7a8477069428b8e24828f089405b85650ad2021c045803f094e235422083a71716082405886ad011602dc2b28087007e129c11288d5088215a40a38d9d19562b543b1823b01fe2de41f3c9d113c220a44fe8f7b199210aa11dc5171bbd089601f81538d5a0de439840b79c0e00fe10480b1007e16d42db800d044a1ab465f80b70c1608ec2a3858515aa054c1f3460b878a1f7c4f38ecb027601b414b8be319b9054e01f80b701b20a8c1048ad5016216d42db800d0d5a1614253888b0a8e2ddc11d829716ce2d8436982dd0d1d02de104803f0b6a16dc00680b7002600543fa85470b0a2b541f380b70ad2388c56a803f002616d42db800d002a1fd45bb8225099e13242a380b107921ab42c28209094e054c30587751c49054e5fb8a0f19da054a5fbc29704022f7c31a826508161b4a5efc2010f47011c1144153852e1b9441587a31912123c10080470da6099411440b78b6a16dc01f800d016208941e287df027601b414b815304122b541e48cbf0d5a3b2c20a8cdd0dae096c392828d016e08042698a0f92d224de37c89d689a731fc42e4225807e16c405884a7044a0a8c79f80d913c614d41c3ccc5017508962da85b7007e00341128013002a1fd42a3858515aa02c410484a717ee0f9a112c5b5007e16dc0068153041216c425380b1007e134c73280bd039d054e00a8ad5028a279c153837906520ffc220403f8b6e16d46ed80b102a60f141dd803f0b6e16d42d8858515aa082435680830542351476482250a8e15a45bb829716ce1b4c7118caf082e0f641f342258b6a16dc05883c50776020c6a28ec90542082425387df11160e1c74482cb03a20c420a9c5b70b6a089401f80b113c608242c28ad502a6151c11d83e68d1f123c3d186e50d1d1e8e41987bf1992332a1f3c3e70d1f33244eb43e79ef6332457489ba84770de46944153807e399405889e30b6208240a941cf926e37820a9c0bd126e274201fc5b70b6a376c058803f07760f241048ad50b62020c0a9856916ee14d4267823b039d09264e18cf71275073e71183e7061e073c64487c1105627844b48c57133d073e14b81fd039e089a11dc3791df5054e01f80b10776020c35683c9041216c40a9823b16962f7c4e8423b8fbe082435680b1079216dc2da8ad506f2092409e823b10321a3c6c981fd0ec72e4c4e84153807e1f7c05883bb010632fc28b81531d950f9e28b8caf0247048c1ec80470619054e05885170d5a16dc2da85b115aa08241bc8249027a08ec41b83611c461a3c14b81fd0da60c3420b8126807f16dc2da82250b6a02c4253815303ea281430c8763141e145c5bb8e651b1a1e8c2a18441002e078c5bb8e6515aa374c14c8d8d017a08242d8837906560c3c140803f13a1054e25380b102a614cc10489d107ce215a712ce9f061a048a1f3c97907cd315e5c1892488371ab414c822d177e106c3928c2a97bf278441489fd191e2dca5dfc227009a0a321f3cbdf1632080c04141538b6a16c40588209094e0f9c62b8e6500ce056c2a18441002e07a45df81529aff35fc31c8998977f129c73280bd0162134428b820906f22efc13c8281061e089c6358cef99de27425f1c26704ca2f8a115c30f04552dce5b9894c92fb01b44be81468beb16dc2da8609001e1adc315407b8c021abc03d8b4b0be910ae215896a96cf00bc5b34e1b94be3e840064bf78a2e2fda707c30f044d381e4e580b09b8f0b7c174895286770ba46e38fbb06763f0a6f0c9b912d2267c6e4cce31249371e4a58911039a251a6dbc5f9141d3676240839f11d9272e2538f8b139536561bc8df298eb02c427e8517002631d26bdc37b028637f20e6c19b05ce0732086c5f90dc100fe4f0883315ba20ac57282e9044e08b40df803f0566251c48880ef0219)) (q (ReplayFast.packedGroup 6 0x13f407e84f281ef1cc41b1817f11b20ba407b89e1106a27fc3ae8f7b01de3e7207bc51701a6048a02fc0f700bd06f601f80b1009201ec081814715aa1a7c5bb85690bae069c69a8fa2834f126421d85ee828f2ddc34f85690bae34d456a820914be13047d08239171e1b7402d8c4d0cc21cc429c8b63065a0a6c40c82288207129c01f80490d3e2d3c03d89f7001e2b547d184a70162040c445803f00921a7c5a7807b194627dc0078a610f1600f45bc853f1eaa307409e81bd017a0412081c4a7007e27dc03d80490d3e2d3c56a87f1020604ee37c8a9a8207129c01f89f7041201ec024869f169e3c7c56a87f111ba0bcc1a08ca314c2003c3c58b2910562b9415880bd055e06fc01b805b01622e3c29f813d04761cc41158b6280f7012410480b1007e3d5434f8ad5094e021c42480b700f615a45bb85d7034a051c7b38bc104660a5c7b586dd0bf614e436980830e620d8c0d3813b01b202ec0818b7103e904ee1ad82690276079a0d3c4fd09e213cc2058f24827704ec28b80d300be324c07482dd13fe1b94507413b941e040c4f080bb105620cc05e8ae515ba0cea03dc049007e1a7c424808701623d542538a610a7e35ac03d8fb109aa069c09d8cb9010501ee01f8849010e129c024853f1ad602c40e08da700f5070601f884915aa0824507407b816201ec56a8049007e298405b88490792021c0e089e1105227f45b98639204d02de043808b18ba1804484407b807e212404384a71f5e01262db85b50b62161410480b1007e1a7c253804900f621a46328b8f0f16339c0078c4d198602dc3ee80df0a2e305409040b7801e31345c7807f05fe066c37288330f7e174c2478421079218e47e4407b807e02dc25380490162222c2d8803f1eaa1a7c65c807b0776020c15180d909aa069c09d8386834f175c036829719b901ee2538cb9109216c405884d91e7e0a0c746884f0899012601f804900f602de5bb807d8a662f02024c0b100920eec1e482090b6e16d401f8869001a003c0f88fc880f702c401f8f550d3e02dc0e78345007e1a7c0588f55041202dc0e78ad500fa0d6c02483bb079216dc0d3830f044a01ec04181f518560a640fe8417045907d62698248839f175c03682970da1051e2eb8eae816f1c9456a807d06b602c402483bb079216dc2da85b1007e1a7c10480b70382069c0a389b912d2267c0e78225107a01ec11e8ee10491073e05883bb03820824492869f094e175c66e84d5017a338a0a3c5b7016200fc02483bb0382069c56a807d06b602dc39283c90b62082434f81cf044a01ec0418609028d073e2d880b1007e16dc02483bb038201f41e48f550d3e129c2eb806d19ba3a7426a8601017a266431c8be483832e741a28f79010502de7aa86c9052e3dac0368083068a069c112407d816201241e485b70b6a082401f869f15aa322c4248ee3171e15f2024c5b70b6a082401f869f009201f42b48b770bea34b429985d71ece2f04330886900b63134073825504522cca03ec049041216dc2da84a7044e01f402485b1041202c401f869f094e02dc0e0828704fa1b5c368866f061e136426880bd0836104423881ce8383070453881f480fb012410485b70b6a129c03e82279afa21a203ec0490b6202c401f8f550412129c05b807d0bae01b474e86010bf607d626c80bd1afe378203ec5b7007e02c47aa807d0e4a07d20a3c30f06b6051c415883315ca2b7419d80bd02da14ec3328281177e3ed2112c13b1b0507d601f80b7009216dc2da85b104121a7c2538a7109b202f474680d7087a020c11e8b4b1dc2073e6bf8248816f3e34058407d894e1b2414b8f6b005201b404180d709b101262db85b50b0a0824058803f15aa322c42488451c3631946738c4d007a0ba43728421084620cc24785170f7e2da43ee403f807e01f405b856916ee159405880490776133c082820915aa0f9c01f807d016e15a45bb8565016201241dd84cf020a082456a84a7039e1a9474a86ad0d56151473f8b711992392a0e7c03f00fa02dc2b48b770aca02c402483bb099e0414823803f00fa02dc2b48b770aca02c402483bb099e041425381cf1c861cc20e7c4a7077622fc47684cf0aca2ddc2b481a518422e241ec8b67052e105c36941058162082414f886f1c6233946bd82cb03b607540a281a5062200dc01c83d88093082456a8049016201f44f18226809302c403e89e3016e15945bb803f04120a7c4378d7b1b2a089421581050d560a7c4378d95020a12640248e3116ce09743694049817a132c0248426820b351464340b7807e129c29e80b718720224045810506fa3a62082c209094e01f4058888b007e14f405b8c3913be0f1414f8e2d1dbe21bc0ea82cf059202f408240b7894e01f4058888b007e14fc1048e651b5e02f405b86ad0d56073c0dec20902861f7478f8ce71866073456f89e0816f01f473280bd094e02c46d7888b0412073c03e80b11b5e3c9c79f84a7007e14fc29e829f028602dc5c581bd021a17fc2fe81f5141631342378f6c816f00fc03e829f1cca02f425380b11b5e3c9c445853d041202dc24c842d09021084036886f0093012474b810585ba33ba05bc4a70a7e050c104873106f22e3c7e4857d1e3d01f605880b7079200fc10484a700fa3b2408286a51d2a1ab43558545162639fc3b18413046b011c1ec410580fa) (q (ReplayFast.packedGroup 6 0xb630388b680570294024802b0d6a10ec52e8de31e12151436e81450cd100ae0e7837b007e069c02680a50fe20034008800f19ce20fc1bd87f1007e06ac4f0882b151a00ac1d582e906c620d43ae8151105227f45d4800d001e00443f2802d0f960b4c0658a711dc5073e0248be90149040e35a81030e5106f60a18ed1037a020432b80e4837b09c418d41a780923f3c0524103887629746f18de71e8e1c1c11c8660814b02944e840b78c0a22b2052c0b71ba602dc052810310ae0ba4372882b105220cc5468a890f7e00d44e989b70aa600ac5d483ab017a3dcc4e4864112720b4c4a881df0c3a1a0c71840a5816e374c4ce80490d4a1cc41b180b702060294666817783da0ba455740a5809a1a94024873106f62e3c1b180a5136e27044f08c3f0c8e19144158923127225ec546804707de12648288420814b0124352873106c600fc4e2885d187e1914052892712fe378c02383ef09320d7421040cb95722a3467c83430ea21e1c16b8a3901e2032a0a3c257048902de4e880b7009a01244e48fc710723f0466f87351fee1b6c3c887270e51049e1f18126806b00d401884e5115d049e2c684e0816f012460340a58c0a07fc0ab404d807e013400e86bb0092295a026c04d024e275c024817706f239aa026c1470d6e013405281271f4a313c1b58049014a049c0a380b7204e06f437c81a6837b012405b902702a718e44b14147814a049c6e940a5809a21241bc86ad189e2672026c03f09ba051c026862910922742026c147007e049c2968153037a1f9c813804d1bee1be405241c1805603de33785fb147502964f0882b151a00ac1d58a7112cd013626e826b120e224446589bb12d60ba41b286e5105620a441a8a8d0f2e27f4544875d170625bc16b815902a207dc07887db01ee16343b9876d009a1e743b38057814a015a0dec14702a6049c81381a70c7239220d3c63913890416082898a82a701240a941778d5a1cc20b8c50303ba01b20acc5911bdd051e093804907aa02dc6e94127809202c63568a4280af0cd41c5824b062901363b687870dca20ac5728a8d00ae15445d48d53019606b45b24049807e16d42db804918ca016c006800f007a0134528801c80c717e43d4404d8b6e16d4024800f18ca003467385b1186600fc2c28869009a02c43f8883f007e1bc403f800f001a00f401b89e1105620a44198a8d15121efc0158b5b0b9a0eac031879e816301242da85b7009a01fc4348ce70b6a16dc2d88c33001e319400687e50f9600b42c28cdf11ba0b8c37288291512138c27083e307c200fc3788cdf11ba0b8c372882913fa27bc4158a8d0aaa20d43ae88330f7e1c0c38c852d152e0db4058404d809231942db85b5001a003c5cf4049809a01240938a8e827718043594127807e007430085b70b6a2422082c6391311013601f85b1020a01342c28049109218a43f38fa504d6049c81380f7006a0f8c1f089e1105620a44198a8d13fa1efc5628eab152d049e4b088a511be25944b58ec313c220ac4198159151a1efc1f183dd005641842e68753088e21ca026c04d0091048e1d5889e820b0124424804d141e012461283d7009a21242d8858501ef05644f0407b807e1f9a026c6b70e6a404a024c5b5007e1ab4024801d151e1ce4143827d0dd218d44268411167d01262d8803f009a01ec024862901ee3e9401f898312ba266c66f894705d20ccc3728365089220ac414864112322b944fe8939008e2d943ec8299175d03de07b80491ba503de02685b1007e0124314826b0b0a337c17486e510522a2444488ff1392259c4a884e306ca03c483a404993a216c44ce89e1007e16144c6807b080209ac415882910662a3454487bf09c2138c6e18eab136e01242a9802b0b9a1744223846b092a05c44fd40498092274a03dc9d113c216142d8804d1ddd01261bc8049179d013635685b70b6a01342fc8b4d121228fc03d80f7109e048c6e9407b8b6201342fc803f0b6a16dc4848a3f0f520f5c5a68dcd0c1e16146f6807b0dc22cc414f82b9020a049c0ac89e11372267c4eb867b1249049e123895a80f716d42d885b7009a17e43d48ded169a183c68f404d8b6216140268cdf00f62d34427812713822744356813b028d05664148a8909c23e920a3c85d0c8e1be4496413b87260f5c4ce884109c1049e3568379028a0394566827910de1274369802f08ae279a03dc5b10b6a27cc03d89c3024b349449a407b8b6216d44f98d5113a101362da807b169a213c091804d12ce27044e889511a0e24e2026cb4d053208040268bdf1c1d0136356804d03d20a3413287250da1048e00a803f06f205141538a3f1766064a082c04b0b6200fc29185b70b6a049c0d2815902c201a40b281250a863f146574103807e263207bc5f9199a080c3d48dcd07d6334a058cae50e021dc403c906102ee154450d407b8b6216d44f98ef28093141c29a8efc807f02c401f85a10e7a20b201fc10316ee00fc34f85690bae34d47b3804901623d5425380f700f6020474582a301b202ec0c4873080f70414058803f0d3e040c5bb85690bae069c03d8ad502761fc2082c0f7016200fc34f810316ee15a42eb81a71a6a3d9c03d8f5515aa3e8470d8105189a00f426784cb084503de0818b77007e1a7c2b485d71a6a3d9c03d8049041202c456a84a7028e06f40408a0f01ee) (ReplayFast.packedGroup 6 0xe5c15c873f0e721e4a0d2c5f91a1a069419042b9822217e45c686eb06420e5c1d08b3105721b8219ac9190eb6265a18dc37505a904462fc8ad105461184088831b0dd20c8419d85150a3610346858334867711ec1fc8323040a055a19ac5f915a20a8c230831b06421ba458a81110a4a10342088a710646081458c8d70864709fc59f43218bf238a4686431b8e7e17e456882a30dc21ce457d40639a1a1a9c03141118bf22b442588bac813b027408841a5971a1afc561417b8dd21d14709903682c737f443b832881c7058c0bd81a4815313fc25280a909aa135c22f83cf002a0e5c3a580ff031613c2054c4ff094a0c6c2c28c0f14ca02a464b80e3072e01a41e7431b9b1a13fc37782dd05020c8419a87bb0f7e0c8c4ed89bb124e25540cd837106360e32191c3350f761efc56e84ff0dde0b7405e86f5137a2604494819b06450cd614084ff0dde0b7405e8321062a40fc6c6804505620d044dd892703360dc4159838f037e0a3c11481ed1caa1f143df831a8647044420385d2864302f43e887b9062a40fc05e87d10f721f543df8d8d05620c6e27f84a5068226ec493819b0ba22acc6b885471152367a18ac9570cd6276a187c33315ce2d7a14bc6fb13550a361528afe850713fc2528dd514c90a0639f8ab684f31c4c33f85e884d706fc15a4255897214647028b2e8497221c4d789bb0a922642124c7110e1e0d442f44247992a2dec0e6423b805e2fd2116c39f09121102115c18b044f16fc01385c4844b118c2bd4209895212ac41d4203913225b20fec6ef03eb07d40468dff060a255c4c98309125225b4199884703fa268a0fac305061207d44de8dc5156507d60fa86e883fb255c4948993011a25b41998b590f6a27f447280e910c640620fac9571252264c543873f13b507a62fd89d483cf172426e89b119d21534510410b8a92288202ac0bd03ae042c6e7805483af26c404684a701b22c0c76c86031075072e2bf86bf0e2907160fd87a10f4a1d3403c858d07be13820e0c957164e24a43e187d11951069e0dc86dd0eaa197c22b866482ef1b7c6ae41738bf619e430d81e103b22a7422a806c82a3159c2b7895f0b1625820a0c1731b31049e01389d48207264c7fd89c680930cc466c403f85ce2492013c0270b4200fc0248faa809b078430b403f807e1c0c0268dd28197190449c40c18ac6398c052c1dd0a050136024804d092d00fe01f89d3014a01340138e3f1bb5029601385a10e5a15840c28d6d14a63cea026c0a5009a3322052c0a513a502c635d8728814b009c2d080b0809b012401385a106f21cb2024c73d004d00fe013873713a5009e0248027007e31e400e402d8112040447e818f00d205941d2402b9cb63b12013c02d0056275c0138e6a8057040c0604027814a00b4015804d018218dc35a843b157e009c52e813d028a0c8c093883c818300b44e840a5805a013402480cb13a101ee0a188ec806b1a14369402d809200ac016807b005a03047d6802b018200d401680a50d56313a052c4ad00920c84261843701490306016802b01821ad421d8abf004e297409e814506460214093c5d7141103060158049095a049c016808901822ec459a8aa2824f0304016802b07da2a8a060c03f005612b401a804906ba00b4044804d07ee1ae440d8d69014b0134024803f010a200c46882451e1e2d0444b407b964a385c62740358092292c016c02d024e17ec0608049009a00ac2568057006a3e845f483631c6e06240c28b790a7e0fec6698547014a01ec4f0882b106a2a343ae8f7b0b3a2d744504127806a00ac2568049009a015c0168fa10182409c0a9802b009212b40268057005a00d45f481891f4238dc0608b7907f6029401f89e1030a14fc7bd8545086a160c0b488350eba06140c48e511c6e0d8c2568e690df21672060c1770059029607d87ac806b01247e7802d809200ac02684ad00ae029401680351ba502962568189030a075c5bc4057801a29d201ac02b095a0134024803f0b3200d40168a750286208c00b88ec806b0dec6c28011041500b60248790805700fc052802b006a18a43578601005a10ec02b402d814a00ac024803f006a18a44b489b9009a24dc3008c5d1e3e06140bf8e3706c61abc4b4899f007e263c0168429086a050409380c112a5049e73480051fce3fa425b816d017a036c6e440c18c02267c16f833320d605440608126828338744e1412786662b9415782b1151a180448188c7111a33e4453893b024e072c0e28e010a8e1d9c0a0874903fe2c6c1ca41518f822c5a093ca8d15ca277425d40579fca19941a3862e806b029402b803f034e00ac2968fa50fce079c81381511bee00d409341598cde2b0a01ac52d006905464dd803512d5049e4b089e110562a340e04057807e069c015852d03ce3e9481389f10fce054c01ac2e90dca20ac4148835151a1e5c4fe8a890eba2b1401a812702b20d944b78f5302a20b5c0fc81f713d603c43cd80571a95079e052817780923174357860106c605dc31741b5836a08120e7c1bf1ffd06f652486e4820701247e7402d9ada3f9c2a2402b814a0134024803f0056032c31b86b5087629746f18de70a8a234409e814500da00b441e40cb82063c7c449837b037a1af2015c0a5009a012401f81a700561a5435a843b14ba378c6f3854511a204f40a2806d0032)))) (q (q (ReplayFast.packedGroup 6 0xa148338b7d005a006481b817b04060a1c2c588c482f707940bd8b7d13a600640f28cc902f712b40bd41e5a0ce00645be8285005a32d46ab4019805a006483386ef050a0b04674829103ca0822101c9db0b1626ba0f2c9d50b1626aa016cb7d00321bbc01681e51322260c37c898d0522256a0f2c02d02222df437780b7050a080c0f289971dfe082614286ef052226da0f2c111016e1bbc8338019005a08244d1887d0a1224a408181e48523309430084e9160509d6612869d14821972104c111050a02dc3778b7d005a1bd4101c9bb134221f4284892706ba07960cd85d10fe62042016c11116fa006405b802d209207944c8835d09761fbc544832309c107965be801920ce075e37a828705822aca016cb7d0032419c142802d124e07944dd402d9bee1bd4494867b132500665be8285206e2d4c5658045005a23e468986ef09fe2df48338285041216146748d570a5a2ddc0eb86f9003225720ebc5850b1e24a40eb820284131bbc27f8b5316fa419c05b820904ca1bd4510892884cb0794493420984ea268a016c6ef09fe2d4c5be9067050a1b8c0168209137a276c4d181e7125108266fa86fb056d026648e8b8312c100b63778b7d20ce0a14088802d01321a746b841b786ea26f44ed89a3125225b463590448133129c45881b70132095456841b7894e13fc00b8603195618bc1cb83f31e4e06dc1138875053e395a0dbc087040900b608888b10dde13fc565802d193e02642448c9c813318142498979010a2e3a016c111159636e479384a711621bbc27f8b5316fa419c14286a70d521a7404c837f036e02f473285390aca14cc0168b88813322c404c41b789fe3b044de82b9134502662538099160505ee61283f5070d02de14280b7060a2df4545817b09fe092c1608ec304da353a0bdc0b7060a2df4545826d050a05ec28c824b05820d120bdc285016e09b41828b7d206e05ec0db82090582092a104c30515220b0c02288f904ca08242a389270a9a246c7918803103d09962a389a10a9a265400ccf2310060062104c54703ca153437a81d78412075c4d88edf1cc9079656089da836f0a1405b830516fa40dc1828b7d04da3b044ed89a3040624a20bdccc5050a02dc136830516fa40dc0db89db134624a42a982e713262a4402288f902f60dd4822896c836f09b414285bd060a2df47608d710582088c0bdc5bd094e0a7c370860310e2193a05bc547050a04441d283d9016e009c833873917e21a9460082dd060e2adc020817b123a265c0db88010f8e2e0c4b08ee91576295c61e837b08fa089a0dbcba10b0a31e20bdc0270dc6153461b89a70c9224ca020c927127a26ec4d7897f1342066c5fd804101de374205bc547074a0f6405b86ef060e05ec0f28927036e276c56089a083cb151c1d280b702f6153414281e5094e1354268826501b209fc1c38ee71c5a3b2213fc60307bd09962538255854235320f2c6f5136106de43d83b11882129406c8d4d0c4902de1428547074a0f6428c84ff0a2a02dc0db81e51bee145428c84b90dea24fc597892913020954635819b0082043c3c789fd170625b402a8a6683cb249c49e89bb13b626844bf837103360b9c02080ef144e312a0dbc3a509fe1454142854707b204440f280170c0612a47198397036d07962a382650db6180430281e500d60f3c26c80d91086193c7b6882684cb2eec50181af04ba099405c8e32816f0e9428a84ff022209fc3738291058e0af413188ad016e280c00b8bba85230e94088827f0dce22c404c8547074a09fc373811111620a4415f84c50dc10ae64948ce312d90ade4d8891b06e20b9c1db4291859a334436f82a109b238cc1cb8ad084ff0cc41d28515050a044437582c5056e0ae413f84090522005c1efc3971c6509fe13f806b1ff2306215cc6eb05ba0e9428a84ff050a151c1ec84d91cca12a46d282b9184a26dc27f85190dc60f7c2a689b106e20eda1efc92713b626841b887f884ff203c22c8c19116a09fc14e43d98e7e2fca1dbcc37132a246c4998b430082289c0cd8c4a874b151c14283a5076e042c807873f1a0a26342a489aa876f151c0138739178a092a1d2c547050a0e9401387391a56092a1d2c2850a8e042c39f8d2a8217042c55943939552276a085c10b10f612b46b88387984a180465c8bad00790d166a78ec286470f5c61289d28217044408582c115660a7c39f8831069e1c442898e5b02be1062085c28506464124812900f19d20d1408589971c4e2582085c34519d233ec4ae895b0216257a1a2cceb12510c8e191830716fa4092191c285022214947098cb51de90a1e37c896c850b41cc3a28b8d068a005c3018e33073e0a1434e862f040a098433242858e8a2e341a280170c0635c43a286a50c5e08141438323050a1cba1a2c745171a29bc374851b05720d121bec32d064e06140cf42b987f211ec04582b8868b1d145c68c25068a41cc1be8d710d4a3ba4102863486fb1d1483983870d4a295c39586350b5a0a1c1be4387984a35c21a2cc250c0a0d14316437586e237fa1b5cb4313290d764bf83b713890d1635290731ae10696713896c8223069468686a5022207646218681067719bc6b841a5834a17e408881d90c320a842308b4d002e1ba42068a4f156e11ec1fc82b98d4e30f20d2c11103b2310c33786810e7235c2088c111034a) (ReplayFast.packedGroup 6 0x2b944fe831b0cce19cc2eb86cb033a0d144ab811f0426268c2a385a50be50d160ce834d0fc63d7c58385f2823f0c5416c80bd01d203bc08f892886371a74300865d0d9e114415dc2bb18490b6e6708ad706350b1634e89d90da21b5c250866f0587271c3228980857718045208a5905272854520428393462c2c5088a9484e71aa4353800c84b718046ec42498c0218c20f7c9d70dea27620adc7a31c1d00ce2dd85b9001900c6018803305b105262fd86770e1e185422f875682170a6c36c40ff8e2615cc3bc40ad8cc213b436a83a7093610fa054ce170e56122c39640578be2131c5f740138e7e004a015c29f069e0cb4786806700d6096c2bd8b0080270d3c38980130056009c2b3808c80270d3c388871308c6302c14f801300ae1de40368c8101562db202bc06702d209ca015c34f0e221c4c2318c0b053e0b6c12d85f100da00ac0b481b104e5004614f834f029221fa007c44709750036008800d001e02a4402805718da009c37f88f08153015c636802711e2003c008800d0dee210c6ed87350d3e009c338872b169228c418c8b7e80ff151c5e7405b82b6092202bcfd100ae339c008800f001a1bf40854057806e3c7c4f0882913fa0a0c38d80371e3e0ba416a8ddb001a003c00886fb0ffe015c7e8870315122a1401e805b03de01fc0548623015a138407f428380ae00dc78f838517ad015e008800f001a16142c7858b18661ffc256805681ff03fc61942798a922a4a105c5f90c65056e23f8278806f0044007800d006e082c1614037801e0044006803d006e0a4c3cf8283044e0b1428a8c01084631b41e282bb0ffe129c1a2815b1c290d162b38fd082b7129c0068b5509aa056c4be8fd085770b14149879f18020aea162cc33001e0044006803d006e0a4c3cf828319ce214c16285210fba2b04636802711e20c8e2a482be858b003c008800d007a00dc149879f07a6018c00e8bf1057623c2161c2930f3e003c008800d007a00dc141878b00b629ac284801d09ee2fc42e14293858631b41498011001e003416288430e7e2e4437d88f0858b1794161c29308020044007800d177a01fc1618843058a18ec40a42c58e72300c3408bf10dd61c3c28885190be215d4185829b18310b0e01388f1001a003c0088293041630cc5f885110a32339c46087dd057f161c51042938022003c0068293102a0afc4788765177a0aea15fc00f0022003401e8027003a02346128dd68527100414942bb8df631b2149c00f0022003414988430e7e1a043878ddb168a29c2149c00f0022003401e8063003a1bdc478420b89fe082a141c51b1c1509c62b78d048417129431241f18d02286208bc06704722cf2085c855100903fe256820a815b172411384ad004e31b41b8800d001e004401e8843015a39dc3128853011a143440287dd1a86403c46e40ad8022003c00688151e3e376c0078011001a07c2054c02718da0dc41c18011001e003475c871f1bb61bd434885fb108609c46468be11b0d01561828018808301041c9808d200a2a2c0208393011a4014085801c80830104056805480832a2c05489bb04ca276c1b889551b021bbc02080ff0f86298c07489d3094a29c4602828281ff255449383710fa232a437d8331135e274c08b80fe815302a44e686ef06120102054cba71376276c49382650336360405481ed1566274c2528c110c3e255416f8371022e03fc19883ff16de0e343e887b90f860ac453180bd01d2135c67f84f50506103c036825f0451045e1c085b3117503fe2528117052630443f8823f112e325c1b980ff05050a4e24383ed052502a64aa89bb04ca3604252892713b60dc43d587c30fa232a437d8331135e274c60880a9022e0fa442188971eb208fc1c08382822f13c427a85b30b5e027c3c58b51032501564dd826509fe2ff44dd826509fe12946ad89d30bf61e541d8805507862332056c9bb04ca13fc3778041815a129427f804117e2135415e8d80815b0b7449389a10576144437389bb04ca009c4d78bfb10021f1c7108aba80830104182811709fe29bc5f88d8109fe12943708e73015a205c64b83c30151045e020830512aa02f430186050bf23a9408b84ff14de29f45f880a8822f045c15dcbf10dd209943a289ba822f268449385110dce26ec1328117048d010602080d90615010616e82bf0576009c6008bf109fe144402042bf8c06181442142bb86160a1415d89bb088a099215ecab31ae22ddc15cc6010d3a2cb2132c26513410ade4c9855313b505ee426817b187900e607d80f90bb600e2148c4ef03161ea2104cd3f15de03ec62a41e588be0b3c72d84cf0af506964d181a5125105de017816b0c0e05da0dbc02f02d6181c30d817788be0e64780806c82e712a41e184d9005e186a05bc8ef004e242a02ac4a5075e17043708b030c4a0f0c0b98176805b0a146fb86f50e060064183830505ba0a14088802d0b0a31e40858929016e36940cd80ef09ba33a40db829f00aa2c0c6a686010c0620ec26f8f0f00d638c20bdc4a300d60a7205bc02d0b0a1bd43818019060a0444085893f13461d7c59b402d8dea1c0c00c8305005a02dc08589a3094a1be44b68b1f13a902de01680270e721bdc4ca8af3135500b60168019060e1bd449480270dee246a016c6f5016e066c2e88811161a336c5fd83d7184a275401389aa8033)) (q (ReplayFast.packedGroup 6 0x2bd2123c51114d908a630884d8843f0ed4242865e843b09042fd861503560ed4266415782ae18cc5dd8ded1101085e35086a3001908060bf810c83d70a7c19641ab8db6069632f84850cc5067636d84af095a065e32f866508ae10fa0c2c4810cc905fe25884af00cd04b627084e50b0e2d0a046c08d13261454709408d825a255c2d489bd0972023418481f51252142406389a3048e03bc1ba900b058233a2046c4b9025a16a44de817f011a317c575417f979a16a4674817e825b0c143758741060a2f34096900f19d104b6182812c82ff12e43758c5f0e8226f40968e670a9226c40468aea825b317c5e680130349043e2fd8950804b0b04227873f0049010e1968327030a0e0a012c2c1089e004c2a3802502fe010c087904b0339043e02182c10a8e113c009802502fe043c2a382c1089e004c096894716462462096c2c1089e004c0cb89111582255c5f88525025a25420cbc2c1089e151c516891b0df60a0c3748525124604b6338869f0e221b3c24e8be0821f0b04837844e817f05244ea40438582151c2278013004a05fc1068313128a2614837898305be261c47388ab122e31845d0819b0ff6200458686e90f921dfc3e388110a4a07340878197038e37942e78401017e010c3b087990ee604b4234852e82ff1ef40bf89850df6264a0bfc7bd1a72399c37d817e833b252c519899682ff25244d28b23123500961608585004a261c4c2858b0b0e264c4c1872d035621644c640258b0a0b0422780250e521cb4145837b14960032012c5850582113c0098ce902fe26c44de89571a7224a468a87f715421dfc4de8ab51252011444280e9064a2d640df83310e22144c0b4815f156a260434086eb138e18ec4e781eb1642067410e81ff109a316c012419d833a08a20f5c6db0dba02ec4fa417f8582113c00986fb02fd0676361862e82ff25244d2837120de246c69b83310e2219c44d540d781ae019a0a6ca611006019a08fc4b3154903f61208f7681cb12ac25480670db62ee206dc3bb0839021627a829109e1020e0f587a880bf180422b8a4100bd020625a84b300cd01a627c84f307e214aa033c081010a020c006405f8c9a18b201ec4db09b21294294401b80be19c44ed828700be19c44ed85d70ce6199c00d869d0c02276410682e900ce20ac55c86f7136204f401e80690cca297411f80e50682255c7a780fd070501a633889db0cce26f433786010d3a271c4ec82e900ce20ac55c86f7136220a44fe85d7029a242c44a86531a3a255c109817d18de155c3b4403d80be175c33889db0cce006c300869d13b20ba4033882b15721bdc4d8813d106a1d745728673007a047c36b80690ca6240406d843d1a3a08041e8895702b60cc4629406993b626f437b89b1027a199452e823f01ca0d044ab8f4f070601a4044884c823f017c2eb867113b6199c00d86010d3a2764174806710562ae437b89b1027a19cc01e82990d96036c52e80e50682255c7a7855f01fb063452c854481cb1c1457d8fca81b7180434e867100ce20d43ae882b1572276c2eb8667137a194c55e843b087a04f468e800d12ae0d04109838b0a8e0adc1b18b550cda03942d9864e80cf1b944ec405f807a1a7430086cf00ce276c143803b0d3a00f4368829b00da019c4ed89d905d20a6414786cf003626f4300890b119e197c32e84791202003409a89e1105620d4572875d00d2036c1948331069a059c0b5839112ae0c540cd82d31252264c28b805f09b635641da40db8c021a7432e865f054e35640ce406986c606240bf838b071e0d040cd895712520c0c06d8c6880cf1a7401e86d105361b3c300865f0cba1144036825b0c5a0d1c7f78a40807b006c34e860113b2047c338865f0cba0ba4307825b0c5a12240ff839f007a0034033806900d603f41a3821f054e1b8462d821707f101a608f86710c021a7432f865d04b618b40ff860f0912003403381ed13b20ba40368117140225b2033c39f007a18040348067026629041a38a590ada0f0429f82a7160d085e4d186710cba27640368d2708a611446748bc70841047e00d874681fb1a7430086730da600ee228865c80371a744ec811f003600ec339849f0da500ee4ec811f0e86006c300860f04b607fc07e867515f6085c3a1825b0036180430781ff01fa19d42eb869d0c5a09d401d800c84eb0a4c5598137826e150a07ec69d0c021b4c2f385df093600340ce8a59169d00ee75b8ab280371d0c36686c905320a6c34e860104ea01b400d8c830019006e34e86010c5e0a6c34e860104ea349c4d8806d05320a3c17489db03da07fc10f82db0cba25b42298433007604fc153862d00760224372882b151a0aec62d85a501fa13cc05d84fb017a006a15dc3d713460fe4213851d1c0a107a00dc01b132509d614d82e913b61a74300806904ea0c6c32f865d04820aea18dc28f12da0b6c162c1ed04b509d614c800d193601a40cec60104e9047e34e89d9058a0a3c14d829905d20674036811f001a0e0c24d86cf0ce2276c37c896d042e1b9441a875d063617cc2cf8ab2863706440d08c351e860e445668a54823f1a74300811f0c5d085e7318ab2833b19cc24f86ce823f0b1414c829b0d3a18040ff821d042e087c08f86710bd2197c32e86cf0e2e0d1c2288be0823f276414782e903da1a744ed82db12da278441588291572) (q (ReplayFast.packedGroup 6 0xb3c114c61b1b8210aa08bc29f08362c043c1868b01c238c411486e081632a6415a407f92560c2c4a98d77064601fc37b895480ff0e841918911022e251c5c1894106fa01fc4a5873701610b6e149835c80ff251c16d807f1441045e185895314d224ac08b873506050e8618589530f8e20d44f043238616254c488894906460e843e3883517450e8648880270af2255a191c9470616254c4958a691292009c08bc957022e1a444a886010c962bbc4a1430b86160c8c4a390670742252418586ef09fe0bd4160842487430c2c833837d8df6255a191c91106462514833891112ae2b041d2894a864712e419189570df6252416086fd08490c8e013822112920c8c4a541178e320e84320894f12221bd437d86fd12a225544a489410c0227844148a8513fa0b5c38f8a3901d216144a384ad09f23d1c1fa811704720d44141837c87bf0a2c73642a39c4e249a110cab105460a1439d86eb089e0a8c83883df0a0a144428f83e1133a0b74110842487c30a8c838851f124508861b18a390f822544572833304410a8e22784250a0a144428f8027054626544c1891907c2251c17088bd002626821f0c5050546146c4b8873b13362e3432189308547147c28d844f004e11541518b0f0b0a0f8222ac8010f8e113c212851f004e1bfc5c1891a889f0f7c1bd8379001a1cec149890c87bf113c1ef44519a32055a1efc42507be146c28f85110e76009c009845113a627244d5897b131a248c37582dd117a25441368ff288a31cec55d444f8e763ba40d140b18162281c149444d8d560d761ae872c81b70fa406d43f38e723ba414483f288930dcc4e844478e7a0fde62482930e5103ee352865080bb09cc02e863481f316cc2d7800c813b031c04e408387ee13d427880fb01f2020a1fbc6db13ca05fa01cc3f507ee00e2222c68515f110de2e685d1089612fa138c74304e10aee24182ba83c706bc0f1442d8b2a4032215c5fd00cd08ee2a68587142e047203bc077047620ba213cceb12d9109600980fe88471ce455b406581fe0194193c327054503fe4b59025004e2322032c06512da1cdc0564065884619c40328cea815b009c338869f1a0a15cc2f48571015a03fa211c7431d81107e15082ce88372f640ec80d8883302f401241a385261cb2054cc070d4a2aec05481a30b4e0a4c1d7805d1856180c31a84a108f5105e30186051d49100e20184ba882b1ccc395441381b21b8204ec09d09790f8626e83e0861f009c7cc41e78dea079a16fc2df061d09fe00b827e857b0af48124411804e07f21e9c13f0bd90f0625383d28297052c1e042498d3a0922207c6af1499052e29b808081b312a40a5406781b2019a09cc13900cd04ce0998066827f04fc03340cf819e019a069c0d300cd03460688066828b051403340b38166019a057c0af00cd052e2558066815702ac03340a18142019a00ac0150295040600a81008817264437b8984880f26bc4dd858713410ff64d78e6f124e397c4d043fb86e2276a1fcc0a305b10fce019888287cf2d6c4b940b5816a04021f0ceb509c62d6c077891487bf1cec396872b0d6e0a4a1ecced118c62972141c2a5050509ae38a861d066209aa008c1690be2159c06c825700210dde1bb83490e3d0f4e06e856909a90f463c1861c878312a42ba85f10cfe3a3c11b81ab087d0ede0438042876301dc1a8847f0be21c3a03bc7130aee1de203ac07500ee1a6215bc6e9209617e467e8519162a0adc68b815681f303e46164321802e0fd419043af831a24221d2c5110ddd099613289ba87430dc44ab438786fe063a075c4ad0a1a03ec075438587ea32aa163c16704c60b1c1ac437386e6009c0098d7086e7004c19240b18e5a2bc4058835d86f600321a2c7fd0ba50c9666089d2854f2f742f8868d10a10a7652e8c170c5d0a262dc890c847b3e5c493419d82fe08f40ce414f8d6a1adc00640bba06a2eda056c25904be02b2012c0bb00cd004e0a7873f002620c40129040844325444918b591319009639f80131062053c33880270545004e0a786890ce2088439f854b0be2004c36182890f7a1cac39481a304fa089c14e802501510a260a786710d12141c14b42758b1626da009c14f0ce21a2428385f10442152c00980250545068e395818d0e51004e11082750026068c39f86e90dd61484185427580261cfc375814f0a26057c34485f10a0e0884338854b06161ba4375850d19fa09d436e86df05123b641538e3300ce0fcc42686a5052f0a5c4ea427584ea005c30186e1074238ca13ac275064a1b6c3028bc300cd0c963708c091c650a2636e901104ea2eec31682891755004e0a786890a0e19c400982a392ce1bfc4d5414f8e7e1c3c388816b0dd20c940368be104be1b642f08c190a2a10441518027029e3094193c0271bad0c9639f816b00d615c42ba845b101e00945c6835884431cfc34083250dd61c3c388816b04be01b422f845b0c3a088440743258d021cfc36c86e90e1e1c442f0902302d6306403684151f4d09ee144827b0da10c6e73c8117090a0ed2112c713044a1c42181caf312a10b6e4a38cf30b1e009c4ab42bb831a089a151c70f1a361c42150c2a10546019a0f2c1e50e290136346804c852716ac14942b78bf2347c375830b19fa0c841e683f31bd90a662458226852716b40064283854e019a13ac3f908f6) (ReplayFast.packedGroup 6 0x151c0f2853111cd01366a3809b009a19dc30a904d01ce114c70f85f11ea1026e04d8f3c838308340c088f70c0219dc6a3889b06f9060600981278c8e240a08ac3bb09ad041e2fd80548207006405240c38c022e6a05fc0c30ba102964e3808d806e0c8c4ec405b8c0e10f40148e791cc5015619189c6808b2ddc23f4037806e015428d8045022a02344ed84111579015601b87450dd6016c08a803720be24a402280550a0a268c07780a513b6264c4c082dd060a255c1a08404814b00dc3a080be80b701144c98037022a040c05282dd060a0c244ab89291c1a0d0419989db00b625b2052c115008a040c4c98037014a276c3a29059171a24a44ab82e11c8102963a086ea80ab060408a4045848e00de022811503fa27540098ab3022a01144de8037094e135405e805512da3b2c21a843d020e24a40cd82df12ae0384036830515960292083c013174a0f04069835b0bae01b414d8f6880ab011408a8055174e24a202ac037008a129c26a8115008a0b9c08380bd006e004c4ed89bd151630444ab8d8d029a0d042a18315087a2b9422b87cf13f2309a022c9bd039a12e428c8515165e24a44c0804500aa255c00989db1132079c4b68037094e0dcc76c814d04b610542c28c7280ab045402a8045839a146402281c112ad011600989db022a073428a8519008a0c1468989bd09722cbc4c089290336273c11d89b1094e00dc27f8127113225b460d8223197a2b3a0e6c013077907064e78929097213fc28a8b2f130207a440687cd0f6a1e3c0e082f90026276a0e0c92905c226f41558115041a233c485819b039a09446b282ad03820e441b6836f00f2087e3d9829483eb10f414141e987ba2a245ba418183ea1bca0b4c70315650306300837c81672a04436409f8bf621b203ec66f10d900de01b80270026087a01bc027022a129c5bb85690aba01f41b9869d13da19d469a8601113a3f943158f6703521acc3708b2d0a7200dc059838680fb009c2ae89bd0ad2129c00989db022a030428a8acb05ba0c24182892912ae066c0b48181134640940138b770506027c1b1838107060bec074837300fa299204fcb771e2e37f404f8a648303129c2b480c10a2a009c08a8b770aba2b2c184830502d2004c4ed8957068226f449484dd113207044b6836305061b846fe81450c1227520b4c3bb16ae135a060c02700320602052cba5008a344a00cc027057a273c00c89db0ace141c2b68169003a077417b89d88033009c0f48703004e0af44e780a513b200644ab82eb15860bda052c027022a029400e4019804e0aac38182bd003214b405b82d1132600744ec82d3137a009c15e89cf01820bde320893e85a3009c15e89cf16ee11140528ed2857b009c00c852d016e17e417b89d9060226f418782d105a60af44c942d392ae276c46786e510562b9416983148603009c17b89d90032151c731855d132636dc1d5853085ef009c08a85f9120a02941de42d1804e276416885f90032276c3108b770dca20ac54682eb0c2a0eac69842eb804e0cea168c5f9004e398c0f0849e850f0a0c19640a596ee15a4052416989260f4200cc019004e121200cc0270032255c0b482d10c2e07742838b7713b60a1c24b89d8850f009c160828685a3009c0f44169822a24fc17b89d880330b74013801902d2077c08a893f05d627620b4ccd105a200bc30b401985ba009c0b489d9022a1bac54585e309960064001416982d2009c24e81d903c2077c036893f08c6117c180892908f6185224ec2dd004e127416486dd093f121430b449d804e00bc30b85fd0bfe126e06882ff1251125e01382ab1be1124e22f83ab0a8e009c2b0856713260c3c36e85f90c22000c4ec848d1be214c2246c00505920b3c16e80bd16221b92187c5070d1a2e140138617120a01341318e19061e2752244c0811bd232fc2a144858cde275223fcd91044e14f223dc5fd01a104de040816b02ce04dc21e802488df15740a185a316a911a606984d688c3005c30483e08857098c0b3806c878f02040a285431f0e0b321decab3043f0b0481241d78c2a087c33140e78bf6351c33b904d0c2a0ed41e383bd0116039c1f041158026276c08a842b03ae0f245388372822b24fc4e38d6f0026276c0eb89d5002604542538ab2822b10ac61283eb0c02045470c845785061b8208ac115002600b44ed445590c20a82215c42b12ae260449f87eb022235ca215c42b13a9113e1be89ce88571fac2fd893f055626043378a81113635d432f441587ae0f7461289ce82e7037c0b943f584b2198202dc05b13a90f8632f8663090a10fa1d2c3a519990f560458087044e0f521d7c84b075e10521d2c51519420f2406c81af16610e86243884a8243146460a80d30241016e3a0805a86fb1a7432f43238c1a1b8c66b86390036273a166c2cd032614fc2a1830b89060032166c143147905ce0b981e10eee135c16583c3054105ce166817305a1088e2538f4f044610d433985650a8600a40a243039a3e186430a81af0d7e18ba153c283021905ce36e8173054108a611481e58be20d540f24229883608a43c180e106ae136430983c3083d08a61538229158e0ad62ff842a854f106c26c822987963d420f2c5770be21e0c0f081e5059e1b7415083c30c3507962f881e10aee1e0c2678228822f0a9c14f81170be2159c38381e103ca))))) (q (q (q (ReplayFast.packedGroup 6 0x1bd44d7402d805a252215dc4251dd2113439440ab935619bc2fd82bb0d3e02aa15dcb0f0cde08842fd869f0e560aec32e430185f22522043c08b010e089a148caef0ebe29f4353829082f71ce452b817b08fa30f20b9c519060e05ca17ec3f515050bee2ba85f10e1638ea04dc577013507366d881cd01371e0c04d405780ae036217bc4a51b550bc603384d482e7037c0b98a2501b10bbe045808715910bae73d8df285c315d434383c51a5d027636f809c843f01e410f40418dd21d145f8804085bf01444e942db8bf20c0a169c2c70c350b467b88956848b062c5a841bb8c12198a09bc5fd0bfe0342047c0e5011d01ee2538087028601ec00b813703760a7c178818d0a8a0e9c37041bb826e01ec00b8143094e06ec2b38d9116aa1224218824517c2362a0ddc089026f01ec2538893087a181c6c88b77047239e41338e4e8113009c6b8407b828602245aa856708de0a0c79a8027026e1d1c03d8239076e097c01784a70a8a1b8432a86d0826f050c0448b550ace3cd401382831bfa01ec2378189094e00dc60880250996034c37a8040811301ec14184a7031a062c78b81371b2101ee2538283011201ec0c68143065e0f4c0dd86e0826f050c1948dfd086a3b4409b806c848b005c04384a716ee09146c884d91c9e10c45f08876858b02040a28542857b129c16641e783ce269215aca710a4d0ab653889a685530f9c4d440998132265a13dc33f1a1d013e0ee8134806300c40278436838b00c402781c48263013c09842618062013c52342078062013c10340218062013c0104223809e00c46fd4209809e1f6a0fec031009e34f20f9c031009e354a0f4c031009e27aa0eec04f00621dca0e0c031009e1d4a0dac031009e1db203cc031009e01e20d1c04f0ea1054e027876e80b3013c02c4149809e1daa09dc04f141904d60278766825b085c31841258c8625fa08ac93d0c86273207fcd51024903be1a78e03044902de0a9896480e701cc07f40b38a1608241f8887b09ea18147cd409585421b7c28b80df022900c604a803081070fc4285808281571cac3948d79006500c646382e9118e00c437240a989fa368a018c82913fa00c204fc4ed04820d7a04ac0950026232c01386f71165026e6b181dd0be1025e0488a04812b233c00986f51195024e36d80918bfe17f4234407d89c22652039c8c90dfe26ba038c241047204fc09a843300d901be00989ac80a340cc02840538c320e5c527405184421abc300862d07ae18bc0f6813b00a201bc013805312361bdc493405380e20b9c02940719342101c07782e7196501be31683a1075d014e37b8df7132a0dac658812c80a300cc63c404f80a2013c37a8906809f013c009890280a3026c46b804f1206024c04b890b016e088447981b5120e1ccc8258b8d0dd6234c46d82dd01222adc47580b30689013e0e0804f0446241a027c85500a2014c037807100e6013c03e82a90e86026c46b863911f602ac0f682e911be02a44b7890b0f861f440a4407d80e601c40378053009e014403e81c1015607b417480950126027c48581a306c60e3c3e887c312de08ec46f409f8136235c039807100de014c027805103d2236c04f8ac283471cf413d81a283d302ac0f6814906e23cb43e841c191e607cc05b890b05d207f41b186e5038220cc2c287bf0f223dcc2a68906839b13f41e480e51199060663e871e82930ba40c040ab8156238c039807100de014c02780510c7e05220bac1e509b20f2c1e18005083d02ae028807300a601c4027806f0156052647d825b10d902ae4f0814911e607cc05b82e9012a01cc038806f00a6024c0278051106620d43df875d071e41b41b183650662237c0ba88e7039a026c46b80e5098602ac27e81e911d502ae1e48a0509ae1b742fe80ab065107ce174837103e5052611189070e8618e447b814911fd088e17483ad044508ee39e844718921aac16d422385d20254049838f19c20d8c1b888df12161cf462481a2842b0ad426c41fd85d207ce1d68f52827304e403641e991e6161c75541cd8c720aa20e0c2e91b1102ce2c3858f016d02762ec81d101b1026e04e890300de01c40288073009e014c04d86410e4502760598013120d0246048809311ce152404e41758126025c2a485d481670b940ba88db016641b47a98331066e0d8c46f829f06e2242c1f982210e721cb43958b07053102ce037807100a201cc027805301361c8c04a80910fa21e9c31e88f7016606fc0f98214816701bc038805100e6013c02980b282eb01bc038805100e6013c029809b0e4605d431e82a882eb23fc1a082ef20da1f443dc8c531501026e039807100de014c0278051013621b2093c3bb09a1039e53b83a50d7e05d204dc09b120e1804073890305fa049c47b866f14e20eac32588e315f2239c29886e50a9e20d405b875d0301049e0738126836b1bdc05b40e78136241c01680e683030dc47a940e781ce1804106825b04c206d2073c69d11b6026c483860100e601c40378053009e014407382a9039a07040f482c5030107a6198809501261d6437c87d311be17741b182ef0711073604d8907184a296c1cf82830df2237a0e0c69d0136241c30086f911be0cb452d865f0bae04f402f41818392025404882ef0429039e33780c08137060447b86010cee18541d5801312060bf40e0804d1602) (ReplayFast.packedGroup 6 0xf820d6c28b02f70634245800c827318fc4d44071847e08e4038800d085e1c8409c403b88ba00ea0abc6391351050601689ad0c9619043238973135201144d34109805a0ba44d640f18e6a1a04518883108be2f82076c0f1041102b607681dc81470ccc189802d135a0bcc0a0836502ca20ac4148835015a02ec57289fd0eba2d94158896f170209341c58009041e028c084815682cb00b459489ac828300b44d682f30dca084441a40ad92be20ac37c89af106a1d7441489fd15ca0ccc01689ad05e605042c281e7180e02b44d489a506ca02ec07386410b1a093410f838a815b257c37c80ad135d05064af86f9135e050437e89a5136202b63a180ad135505064af8141005a26b417984dd02ca1b920bcc0831351059601689ad12be0ccc179882b105220d457289fd0eba2d9415887af06ca25bc5c0824d0716365c10780090146055e07a82950f621e320a0c02d135a0ccc155836505d221e44ca8b2906d220ac414883515ca27f4544875d16ca0ac44b7838b037e359c0f681ad041e00241478933038a056c1f3406f80de2322099c639134d03964d38027138d035e07982d702f2008a05ac2a51cc101162fc8af90cde17e457c81410b8e03945028515079220943408597024a145c66a8c991b6e1b8430781b302f60f5c1f783eb045a02d406b813305060114047854702ca055c66681ed03c60d8c6e381d305a9078e0c785851b8e078c72c81d312dd078e16c87c50ef61efc273833483a71f1c41a88c9022106ce0a083c9166217e457c8d0d04161b0410d417b84e632b20b9cd8d08560cb20b0c58519d22ddc4e5414182c211540a041618bf20f245988d1f036605062fc86e101cb03941e48db7166205040f18ccd094e17e457c868102af1a741924141879203640ec8b30824b17fc5dc412181b20bc208ac3b10ace045414183c6822b159c0fa8709005104464eb8ba3124d024e28b809281df03bc50f89d081f73bac7e040ef8be209640e4857701de009c70b89d10d3e0bf459e83a7169103be5e98bce81d70dec1bc800d0d5619c452584830cc20c64388402b869e0a7c11280ef1cb6057c0d8802a81cf07e41b682d4818f04ec37b8878817720d43ae882913fa0dbc0a0838c80df1c0c5598cc10e7a1a7c037409785d220ac57282b1106a1d7441489fd049a3df465481490146366a042c0790f65018e26c80bd04d5014e624828900660d72020c161035100e600980038006031a00ec1c10fd9000e123800300a6010427f8264800727b4001893d138a007431e89cc803b2d4c183851900a6276c17a896b0df626bc1e084a71db2274c12d85d703860812001c003048e014c1fd801d00063114493828512aa264401c89a10176000c00e8c45050a00e402983fd13b5007602989db00c600745544063848e000e01c805304ca014c0318003127a27b41de406380a605cc1de4003841a00e4001805313b6018c4e685f9056e055c16d827f0df60bbc4d784510bee14641e0850280c7000c092403981ce044401c892712aa29bc4dd8097010a014c4ed80631321025e0298a6f0072249c073811112aa26ec10180971322092c59140978072021627f80408073039c001809700a62acc190850d0bf22c84088804b14de12b407580850bb600e409083cc81cf000c4bf8115012f40d404b8053008213fc00e8392812f014c53790350222010427f823d05820e4a001c0030a12010406384a50792025a001c003018f014c1de40bb908e0b0419984248007039c001406385824004212400380a6276c031852120aa1bec4d780030782171c049406380a6415413240538e72014c110802714ee2ad412589a10176018c49340bb99fa014a031c2211376009c15f802c80a725fc0318053138a02ec31d89cc81770b7c031c063118608843528c79010e05ea031c85f0e72088452b82890e5626cc01940538176014c088895480a709b481a892701760b9c2fc8027005a074c4c882211376092c06382791a8206fc199805312d603ec03140bb84da40d449381d31322088401389bb005a02ec4aa8d150fee2a841f98aed084909b601381d30442092c20382df1d0e1fec546826d0e72412c7f141d3804e108c4d08221080e27b4151896b03a6274a15dc5fd18190a36341906285031be421241f5894e159c7c2813d1c2207d415e41e799f6109a0e4c5770a2505a62ba85f10ace2f845da828c81270f240498af8815715d42f88567046e118204fc6db09a901be1fb8ab280a3182404f402d80a224cc05589a70dc618f403789a9135e00b4055805102d224cc4d3864912e640a448d906705ba300411086e300de092c4c281c9152505a6371806f06090146371806f00a205a412582210609014619b80ab134e079c53b89731876079c15d8ab700a226520f3c2bb0b920a044ca80130e72079c4d740519582014401b428185020c5215dc247134905a60b4898506121bb448d8013135e2adc37489950a22079c4d2889905761614510433793da246a0b4c16906130c2418ac9af0e721bd401b416982d2412c48d416982d20c244d74169862a2524136816880a301444d543158dc60c5403789ae862b031c25e87f715420d045ac40ab81560c5439c803683a717ec33786170c2a074c1e1828308250c5638c801315650c3e44d88f486131b8c03740ab802602ac182c0370607)) (q (ReplayFast.packedGroup 6 0x2c4d488c900122524660870300de00b44d6824b000e00c200fc01f130a001c027407d8276189a00fc07d003e003203ec06f134a042401689ad0dca20cc3df882b15722a345d488c90012252414f87031566330443c823f06f2074c2ee87310cda269c3038585068633e40508db315d2223c0a4401f88ce007c4ca806f134a042401689ad0dca20cc3df9061105227f400589a90012252466080e70c8224cc02786db00fa05644d3407d83ba1fa40f4806f134a042401689ad0dca20cc3df882b15722a3451b834319f202fc0cc80c6809f002c4d4800912923304464802d135a00c66098132803f042401689ad0dca20a44fe882b151a002c4d4800912921c0c5598cc1119216e46178363016a0b5c0bf80e9182613e44d383ed146e25ca005c70315663304037802d135a1abc0058985049627844158a8d003e00c403e804f033901f6018802d135a1c0c559806f001626144f0882b151a092c66086af11920f54006804f89760eac3008b2b12e628dc1564031805a26b43818ab313c220a45448cc10d5e1804464865106f62fa42c28c6700f9007e66088c900122c7c4a4400b9982180400489491192001c58140098e062acc66088c9021200b44d6806f134a21e41a086e5155620ac41481bf15ca2a2415880bd0016151c12585530ab2155c003800908ce007c018809706c62fa42c2808b02921e140278651132a359c5d080cc809f18040068227047e070c5cd84d90efa2fb2018c06f0e06002c12585470682042401689ad0dca20ac57282b1017a26a401689ad0c7e050431c89731266023c4d34009805a26b408486e5106a1d741a08031009e00241c88c8504de02ec0ee400990f201bc4d2800b0aae1564018808b02921e1402785530682042401689ad0dca20ac57282b1106a1d7441489fd032a066c0ee80cd00120fe2045c06f0e06002c12580070a8e0d04084802d135a2694372882b15ca0ac405e88350eba20a45448aab119205f41f28251134e24cc0cd808f12360bdc26c899507860a9c154404f80de269400585570ab2154c381824b0a8e0d04084802d135a1b944158ae5056202f441a875d10522a2455588790f0204d4128819b1236033417b8d67132900c603789a50016155c2ac802d135a042437288350eba20a44fe8341155621e42e58391190a0944637836f009d002e01689ad02121b9441489fd10562ae41558703156633041098667003e022c0058973027223c401885850c7e26a462e840f06c612043ec81ed08e100c600f82ab005a26b403789a502121b944158ab90426199c045800b12e6069c1a08aab04a62b9415888330f7e20a44fe86f510f2348c6d98031040e039c0a94139803e00b44d6806f134a0424372882b1572084c005897306822b9415888330f7e20a45448a8d0e062acc46486f50ca2265409c85851a4636cc2e684e116b6100c0a941398e062acc464837b198200b44d68c5d0271069e01689ad021201bc4d286e510661efc3818ab31192119c248800d0b9a19442c68994803f1c0c559869f1981002e1a08109005a26b403789a515561b944158ab90426094c3338ae5056220d43ae882913fa2a3415587031566232443c808b003e0d8c1bd8c8504f60e2c65488f1032a31bc3ec8d5508ce002c0f981dd1a21007e155802d135a0424372882b1572084c333808b0e062acc660801f132a00cc5f4401f998200b44d6806f134a0424372882b1572084c20083411556094c57282b110661efc4148a890e062acc5f485850b9a1384225801e81171c0c5598cc101162322094c6090251065e36d81e5079608520c2c7350e25055e0ab895e82d3037c6f54007800e0362030c06f134a02f406f806112350126024871482af26ac075c69f0e6a03ac395408b811608fc1bc87b70cc2197c1ff8b9682a700b44d6806f134a0bcc372882b15ca199c56989ab0682028c4af89b110f226a420781c308520be404b80bb04a60d8c1b6815302762fa40f488210b0a00cc248899507b61a5c23b414b805a26b431c89a70bf62be2003c007135504962bb8168800f04940ab81850296001c0518bcf12bd0616304801719722524051845712bd02d641489fd10562b944d78109005a26b41b1860900e6190416a893303da02d40df81d10601055e4d7802d135a06144d48157026626bc00381a7118a09046c2866f0355055e0ab89a70df2130c4af40079362001c1814157805a26b40c28156800f065c0c289a9005a26b40dc81330212069c304802d135a19dc00380ab0e2a252471a8048837306144d4802d135a18e44d386770439065e0c289a912be065c4d3802d0c7226b20d3c185135200b44d681a70265001e33b8006834f182400b819712be3164768815d0cf206cc1e58a70832f1be44d7866f032e001e05581d91ea20f2c003419781462522092c949030a26a401689ad028218e44978933024a269a0c2c1c50d5e18240c281a7053a07143578609002e120457b8196834f071435786090c5906163578609144635a40dc8185034d07160e28363005a26b403789b10c12005c08486e510522a144fe8a8903ea115c0f141f595b63694270871f07ae1f820e2c9b1038a078e37e895e838b1a743364127869e0c9a037c06f038a26ba090c0d9024e04820e0c1c11b79074e11f85fb0bb907168398949014621544af41b39e96) (q (ReplayFast.packedGroup 6 0xb411c8267020e197a048c07b0dea02d2047c02700f61bd4174802c80f7000c4eb82e90006009c4eb804f204a0a0c03d886f069a10d457e8051058a264404085470a8a016c5d4818b083101ee001895513ae0cc40278027204a0a0c1fd807b011e01440b58f7f004e40947688609048236fc56780910a7d023e00189d7004e40941418081004a03a45568a6280f7000c1ff89d702ce10ac0b1806d106e014418c825f0cbe18042fd90071c9627340ad8976809f000c01390250506023c21a843b0caa1964326832f065a35e41b183df035a0cc4437800d00f6371c048853f0a8e05ac02788190146009405e80b50dea25546a08990816b009c081401980320152051c027204a3b5c051800303da371c4eb89db155a3952048c0031b8e009c04080a313ae02444aa40a38006371c37a802d12ae02464f08829155627f450e408f804e409404785450a82020412081bb005e03f2047c003004e4094141808f09160f6404082c50a8e398c5bb81ad065e0ca411f80f903de08ac01280bd01221bd44c98ca709362ea2047c2391bfa0cb414582670cc61b6c0bd8544802f10f425980170a8501be0139025027a14e403781450c0e02ea037c539004e40940a1821714b9016e0018027204a005c141805b0e9e175c0a2808f001a08fc7d4827d0da21b4c2f3874680b740940b5815f032603f4047800c802f009c8128607087a02fc03789a1096610f43038547004e40944ed811f002e01ec0c685a3132226ec05a8329005e05dc32e83a90d220f5c18e4017823e005c013902500b63d9c73180a3044d016e14c8e631dee016c11c826705160caa037c43d0c0e009c81280c5023e16cc07c823f1d421994017806f0655031621e8607004e409405fc13d0177050c09640b58006275c14f828312aa047c1718585114614c41eb81228147009c0474091800626444eb80bd097a2a344158ba901220344088409180063cdc4eb408f93b6357c5598081087615142438fad138a000c4eb8c251d35012e1a5823103d500264ed8929005a0ba402589c7011e255c04b882b15ca024405e80dd0c8e0acc1588513127e06fc19887150be200244ea409193b624a417b81c90121025e372802c8123276c49482f70be204bc048809713a902464ed892905ee17c42808da9025e02441ce831b13a902464ed892905ee049409785770aea012c42a84a51f360f3c0128a7d027e273c74f8ed4811f012c016829f069e05a466b404b90aa012c1a78116809700b41748501094a255c372882b15ca023c05e8da10095023e00186810126215428084a505ee04bc2ba857707860a0c0928f9b1426009409f8c1502e23ab2025c0dd0f061c5426780910c2900ae013802a80730a8462883e9048a29ca001c03900060a0201bc1b1028d004e025831680070dcc0098003006e0b0404740a188ae081463b40978dba0a0c1cc8e78811f1bdc0034037802600dc00386f7000501be0a7819e806f009c01b84a71822045437a8002809f05ac1b04043884a25a2016c03713b100261a88239009d001e0158297005a26b400389490086269c00489af02ca20ac57282f300de0cc46a482ae80df00ac14b80071292028c4af8043134e01bc11c8009135e19dc2fd816510562a346c385470be229144c2406f801226bc01582970cee17ec0eb4059876a1852021c02d135a001c4a48009135e05944158ae50116010c4b9802b052e2a3403789a50146257c3388059088633e45f089850e2a17c411c8009135e00ac14b86710182052c4d4408b85e6397202cc04300de269401689ad000e2524179800902ca20ac57288330f7e20d43ae802b1362018456e8a8d10f2016432387ed101224cc047891b06e2022a047c19b0262156c05f408b80de269401689ad000e2524179816510562b9441987bf106a1d7401589b100c221e409a89730116023c03e842d03b9023e01589b1000e25240b2882915122a1403789a50b261c7c23a869302f22652045c02b1362001c4a48165105227f4542802d135a0bcc037837701ce05e46744061867e09ec158871d1b65013e14d8268808700b432289ac805700244d780071292028c0ab401f9b1e174409a8155067e0ac200ecbff01e20cc463d4007803a001c00489af00de1cd43868bf300560c9a00ec01d005a26b403789a5000e261400489af10f226c40f38297053e0d3c05382cb0ce20b7458086e50a8e20ac419883517522a343df875d09760eac1b8801f1bd6077c48d89a7033603145748a3719f217541c6838f0b26093c03e401f801226bc14b867103ce00b44d689330c8226a40e182b50085007601689ad000e261400489af017a007c0f382970ce22c042a3801c803f02f400f8547001226bc0c28009135e0d3c19380318e6a1c3200fc02d135a001c4c2801d85d22ea2003c02d135a01bc4d28007003a151c00f80df0996246c17f8ae90dca16144198add00c203a4279836a803f00244d7801d0be207944d3802d135a007c0f380a703b633d200fc009197626ba00ec009135e00745808cbb03cd007600489af197619c414b400b89b205d41e586131ea100263818ab319821a7c018800b135223240048949053e1c0c5598cc1021200b44d6806f134a007c0b7865106f626545f486e50b0a2c1c414883310de27f454487bf08862d6c27085cd07c61254073801c8063) (ReplayFast.packedGroup 6 0x15c2a38047053e01cc03386e107461074247811082f303840bbc5130e29044641987bf136e02742e6410190aa15bc023850f02de03e6048811302221342023ccbb008e079406681570df60b0a01fc6fb13d2174200ac56f019a03e42f8857702ee06a40f2803f02020dfc00a818e82ef181c10b8631167a10e4119800c82670b3c0ea813282c707942ba85f100e6058a0bac16f019905b62c5904e826704cc1674163853e38c4099c1db00b102762c3858b1345011e5158cbb20e627540b682290e2a144c070816302ae011c04e80fe808f05b411487150a26011c6dc813282c700a40b1416f8df627520b6c15704521294389871502da144c34386bf1b720f3c1c2904f02670c9c37d813282db129426c80e10a250596002834f08361a2c1e5819705a613620b1c03d09aa0e6c204415b8596074401d4157997600b4224867102ae056637d80cc807f19c405580770e1617c414f8f5b007e004402c4157960205520a9c21716fd00661748019197600b200cc2e905ba00640a981558dfa010a0a9c34f10b5053e03685f109aa059c38a414d8ab6068c403414b800e01a40c38c20828f03540a2874f01dd051605786070cb9050e36e860701de0cb205ac6010d6202d209fc13f0cb9050632e8b2d027f02a4036413d8c7e253a09cc027089104d60548068816b02d432e413381aa001a097c0ef01e104b60b58c43051a40ea092c715058e1362001c73503e2000c5ff41238bf209fc30a411f81b603bc38a85fd04ee2f8201ac115006a035407785fd057618540b8845f00d100d6078805f01d6031415d84411fda01b423c829b0069045e5ee8711018a2f8208ac5ff167504362fe8bda80d7028c086403783d6064c01b404b81462c0414f82550dc203ac062860300da03bc035804b01a2105c02a80b3817e02cc006411380d23a140034111997e30e476380f08213145c56c4107804e2542019c2e905ca00ca01cc4fd0071002e20d800a820714b42bd40158a5a005207dc52d087d03e629685bc800f150c00340f18a7e001a077c145000d03b6299800681d715b400340e58a72001a06dc535000d035609e8006819f050c00340cd8ace001a063c431000d03162b58006817f16cc00340bb8ac2001a05ac43b000d02ce2d78006815f10f400340a9886a001a040c081000d028e25680068123129c0034039812a00e2041c0830165002e0f2800a80d701ac672404d8bf60132047c4fd01b5022625280a880f715d46ee4073854a049200dc027003501c6174844880df37c40164031961200c2034c53d000d017e2a280068007000c077405b8006371a01ec003007901660018ea280ab000c0344051800641da00dc0030035013e0018eac808f000c78c403f80062f2201dc003062100ce001893a8063000c446402f80060c32014c0030a51009e00b867114621cd468280310ce203ac34f802702d60d6412f825901f62cf43038b4916fd006600182e9007d005e00b80890649005e00b8ab30d3e000c00b80070dee275c014802f138a0064303865d073e18e465589cc8033000c00b80070dee00bc4e2802913ae2acc00c840f1d35006600b8ab300e600a402780190506015400386f71a6600cc4d082930256161401789c50cb6120c1da843f007601444148a8902260f5c02c89cd1d0e2e84493863d127a011c2104059800e319c08940518006005c00386f713ae0ba402840559a660cbc330837b061500660018017000e1bdc01789c5005200644eb807300aa197c038865c809f000c00b80070dee00bc4e289d7009e01563008e9a809f000c00b804f1566001c37b89d7005e271462e8e9a809f000c00b80290cba01cc32f823f15660dec006842f087206cc00386f713ae0ba42408467063e0d8c00c8071085200bc4e28891009e2684028882b105227f416a82d7147207b407480f3124e11c406789cd004a039c13081f701da03641ca83b30815014600180070dee1b944eb404f82fe13e40748812805f005c559802f0e62000c00b8019005217ec32e80730cbe001c37b804f0632114c1cc81b305060ed424083ab13ae0ba403887951a1a036405789cd081619043728531127a20ac2a3824b151a05b456181a116d5013e0148bd0805f005c01485fb0cba120c02c40298cde000c00b80070dee275c0398ab3005208ec300812b05d200bc49e8b190c1e30941eb8aa703da005c00386f7156627f454482d502260d8c4d08cb718b900be0018017000e1bdc4e2864713ad00a600b80070dee27140018017000e1bdc74d89d68033005c0398a5d025219bc0018017000e1bdc4eb89c500be3a6a00bc027204a005c0a18019050605141208609005219942ee812910ca0e0a014c027204a005c0a182168033009c8128017027a01bc2eb8028802f009c01780170dea00b4259843d0032150a017c027204a0a0c027802f06520cb407e823901020b3402a805100b50156040818d03121514790802480a3009c8128283005e03f404082cd0dea040a017c003009e009c8128055069621bc1a6843500a20b140178e6308b61d1c3674055804e4094027807b0dea00b404781290cde0152047c027204a013c03d83ff011e024406a814d0102009c37a8957005a0cc4141852d014601b40b3802501d2062c006823f065e0d8c53187c115ca0abc0df832315020392051c0270dea)))) (q (q (ReplayFast.packedGroup 6 0x17c41318d628023002c01f800903e22ffc34082fa8017002401f800b0d02005400883c915f2024c6b186db024a151c04d8e1905ea05444b08ae91225004600a80130012002c02d86e510560044572896d1b6a2d92008c011002a1bf44b2863f12b1005600980090d02002c02d801500320f2457c80931ac61b6c36e85ff00361b94415882915ca27f4031809b061e0d8c37d8b268037022403d81cd113605ca00cc0110032260431f89ce80331bec00ac01300121a04005805b019a024438a8be107960122009c00900161a04008813d1286043c57c40118016016c0048bcb037e004c00a8011037a1bec4b6401580121a040868bcb0b2e01140058be105061c542f880731922097412b8201061e0edc05c8b0500b9004e00486811a12165c005895700261bec008c681021a2f2c2cb85f9008a03340488715194a098c008815d029e030434e80f118520d1c31a40138012011401f800b17c21c542f885770992133c648807f005e004a004c015004e002200ac32717aa00260048019002a25b44e3801b0dfe024200dc00b00de255c4b68333012e20ac57282b1017a006c27e84d50dfe033200dc00b00de255c4b68333007e025c4158ae5056202f4016808b106a1d7441987bf1c3208344de89a30dfe1ebc199889509721c0c06684d50a2e24a40cd8d970672010c59c83670b1a021200ac0150032055200ac6fb0012006c27e8019019a005437e80c3016d006e37d800b007e016c37288350eba20cc3df8829151220ac5728019001212e438180cd064e006c1688a7f1bea1bf4338895d12c61c54271806101160cc4074804315560ac40c8819b11c202f411a891280371bf475d401980ee006403b801b0df6007a00dc4490df6002400580cd003e013c00d84fd1b5e011c26a401b807e002400f801b007a00a2027c517021213545f080dd02ed00f6005805b0dca20a454489fd150a26741b884e1038e0ddc38f818108e60702014c01f0016254200fc0cd0ce21c540038be080370334005858501e203540bb835117c20f140b040098012024400d801900cd006e01f8009094a369406c86db0016006c4ab802d1302268c594882913aa2a24120867116b6113a00dc00900331bec048400980120b0c01640098012055400480190dfa258a00cc0090c8a1bf44ac40098052002c01f8703007a013c4ab806f0012275433889d5005a26f44c0819b17f220cc3df8019105227f44158ae5138e2254045801b139e039c0b6801f015a088a00dc69d0c02006c0e181290141013e37d803d807e00a400580cd007a02fc059804f03061122027c0cd047e054c33880a917cd010e2e88d8f029900f602c80f100d214046c68db9007900a602780290086019e37f896c80871bec014c08f019a013c01f800b0ce21c541988a9f011a0d64623825904c6019c26c84d1017a00a408c811b045e0bd470480431282016c058408f864e013e01f800b009e03342f8808f02b2255c01689bd1302268c59488291512047415c89ce811f27540ac804f807e002c02786710e2a2f841a98007011e025637d802c811f001c02d86e510522a2404a89bd1302268c04e811d139e1a741248129011e2a546dc80d309b1025637d8006811f181c219865c800f02a40038087828e033c10b404f8892275437d800b007e016c3728829011e144c0bb808709aa13640148db901320efc03480e3019e03bc61482991a06027c0274087807e023c0bb8be106a2144c418800b012a02ac6dc8099077e01a406780d3010e003414c848700b61b94414809f01fd02ae04a84d10236046402d86e5105203fc58e86cd0d8e11946e580c701a6027e6b081ff0c6902560148d8d01321342047c0d50132136426880dd005102360b3815d09b236e40034077938e02344ea40679b7222d43314059812236ec03440479b1a026201fc2710073215419340118122059c0ae809909b1002e65d800b000a15d40088157199e00fc0b28355069e00e402b867d0aea02440548069000e021c0c382170485006624885890ba5004665d800b000a0d3c0ab80190072011c03d82e1002202a2023c039001600142ba8165008e015e37d80a480231b9441489fd0df60042023c03f0072002c002867d069e15d40b28357012202a4089814b00d2001c26c84d5030e11640148ae10166308c02c403f84e200e2008c011125100e6093800a802b024407c84d4802325b45c189a280170054023809502d2004406f800b059e149c03b8157007e1c1c0608b92802b004401f81e50be2011c02b8133054200e465d801480af32ec008803f00ee1c1c055806703ca03342b78547008e055c00a808f00ae1bec4e34057811a18e44da8b95124100fe5158011997605d40088047012a2e1c06f822902d2145c0ab809f024206bc0e5862f172500460238011045203842f88057007e13f426b83bb054204ca01fc0e1002241cc066854702ae00640b186e5105220cc4fe87bf007d03860238011045205dc0e580e109aa13641dd840d05420b3c165803b03a2086431a87d681c31b7c06c815b17d502660038cbf01e10046023809902f20044193408f9a020a42008c1c901c201ec03684fd053e01cc00882eb00ce0fa40478499001a2c1c2c0409982ae27840808829106627f43df81790a8e0334088803f8132027401f4111820205e406684cb099e) (q (ReplayFast.packedGroup 5 0x2b3c11f81431af100165f0832b0472001438a40098ce2021c5f0800900be08e40578286800f03140548007099a0202004c03d01e20016075806c8003002c052800d00220dc400a812b001619c4043800d000a016c0118001001619c404386e5106a1d744148a8913fa2a140098a3505ae039c074801b0e3e1a440a281290506020401280bd1752151c004800717c20ca40c9869a8037164c2ca81b500f21e343d9801b0336172c6d68ba880031b9441a875d10522a244fe8a8510562b945468031137e253c67c801305aa0b5c2aa824d0276266c3c487a1103a191c051802f006a1c7c1bb8075000207ea01ac5850b2a03c46d68974804700340018104801b0054002805b0dca20a454489fd150a002c00683751bea1bf44b180130c8a25740618958801b002c338869d0c0219740548145010e070c094814105062f841948acf01d60022002c00b001a0014008c6fd016d00363388087069e2c040f580eb018a3d2a002c00b0ce2005434e8601016a28bc0a2865f01520a840028f5101d603b40728011028208dc12b823306fe0b3c00680d11d4a01040c7400b80161122007c551001d002e0b78327002a275400189b706e201c44f08829150a27f45448013133a20ac572800b006a272401d89510046032a01dc01513aa000c4c689b706e201c44f08829150a27f45448013133a028c0058681007600fc05940358d0201ac025828312a2008c09140138b1e004c38f88a308ea0d240c081c08003000407a40238046028c3408035022a02cc08f80430e2a064c07580c50dba05c2021c3310e160bb404c8d20807f0a7c1a78b0101b6064a01dc00b0d020a7c1a78b01006a151c07580c500da078405382c9091a00ec1d581370c35002e224800b13a900be4198add10562b9454686450261002e42b89c1005e27840058829150a27f403883710e3e1a4472a864503da331c4bd400b8c3e27844148a8513fa2a244ce807106e2138438f8473001500be00a827510ae270401780a30b0a0054001803f00b61b9441489fd06e20b5c32280e912f6020c02a403f802a000c01f8326805f3914017403f81460954025834f0a260354640403d818a04d2018c03110cd00be00a89b680530d3c388402397ba045c0758782802b1d0c01c867120e6005442a85fb14f21c3c54f85e90176096413181a50cc606dc07d40158072215400a80a4803f25b40268d47039e255a00dc38f168e0e3200cc46b08da228a00ac6fd00c9004e2cd80f30045004625b813e8017035c1a481c08013020409740038012002c001800b005a0554008800b005a1bec048801e80231124005c00b001200440f88bff0d02) (ReplayFast.packedGroup 3 0x1cd402940058002009c0008735064e2fcc1a7829f0052144c72d815f006d000600080950012016c0058005000d002600080950016001c5718033000b000400a8003000a264c4de86e50a9220ac54680f70975001e00080570015001637d8001800a01440058001000a013400386fd1172007a003c01500b60dd4005800312da21ac4ad8961128227844158829106620d45468ae5150a27f454487bf0eba093460f8e5505ae004c0f6800712ca190407381f700121c7c80a86930802003c0fe807d085900264f088350eba006a003c69d19990006000802d02aa00160058671000e002c338808717c203f40408009000a))) (q (ReplayFast.packedGroup 2 0x128408540098002009c4e48007000217e45ff81f10d0204b2003c00702720002003c001004e00140048001020e00ac001800700b6263441c800a800f001c193400b9bf2152444489c1133a19145d485311a761b942c380c907720ecc010883311462aac3df833d11d2052400c8e3c801300040138038800f) (q (ReplayFast.packedGroup 1 0x45ff81f102d61a04002810700b600ac00180090b92040c3728a9f10562b9400e40098012001c00081f10d02009c39a863f0c8226dc4bd89390bd2) (ReplayFast.packedGroup 0 0x5c0008139000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2176902 : (runProg 6 (evenMask 217) (s2176902,get4 s2176902 0) p2176902).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1.H3 := by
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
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
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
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
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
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
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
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
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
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
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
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
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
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
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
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
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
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
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1818 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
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
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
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
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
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
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2828 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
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
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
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
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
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
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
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
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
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
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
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
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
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
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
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
  intro h27 h32 h44 h52 h53 h58 h59 h61 h64 h91 h120 h122 h123 h125
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u96 := (R u32 Z1587 32)
  have u116 := (R u52 Z2647 52)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u49 := (R u61 (R u57 Z2923 57) 61)
  have u41 := (R u61 (R u57 Z2924 57) 61)
  have u25 := (R u61 (R u57 Z2925 57) 61)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2176902 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3724,(R u1 Z15 1),(R u1 Z15 1)⟩,Z931,Z1799,(R u121 Z2525 121)⟩,⟨⟨(R u71 Z308 71),Z3925,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u71 Z1148 71),(R u71 Z1997 71),(R u120 Z2790 120)⟩,⟨⟨(R Z524 u91 91),(R Z4006 u53 53),(R Z524 u91 91),(R Z524 u91 91)⟩,Z1395,Z2253,(R u61 (R Z3129 u53 53) 61)⟩,⟨⟨(R u71 Z721 71),Z4112,(R u71 Z721 71),(R u71 Z721 71)⟩,(R (R Z1583 u91 91) u96 96),Z2380,Z3412⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3824,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,Z988,(R Z1848 u116 116),(R u52 Z2604 52)⟩,⟨⟨Z368,Z3946,Z368,Z368⟩,(R u121 Z1251 121),(R u120 Z2054 120),(R u120 Z2835 120)⟩,⟨⟨Z575,Z4026,Z575,Z575⟩,Z1466,Z2269,Z3245⟩,⟨⟨Z778,Z4130,Z778,Z778⟩,(R u65 Z1681 65),Z2411,Z3500⟩⟩,⟨⟨⟨Z161,Z3874,Z161,Z161⟩,Z1048,(R Z1901 u69 69),(R u52 Z2656 52)⟩,⟨⟨Z431,Z3968,Z431,Z431⟩,Z1303,(R (R Z2143 u44 44) u58 58),(R u120 Z2888 120)⟩,⟨⟨Z619,Z4049,Z619,Z619⟩,(R u32 Z1494 32),(R Z2326 u125 125),Z3302⟩,⟨⟨Z847,(R Z4148 u53 53),Z847,Z847⟩,Z1725,Z2431,Z3574⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3904,(R u70 Z274 70),(R u70 Z274 70)⟩,(R u70 Z1099 70),(R u70 Z1950 70),(R Z2750 u125 125)⟩,⟨⟨Z466,Z3988,Z466,Z466⟩,(R u27 Z1378 27),(R (R (R Z2191 u41 41) u44 44) u59 59),(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125)⟩,⟨⟨(R u70 Z670 70),Z4082,(R u70 Z670 70),(R u70 Z670 70)⟩,(R Z1533 u96 96),Z2358,Z3351⟩,⟨Z889,Z1760,Z2472,Z3647⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3749,(R u65 Z22 65),(R u65 Z22 65)⟩,(R Z949 u91 91),(R Z1821 u44 44),(R u121 Z2532 121)⟩,⟨⟨(R u71 Z312 71),(R Z3929 u53 53),(R u71 Z312 71),(R u71 Z312 71)⟩,(R u71 Z1155 71),(R u71 Z2003 71),(R u120 Z2794 120)⟩,⟨⟨Z528,Z4012,Z528,Z528⟩,Z1421,Z2257,Z3199⟩,⟨⟨(R u71 Z729 71),Z4116,(R u71 Z729 71),(R u71 Z729 71)⟩,(R u32 Z1608 32),Z2384,Z3424⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3858,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R Z1000 u116 116),Z1852,Z2633⟩,⟨⟨(R u65 Z396 65),Z3956,(R u65 Z396 65),(R u65 Z396 65)⟩,(R Z1263 u91 91),(R u121 Z2098 121),(R u120 Z2839 120)⟩,⟨⟨Z579,Z4031,Z579,Z579⟩,(R Z1477 u125 125),Z2274,(R (R Z3258 u123 123) u125 125)⟩,⟨⟨(R Z791 u96 96),Z4134,(R Z791 u96 96),(R Z791 u96 96)⟩,Z1687,Z2415,Z3512⟩⟩,⟨⟨⟨Z188,Z3879,Z188,Z188⟩,Z1057,(R u6 Z1920 6),(R u52 Z2663 52)⟩,⟨⟨Z440,Z3974,Z440,Z440⟩,(R Z1317 u122 122),Z2154,(R u120 Z2900 120)⟩,⟨⟨(R Z628 u69 69),Z4054,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1500,Z2330,Z3317⟩,⟨⟨Z860,(R Z4153 u53 53),Z860,Z860⟩,Z1733,Z2435,Z3591⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3908,(R u70 Z278 70),(R u70 Z278 70)⟩,Z1105,(R u7 Z1962 7),Z2770⟩,⟨⟨Z474,Z3994,Z474,Z474⟩,(R u32 (R u27 Z1382 27) 32),Z2198,(R (R (R Z3099 u116 116) u122 122) u123 123)⟩,⟨⟨(R u70 Z677 70),Z4087,(R u70 Z677 70),(R u70 Z677 70)⟩,(R u32 Z1537 32),Z2362,Z3373⟩,⟨Z896,Z1774,Z2477,Z3689⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3760,(R u65 Z27 65),(R u65 Z27 65)⟩,Z957,Z1830,Z2577⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3935,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u32 Z1168 32),Z2016,Z2806⟩,⟨⟨(R Z553 u44 44),Z4016,(R Z553 u44 44),(R Z553 u44 44)⟩,(R (R Z1426 u91 91) u96 96),Z2261,(R (R Z3206 u122 122) u125 125)⟩,⟨⟨Z739,Z4121,Z739,Z739⟩,(R (R u32 Z1613 32) u64 64),Z2389,Z3433⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3862,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1032,Z1883,(R Z2643 u116 116)⟩,⟨⟨(R u65 Z405 65),Z3960,(R u65 Z405 65),(R u65 Z405 65)⟩,(R (R Z1292 u25 25) u58 58),(R u121 Z2106 121),Z2844⟩,⟨⟨(R Z604 u5 5),Z4038,(R Z604 u5 5),(R Z604 u5 5)⟩,Z1481,Z2303,(R (R Z3263 u123 123) u125 125)⟩,⟨⟨(R u65 Z824 65),Z4139,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1698,Z2420,Z3548⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3886,(R u6 Z256 6),(R u6 Z256 6)⟩,(R u6 Z1074 6),(R u70 Z1935 70),Z2733⟩,⟨⟨Z450,Z3978,Z450,Z450⟩,(R Z1321 u122 122),(R Z2164 u122 122),(R u120 (R Z2907 u116 116) 120)⟩,⟨⟨(R u6 Z648 6),(R Z4058 u53 53),(R u6 Z648 6),(R u6 Z648 6)⟩,Z1516,Z2340,Z3321⟩,⟨⟨Z873,(R Z4159 u53 53),Z873,Z873⟩,Z1743,(R (R Z2458 u44 44) u64 64),Z3616⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3917,(R u7 Z286 7),(R u7 Z286 7)⟩,(R u7 Z1120 7),(R u7 Z1976 7),(R u120 Z2781 120)⟩,⟨⟨(R u27 Z490 27),Z3998,(R u27 Z490 27),(R u27 Z490 27)⟩,(R u32 Z1387 32),(R Z2217 u123 123),(R (R Z3103 u116 116) u123 123)⟩,⟨⟨(R u7 Z691 7),Z4103,(R u7 Z691 7),(R u7 Z691 7)⟩,(R u32 (R u27 Z1541 27) 32),Z2369,Z3380⟩,⟨(R u27 Z903 27),Z1780,Z2484,Z3708⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3811,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z979,Z1840,(R (R Z2591 u116 116) u122 122)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3940,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u120 Z1196 120),(R u120 Z2043 120),(R (R Z2829 u53 53) u56 56)⟩,⟨⟨Z568,Z4022,Z568,Z568⟩,Z1456,Z2265,Z3211⟩,⟨⟨(R u32 Z755 32),Z4125,(R u32 Z755 32),(R u32 Z755 32)⟩,(R u65 Z1673 65),Z2399,Z3441⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3866,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1039,Z1890,(R u52 Z2649 52)⟩,⟨⟨(R u65 Z412 65),Z3964,(R u65 Z412 65),(R u65 Z412 65)⟩,Z1297,Z2117,Z2849⟩,⟨⟨Z612,(R Z4043 u53 53),Z612,Z612⟩,Z1487,Z2311,(R u120 Z3295 120)⟩,⟨⟨(R u65 Z835 65),Z4144,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1710,Z2425,Z3566⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3900,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u70 Z1091 70),(R u70 Z1944 70),Z2742⟩,⟨⟨Z457,Z3982,Z457,Z457⟩,(R (R u27 (R Z1346 u25 25) 27) u59 59),(R Z2168 u122 122),(R u120 (R Z2911 u116 116) 120)⟩,⟨⟨(R u70 Z661 70),Z4078,(R u70 Z661 70),(R u70 Z661 70)⟩,(R Z1528 u96 96),Z2345,Z3335⟩,⟨⟨Z880,Z4166,Z880,Z880⟩,Z1748,Z2464,Z3620⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3921,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u71 Z1139 71),(R u71 Z1988 71),Z2785⟩,⟨⟨Z504,Z4002,Z504,Z504⟩,Z1391,(R Z2222 u123 123),(R u61 (R u57 Z3112 57) 61)⟩,⟨⟨(R u7 Z706 7),Z4107,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1575,Z2376,Z3386⟩,⟨(R u27 Z916 27),Z1794,(R u121 Z2516 121),Z3716⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3733,(R u1 Z16 1),(R u1 Z16 1)⟩,Z937,Z1800,(R u121 Z2528 121)⟩,⟨⟨(R u71 Z309 71),Z3926,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u71 Z1150 71),(R u71 Z1999 71),(R u120 Z2791 120)⟩,⟨⟨(R Z525 u91 91),Z4009,(R Z525 u91 91),(R Z525 u91 91)⟩,Z1415,Z2254,Z3158⟩,⟨⟨(R u71 Z723 71),Z4113,(R u71 Z723 71),(R u71 Z723 71)⟩,(R (R Z1585 u91 91) u96 96),Z2381,Z3413⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3825,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,Z989,(R Z1849 u116 116),Z2613⟩,⟨⟨(R u1 Z370 1),Z3948,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u121 Z1252 121),Z2059,(R u120 Z2836 120)⟩,⟨⟨Z576,(R Z4027 u53 53),Z576,Z576⟩,Z1468,Z2270,Z3246⟩,⟨⟨(R Z786 u96 96),Z4131,(R Z786 u96 96),(R Z786 u96 96)⟩,(R u65 Z1682 65),Z2412,Z3501⟩⟩,⟨⟨⟨Z162,Z3875,Z162,Z162⟩,(R Z1051 u69 69),Z1905,(R u52 Z2657 52)⟩,⟨⟨Z433,(R Z3969 u53 53),Z433,Z433⟩,Z1306,Z2145,(R u120 Z2889 120)⟩,⟨⟨Z622,Z4051,Z622,Z622⟩,(R u32 Z1496 32),(R Z2327 u125 125),(R u120 Z3304 120)⟩,⟨⟨Z850,Z4150,Z850,Z850⟩,Z1727,Z2432,Z3575⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3905,(R u70 Z275 70),(R u70 Z275 70)⟩,(R u70 Z1100 70),(R u70 Z1951 70),(R Z2751 u125 125)⟩,⟨⟨Z468,Z3991,Z468,Z468⟩,(R u27 Z1379 27),(R (R (R Z2193 u41 41) u44 44) u59 59),Z3052⟩,⟨⟨(R u70 Z673 70),Z4083,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1534,Z2359,Z3352⟩,⟨Z892,Z1763,Z2473,Z3656⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3756,(R u65 Z23 65),(R u65 Z23 65)⟩,(R Z950 u91 91),Z1826,Z2537⟩,⟨⟨(R u71 Z313 71),(R Z3930 u53 53),(R u71 Z313 71),(R u71 Z313 71)⟩,(R u71 Z1156 71),(R u71 Z2004 71),Z2796⟩,⟨⟨(R Z550 u44 44),Z4013,(R Z550 u44 44),(R Z550 u44 44)⟩,(R (R Z1422 u91 91) u96 96),Z2258,Z3200⟩,⟨⟨(R u71 Z730 71),Z4117,(R u71 Z730 71),(R u71 Z730 71)⟩,(R (R u32 Z1609 32) u64 64),Z2385,Z3425⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3859,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R Z1001 u116 116),(R (R Z1875 u5 5) u53 53),Z2639⟩,⟨⟨(R u65 Z399 65),Z3957,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1269,(R u121 Z2100 121),(R u120 Z2840 120)⟩,⟨⟨Z580,Z4032,Z580,Z580⟩,(R Z1478 u125 125),Z2275,(R (R Z3259 u123 123) u125 125)⟩,⟨⟨Z792,(R Z4135 u53 53),Z792,Z792⟩,Z1693,Z2416,Z3545⟩⟩,⟨⟨⟨Z189,Z3880,Z189,Z189⟩,(R u6 Z1060 6),(R u6 Z1921 6),(R u52 Z2667 52)⟩,⟨⟨Z442,Z3975,Z442,Z442⟩,(R Z1318 u122 122),Z2156,(R u120 Z2901 120)⟩,⟨⟨(R Z631 u69 69),Z4055,(R Z631 u69 69),(R Z631 u69 69)⟩,Z1512,Z2331,Z3318⟩,⟨⟨Z863,Z4155,Z863,Z863⟩,Z1736,Z2439,Z3613⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3911,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1110,(R u7 Z1965 7),Z2771⟩,⟨⟨(R u27 Z477 27),Z3995,(R u27 Z477 27),(R u27 Z477 27)⟩,(R u27 Z1384 27),Z2201,(R (R (R Z3100 u116 116) u122 122) u123 123)⟩,⟨⟨(R u70 Z679 70),Z4088,(R u70 Z679 70),(R u70 Z679 70)⟩,(R u32 Z1538 32),Z2363,Z3375⟩,⟨Z897,Z1775,Z2479,Z3690⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3762,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u52 Z958 52),Z1834,Z2586⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3936,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u32 Z1174 32),Z2022,Z2823⟩,⟨⟨Z559,Z4018,Z559,Z559⟩,Z1428,Z2262,(R (R Z3207 u122 122) u125 125)⟩,⟨⟨Z746,Z4122,Z746,Z746⟩,(R u1 Z1644 1),Z2390,Z3434⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3863,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1034,Z1884,(R (R Z2644 u116 116) u123 123)⟩,⟨⟨(R u65 Z408 65),Z3961,(R u65 Z408 65),(R u65 Z408 65)⟩,(R (R Z1293 u25 25) u58 58),(R u121 Z2107 121),Z2845⟩,⟨⟨Z607,Z4039,Z607,Z607⟩,(R u32 Z1482 32),Z2304,Z3291⟩,⟨⟨(R u65 Z826 65),Z4140,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1701,Z2421,Z3550⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3896,(R u6 Z257 6),(R u6 Z257 6)⟩,(R u6 Z1076 6),(R u70 Z1938 70),Z2736⟩,⟨⟨Z451,Z3979,Z451,Z451⟩,(R u27 Z1339 27),Z2165,(R u120 (R Z2908 u116 116) 120)⟩,⟨⟨(R u6 Z650 6),Z4060,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1517,Z2341,Z3328⟩,⟨⟨Z875,(R Z4160 u53 53),Z875,Z875⟩,Z1744,(R (R Z2460 u44 44) u64 64),Z3617⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3918,(R u7 Z287 7),(R u7 Z287 7)⟩,(R u7 Z1127 7),(R u7 Z1977 7),(R u120 Z2782 120)⟩,⟨⟨(R u27 Z493 27),Z3999,(R u27 Z493 27),(R u27 Z493 27)⟩,(R u32 Z1388 32),(R Z2219 u123 123),(R (R Z3104 u116 116) u122 122)⟩,⟨⟨(R u7 Z694 7),Z4104,(R u7 Z694 7),(R u7 Z694 7)⟩,(R u32 Z1543 32),Z2371,Z3382⟩,⟨(R u27 Z907 27),Z1784,Z2485,Z3710⟩⟩⟩,⟨⟨⟨⟨Z35,Z3816,Z35,Z35⟩,Z980,Z1843,(R Z2592 u122 122)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3941,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u120 Z1202 120),(R u120 Z2045 120),(R (R Z2830 u53 53) u56 56)⟩,⟨⟨Z569,Z4023,Z569,Z569⟩,Z1460,Z2266,(R u61 Z3226 61)⟩,⟨⟨(R u32 Z758 32),Z4126,(R u32 Z758 32),(R u32 Z758 32)⟩,(R u65 Z1675 65),Z2401,Z3443⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3868,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1041,Z1892,(R u52 Z2650 52)⟩,⟨⟨Z417,Z3965,Z417,Z417⟩,Z1298,(R (R (R Z2138 u41 41) u44 44) u58 58),Z2850⟩,⟨⟨Z613,Z4045,Z613,Z613⟩,Z1488,Z2317,Z3296⟩,⟨⟨(R u65 Z837 65),Z4145,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1721,Z2427,Z3569⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3901,(R u70 Z271 70),(R u70 Z271 70)⟩,(R u70 Z1093 70),(R u70 Z1946 70),Z2745⟩,⟨⟨Z459,Z3983,Z459,Z459⟩,(R (R u27 Z1347 27) u59 59),(R Z2169 u122 122),(R u121 Z2942 121)⟩,⟨⟨(R u70 Z664 70),Z4079,(R u70 Z664 70),(R u70 Z664 70)⟩,(R Z1529 u96 96),Z2354,Z3337⟩,⟨⟨Z882,Z4167,Z882,Z882⟩,Z1751,Z2466,Z3621⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3922,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u71 Z1142 71),(R u71 Z1991 71),Z2786⟩,⟨⟨Z507,Z4003,Z507,Z507⟩,(R u32 Z1392 32),Z2250,(R u61 (R u57 Z3117 57) 61)⟩,⟨⟨(R u71 Z714 71),(R Z4108 u53 53),(R u71 Z714 71),(R u71 Z714 71)⟩,Z1576,Z2377,Z3388⟩,⟨Z921,Z1795,(R u121 Z2519 121),Z3718⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3735,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R Z945 u91 91),Z1803,(R u121 Z2529 121)⟩,⟨⟨(R u71 Z310 71),Z3927,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u71 Z1152 71),(R u71 Z2000 71),(R u120 Z2792 120)⟩,⟨⟨(R Z526 u91 91),Z4010,(R Z526 u91 91),(R Z526 u91 91)⟩,Z1416,Z2255,(R (R Z3184 u58 58) u64 64)⟩,⟨⟨(R u71 Z726 71),Z4114,(R u71 Z726 71),(R u71 Z726 71)⟩,(R u32 Z1590 32),Z2382,Z3415⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3830,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,Z998,(R Z1850 u116 116),(R (R Z2620 u49 49) u59 59)⟩,⟨⟨(R u1 Z379 1),Z3951,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u121 Z1260 121),(R u121 Z2093 121),(R u120 Z2837 120)⟩,⟨⟨Z577,Z4029,Z577,Z577⟩,Z1471,Z2271,Z3247⟩,⟨⟨(R Z789 u96 96),Z4132,(R Z789 u96 96),(R Z789 u96 96)⟩,(R u65 Z1684 65),Z2413,Z3505⟩⟩,⟨⟨⟨Z164,Z3876,Z164,Z164⟩,(R Z1053 u69 69),(R u6 Z1912 6),(R u52 Z2661 52)⟩,⟨⟨Z434,(R Z3970 u53 53),Z434,Z434⟩,Z1307,Z2147,(R u120 Z2893 120)⟩,⟨⟨Z625,Z4052,Z625,Z625⟩,(R u32 Z1497 32),(R Z2328 u125 125),(R u120 Z3307 120)⟩,⟨⟨Z854,Z4151,Z854,Z854⟩,Z1730,Z2433,Z3578⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3906,(R u70 Z276 70),(R u70 Z276 70)⟩,(R u70 Z1102 70),Z1952,(R Z2752 u125 125)⟩,⟨⟨Z469,Z3992,Z469,Z469⟩,(R u32 (R u27 Z1380 27) 32),(R (R (R Z2194 u41 41) u44 44) u59 59),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨(R u70 Z674 70),Z4084,(R u70 Z674 70),(R u70 Z674 70)⟩,(R u32 (R u27 Z1535 27) 32),Z2360,Z3355⟩,⟨Z894,Z1769,Z2474,Z3663⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3758,(R u65 Z25 65),(R u65 Z25 65)⟩,Z951,Z1827,Z2541⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3933,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,Z1158,Z2005,Z2797⟩,⟨⟨(R Z551 u44 44),Z4014,(R Z551 u44 44),(R Z551 u44 44)⟩,(R (R Z1423 u91 91) u96 96),Z2259,Z3204⟩,⟨⟨(R u71 Z732 71),(R Z4118 u53 53),(R u71 Z732 71),(R u71 Z732 71)⟩,(R (R u32 Z1610 32) u64 64),Z2387,Z3427⟩⟩,⟨⟨⟨Z88,Z3860,Z88,Z88⟩,(R Z1002 u116 116),Z1880,(R (R Z2641 u116 116) u123 123)⟩,⟨⟨(R u65 Z402 65),Z3958,(R u65 Z402 65),(R u65 Z402 65)⟩,Z1286,(R u121 Z2102 121),(R u120 Z2841 120)⟩,⟨⟨(R Z601 u5 5),Z4034,(R Z601 u5 5),(R Z601 u5 5)⟩,(R Z1479 u125 125),Z2276,(R (R Z3260 u123 123) u125 125)⟩,⟨⟨(R u1 Z795 1),Z4137,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1695,Z2418,Z3546⟩⟩,⟨⟨⟨Z190,Z3881,Z190,Z190⟩,(R u6 Z1069 6),(R u6 Z1923 6),Z2729⟩,⟨⟨Z443,Z3976,Z443,Z443⟩,(R Z1319 u122 122),Z2158,(R u120 Z2905 120)⟩,⟨⟨Z633,Z4056,Z633,Z633⟩,Z1513,Z2332,Z3319⟩,⟨⟨Z868,Z4156,Z868,Z868⟩,Z1741,(R (R Z2456 u44 44) u64 64),Z3614⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3912,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u7 Z1116 7),(R u7 Z1967 7),(R (R Z2776 u53 53) u56 56)⟩,⟨⟨(R u27 Z480 27),Z3996,(R u27 Z480 27),(R u27 Z480 27)⟩,(R u27 Z1385 27),Z2203,(R (R Z3101 u122 122) u123 123)⟩,⟨⟨Z682,Z4089,Z682,Z682⟩,(R u32 (R u27 Z1539 27) 32),Z2365,Z3376⟩,⟨Z898,Z1777,Z2482,Z3696⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3763,(R u65 Z32 65),(R u65 Z32 65)⟩,Z972,Z1836,(R (R Z2588 u116 116) u122 122)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3937,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R Z1186 u56 56),(R Z2034 u56 56),Z2824⟩,⟨⟨Z562,Z4020,Z562,Z562⟩,(R Z1449 u25 25),Z2263,(R (R Z3209 u122 122) u125 125)⟩,⟨⟨(R u32 Z749 32),Z4123,(R u32 Z749 32),(R u32 Z749 32)⟩,(R (R Z1661 u41 41) u49 49),Z2392,Z3437⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3864,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1035,Z1886,(R (R Z2645 u116 116) u123 123)⟩,⟨⟨(R u65 Z409 65),Z3962,(R u65 Z409 65),(R u65 Z409 65)⟩,(R Z1295 u58 58),(R u121 Z2109 121),Z2846⟩,⟨⟨Z609,Z4041,Z609,Z609⟩,(R u32 Z1483 32),Z2306,(R u120 Z3292 120)⟩,⟨⟨(R u65 Z830 65),Z4141,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1704,Z2422,Z3563⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3897,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u70 Z1086 70),(R u70 Z1940 70),Z2738⟩,⟨⟨Z453,Z3980,Z453,Z453⟩,(R (R u27 (R Z1344 u25 25) 27) u59 59),(R Z2166 u122 122),(R u120 Z2909 120)⟩,⟨⟨(R u6 Z651 6),Z4061,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1525,Z2342,Z3331⟩,⟨⟨Z876,(R Z4161 u53 53),Z876,Z876⟩,Z1745,(R (R Z2461 u44 44) u64 64),Z3618⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3919,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u7 Z1129 7),(R u7 Z1978 7),(R u120 Z2783 120)⟩,⟨⟨Z496,Z4000,Z496,Z496⟩,Z1389,(R Z2220 u123 123),(R u61 (R u57 Z3106 57) 61)⟩,⟨⟨(R u7 Z697 7),Z4105,(R u7 Z697 7),(R u7 Z697 7)⟩,(R u27 Z1547 27),Z2372,Z3384⟩,⟨(R u27 Z909 27),Z1786,Z2486,Z3713⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3820,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,Z982,(R Z1846 u116 116),(R (R Z2593 u116 116) u122 122)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3942,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R Z1210 u96 96),(R u120 Z2049 120),(R u120 Z2833 120)⟩,⟨⟨Z572,Z4024,Z572,Z572⟩,Z1462,Z2267,(R u61 Z3227 61)⟩,⟨⟨Z769,(R Z4127 u53 53),Z769,Z769⟩,(R u65 Z1676 65),Z2409,Z3446⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3871,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1043,Z1895,(R u52 Z2651 52)⟩,⟨⟨Z421,Z3966,Z421,Z421⟩,Z1300,(R (R (R Z2140 u41 41) u44 44) u58 58),Z2858⟩,⟨⟨Z616,Z4046,Z616,Z616⟩,(R u32 Z1492 32),(R Z2323 u125 125),(R u120 Z3298 120)⟩,⟨⟨Z840,Z4146,Z840,Z840⟩,Z1722,Z2429,Z3570⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3902,(R u70 Z272 70),(R u70 Z272 70)⟩,(R u70 Z1095 70),(R u70 Z1947 70),(R Z2747 u125 125)⟩,⟨⟨Z460,Z3984,Z460,Z460⟩,Z1375,Z2170,(R u121 Z2943 121)⟩,⟨⟨(R u70 Z667 70),Z4080,(R u70 Z667 70),(R u70 Z667 70)⟩,(R Z1530 u96 96),Z2356,Z3339⟩,⟨Z884,Z1754,Z2468,Z3623⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3923,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u71 Z1144 71),(R u71 Z1993 71),Z2787⟩,⟨⟨Z513,Z4004,Z513,Z513⟩,(R u32 Z1393 32),Z2251,(R u61 (R u57 Z3118 57) 61)⟩,⟨⟨(R u71 Z717 71),Z4110,(R u71 Z717 71),(R u71 Z717 71)⟩,(R (R Z1581 u91 91) u96 96),Z2378,Z3390⟩,⟨Z925,Z1797,(R u121 Z2522 121),Z3719⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3746,(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z948 u91 91),(R u52 Z1818 52),(R u121 Z2531 121)⟩,⟨⟨(R u71 Z311 71),Z3928,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u71 Z1153 71),(R u71 Z2002 71),(R u120 Z2793 120)⟩,⟨⟨Z527,Z4011,Z527,Z527⟩,Z1417,Z2256,Z3198⟩,⟨⟨(R u71 Z727 71),Z4115,(R u71 Z727 71),(R u71 Z727 71)⟩,(R u32 Z1601 32),Z2383,Z3417⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3854,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R Z999 u116 116),(R Z1851 u116 116),Z2632⟩,⟨⟨(R (R Z391 u25 25) u41 41),Z3952,(R (R Z391 u25 25) u41 41),(R (R Z391 u25 25) u41 41)⟩,(R u121 Z1261 121),(R u121 Z2096 121),(R u120 Z2838 120)⟩,⟨⟨Z578,Z4030,Z578,Z578⟩,(R Z1476 u125 125),Z2272,Z3257⟩,⟨⟨(R Z790 u96 96),Z4133,(R Z790 u96 96),(R Z790 u96 96)⟩,(R u65 Z1685 65),Z2414,Z3510⟩⟩,⟨⟨⟨Z187,Z3878,Z187,Z187⟩,(R Z1054 u69 69),(R u6 Z1918 6),(R u52 Z2662 52)⟩,⟨⟨Z437,Z3973,Z437,Z437⟩,Z1312,Z2150,(R u120 Z2894 120)⟩,⟨⟨(R Z627 u69 69),Z4053,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1499,Z2329,(R Z3313 u96 96)⟩,⟨⟨Z856,Z4152,Z856,Z856⟩,Z1731,Z2434,Z3579⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3907,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u70 Z1103 70),Z1958,Z2753⟩,⟨⟨Z472,Z3993,Z472,Z472⟩,(R u32 (R u27 Z1381 27) 32),(R (R Z2195 u44 44) u59 59),Z3097⟩,⟨⟨(R u70 Z676 70),(R Z4085 u53 53),(R u70 Z676 70),(R u70 Z676 70)⟩,(R u32 Z1536 32),Z2361,Z3372⟩,⟨Z895,Z1772,Z2475,Z3683⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3759,(R u65 Z26 65),(R u65 Z26 65)⟩,Z952,Z1829,Z2573⟩,⟨⟨Z315,Z3934,Z315,Z315⟩,Z1163,Z2011,Z2804⟩,⟨⟨(R Z552 u44 44),Z4015,(R Z552 u44 44),(R Z552 u44 44)⟩,(R (R Z1424 u91 91) u96 96),Z2260,(R (R Z3205 u122 122) u125 125)⟩,⟨⟨Z735,Z4120,Z735,Z735⟩,(R (R u32 Z1612 32) u64 64),Z2388,Z3432⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3861,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R Z1003 u116 116),Z1881,(R (R Z2642 u116 116) u123 123)⟩,⟨⟨(R u65 Z403 65),Z3959,(R u65 Z403 65),(R u65 Z403 65)⟩,(R (R Z1291 u25 25) u58 58),(R u121 Z2104 121),Z2843⟩,⟨⟨(R Z602 u5 5),Z4036,(R Z602 u5 5),(R Z602 u5 5)⟩,(R Z1480 u125 125),(R Z2298 u41 41),(R Z3261 u125 125)⟩,⟨⟨(R u65 Z821 65),Z4138,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1696,Z2419,Z3547⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3883,(R u6 Z255 6),(R u6 Z255 6)⟩,(R u6 Z1071 6),(R u6 Z1924 6),Z2730⟩,⟨⟨Z448,Z3977,Z448,Z448⟩,(R Z1320 u122 122),Z2161,(R u120 (R Z2906 u116 116) 120)⟩,⟨⟨(R u6 Z644 6),Z4057,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1514,Z2335,Z3320⟩,⟨⟨Z872,Z4157,Z872,Z872⟩,Z1742,(R Z2457 u44 44),Z3615⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3916,(R u7 Z285 7),(R u7 Z285 7)⟩,(R u7 Z1118 7),(R u7 Z1968 7),(R u120 Z2780 120)⟩,⟨⟨(R u27 Z484 27),Z3997,(R u27 Z484 27),(R u27 Z484 27)⟩,(R u32 Z1386 32),Z2214,(R (R (R Z3102 u116 116) u122 122) u123 123)⟩,⟨⟨Z686,Z4102,Z686,Z686⟩,(R u32 (R u27 Z1540 27) 32),Z2367,Z3378⟩,⟨(R u27 Z900 27),Z1778,Z2483,Z3707⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3789,(R u65 Z33 65),(R u65 Z33 65)⟩,Z978,Z1838,(R (R Z2589 u116 116) u122 122)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3938,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u120 Z1193 120),(R u120 Z2040 120),(R (R Z2828 u53 53) u56 56)⟩,⟨⟨Z563,Z4021,Z563,Z563⟩,Z1455,Z2264,(R Z3210 u122 122)⟩,⟨⟨(R u32 Z751 32),Z4124,(R u32 Z751 32),(R u32 Z751 32)⟩,(R u65 Z1670 65),Z2394,Z3439⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3865,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1037,Z1889,(R Z2646 u123 123)⟩,⟨⟨(R u65 Z411 65),Z3963,(R u65 Z411 65),(R u65 Z411 65)⟩,Z1296,Z2112,Z2847⟩,⟨⟨Z610,Z4042,Z610,Z610⟩,(R u32 Z1485 32),Z2307,Z3293⟩,⟨⟨(R u65 Z832 65),(R Z4142 u53 53),(R u65 Z832 65),(R u65 Z832 65)⟩,Z1707,Z2424,Z3564⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3898,(R u6 Z263 6),(R u6 Z263 6)⟩,(R u70 Z1089 70),(R u70 Z1941 70),Z2739⟩,⟨⟨Z454,Z3981,Z454,Z454⟩,(R (R u27 (R Z1345 u25 25) 27) u59 59),(R Z2167 u122 122),(R u120 (R Z2910 u116 116) 120)⟩,⟨⟨(R u6 Z653 6),Z4062,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1526,Z2343,Z3333⟩,⟨⟨Z878,Z4165,Z878,Z878⟩,Z1746,Z2462,Z3619⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3920,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u7 Z1130 7),Z1979,Z2784⟩,⟨⟨Z501,Z4001,Z501,Z501⟩,Z1390,(R Z2221 u123 123),(R u61 (R u57 Z3111 57) 61)⟩,⟨⟨(R u7 Z703 7),Z4106,(R u7 Z703 7),(R u7 Z703 7)⟩,(R u27 Z1552 27),Z2374,Z3385⟩,⟨(R u27 Z913 27),Z1789,Z2487,Z3715⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3823,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,Z983,Z1847,Z2594⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3944,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u121 Z1249 121),(R u120 Z2051 120),(R u120 Z2834 120)⟩,⟨⟨Z574,Z4025,Z574,Z574⟩,Z1465,Z2268,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z772,Z4129,Z772,Z772⟩,(R u65 Z1679 65),Z2410,Z3491⟩⟩,⟨⟨⟨Z141,Z3872,Z141,Z141⟩,Z1045,(R Z1900 u69 69),(R u52 Z2655 52)⟩,⟨⟨Z424,Z3967,Z424,Z424⟩,Z1301,(R (R (R Z2141 u41 41) u44 44) u58 58),(R u120 Z2887 120)⟩,⟨⟨Z618,Z4047,Z618,Z618⟩,(R u32 Z1493 32),(R Z2325 u125 125),(R u120 Z3301 120)⟩,⟨⟨Z845,Z4147,Z845,Z845⟩,Z1724,Z2430,Z3572⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3903,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u70 Z1097 70),(R u70 Z1949 70),(R Z2748 u125 125)⟩,⟨⟨Z463,Z3987,Z463,Z463⟩,(R u32 (R u27 Z1376 27) 32),Z2188,(R u121 Z2944 121)⟩,⟨⟨(R u70 Z668 70),Z4081,(R u70 Z668 70),(R u70 Z668 70)⟩,(R Z1531 u96 96),Z2357,Z3341⟩,⟨Z886,Z1757,Z2469,Z3645⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3924,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u71 Z1146 71),(R u71 Z1994 71),Z2788⟩,⟨⟨(R Z521 u91 91),(R Z4005 u53 53),(R Z521 u91 91),(R Z521 u91 91)⟩,(R u32 Z1394 32),Z2252,(R u61 (R u57 Z3124 57) 61)⟩,⟨⟨(R u71 Z720 71),Z4111,(R u71 Z720 71),(R u71 Z720 71)⟩,(R (R Z1582 u91 91) u96 96),Z2379,Z3410⟩,⟨Z928,Z1798,(R u121 Z2523 121),Z3722⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2176902 ok2176902)
