import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1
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
private def s2458782 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3350935) (lf 155653) (lf 155653)) (node (lf 125905692565667) (lf 139652204838996) (lf 125905692565667) (lf 125905692565667)) (lf 945866985711370435) (lf 9371950412022486253726)) (node (node (lf 9961593105864873607174) (lf 3539315) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 4094009381) (lf 120410282221763) (lf 1941613)) (node (node (lf 10256777027746147745798) (lf 10200743943) (lf 10256777027746147745798) (lf 10256777027746147745798)) (lf 103916265447603) (lf 14295916691) (lf 141303956054201)) (node (node (lf 10805813397) (lf 116558433779736) (lf 10805813397) (lf 10805813397)) (lf 4094124085) (lf 6107586587) (lf 3383707))) (node (node (node (lf 873787397950718084) (lf 3457353) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 127005338443943) (lf 125359358771296) (lf 127005338443943) (lf 127005338443943)) (lf 125907840344261) (lf 6778806339)) (node (node (lf 1187977) (lf 3539325) (lf 1187977) (lf 1187977)) (lf 4228259887) (lf 15906480331) (lf 16980484301)) (node (node (lf 10330428900450345598996) (lf 15033171975) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 12819259543) (lf 118761551708308) (lf 140754468831420)) (node (node (lf 10805829783) (lf 123156577386536) (lf 10805829783) (lf 10805829783)) (lf 103916399665309) (lf 8389353549) (lf 3178773))) (node (node (node (lf 1368199) (lf 3539287) (lf 1368199) (lf 1368199)) (node (lf 101716705222823) (lf 16913350780) (lf 101716705222823) (lf 101716705222823)) (lf 118210990497987) (lf 129757741613220)) (node (node (lf 10403111059) (lf 10201636888) (lf 10403111059) (lf 10403111059)) (lf 1450033) (lf 14966972619) (lf 17114718415)) (node (node (lf 7969822190145161576584) (lf 11274616849) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 8120639529) (lf 999917878962176198) (lf 140754603065566)) (node (node (lf 6509830169) (lf 136351522422836) (lf 6509830169) (lf 6509830169)) (lf 8523341855) (lf 53332690001951) (lf 3244315))) (node (node (node (lf 1417361) (lf 3457381) (lf 1417361) (lf 1417361)) (lf 129204227498147) (lf 114912455614661) (lf 6913040425)) (node (node (lf 117108257235091) (lf 15033475168) (lf 117108257235091) (lf 117108257235091)) (lf 12148170915) (lf 15101206733) (lf 140753462198448)) (node (node (lf 120409073901723) (lf 15301640209) (lf 120409073901723) (lf 120409073901723)) (lf 94905178124558541550665770) (lf 136904298930389) (lf 3162371)) (node (node (lf 11208532131) (lf 119860189937736) (lf 11208532131) (lf 11208532131)) (lf 1441185969645944864) (lf 140202833862871) (lf 3211569)))) (node (node (node (node (lf 286739) (lf 3473729) (lf 286739) (lf 286739)) (node (lf 125906229469349) (lf 126458199326806) (lf 125906229469349) (lf 125906229469349)) (lf 46734412161093) (lf 1585320401457250336)) (node (node (lf 1302663) (lf 3424633) (lf 1302663) (lf 1302663)) (lf 11611234469) (lf 129206509461699) (lf 15906726117)) (node (node (lf 10671562903) (lf 12080021511) (lf 10671562903) (lf 10671562903)) (lf 103915996881045) (lf 14698569923) (lf 16711876792)) (node (node (lf 1302559) (lf 125354526933016) (lf 1302559) (lf 1302559)) (lf 33539064504349) (lf 122060489244874) (lf 3178765))) (node (node (node (lf 303109) (lf 3211601) (lf 303109) (lf 303109)) (node (lf 15503515811) (lf 138553498501216) (lf 15503515811) (lf 15503515811)) (lf 8412634141899923931268) (lf 13060754226330580041762)) (node (node (lf 1204243) (lf 3441023) (lf 1204243) (lf 1204243)) (lf 7449600047) (lf 1062963875027697860) (lf 9298226494919463764140)) (node (node (lf 88520954929301) (lf 15435874311) (lf 88520954929301) (lf 88520954929301)) (lf 104465954128022) (lf 1761367) (lf 2089087)) (node (node (lf 12819095707) (lf 136350717116456) (lf 12819095707) (lf 12819095707)) (lf 139100905971885) (lf 6510256157) (lf 3293461))) (node (node (node (lf 110512261243017) (lf 3277149) (lf 110512261243017) (lf 110512261243017)) (node (lf 101716705222793) (lf 139654889193596) (lf 101716705222793) (lf 101716705222793)) (lf 127008023060679) (lf 7449927751)) (node (node (lf 7748434236364146507923) (lf 12080685108) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 11879702701) (lf 16040845519) (lf 131407411994799)) (node (node (lf 50031738740763) (lf 12482723857) (lf 50031738740763) (lf 50031738740763)) (lf 12416622761) (lf 999917328870719638) (lf 140203706269886)) (node (node (lf 123705863954585) (lf 116560715481146) (lf 123705863954585) (lf 123705863954585)) (lf 12819325087) (lf 52232909938719) (lf 3359011))) (node (node (node (lf 1679493) (lf 3195245) (lf 1679493) (lf 1679493)) (lf 129205167055019) (lf 114912455614601) (lf 8121000009)) (node (node (lf 99516339658901) (lf 15436128358) (lf 99516339658901) (lf 99516339658901)) (lf 1466515) (lf 5839167571) (lf 140753327751344)) (node (node (lf 981886983952629915) (lf 1916945) (lf 981886983952629915) (lf 981886983952629915)) (lf 94905178124557991190806554) (lf 136903762026649) (lf 3227907)) (node (node (lf 12013854883) (lf 15705112648) (lf 12013854883) (lf 12013854883)) (lf 4765294659) (lf 122610245099727) (lf 3375413)))) (node (node (node (node (lf 1335429) (lf 3391811) (lf 1335429) (lf 1335429)) (node (lf 8412526040113556504708) (lf 139652339056726) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 97926681079912863791333380) (lf 141302345490641)) (node (node (lf 1695903) (lf 3539321) (lf 1695903) (lf 1695903)) (lf 12685025453) (lf 1053955576194228418) (lf 139104127639781)) (node (node (lf 118208171532435) (lf 13422362631) (lf 118208171532435) (lf 118208171532435)) (lf 846776247694688404) (lf 5704933445) (lf 8389615675)) (node (node (lf 6375612447) (lf 138548666662936) (lf 6375612447) (lf 6375612447)) (lf 4094074909) (lf 999919527894007962) (lf 3293453))) (node (node (node (lf 1351813) (lf 3424597) (lf 1351813) (lf 1351813)) (node (lf 3288670247) (lf 136354743648356) (lf 3288670247) (lf 3288670247)) (lf 47833655337027) (lf 7315693605)) (node (node (lf 1812127763) (lf 1105925) (lf 1812127763) (lf 1812127763)) (lf 16040468655) (lf 7449747535) (lf 1648378493358686254)) (node (node (lf 119307817394327) (lf 16643981319) (lf 119307817394327) (lf 119307817394327)) (lf 1515577) (lf 1540278906820018198) (lf 1720444884832075870)) (node (node (lf 14966841503) (lf 109963242962996) (lf 14966841503) (lf 14966841503)) (lf 1135011022429913244) (lf 8389304349) (lf 3277079))) (node (node (node (lf 237585) (lf 3342687) (lf 237585) (lf 237585)) (lf 828755251310133384) (lf 127008023109831) (lf 15973802182)) (node (node (lf 29139004497941) (lf 13422862408) (lf 29139004497941) (lf 29139004497941)) (lf 1466419) (lf 12396576851988690042896) (lf 140203773452463)) (node (node (lf 87421711769747) (lf 14227767313) (lf 87421711769747) (lf 87421711769747)) (lf 16711622825) (lf 119311441764505) (lf 17249067257)) (node (node (lf 1008894837821472912) (lf 125356808634426) (lf 1008894837821472912) (lf 1008894837821472912)) (lf 17114325167) (lf 69825364418591) (lf 3375401))) (node (node (node (lf 918828892453732484) (lf 3309935) (lf 918828892453732484) (lf 918828892453732484)) (lf 1417261) (lf 972888033719779464) (lf 1621361843262521384)) (node (node (lf 6641530511650192507012) (lf 16644087928) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 31339638579237) (lf 6107619411) (lf 811091)) (node (node (lf 237595) (lf 16912449553) (lf 237595) (lf 237595)) (lf 105015911211163) (lf 136903761928345) (lf 3293443)) (node (node (lf 29139809902627) (lf 117661971955796) (lf 29139809902627) (lf 29139809902627)) (lf 6644359235) (lf 140202699612319) (lf 3506485)))) (node (node (node (node (lf 1597575) (lf 3342661) (lf 1597575) (lf 1597575)) (node (lf 10847144907794593103878) (lf 15705260122) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 117111747289283) (lf 1153045214564909216)) (node (node (lf 139273) (lf 3391869) (lf 139273) (lf 139273)) (lf 15906349229) (lf 630853) (lf 139104127639725)) (node (node (lf 1253401) (lf 14362001415) (lf 1253401) (lf 1253401)) (lf 12819308711) (lf 119311307530437) (lf 2072701)) (node (node (lf 4228112407) (lf 109962437656616) (lf 4228112407) (lf 4228112407)) (lf 68723570810925) (lf 6510305309) (lf 3244303))) (node (node (node (lf 188423) (lf 3359063) (lf 188423) (lf 188423)) (node (lf 89462576903014139050622984) (lf 136354877866086) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 56630687883331) (lf 15839568068)) (node (node (lf 10134659219) (lf 1187845) (lf 10134659219) (lf 10134659219)) (lf 12819226791) (lf 14027448519) (lf 16040943791)) (node (node (lf 6789122479188201341064) (lf 17046683655) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 31339638497305) (lf 122610110881943) (lf 14093884496544365527102)) (node (node (lf 53328528793625) (lf 123157382692916) (lf 53328528793625) (lf 53328528793625)) (lf 4228341807) (lf 53332690034775) (lf 3490073))) (node (node (node (lf 368669) (lf 3514795) (lf 368669) (lf 368669)) (lf 25841543503907) (lf 8486466157489772093574) (lf 130857387475110)) (node (node (lf 83418980732527781374738436) (lf 14362386518) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 3959840803) (lf 14027448521) (lf 16040730801)) (node (node (lf 120407060603027) (lf 14630469649) (lf 120407060603027) (lf 120407060603027)) (lf 136901614280857) (lf 136903762043081) (lf 141304224751841)) (node (node (lf 3422855203) (lf 138550948364346) (lf 3422855203) (lf 3422855203)) (lf 4228358177) (lf 123710025195727) (lf 3244331))) (node (node (node (lf 385031) (lf 3391859) (lf 385031) (lf 385031)) (lf 7315234859) (lf 1486230763086635074) (lf 130857723322538)) (node (node (lf 1237015) (lf 17046741118) (lf 1237015) (lf 1237015)) (lf 11363464596172608782356) (lf 6107586579) (lf 1728691)) (node (node (lf 499741) (lf 92369177608216) (lf 499741) (lf 499741)) (lf 855787295844155546) (lf 9150562459341049888920) (lf 3449251)) (node (node (lf 55528894341157) (lf 126458065109076) (lf 55528894341157) (lf 55528894341157)) (lf 14161584323) (lf 8265145767599913156766) (lf 3391803))))) (node (node (node (node (node (lf 286725) (lf 3375425) (lf 286725) (lf 286725)) (node (lf 125906229436579) (lf 119861129461846) (lf 125906229436579) (lf 125906229436579)) (lf 1613893) (lf 1843297)) (node (node (lf 1302673) (lf 3252619) (lf 1302673) (lf 1302673)) (lf 7315234853) (lf 129206375243971) (lf 68726792429645)) (node (node (lf 10256777031044682629126) (lf 10201653272) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 103916265447589) (lf 14698602707) (lf 17181909208)) (node (node (lf 12684894365) (lf 117657945423896) (lf 12684894365) (lf 12684894365)) (lf 4094124077) (lf 104576584825607806998102042) (lf 3178761))) (node (node (node (lf 1089541) (lf 3195211) (lf 1089541) (lf 1089541)) (node (lf 15503532199) (lf 126458870415456) (lf 15503532199) (lf 15503532199)) (lf 125908377215173) (lf 6778806307)) (node (node (lf 1319057) (lf 3359103) (lf 1319057) (lf 1319057)) (lf 7449485359) (lf 14027432133) (lf 16980484269)) (node (node (lf 10330428896601853558792) (lf 15033491552) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 12013854871) (lf 972894631594852500) (lf 17181941948)) (node (node (lf 12819112095) (lf 125355600674856) (lf 12819112095) (lf 12819112095)) (lf 139100906021045) (lf 8389353501) (lf 3195157))) (node (node (node (lf 1630343) (lf 3391835) (lf 1630343) (lf 1630343)) (node (lf 97318121824393) (lf 17047568510) (lf 97318121824393) (lf 97318121824393)) (lf 127007083520195) (lf 1892455)) (node (node (lf 14161207443) (lf 11274616837) (lf 14161207443) (lf 14161207443)) (lf 3288719401) (lf 16040714443) (lf 17114718383)) (node (node (lf 7969822190145161560200) (lf 11275477032) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 8120639513) (lf 999917878962176150) (lf 140754603065534)) (node (node (lf 87046200935750735069642768) (lf 138550545711156) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 69823216705583) (lf 69825498701903) (lf 3277083))) (node (node (node (lf 1679505) (lf 3424615) (lf 1679505) (lf 1679505)) (lf 129205167038635) (lf 119310502125765) (lf 8121016393)) (node (node (lf 99516339626131) (lf 15301640197) (lf 99516339626131) (lf 99516339626131)) (lf 12148170899) (lf 15101206729) (lf 130857723101360)) (node (node (lf 120409073868947) (lf 15302008932) (lf 120409073868947) (lf 120409073868947)) (lf 94905178124558541550665754) (lf 123709622493337) (lf 3187075)) (node (node (lf 11476967587) (lf 123158724870216) (lf 11476967587) (lf 11476967587)) (lf 1441185969377509408) (lf 123710025162911) (lf 3244337)))) (node (node (node (node (lf 548883) (lf 3506497) (lf 548883) (lf 548883)) (node (lf 125906229502117) (lf 15705227350) (lf 125906229502117) (lf 125906229502117)) (lf 55531042054213) (lf 123710025179345)) (node (node (lf 1433735) (lf 3449251) (lf 1433735) (lf 1433735)) (lf 12684992683) (lf 129207314800843) (lf 16980484331)) (node (node (lf 118208171548823) (lf 12080701492) (lf 118208171548823) (lf 118208171548823)) (lf 846777897163571364) (lf 14698569875) (lf 140754200232120)) (node (node (lf 2214846491) (lf 126454038577176) (lf 2214846491) (lf 2214846491)) (lf 68723570860085) (lf 122060489244826) (lf 3195149))) (node (node (node (lf 565253) (lf 3342673) (lf 565253) (lf 565253)) (node (lf 15503581351) (lf 139653010145376) (lf 15503581351) (lf 15503581351)) (lf 8412670172895966150788) (lf 1876069)) (node (node (lf 1543675923) (lf 3506559) (lf 1543675923) (lf 1543675923)) (lf 11879702699) (lf 1695823) (lf 1957999)) (node (node (lf 101715094462613) (lf 15436144742) (lf 101715094462613) (lf 101715094462613)) (lf 101167016493206) (lf 1540282755446358086) (lf 69827243663455)) (node (node (lf 14966579355) (lf 138549740404776) (lf 14966579355) (lf 14966579355)) (lf 139100905971869) (lf 8389402701) (lf 3162391))) (node (node (node (lf 6198790635083801870468) (lf 3211615) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 6789194545579406164104) (lf 118211393151171) (lf 61029808365639)) (node (node (lf 1220629) (lf 12482723845) (lf 1220629) (lf 1220629)) (lf 11879702697) (lf 8781650092566125297862) (lf 140203773485263)) (node (node (lf 50031738707987) (lf 12483436602) (lf 50031738707987) (lf 50031738707987)) (lf 12416622745) (lf 123709622509781) (lf 141304359002361)) (node (node (lf 123705863938201) (lf 117660227125306) (lf 123705863938201) (lf 123705863938201)) (lf 17114325179) (lf 69825364451407) (lf 3178789))) (node (node (node (lf 1417373) (lf 3309933) (lf 1417373) (lf 1417373)) (lf 129205167022243) (lf 119311039013061) (lf 8120999977)) (node (node (lf 117108525703317) (lf 1916933) (lf 117108525703317) (lf 117108525703317)) (lf 12550824099) (lf 6107603027) (lf 1007715)) (node (node (lf 1286173) (lf 1917073) (lf 1286173) (lf 1286173)) (lf 105016045559979) (lf 136904298930377) (lf 3252619)) (node (node (lf 12013887651) (lf 136352864600136) (lf 12013887651) (lf 12013887651)) (lf 5570601027) (lf 140202699612375) (lf 3391797)))) (node (node (node (node (lf 1597573) (lf 3178821) (lf 1597573) (lf 1597573)) (node (lf 8412526040113757855876) (lf 123159932829786) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 97926681115943859833552900) (lf 123710025113761)) (node (node (lf 1695919) (lf 3187075) (lf 1695919) (lf 1695919)) (lf 15906250925) (lf 1053962173398221003) (lf 130307900350669)) (node (node (lf 14429642899) (lf 13422878792) (lf 14429642899) (lf 14429642899)) (lf 846777897163456660) (lf 5704933397) (lf 8523833435)) (node (node (lf 2080595991) (lf 139648178307096) (lf 2080595991) (lf 2080595991)) (lf 8389107765) (lf 6510305365) (lf 3326221))) (node (node (node (lf 1613957) (lf 3473749) (lf 1613957) (lf 1613957)) (node (lf 3288670245) (lf 138553766936676) (lf 3288670245) (lf 3288670245)) (lf 47834058006599) (lf 6778560549)) (node (node (lf 3422740499) (lf 1089543) (lf 3422740499) (lf 3422740499)) (lf 11745452199) (lf 7449731143) (lf 16040943847)) (node (node (lf 101715094446217) (lf 16644104312) (lf 101715094446217) (lf 101715094446217)) (lf 3825639465) (lf 1540282755446259734) (lf 1720444884832075838)) (node (node (lf 8191210140627843104918) (lf 116560312827956) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 1135011022429847708) (lf 12839366270349736509468) (lf 3375385))) (node (node (node (lf 368657) (lf 3375457) (lf 368657) (lf 368657)) (lf 828759099802173576) (lf 7896134315035445444742) (lf 15973802150)) (node (node (lf 46731190542357) (lf 14227767301) (lf 46731190542357) (lf 46731190542357)) (lf 3959857203) (lf 12396644407632502292496) (lf 17248936173)) (node (node (lf 102815008792731) (lf 14228267092) (lf 102815008792731) (lf 102815008792731)) (lf 16711622809) (lf 123709622509769) (lf 141304358969569)) (node (node (lf 1008894837687255184) (lf 126456320278586) (lf 1008894837687255184) (lf 1008894837687255184)) (lf 17114325151) (lf 105784551419033653416149022) (lf 3457321))) (node (node (node (lf 253969) (lf 3342703) (lf 253969) (lf 253969)) (lf 3288703019) (lf 972891882211819656) (lf 131407546245323)) (node (node (lf 7822122132367603810436) (lf 16912449541) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 31339638579221) (lf 5839151171) (lf 811059)) (node (node (lf 2214830101) (lf 16912621692) (lf 2214830101) (lf 2214830101)) (lf 102816351084699) (lf 9150593986187843240136) (lf 3326211)) (node (node (lf 55528894275619) (lf 119860995244116) (lf 55528894275619) (lf 55528894275619)) (lf 97322144410151951708749891) (lf 140202699579599) (lf 3522869)))) (node (node (node (node (lf 1335443) (lf 3227975) (lf 1335443) (lf 1335443)) (node (lf 11342766243) (lf 136354072559706) (lf 11342766243) (lf 11342766243)) (lf 125907840311491) (lf 1153045214564843680)) (node (node (lf 270353) (lf 3416479) (lf 270353) (lf 270353)) (lf 8707709976289488486564) (lf 893005) (lf 16980484325)) (node (node (lf 18143619768341) (lf 14362402902) (lf 18143619768341) (lf 18143619768341)) (lf 12819308695) (lf 119311307530389) (lf 8389500989)) (node (node (lf 6375596055) (lf 116559507521576) (lf 6375596055) (lf 6375596055)) (lf 68723570810909) (lf 6107603021) (lf 3260687))) (node (node (node (lf 581639) (lf 3408215) (lf 581639) (lf 581639)) (node (lf 97318121824421) (lf 138553901154406) (lf 97318121824421) (lf 97318121824421)) (lf 56630687948871) (lf 15839568036)) (node (node (lf 10403094675) (lf 1089553) (lf 10403094675) (lf 10403094675)) (lf 16040452263) (lf 14966989007) (lf 17114718439)) (node (node (lf 7969714099905612644488) (lf 17046757502) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 66524279119913) (lf 122609976631447) (lf 141304358887647)) (node (node (lf 6509830175) (lf 125356405981236) (lf 6509830175) (lf 6509830175)) (lf 4228341791) (lf 69825498701915) (lf 3522841))) (node (node (node (lf 630829) (lf 3309923) (lf 630829) (lf 630829)) (lf 32438747504683) (lf 8486466157489704943750) (lf 130857387475110)) (node (node (lf 83418980840616371454885892) (lf 14630469637) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 3959840787) (lf 15101206735) (lf 17248919761)) (node (node (lf 120409073885339) (lf 14630920282) (lf 120409073885339) (lf 120409073885339)) (lf 136901614182553) (lf 119311441666201) (lf 17249050849)) (node (node (lf 6644080675) (lf 139650460008506) (lf 6644080675) (lf 6644080675)) (lf 4094042145) (lf 140202833862875) (lf 3260715))) (node (node (node (lf 647175) (lf 3424627) (lf 647175) (lf 647175)) (lf 3288703013) (lf 1486237360290627659) (lf 1071986469458493610)) (node (node (lf 47830433718291) (lf 1187847) (lf 47830433718291) (lf 47830433718291)) (lf 11363446580124630417428) (lf 14430150867) (lf 1720498)) (node (node (lf 10805813403) (lf 98966247473176) (lf 10805813403) (lf 10805813403)) (lf 846779546229620890) (lf 9150593986187843141784) (lf 3482023)) (node (node (lf 88255274378863047984037892) (lf 15705210964) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 13624729795) (lf 9371954918371161194654) (lf 3440955))))) (node (node (node (node (node (lf 155655) (lf 3408193) (lf 155655) (lf 155655)) (node (lf 99517413531813) (lf 123159664394326) (lf 99517413531813) (lf 99517413531813)) (lf 46734143692867) (lf 6510338129)) (node (node (lf 1433745) (lf 3375481) (lf 1433745) (lf 1433745)) (lf 7315365933) (lf 129207314784459) (lf 68726792429613)) (node (node (lf 10268893331) (lf 11274616839) (lf 10268893331) (lf 10268893331)) (lf 103916265447573) (lf 14430134467) (lf 17181909176)) (node (node (lf 12684861589) (lf 119856968712216) (lf 12684861589) (lf 12684861589)) (lf 8389107771) (lf 122610245066907) (lf 3211529))) (node (node (node (lf 73733) (lf 3342667) (lf 73733) (lf 73733)) (node (lf 11745419427) (lf 15705309280) (lf 11745419427) (lf 11745419427)) (lf 125908377247941) (lf 6913024067)) (node (node (lf 1450129) (lf 3383707) (lf 1450129) (lf 1450129)) (lf 4228243499) (lf 15906513101) (lf 139104127590605)) (node (node (lf 10330428900450345598984) (lf 15301640199) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 12819161239) (lf 117112082825364) (lf 16980476092)) (node (node (lf 14966595743) (lf 126455112319016) (lf 14966595743) (lf 14966595743)) (lf 139100906021037) (lf 6510256205) (lf 3227925))) (node (node (node (lf 40134926082057) (lf 3178845) (lf 40134926082057) (lf 40134926082057)) (node (lf 101716705222821) (lf 138555109113976) (lf 101716705222821) (lf 101716705222821)) (lf 118211393167559) (lf 7449927779)) (node (node (lf 12013756563) (lf 11275378728) (lf 12013756563) (lf 12013756563)) (lf 3288703017) (lf 14966972615) (lf 140203773485287)) (node (node (lf 1269787) (lf 12080021521) (lf 1269787) (lf 1269787)) (lf 66524279021593) (lf 972895731106496662) (lf 140754602934462)) (node (node (lf 88521357631641) (lf 139650057355316) (lf 88521357631641) (lf 88521357631641)) (lf 69823216705567) (lf 69825498701855) (lf 3178785))) (node (node (node (lf 1286277) (lf 3457383) (lf 1286277) (lf 1286277)) (lf 102816082649251) (lf 110514274869385) (lf 8121016361)) (node (node (lf 117108525670547) (lf 15301910628) (lf 117108525670547) (lf 117108525670547)) (lf 1532083) (lf 8265082710607389065360) (lf 1153052362329948336)) (node (node (lf 837756402579759250) (lf 15435874321) (lf 837756402579759250) (lf 837756402579759250)) (lf 94905178124558541550600218) (lf 136903762026697) (lf 3195139)) (node (node (lf 12013838499) (lf 125357748158536) (lf 12013838499) (lf 12013838499)) (lf 1441184869865881632) (lf 140202833862863) (lf 3260721)))) (node (node (node (node (lf 9518817198302440767492) (lf 3522881) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 6641602578041397330052) (lf 136353804124246) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 55531042086981) (lf 141302345490649)) (node (node (lf 1695879) (lf 3473785) (lf 1695879) (lf 1695879)) (lf 15906218155) (lf 129207314768067) (lf 15906726093)) (node (node (lf 14429659287) (lf 12482723847) (lf 14429659287) (lf 14429659287)) (lf 846777897163571348) (lf 8043744303020015894674) (lf 8523849851)) (node (node (lf 2214846487) (lf 15704719384) (lf 2214846487) (lf 2214846487)) (lf 68723570860077) (lf 122060489179290) (lf 3244301))) (node (node (node (lf 1122437) (lf 3375445) (lf 1122437) (lf 1122437)) (node (lf 8486285992611741450374) (lf 126459138850916) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 8412670172896167501956) (lf 59930162520101)) (node (node (lf 1812111379) (lf 3539327) (lf 1812111379) (lf 1812111379)) (lf 11879702695) (lf 5436465223) (lf 69826438291535)) (node (node (lf 119307280507029) (lf 1916935) (lf 119307280507029) (lf 119307280507029)) (lf 104465954029718) (lf 12617996332616565440534) (lf 69827243663423)) (node (node (lf 12819095703) (lf 139649252048936) (lf 12819095703) (lf 12819095703)) (lf 851282596235411612) (lf 8389402653) (lf 3211543))) (node (node (node (lf 7379382255801213173892) (lf 3277151) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 828759099802173604) (lf 127007486173379) (lf 13208364209366475784230)) (node (node (lf 29138736029715) (lf 12483338298) (lf 29138736029715) (lf 29138736029715)) (lf 11879686313) (lf 1712209) (lf 140203773485231)) (node (node (lf 10404224882845128286226) (lf 13422362641) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 16711622837) (lf 119311441764553) (lf 17249067261)) (node (node (lf 725166411895472272) (lf 119859250413626) (lf 725166411895472272) (lf 725166411895472272)) (lf 140200551866543) (lf 69825364451359) (lf 3227941))) (node (node (node (lf 1679517) (lf 3162479) (lf 1679517) (lf 1679517)) (lf 837765199746654370) (lf 972891882211819716) (lf 6778593321)) (node (node (lf 117110136316053) (lf 1917061) (lf 117110136316053) (lf 117110136316053)) (lf 12550824083) (lf 5704933443) (lf 1007699)) (node (node (lf 2214830107) (lf 16643981329) (lf 2214830107) (lf 2214830107)) (lf 103916399648923) (lf 123709622395033) (lf 3260675)) (node (node (lf 801734203301724323) (lf 138551887888456) (lf 801734203301724323) (lf 801734203301724323)) (lf 6644342851) (lf 122610245099679) (lf 3424565)))) (node (node (node (node (lf 1204359) (lf 3227973) (lf 1204359) (lf 1204359)) (node (lf 1368103) (lf 125358956118106) (lf 1368103) (lf 1368103)) (lf 117111478853827) (lf 1153045214564909264)) (node (node (lf 927837191354318982) (lf 3219847) (lf 927837191354318982) (lf 927837191354318982)) (lf 12684992677) (lf 1679437) (lf 130307900350637)) (node (node (lf 14429708439) (lf 14227767303) (lf 14429708439) (lf 14429708439)) (lf 12416606375) (lf 5704818709) (lf 8523833403)) (node (node (lf 4228112411) (lf 98967321215016) (lf 4228112411) (lf 4228112411)) (lf 8389107757) (lf 6510305357) (lf 3162383))) (node (node (node (lf 1105927) (lf 3490133) (lf 1105927) (lf 1105927)) (node (lf 2751766537) (lf 139653278580836) (lf 2751766537) (lf 2751766537)) (lf 56630687899719) (lf 13134568224772871192612)) (node (node (lf 5570224147) (lf 1106053) (lf 5570224147) (lf 5570224147)) (lf 12819226795) (lf 7449862223) (lf 17114718443)) (node (node (lf 119307280490633) (lf 16912449543) (lf 119307280490633) (lf 119307280490633)) (lf 3825639449) (lf 12617996332616565440534) (lf 1720444884831944766)) (node (node (lf 1318945) (lf 117659824472116) (lf 1318945) (lf 1318945)) (lf 1135011022027194524) (lf 12839492371139302883356) (lf 3408153))) (node (node (node (lf 630801) (lf 3408225) (lf 630801) (lf 630801)) (lf 828759099802157192) (lf 8486430125394151096454) (lf 130857387475110)) (node (node (lf 46732801155093) (lf 14228168788) (lf 46732801155093) (lf 46732801155093)) (lf 3557187619) (lf 114912858317001) (lf 16040960209)) (node (node (lf 120407194837147) (lf 14362001425) (lf 120407194837147) (lf 120407194837147)) (lf 101716973658265) (lf 136904298930391) (lf 17249067233)) (node (node (lf 1335331) (lf 15704997946) (lf 1335331) (lf 1335331)) (lf 1144019321196232862) (lf 105785658228184424664121374) (lf 3162411))) (node (node (node (lf 385041) (lf 3482023) (lf 385041) (lf 385041)) (lf 3020251173) (lf 972891882211803272) (lf 131407411765419)) (node (node (lf 7822230220957683957892) (lf 16912523388) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 33538661720085) (lf 5839151123) (lf 679987)) (node (node (lf 270365) (lf 17046683665) (lf 270365) (lf 270365)) (lf 855787295844221098) (lf 8265118743802991411352) (lf 3350935)) (node (node (lf 29140078370853) (lf 123159530176596) (lf 29140078370853) (lf 29140078370853)) (lf 13356277955) (lf 140202699579551) (lf 3178809)))) (node (node (node (node (lf 1597587) (lf 3342663) (lf 1597587) (lf 1597587)) (node (lf 127004935774371) (lf 138553095848026) (lf 127004935774371) (lf 127004935774371)) (lf 125908377182403) (lf 1153045214162190496)) (node (node (lf 401425) (lf 3441021) (lf 401425) (lf 401425)) (lf 1433647) (lf 14027432139) (lf 15906676941)) (node (node (lf 31337759301653) (lf 14630469639) (lf 31337759301653) (lf 31337759301653)) (lf 12416508055) (lf 119311307415701) (lf 1711436586065690684)) (node (node (lf 6375858207) (lf 117659019165736) (lf 6375858207) (lf 6375858207)) (lf 95509714816837451367415836) (lf 8389353557) (lf 3293455))) (node (node (node (lf 1122439) (lf 3424599) (lf 1122439) (lf 1122439)) (node (lf 101716168335525) (lf 139653412798566) (lf 101716168335525) (lf 101716168335525)) (lf 98531217785703672605851654) (lf 15369535652)) (node (node (lf 12013707411) (lf 1187973) (lf 12013707411) (lf 12013707411)) (lf 16040583343) (lf 16040730831) (lf 16040911055)) (node (node (lf 7969822190145161576596) (lf 10200743953) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 66524279119897) (lf 118211661586583) (lf 141304358887615)) (node (node (lf 2214830105) (lf 126455917625396) (lf 2214830105) (lf 2214830105)) (lf 8523341883) (lf 53332690001999) (lf 3162395))) (node (node (node (lf 9887797121271134814212) (lf 3391845) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 1342097980676988962) (lf 1646665) (lf 8121016421)) (node (node (lf 86321931657363) (lf 14630821978) (lf 86321931657363) (lf 86321931657363)) (lf 1482931) (lf 123709085556937) (lf 17248919729)) (node (node (lf 102815008776339) (lf 15033171985) (lf 102815008776339) (lf 102815008776339)) (lf 1116994424494424216) (lf 136903762043033) (lf 17249018081)) (node (node (lf 6644129827) (lf 116561655005256) (lf 6644129827) (lf 6644129827)) (lf 1441185969646010416) (lf 123710025195679) (lf 3309867))) (node (node (node (lf 385055) (lf 3473779) (lf 385055) (lf 385055)) (lf 4094042157) (lf 120410416455883) (lf 129758144315562)) (node (node (lf 47830836387863) (lf 1105937) (lf 47830836387863) (lf 47830836387863)) (lf 11363464594523139899412) (lf 14698586323) (lf 2039929)) (node (node (lf 10537361557) (lf 102264782405656) (lf 10537361557) (lf 10537361557)) (lf 855786745484361882) (lf 1794139) (lf 3514795)) (node (node (lf 99517145063587) (lf 136353669906516) (lf 99517145063587) (lf 99517145063587)) (lf 14161600707) (lf 9371954918371161129118) (lf 3522875))))) (node (node (node (node (node (lf 286727) (lf 3440961) (lf 286727) (lf 286727)) (node (lf 125905692598437) (lf 125358687682646) (lf 125905692598437) (lf 125905692598437)) (lf 55531042021443) (lf 6510338081)) (node (node (lf 1695889) (lf 3408249) (lf 1695889) (lf 1695889)) (lf 11879686315) (lf 120410416439491) (lf 1639370194458083372)) (node (node (lf 118207768879251) (lf 11275395112) (lf 118207768879251) (lf 118207768879251)) (lf 101716973625493) (lf 14430134419) (lf 140754200232120)) (node (node (lf 846764701413228692) (lf 123155503644696) (lf 846764701413228692) (lf 846764701413228692)) (lf 33539064504365) (lf 120410684874907) (lf 3326217))) (node (node (node (lf 172037) (lf 3178833) (lf 172037) (lf 172037)) (node (lf 127005338427555) (lf 136354475212896) (lf 127005338427555) (lf 127005338427555)) (lf 7822338331541218279556) (lf 6913024035)) (node (node (lf 1712273) (lf 3408255) (lf 1712273) (lf 1712273)) (lf 7449468971) (lf 15906480325) (lf 139104127590573)) (node (node (lf 10330428900450345582600) (lf 15301927012) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 104465954128038) (lf 118761551593620) (lf 140754468831420)) (node (node (lf 10671579287) (lf 15704850472) (lf 10671579287) (lf 10671579287)) (lf 139100906021021) (lf 8389402709) (lf 3277077))) (node (node (node (lf 79791760605864921497911300) (lf 3195229) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 97318121808009) (lf 139654620758136) (lf 97318121808009) (lf 97318121808009)) (lf 127007486189767) (lf 6913024071)) (node (node (lf 14161240211) (lf 12080021509) (lf 14161240211) (lf 14161240211)) (lf 11215841098488869093392) (lf 16040714439) (lf 131407411994831)) (node (node (lf 50031738724379) (lf 12080783412) (lf 50031738724379) (lf 50031738724379)) (lf 11511308765289616048152) (lf 999917878962077846) (lf 1153061708313116862)) (node (node (lf 123705863954589) (lf 109963645616186) (lf 123705863954589) (lf 123705863954589)) (lf 12819325103) (lf 69825364451415) (lf 3277089))) (node (node (node (lf 1417349) (lf 3309929) (lf 1417349) (lf 1417349)) (lf 129204361715875) (lf 119311039013063) (lf 6912811049)) (node (node (lf 117110136283283) (lf 15435874309) (lf 117110136283283) (lf 117110136283283)) (lf 1466531) (lf 1728595) (lf 140753461969072)) (node (node (lf 981871590655615122) (lf 15436226662) (lf 981871590655615122) (lf 981871590655615122)) (lf 94905178115550791936065562) (lf 119311307448473) (lf 3219847)) (node (node (lf 11476983971) (lf 126457259802696) (lf 11476983971) (lf 11476983971)) (lf 1597507) (lf 140202833862815) (lf 3309873)))) (node (node (node (node (lf 1204357) (lf 3547567) (lf 1204357) (lf 1204357)) (node (lf 8412490009117514285188) (lf 138552827412566) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 97926090784102505085681668) (lf 123710025179297)) (node (node (lf 1433759) (lf 3506553) (lf 1433759) (lf 1433759)) (lf 11879686309) (lf 981897982156300482) (lf 15906726061)) (node (node (lf 10671546515) (lf 12483354682) (lf 10671546515) (lf 10671546515)) (lf 828761849185206420) (lf 1744981) (lf 8389615707)) (node (node (lf 4228128799) (lf 136349643374616) (lf 4228128799) (lf 4228128799)) (lf 4094074925) (lf 120410617757850) (lf 3260685))) (node (node (node (lf 1220741) (lf 3391829) (lf 1220741) (lf 1220741)) (node (lf 1384489) (lf 15705342052) (lf 1384489) (lf 1384489)) (lf 1630279) (lf 7315693637)) (node (node (lf 5570207763) (lf 57349) (lf 5570207763) (lf 5570207763)) (lf 12819243183) (lf 6376005711) (lf 69826438291503)) (node (node (lf 88520954929289) (lf 1917063) (lf 88520954929289) (lf 88520954929289)) (lf 104465551376534) (lf 1540282755446358038) (lf 69826438225983)) (node (node (lf 14966579351) (lf 102266661453876) (lf 14966579351) (lf 14966579351)) (lf 1135011022429913260) (lf 8389304397) (lf 3227927))) (node (node (node (lf 7379454313395251101828) (lf 3318163) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 792726454291169416) (lf 127008023044291) (lf 131407143297191)) (node (node (lf 46732801122323) (lf 13422362629) (lf 46732801122323) (lf 46732801122323)) (lf 797232803100295312) (lf 53331750412361) (lf 140203773452495)) (node (node (lf 10404368998033204142098) (lf 13422960712) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 12416524441) (lf 136903762043093) (lf 141304359002337)) (node (node (lf 1008894837821505680) (lf 123157785346106) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 140200551866527) (lf 69825364418639) (lf 3227943))) (node (node (node (lf 1679533) (lf 3285391) (lf 1679533) (lf 1679533)) (lf 1053937981860438178) (lf 936859236700815496) (lf 8120770601)) (node (node (lf 117110136348821) (lf 16643981317) (lf 117110136348821) (lf 117110136348821)) (lf 1482805) (lf 5704933395) (lf 1007667)) (node (node (lf 1946378261) (lf 16644186232) (lf 1946378261) (lf 1946378261)) (lf 103916399583387) (lf 136904298930329) (lf 3285391)) (node (node (lf 1351717) (lf 139651399532616) (lf 1351717) (lf 1351717)) (lf 5033746499) (lf 140202699612367) (lf 3473717)))) (node (node (node (node (lf 1335431) (lf 3293509) (lf 1335431) (lf 1335431)) (node (lf 56628003266595) (lf 126458467762266) (lf 56628003266595) (lf 56628003266595)) (lf 125907571876035) (lf 1013431976446263456)) (node (node (lf 1187857) (lf 3375485) (lf 1187857) (lf 1187857)) (lf 15906218149) (lf 663629) (lf 139104127639757)) (node (node (lf 7895918115861830975622) (lf 14228185172) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 12416606359) (lf 1531270608053633044) (lf 8255135803)) (node (node (lf 6375596059) (lf 102265856147496) (lf 6375596059) (lf 6375596059)) (lf 8389107741) (lf 8389402715) (lf 3211535))) (node (node (node (lf 73735) (lf 3539285) (lf 73735) (lf 73735)) (node (lf 3288670217) (lf 15705358438) (lf 3288670217) (lf 3288670217)) (lf 47834057990211) (lf 130307497435301)) (node (node (lf 5570256915) (lf 139269) (lf 5570256915) (lf 5570256915)) (lf 16040452267) (lf 14027448523) (lf 16040943823)) (node (node (lf 119309428007061) (lf 16912539772) (lf 119309428007061) (lf 119309428007061)) (lf 8120639541) (lf 122610110881991) (lf 1720444884026638398)) (node (node (lf 2214846489) (lf 119858847760436) (lf 2214846489) (lf 2214846489)) (lf 1564735) (lf 1826911) (lf 3424537))) (node (node (node (lf 630789) (lf 3490145) (lf 630789) (lf 630789)) (lf 1400875) (lf 8486466154191170060422) (lf 15503769766)) (node (node (lf 46732801187861) (lf 14362001413) (lf 46732801187861) (lf 46732801187861)) (lf 3557187603) (lf 123709085573321) (lf 17248936145)) (node (node (lf 102814874558611) (lf 14362484822) (lf 102814874558611) (lf 102814874558611)) (lf 136901614280873) (lf 123709622509721) (lf 17249050873)) (node (node (lf 2885984291) (lf 136351925076026) (lf 2885984291) (lf 2885984291)) (lf 4228358193) (lf 123710025195735) (lf 3195179))) (node (node (node (lf 647185) (lf 3359091) (lf 647185) (lf 647185)) (lf 4094009387) (lf 1663051) (lf 130857723322570)) (node (node (lf 7822230220957885309060) (lf 17046683653) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 11363464596172608782372) (lf 6107586627) (lf 1666398938913718322)) (node (node (lf 237589) (lf 17046839422) (lf 237589) (lf 237589)) (lf 855787295844221082) (lf 9150593986187843240088) (lf 3416479)) (node (node (lf 55528894308389) (lf 125358553464916) (lf 55528894308389) (lf 55528894308389)) (lf 13624713411) (lf 9371954918371161194702) (lf 3359035)))) (node (node (node (node (lf 1597603) (lf 3424585) (lf 1597603) (lf 1597603)) (node (lf 11745435815) (lf 139652607492186) (lf 11745435815) (lf 11745435815)) (lf 117111747322053) (lf 6913040483)) (node (node (lf 663569) (lf 3506557) (lf 663569) (lf 663569)) (lf 3288719403) (lf 13758980293) (lf 15906676909)) (node (node (lf 31338296188951) (lf 14630838362) (lf 31338296188951) (lf 31338296188951)) (lf 12819259559) (lf 118761551708356) (lf 17181941996)) (node (node (lf 10805829787) (lf 119858042454056) (lf 10805829787) (lf 10805829787)) (lf 103916399665325) (lf 6107602973) (lf 3326223))) (node (node (node (lf 1237127) (lf 3490135) (lf 1237127) (lf 1237127)) (node (lf 92919941079177) (lf 16644915320) (lf 92919941079177) (lf 92919941079177)) (lf 113812943986883) (lf 129757741613220)) (node (node (lf 14161191059) (lf 10200743941) (lf 14161191059) (lf 14161191059)) (lf 8781505959783715651750) (lf 13893198023) (lf 16040911023)) (node (node (lf 7969822186296669536392) (lf 10201735192) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 3825541145) (lf 122609976533143) (lf 141304358756543)) (node (node (lf 6509830173) (lf 15704948788) (lf 6509830173) (lf 6509830173)) (lf 8523341871) (lf 69825498701911) (lf 3195163))) (node (node (node (lf 1286289) (lf 3424613) (lf 1286289) (lf 1286289)) (lf 129204361732267) (lf 12101424440460528091144) (lf 6913040457)) (node (node (lf 99516071190675) (lf 15033171973) (lf 99516071190675) (lf 99516071190675)) (lf 12550840499) (lf 14027432137) (lf 140753462198480)) (node (node (lf 120407194820755) (lf 15033573472) (lf 120407194820755) (lf 120407194820755)) (lf 1531963) (lf 123709622493385) (lf 1157564759124410592)) (node (node (lf 87650737709102135901454371) (lf 117661166649416) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 1441185969646010400) (lf 123710025162959) (lf 3178801))) (node (node (node (lf 647215) (lf 3506547) (lf 647215) (lf 647215)) (lf 7315267629) (lf 129206509478091) (lf 130857655943338)) (node (node (lf 10256524826167014998022) (lf 1187975) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 11363464596172608667668) (lf 14295916739) (lf 25233924152)) (node (node (lf 12684861595) (lf 109961363914776) (lf 12684861595) (lf 12684861595)) (lf 1548349) (lf 6376087579) (lf 3547567)) (node (node (lf 125905424130211) (lf 138552693194836) (lf 125905424130211) (lf 125905424130211)) (lf 14161633475) (lf 9371954918370892693662) (lf 3178813))))))
set_option maxRecDepth 524288 in
private def p2458782 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x226c3f54b5d8a2e2abc27388db16b7175c2a14b59913621725abc6a300e12d5637f8127111e2d4e42c87b896a3108c31e4b4f8892151a5a6c41f0a3d2d2e3bc88888f7b224c3de4b499112222c4034b478e6a12d43994b4585be0dda3cbc081029e1e5c3dfc8950f7d2d0e2b2870896832ce43f44b3f8dfe2cf65668734967714ac259873096731e044518734966f1c4438688cb079623da590cb2101292cd61d1837696670b941944b31861218fa597c5610e052cb63ae88de965715843844b298056009c58f4b2786fe1c8a592c34d0e092c8e104863a964317943a787410d9623aa58fc4e90a2d2c7616e834d06512c6e3bd87d296331bdc3f488a510ed2c5e20c851e8d4f1a9c0384b158d761d0a589c44f0a912c4644d8898961f153c3844b0d8a9e1c1a585c34d0e112abe0158027155d2c262aa875d0e0d2c1e52b85e30a852c160e088de960713ec2a24b018ab21c0a57fc7530e052bf62dd873495f713ec0e088df0e6a152c2db854295f313ec2a585e10a852bde33288c295df22dc45786ff110a1e0445187350e6612d45774adb8056009c44288870f021ddc451882f0a2e234c27d854b0a8616dc2f08ada95eb2b9417b4af3910a1bfa578c48d0b212bbe35780808fe71dfc3f94aed8a2e2bae571882e95d3231c573c2fb15cb1fac571c77715c3221c37f4adf8e662b7656686fe95b71cd447b4ad985ba0d241954ad78efa20d2430c51710c221d44194ad590b21fc2569c89b105d2b461ab8708959f13ec2a585430bc2175c47b871311b52b364428acb914a228a564c5eb0a911dbe3b7814e958f1d8c3ea825c958b1d4c3ac88f70e1a23ca3e7c8cb0e2223ca10cc2e905ce0082001c8b7000622bc04082190f32220c3e74ac386c21fde3c087f6958322e445883c9078e025255fc2d3157b00a401382fa9577233c556c44915592ae62118474956f15943814ab58ea223da559c83d111622a2558c7991037220c40d4aaf89d6145a556c4fb0a9a151253ac6bb0dcd1f6e53a87ea8edf1f0c3b787db04b92aae16e834d06552aa60e088df154f1554552c75d0e052a8e43787da95430b4c1c582f6953f13ec2a78542953b18f431d84a70d3e01c254dc63d0c76129c2134a95898e2a5254cc26b0cfd2a5e359867e952b0af404a4a938ea21d021b8c37114492a46250871e86db1be41b6858a950f1b043a6874094eb226c443486590ea21921b8c371150e28aa537c2f703de18fa1bcc5010df50dc61b8837904d209ac4af892311c21c4c53a8a13091a122c5378021012a058c1768a8c950f0f2c1bc8371150e28a433a8a8f8e9a1d0a543c37904d6248c470870f142629bc5434a8d86ee06c42c54a8786e20de4134826b12be248c470870d0e1e28ac509848d150e0084545c1630b152a261e5837694e31dec430437191c2248c1bc826b06e229bc509870f145229c4540c68b0ced29c6470892306f209ac1b88a6f14261c4c35a8a2a86e30de4134895f12462384538837114561c343898a29142605840ad80950d3229fe33b84c90b110dc61bc826912be248c1b88a290e1e284c543858886e329c41bc837114fd29c65388a890b22284c3898a2b14e70f2c3a44a719246257c5398a890b22284c3898a2b14e20f3c5404a8994e6163c50987130e1e28ac5148a890e7e1c8a544ca7315030b941bb4a7386f209a4135895f124623841b78a7314562a04514870f142629bc2c88a878be217bc04a4a8194e628ac1bc836b14ff1d3435a874294fb1e0441c852a94e70de41b7826b124623843898a130b1e29be285850900410de6537895f124623845398a2b150e29c433f8a7d06f60de417582ed1502008253ec92312be29cc5158a8714e219fc33c8a6f11c22a0c53f8a290e1e284c2458095079a29f41be4a8794e628ac537895f124623841e7837906fa1be417582ed004229fc33e8a8314521c3c50985f10b212a0e1d3869894ff257c470848d0906284c3878a29074e0e940384a7394de257c49188e10e1a1c4c5148a1314e6123453a837b14fb0bac176802094eb1c3451483a714e929ce33e8699074e0dec37c858e94df257c49188e114e605fc537816114f229c4515870d14ea28a434c867c94f319e433f8299094201c2537ca7302fe257c4708a1314f21c3c5374a7394e6058c1768a1306ea1c4c1e58a2a94e7257c49188e1150605840ad8a7300420bac1ba8a7d0cf219fc34c848b145202543868a7e950723844918a130e2628ac541802105d62a161e5837495072a0c172837514fa2a0433f4a8394261c4c51583cf05ca0dd2539c95f124623840b0815b14d6123434c867f14521c345394a8192be248c2468489142602543898a7f879a28aa53ec1a912be248c47082bd012a1b2c2618a2b0cfa1c343898a291426056c34c4a7b8d6a19e253cca130e1e28a43898a2b14ef1d3438f4a7592be238438687131452284c1d2848500e129ce5158a718d9a1b2c04a478b8f2e1d9e02e87670f1529be34c8a2894db1d840064a6b891a19f2534c00d00ba1d8444987888d331a6434b807094cf122c2f7858894cb0e4c38e4a6388921502530c00d01021d9444a879694bf1e5c0404a5d8ef2227252dc3f70ced29661a7814094af1414283802094ab087432b4a53821a1512528c449149f088c32b4a4d841218f2525c02f017605f40b2808300e1) (ReplayFast.packedGroup 6 0x2a4a562c8ef165a015c45f8ac50ad22d7256dc78111462dda562cac50e112b3e0158029004e2e42560c029004e0bec55f82d111962b041944ac580ae0d4c45f4abb8b7e2ddc3e7cab30a551ee6445883c8efb229441c43d986b2047e2ae870880af047c477834300ae047c47780f90052009c1ec86ef15d21bfc55a88f7023222e44588027004a221c44787770efa20bc3dc8b29024e234c0e088df0f9e2cdc1e983d1164223ca55ac6ef0dd600a401387150e1a232c47988eb15d200ac01483a30dfe221c3bb885d0e4a1a043488a578c6a238a001c00304710f6602b811f11de03e41ec88f7023200a401380250dfe221c44787770efa1fac41787b91652049c46981b50382237c52b87cf118e0bfc1bf839311e61d3c3914a57917222c41e983d1012a17943aa8741097a186a1ecc11f11de00a401380250dfe221c44787770efa1fac3dc81270382237c1ec82ff06fe0e4c47987d18eb61c8a1ecc025004e047c47780570dfe223c3be87b9024e070446f88870eee20bc59488d3110a1e04451811901f2231c16e83d90f9f0b7445c88b100460ca41a488c3009619bc33588cf11c6157c2718ab887b30edc39a85c716fd015e08f88ef0686235c02b80f9023e23bc37f86ed0056009c0128887111e1ddc3be882f0f72145c09388d303822b3c46f405781f2047c47788d700ae0cf40148027004a1bfc443888f0eee1df43f587b905fe0bec09383d90dea070456d88de8f3f0824269c6890c7512c63ad88de831b1994337879e80af047c477834311ae03e4013802500ae063447b8b63024e06d40e087ce831b015c08f88ef0686231c16e88d701f200ac0138025000222bc37f8885110e223444787810eee1dec3be88a3105e20843dc8127036a06340e0810311be1ebc3b5879914ae239c55a88d31672145c557855309ce236c46785d70fa1015e08f88ef0686009c012805711ee2d8c09381c10eaa237a02bc11f11de0d0c46382dd11ae03e402b88b70056009c0128001115e1bfc4428887111a223c3c087770ef61df4451882f10421ee4093818d0382040c46f87ab0f5e1d8c3b588270f32295c4738ab511a62ce428b85530c1a139c4678549085e117c26984af895e12c255ac1c111be13ec57d854b076e150c19785df160d295e16e8aef076e0ca41a48af68f9f237c37f8af911a617840158027004a221c44687770ef620bc41087cf0aa6145c46784e70fa3152430d842f099a117a3cfcabb11cd1dd604087750f3d1f3e57c8b3911a5047e07c87d1023e1f3c5b38a57118e1f3c3778029004e009417d87030fd61fc43bb877d0f6a20d40938b2911a615845824a57964a1f3e3778029004e00943e788c7066a0bec3f587770f6a049c0e08ac4823f03e43e88a57023e2ad45b34b7b87160d8a55acab5066a231a55acb8b163a2aac1988119067e230c11188e7165a2dec1db82dd117222c40118b9311960e142d388d30aca01344678b950f02228c5bb8ab4972b200c1f082c10cbe095410488e297270edc1e588f716ee228c3c0882d1652234c2cb8b7f91b62cce27e86fa94af1f4407c8a570e0600a40138b7f0382237c2b088d3164a231c59488350efa1fc417f837f07262cca5bfcb25118e2db45c98b7e94af295c5964b9387262db252bca570e0207040128027024e1edc3bc88070f661e044518b93163a0ca446382e516da0e044654b93876e0f7c5bb88f70e960f2c47983851195295e0e08b0b118e2db41c98b7a8fa303e446b87d1172622c40118335067e231c4618aab05ba086c52b4b9397262e5446f8b978aaa1c0a5adc50316b52e56376802b004e00945ca854f11a6145c41787770f6a07040934b958e062e4e37786ed17262b1656288de972722c40158029004e009401181c1024e1ed43bb87eb105e0bec28b88c711a613ec2a785450a3e14841fa80e700422e3617086fa8fa3235c3e88b671716155446f854f16bb2d744694b8b86621c223e8c8d701f21f445c685550a9e237c4698b8b076e00ac0148027004a070409387b5163a1ddc4638b918fd620bc17d8b8f8dea145a5c5c55511be153c5c588d2971b1f443814b8b804e00940e081270f6e1de440383df0b4e2dfe1bf8b338e4623ca554c3f508a91f4646b80f915521f442aa854f0e02237c46983b70b4e23cc3a588f7077a2ccc46547d191ae03e43e888f70ea61d2c46f88f316fe2a7c2d388d296ff17ac2cb88da8fa32aa40cc83b711ae03e445888b70046000445783bd077e232c08182e5163a0ca43d7832f118e0d443b5821511861e643e880810f022dfc4518b8111ce08a452bca570df52aa655a8aa911a62cb45aec5a716f52ce6015802716b92aa646b80f9004e009454f85b716722aa40934b3996721eca5c4c3a30e492e1e0b1837c970b1a740384b838d121b8a5c0c6ad0e612c1e45c88b1004608ac1148b0701292dfe2db85cb16fe150a3e8c029004e00943e887e904720f5c17f47cf963a2e0447b83cb0e961f3a5c0c70d16f52dfe28188da96fb108c31c4b578d422d5a52eca5d0fd92dee3ab88f296f3088c3294a8985ca2a225bbc5bf0e692dd62f98b738d9e1d025b8c4490ca12dbe1118ad890a72b2c4294b6d8052009c012812705fe2dae5af87b496d30ae404a4b6786621c125b2cb5f10092d8e3dc877d111e1bfa5b0c5c30c1212c6258873096bf)) (q (ReplayFast.packedGroup 6 0x11e61f7847898230cf437f4bb9868a2ee44a14c0f8cc6259a606c65d12cd215e42c8856981713ec5314c098d6a1d221b9c6f9091a29ac1b98590980f107431c4c0586fa09ac4b54c0386a61c22600c4e70df52ffe376852e97fb1a0431d4bfb89fe1bea5fbcbf7014e02943734bf987961d0a571cae311312fde35a896a97eb03b40a14bf3814602840868bf186a605025f7c2e70df52fb62a7870297d70edc3a14be9814602841988343127e04342a8814097931d345e44be7821a06325f2c20904a92f8e05380a50eae1b9a5f0c6ab0e612ac6558808097bf029c05084490ab211ca5eec5590e112f6e06a82fa90c7222c4314bd98d1625aa5ebc10d02812f561a186fe97a710bc53e4bd19076226c43c4bc9979225aa5e7c2dd0df52f363be88849797020c02f80c702cd2f2605380a50d6a1a2c3724bc781f22c725e2c0a501422f0e1a88b2c9783142c0b24bbf86fe1c925dec3570e092eee0dc860897730294050833116592ede114865a976b08a432b4bb38cd2253a406c8ad07be1dfe3bf880c976316fc398486190c218d25d7c34d05ba0c2a5d6c3310dfd2eae279876297531d6c38f4ba789da13bc5344ba585c20b8c010431380be22f4185831305c603ca5d1c7570e092e860de80d102411d9644a87648f171e2c0404281850209ec1f24b9f814a02841a88254973b0d5c12a4b9b81a20be25ccc0d5163d2e5619b8b9385a60e0417b4a75814e02943a68a7497231e2402e46338c66145a536c40308dd1d8e3b18a6c971710d42954b7f85a62d7606a82f890e30204358879d109e21c21d8c3f7093e10aa1d7c3b100d60eba59cc4fd0b152cde30f8a390d6628fa596c22304a52c8625284a30c712c1e35f82270ca50f5e22883d6960b141422786510a921afc35e811501292c0e35f86e695db1aec4b34aeb80c2018c05386a90dd12b063368a34956b00c401988d10cda295e31e88e490bb0ce4417c045024d1fae508854f14011f4e3e989e70cda26923e9c65f0cc226623bbc4c3096e1b9a309c6c109b21b9a080c4470ca1000e08088c3158a000c560418d8aa22c0a001c10111862b14001818d118e0d040158029004e1bfc44387770fd6217417f82fb06fe0e4c37988f30e421a0434d8a56831b04044618ac50682184c46b8aeb11a62b1402b88bf0ace03b40c64613958a0404461834100ae22fc07c802b004e156c3e988e7155a112430988d28fa704044618665158906364588023160904060c68ac502021f4a0c6c057117e0d3c5628101118e063446780f90052009c37f8663110e239c3bb82230fd60cac16882fa8c2715142738aec831b04044638ac50c26235c02b88bf031a159c417418d8202231c30988d7158a0634417c8d3165220bc3bb8887111b0cdc37f418d8202231c02b88bf009203e44468141027e06040c68057117e03e4024888d02822b140e48ab511ce2b9c45c88b1088e025411082530562194a0c6cac5066e22e40e7809103192b9e2718472959f0b2c3734ab589c62ad2309c8b9116203e402b88bf0ab601244468141027e06040118101159e03d42838545088a150c0d280950006073c30982cb0dce0aec1294acf80ae22fc024888d00ae22fc07c855b028213ec2a181a5155a239c09f81811172073c3098b06911b015c1a788be90eb1ba415886de8203015c45f835510e9000e5628003111a0402560c66f119d22365628003111a1f4a451c21b06552236001833110eb2b1402b88bf01f222e401182dd15b2088c473865d11c6082418780e91539208643a88208fa70cdc463478185ba0c3a3bdc5df088a151a080c3411185000e5628029004e040446380030dde2b9a001cac50202231c00188d315c62b3a258c44707af1af4328400380062b1408088c701f200a401383d711ae1bfc44288870f021ddc45187eb05f60bfc55f82d111960ca41db83cb11ee0e4c5bb84b111e50f5e5628101118e015c45f80f90aa213ec2a28543098a063657280f91581000e5628101118e015c45f8029004e00941a788c3031a235c37f8885110e22343c087770ef620e445187eb0fa60bec17f86f5072623cc3ad874d11be23dc2df8b770e6214ac0cc83bf07ae19942598002831b2b1407c818c960f2b1455ac65d08ea108c4714101958a00ac01381010dda1bfc4438777105e145c4698ab511ee1d34479870f0e22236c46584fd116f0b7c37d476b84520caa232c4230a4d04062328b07158a015c45f81010dfe221c3bb882f1652234c2b388cf0cc61dac47347798d76194a3b5cac501f20b7419582230cde230a080c057117e03e400088af11ae155c2a888df11a6040416e83290f5e0edc3b58799158a22dc45786ff110a22243c087791146201c2d388f30e9a23dc3998735096a066c303808105460f8a575c6ff16522b4c4434465960e2b1402b88bf01f20b7419483b708ca235c37f888711121ddc3bc882f100e2ca446980ed027a0c340da837f07bd119607c82dd06560ca415c8ac508ca234c57588b9116200ac0138517155e139c46d85450a8617b4262809488cb015c45f80f901da119409f823f061d119602b88bf01f222e4458802301da13ec09f85230a8a11940274b0780ae0d2c45f4b058cd6238c211863d0a46080c28084ff00412bee1a9870695ef2b2c44b4ac591de2b1402b88bf15df0d4c3824ae98d6a) (q (ReplayFast.packedGroup 6 0x12a026c02d0099011e04c8037008d025645a80948033006404a4017802e025200ac0150129008648d80209137245c0104895926e0082449c9230041222e4998020910724ec0104881925e008243fc913004121f6485802090f7240c01048799256008243bc927004121be483802090d3243c010485b923e008242cc8ff0041213e47e80208117022c010408981120082021c043004101060208020807b00f40104035806a0082400c8b1004102360468020807f00fc010405d90020172006c80100191e1e40087868103213c0404771909e1dc23d4c84f0f511e3e437878e8ee721bc3b9476d90de1db23f2c86f0fc91da644187688f9b220c3e647af91061eba3d2c8830f49211e44a8868908722544234823912a208a3ebc8950fad1e8e44a87a28fab224c3ea47ab91261eaa3cec88b0f3920fe44d887887e7226c1f9480f9136210a3fcc89b0ff11e6e452879a83bf22940ef47fd901e1ff23ddc80f0f75204642c883e8def220437b47c990fe1bda3cec87b0ded1e6e43b86f68f2721f437b462990b618a21f9c81107e5077e3e481de81031e74040478f8f36020202ec79300b91e363c6805c8ee71e3c02e400d8ee600323b8c77100191db63b6800c8ed31da40064b0580322c1265bc6ff144d32960218ca4818b031465b476180521d82620c56518812e8619a8ba095d702945754ca38086328a658c2e7196133461ad8cd0966b0b7c59a42c7813a0b1a0e1c09b0385036601380d881b7009c06d41fb805207ea081c039020503fe01c80fe887b00ec21e441180561042207c02b081d104e015841289a3027c2684047804a011a684c70d14c9335e3868732992b029c64a4bf38aba2fca554c0431551116e021845a88a7010c22944578086115a22cc04308b111560218454809f00f402744e5814e1392078c02f01e103ce01780f281eb00bc07a42cf814a0b3a0e6c0a30399074605181d0809700f402541d38146074a026c03d00992a560218a94822f00fc08b44278066109a07bc02f01ed084e0188212839f028c0e7422d808208b2215c033085510a60198428885b00cc216421180620842107c031041d0836018820c98df00bc66b47cb893e31ba1d8c03307611d8630f86250c4e00340fd876111261f2a683c2e5196534160e0833507bd340e03783b49a03122c2c44cff88a2196a67ec48b0ced33ee26484bb0dcd33e637084bd0dd133de02484728997122c265485390a6182244cc8990dfd33d656e8bb099e70bdc3f6c88b0fd9222644588890dfd33c6210864099df1a4c33b8ced893e18e244cc899110d33ae0d5837699d313c44f84ce78d1a1a3c0384ce584c60dd23cac7950101338e146826e99c3171439a40d181a20e6c17c4cdf82ee0be23c8c05d109e1e4266ec5c709e214aa66dc70d0e391d963b2800c902f213c40b48159106205266cc0cb05f1335e05d817d01e93356024813883d307a40f3837499a710bc3284cd1809215c40a04ccf809211d244cc89b11321c72666c5710e11332e3628748999309ac1ba4cc785be0dd2662c4170c71330e2f587489983140c37d4cbf836a182265ec66313b92ffe27889f29073221445288391112222c4548bff0e6132ee210863899730df41ba817f14f12e1634f8b84996f031c37d4cb593f21b144fd4cb384460c9a658c229065d32be27e8723167232b62c4829902fe2a440384cab888e195a654c5d10e69329e09181210382268402289e2994b114c25c84c70dc5328e1e48a9495eb1bbc57a4ca18b7a1824256852a993f01b403783ac993b06c41ea4c9b861e0c2c0c280f299330e144ea4a9b9536325e019863c992b1294272487990f21bda649c68b134d32460ff863a96d301045b44c8f8796316a646c6c3079a1d0a645c3510e0932263618c8787a21d0a642c02f0066148a641c3d30e89320614883ac96d72dac17c4c7f89f6153c2904c7d87a617d43a24c7b9266025263cc1ad0a9131de2c5858d07fe124263ac61f146d31ce0bf858e8f2b224c3ca4c718cbe285a637c3f7092131b650d856513c131ae017818516ad2f4637b8bd10a5531a601780330a4921b635d8b788f1301743588789112621b2633c3b70e91319616982f698c70f2c1974c618e961d0262fc7510e052ec63868bb098bb1a244b54c5b85ca0cba5d2c8bd11fe2e9262cc96b1707029c05286b31705315e2b28ab89063222c418485f9116217a3dbc88b0f6d207e445881e981715346054c558a062f3a617c65d0cc6258c4a7854d185d314e35d8749063e194a628c6fb043322f447f8218989f0ba40b24c4d8d8a1d02625c2e50df531263558678988f22f447f8ba50df531163a68c438d761d02620c0a7014223fc043847308ea105422d4c3f959a1cc260ac0a7014a305261ec0a7014211ca61dc0a7014a1a0460986e2987308743294c3792ce30be3318c2e986b1aac3994c338eaa25da41ec88b107a14aa618c75d12dd30be55c894e985b13c45c54c2b86421bea55cc0a701422ae2614c3f70c71309e0a1893e984b0b8c37d4c238d36029c05287570dd12b5627d8540906b20d456a82f898430ef43994c1f9136095c3fc83608a1b006c00f850c983b0cd41c082d305f1306e2b6894e8f331e640404c19868624fa576c6e70cc62bb260bc0810f3621bc3d880fe982b1aac5ec86e497c72f8c609c6b312d5) (ReplayFast.packedGroup 6 0x7740a4814b1a9d35be27882d30a1e0ef4199838116ee22a445388ad0fda1ee43ce87f90efe319417c852b0a5e0d8c682802903e202ac01d83f1028e35ba6b2c4c708a52b6e2fb8d331ad22b6c4e18a45135632d45244adb9ad235944e289b913822b6c4da4d658c5634cc6b482d31aca291c47b8939135a284450f833b09e21bfc443888516be20fc3be852b0a5e0fc41c08b9505f207bc0f880ab0ee2290c3148691086a18fc21189ee9b0f1a6c31d4d659a6635a46b289a91a7236164548b4b111935966998d6918c222a45a58d851aca35ec50d4d859af6289a6b2c8ad0efe35943fc8b5f05a6143c1de83330702341417c836306c231941ee81470296075c0fa8d838586360606c8ac70f4135ce27f841d080131866b48d3890ab12e427245f79a6617dc6b4835f18c2215451089bb146a35cc5188d39115a1dfc1de83811a0a26242b489030e0d35ce4d18cb59a7635ea42ac5f706be318442a8d331ad235cc65a8d809afb0f141e1878a9af70cec37f4cb5996a34cc6b48d7b148e26b447a87db111935ee5a089a915b7350437f83bd15b6221265acd331ad232d242acd331ad221546b9ca11133a2d044da48559ad221546b98a1e9adf03643b687a6996b28ac5a089a090ab35a442a8cb49aaf15a457d485590aa355c4e14d5b81f20ca26abcd59137d2ac60a58a6890ab13c46b482d310aa26b4558883f1ac92ac648288c305a6143c3108623077a0e045bb88a9114e22b43f687f90efe0d8c6828147029625e43b185690f421c1c06c833105f121566b4885505a613c46ad8ab11aae359e5218d598d161c7a6abc6230c4207dc16984f10dfa2ddc45488a70fda1ee43fc852b0a5e00ec562872306fe0bf4632836301560ce40a48d4f8eca1eb407f485585a613c46b488551ab535363d2878c95632d0452448559ab213c441d852f0a5635a442a8d470332229c310861f0cda2ac455b89ee956300ec1e1873109662ac421e4d47813e026c3044cb5945626845a089b898c3355c1db8d471ade32d438b8a15133e26dc50e8a1903ee318450d833b07022bd2630cc61057a1b2c1e9895b92b6006400a801710b532d66a78d671a9a266c4f989f1136627f427882d306761bfc443883f196a1d026a6cd4d141a267446b89551232280c4da8a05067607dc2758d7a9a9b13a46a68d7d1b0326546bfc66b138135f6274859311b624744ac899f143607dc19d8d7b8dfe35544434d4d9342289c4dc833b05a61bfc443883f1a9a1d026a7cd4f1acf359c4fb4d778822003440c4d4f9a9e266c4f989f1136627fc27882d318c2356c65ac61f1969353e6a78a030b2628126a7c4e91a9e267c4db8a1d05a631846ad861f142e35d63628a189a9f164c6a74d5d8ae22bea6a7c4e9145226844dc8c6105a6356c6a6c61f1a9d351e6998d6f1ad235746a6873511522d2c6ba8d770b26266c6a389fc9af30b4c41f4d77933e286c6a3cd470dfd35d64d08a271a8e32da6aecd331ad2357450089f713362d044d94d5d9a6635a46ae8a1f142a35ce4cf8b41136d35766ae8593144135766ae8593137135766ae87351ae3164c5154d5d914e164c51489a103ee35726abc7451aae35be4e789c90b2627320a6cd49029935b63b487c09aaf35a46ab8d6b936626e42c989b69ad31c5438b8a1e9aaf34cc6ab8a0113ee2d044cd4d579aae359e51085931429357e40888ab1a71355e6ab8d5f0b2626826b2c8a71a71358e173822c9ac320fc4534d5f9a66164c5a08a2a9abb2d7c5b38b2718c9356e37b87f311e935665af88f49aaf34cc50f8b41133d35561698b5f107e0bec63286210c46035c06783870ec616945c84d538c3e20fa6a8c9b70b7226d26a7ca230d8a28926a6cd25148d2d061de8b4111e9352e4cb866b13a135263df8a5e9a8f0cec6a2c66b1375350e278852e9a830d0469fc337132934f637f8d3b910a2b2c69cc3bd0e6923d61c088f49a6f1c5438989cc9a6734cc69a8a130b8e281269ac5bb0b7e280a699ca2b142216e450f4d31944e165c50d4d2f8be617d400c4d2d897613142394d2b84d632e2694c46b0dc5349e5158597143d349651a866b1359348e212863e9a430adc15d81ec9a3f089c32d4d1d84d6339c33c4d1b99ce19da68cc0930982345e33f828d04d9345638889d49a27131426084009a23010c01f85449a1f131422d4d0d8e1e2862685c9a7144a26340e0833f07bd325e0d58164927700c464b4937811e17fa2fdc031005e0c3a2fbc5fb012217da499c7110e1a276a497c1af022d013e050804e924728842cb8a14914b246c49188a492570b8c1bc492782260ca2491c71d071626e448fc597136d246e38787111399245e14386789227216c2cb889291ff006c17188fe921f010c020865a9163078c458490b86a625ea483c1f71541240e1a9898891ff039c47ec30f061a0a5410748f585a60ccc0fb82f691bb13f420e88bd891a1002146c677051a19fa45ac1c1067e0f92458c289041922964e785971399008646c80209137235444d489591ea2252449c8e11125222e478888a910723e4441488191da220243fc8d110fd21f6464887c90f7230443d487991d221e243bc8e510ed21be462886e90d32334434485b91ba216a04ac8bd0129216645e8858909f22ec427403d805a00f201ac8b3006920060118800809f00b4027404b805a)))) (q (q (ReplayFast.packedGroup 6 0x25e26ebc0d51a0a2d9417c4dd584c219e26e9c4e90a5d3746456877f1b9f0e040dd83de9927324c38f47e5815a053c3e187e5058d35ae274879c9a930b4c1c480d781ae0be2639c8ad0efe229c3fc88a90fda0b4c1de838106c60d8417c83dd015a053c14f8d48949705241af8a4b0e2a25dc4d68a491402290c2fb871f148e1a443358a34949705246398a4b1ad629226c5c019002a01026b5ca45135627fc6c585b70b7e35ac5074d8b93fe26ac522833b0dfe221456587310d56362c51986650cde28ec4f684230ca6368631e863903c236826e6c0ad029d362e3358a449ad719943378a3b181627b2525c35f149623e44bb89ad1402291c27e87230e3e32b414c866b146a1a446b583ac9497292c4fe899b067624544a88d8b0b8a170c6e1c6ff1b2b221c4488b5f0ff21dfc657c2d3077a0e046e14a4b9b2a0ccc6ca87230e3e0a6427e8c6906be373469c85b7195e2ce42c48063010e25bc525866b0a4a258c34887ca9b9b15f46c44d95935236546e5c8a91b9335044444d9589fa31a44a18cad0b6e34e2639c14918e629244ff8bed1b293626456877f114e1fe445487ed05a60ef41c08d889b2b36545074c7386be31cc4bb85f7140131ce639895311aa266c6c585b70b7e27c46e3c5031959371615387969b870be41b183dd1a0a0f7c056816d058603643d28798995b1c8c38f8cad0b15362e169857d077a0e041998d8b0e6935be0568d6e98e70d7c63985f78e461c7c14c84fd18d232bc2fb86910d4a01c46b5c17f030a163c2928c9789821f2a639c7230e3e0a641af805f075917de391871f053213f46348caf0bee06140388a910b1e02ec64b45f7853213f463485210a4a1594253842900e20fdc63941498bee05246b5490b92161c126e0c82709a135fe3598650829305246bf8a289b6b1ff44564d7f9ab22892685c5fd130d31862018516829317dc5e985f7029235a46bf8c611b6a16ec50e866b1a1536fe2d485a50ecd36f619d838785a60e1a6daccb51afd31866308d5593fe164c50e4c619ad236d463085bb13e6286c6aa8d0a974f07c40fa8ba69aab36fc2dd86071b8207dc4ac891d11b60ce406a8d550f6a36f26dfc5bb05a6181c2898dbf1b8317f44c24dbf83ee0ce417d87f116a636f642e8b0113c136d66da89fd1b77164c50d4db59b6a36ec685cd0b142936ee38185591b7319b44f04db5915a1dfc45387f911521fb416983bd07020ccc1b18c6507be0d841ee8abd028e07c40fa809b058609743ee85950f2135fe4cd8593133d17f62ae8afa8bef35a42fb85fd145228844dc82d3134228ac51283bd11ea0e043f487f715960d8439982570d562b1634586788bfb17dc0a48d69158a17f44ca89bb138626dc2dd83bd0e6a22b43bf8d7f0a9e1c1c6da890b8382242a6dac54f0e0e0cc459383de9b4b13e43b445fd958a17dc0a48d6905a617f46da833b0cd628542dd83bd07021cd445488ad0fda1dfc6d282f69b6b35a46da8a15146216ec2a78d390e0e22b43bf8db7877a0e0468289029b6b35a45a085bb1436153c38383bd11ea0e045af88051a0a0d4c4c245fd958a17dc0a48d691346267c2dd83bd07021cd4456877f1a0a25e42a88db5135219a432e89990bfa26926dacafb12f136ce4b289290f1536c633789e4958b17dc0a48d2517da291a2fbcac50bed36a66d4863a9b5f13ec2a88d8f821a150a562cac51b1e16ec6858a1c958b2b146c7cd8f149136b62a8851e9b5307bc5ca45f78bee28a2562cac5029236a44d58a451b5a199451d4dad8cde17f44f64da99ad234e44548b4b1b5236ae6a086fe9b53363451f4da783de18ea6d2c23307b917f66058aad16e213240d785fc9b4718f431c8da1852e08326cfcb2109c936760868328870f0e1c6cbc1f505ed2b165f681488bef363451241498bee05245628d5f93fe28742c98a28958b2b145158bd39402164c50f4ac5958a34cc6b48bd3141a267465a89b497a736344df8d33158a363450c8a251abe2f4c4d38665147d357e4548b4b1abe1bfc19d85931335357e2c989fc97a713c46b48bd294fb29f44424bd38e621aac4d38a3f146e0cec37f865117a62212685cd8d14312b166c78ac51b1a282a562cd8d137e363450c8a251b1a34cc6b48ac51abe27a43818571077a0e045bb8d911a15357e27882d3086a14ac5e88811115619143984ac59a6635a46af8d970e0a0cc427882d30dfa14ac297803b085e2b1432886ab0e6222a445687ed0f3a1dfc1f883bd07020f7c63282f91a0a06ec0ed80ab1a9d366e3b687b09b331c141a985749b2f164c4fc4adb95661cc20a4c5f71ad22b6c0a48a291386283c5248d958e0615a41de83811322364e5bb8d051b231dfc45641498292363e5218d8d8d221c7a0a4cd331ad205244ca89b9136e26d427883bd16ee22a445687b90efe14ac29789451212231c38187050ad21594198897b1362070407e843307c60f7c2cc859504fa0b0c3c541499a6635a40a489a1077a0e04199873511521fb463281ef1b0d05266998d69029234e4456877f077a0e046828d5713050526169850f1ad205244cf83bd06660e045bb8d8b9152229c45687ed0ff21dfc6c4c2f906c634141ef816d015a062c6b7c14f01b21e943e0414985a613c46b788c3120a0ef41c08b771152229c45687b90f3a1fe43bf852b0a5e0d841b18d0507e2) (q (ReplayFast.packedGroup 6 0x3e45b581249c47181c2df85c50b6e0e2c38e8ac30b5616b41698e170ee6001401c803712321f0c6d7814f12020d8c09287b70ff5388665a87dd1c3d37e62be82d3071637e470ec89d112e1fb43fb8acb18ca0e1c17c836306c21ccc39a81f1015a0a9c2e2876e9bf315f4169838b0e3a16ac5618df91c3a1cd445488a70fda1fe455e8c6506c60d845c881f1196a1f5470fc07d04b938761c585b70b7e181c70e8b6d96da235c6d788be9c3b384470b8e138dfe24c26a6ce13066624544a888d30afa35342d68e151c37170c2e282d30716385c44e88970fda1fdc56582f906c60d843998e19819a371270bc5c30b8a0b4c1c5871d0b562b0c3b3879114be21ac70b87331152229c3f687f9196a0d8a70bc2d307160a9c1b086870ff61fb44834ac385a62b0a6a6c95111a60b4c1c58e170b7e2ddc45487ed0f720e1c17c85ad1c1616ac6a680d89c2f15f470085b71c2b362439a4e1392a2234c2be89fd06761bfc708c2d30716221c4428b5f0ff22b2c2d683630e6a16ac2e28cb49c1f075c13a825c9c1b16dc2df8daf1339382e05584f50a5d382626786089c0f16dc2df8daf141938163c88e0390d61a1a012c027004a015c0914e01930237bc4f84dff884619026fec10d027d37ee27e85209bf30b4c1c5896d12a219ac27e89610dfe221c5af82f9019614942118df78cde25326fac4230a3d37ce63283871b8f07c45344d6789ea02c42974d0b883a147a65ac2d3070e0be43b980ad0f86053a5b3cae51b79292e0a48a4b164f169c5154a4b82920d7c49983bd0b4e26845938a4b06660b4c1c58b670e6a22a445387ed0f721fe417c836301aa144c0c989870a5e17f45024b6785a60e2c0cb85d106c628143fd87ed05f203546854a4b964e26842be8cb516ce257446f82d3071632dc5258732996f0b4c1c582a706c21fec3fe87ed11423194483871d03de2ff45104cb5934215f449088df12ba0ccc169838b16762d1c525c8a9114e1fb43fc8d49070e0d8c2d78a4b0f7a2e4259dc2d307161e3c3ca87c316761c742d785b117222b0e1c3827915861fa259dc2d3113a225c3f687f714960d8a593c9a105a60e2c513833b196e221c4428b110ff22b2c38e83610e661a0412b86ab0cf22892525c2d31a920be4067814e9217173c59d45f7896614aa21bc5cf0f9e2e020a4c149086e27144e189b9132a17dc4e083bd196a26ec525890a81a7034c093490b8e2a19b44d88b01136a2ddc456877f164e242a65acd8d137d292e19f8a4a9217242c1ef4a4b95de25ea2fbc715138626541de866b128e26e46a086ff110a2b2c39a8b770b6e371a24cc5bf1ba510de0a4835f086e28ac51488e112be268438a849913ea13f42fb8cad144e16dc65a4499945626844ae88df124215f41c0833302da23d46328a2103de18ec3488a2482db0ccc1c083bd0e2a0b4c3f487f116be1fdc5658ad7100a0d8c1b087330e6a0f7c1ee8197054e12d40b682c50f2a297c3ba87c517221efc42881c3029e174c06a84f50932145a21bc2d30292292c21b89ab1492359c4c88339077a37aa6f8c1e704d9376e3b481930f82053a6b3c9ab06661c544d5857d1ace29141de85fd141e2ddc45488a7115a1fe43bf8dcf1bb537be281855d1b1d359e38a8971126a1bfc4438b5f077a0bd617a8b94886f292c0a484370e2a359a6f3c1ef17271a4431d4437972626b419982d3086e379c4c98deb8702375a6cdc4e9142110de4d68437148e25d449c88f705a6366c50884e91bce264c06a838107720eec0e082f90fd21fc45af877d10ae201465088b50b5216943ca82c51721379e4d6843715de291a6cdc2d3070217f44c980d503820be43f88b5310ba2c044f7443792ea23dc169857d06761bfc443889116be1fe43bf8d49070e0e0417c80cf1bd610dc6e7814f06c510de19d86ff110e2d7c1698975127223dc1c082f901aa033c5ca81f1070e22143be83b90776379c6f08a110b7a13a4297852b01fe10dc6cd4deb8f8616943b94de78a060cec37f888716be0b4c1c082f901aa264c649810d1bce199451e4c938cde27ba5c9cc93172637ac6a089a89bdb04346f34deb86662e4a6f4c5031bca08a42a485e91b15379e2ad84490a89379611484511b152e9e1b181450b1518a62ad8d8e87db0a9c3c542f58dfe221456587350b861714399888716be35243fc8ad303ea07c40fb802905a616946df8ba70f22297c41f86af054e18a41f6836105ea145a6f1c2a706d137866df8a5e9bbf2d2c3fd4ddd880618fa649cb67172531ce6e989569727324c6398ddd1bbe1cbc5c988070e460dfc30383de9bbf324c6ee8b93115234e26eecdd103ee0d7c69c85b70b7e37746e3cdc70e3d377602f8061075a1c8a6e3cde11b8e1a446f14dc79bc2371c5034dd19bba0f146e84ddd8afa3772639cc731bbe30826f1ccad0a06282a6efc8a917271fb45c94c739842324c6ef85c30b8a0ef445487ed1a9207dc2be8de3115a1dfc1c083df013631cc34d89249bc722a43f68d49114e1fe40fa81f105a615f4390837f05f20d8c1b080cf029e1f0c55188ad0efe0f74161825c9bbf1cc4456877f1bbe0f146e74ac78b4a2b1c5c84ddf9bbe324a6f0c8e50d2223b26efc57d0e62377645488a70ff222b43bf8ddb8fda352416983bd07020f7463282f906c60d8416182c503e2033c3b74dd9866a) (ReplayFast.packedGroup 6 0x25644cf89f314360ef417a40058e2a001469c43698d221c9213bc38919bd001616985b70b7e00144d4899b133a140c2c58145120a230c4a085c30b8a1c541de873304ee37243fd427786d20d8c13b82a71bc100162e185c50e2a37ac0024dc389361d9a002c5c30b8a1c540028951122a27f419d8dc2800b181c2df85b71c66001449e89550a0604342a1855b1bed38ce38a82d3141a140c2c58145077a0e041b187f710060ccc1ef40058b4a16a42e2857d0e2a0b4c19d81b91af6221c5af87f9157e2e443de83bd05ea00140a78e3187020d8a17ac33b1af6221c5af871505e938b60f882fa9c3f1a4431f4deb867237ac4a8891513fa36546084b9b85a60e245cd4deb86720ef46e6c2d31bd52db62818d8e96cf19bc488491f86761bfc3ed8d4883730cec5b34149829206e44dc891f037205244e28b6d137237347168e1f11590e361c6871d04f20d8270fc77f1366355c4bd8e1f0e0938be1e283c314bd38b60dc814906be24cc4e28b6d136637344dc8d390b7e2fb44da4e1f8662385e1de881e9b9b06e40a48b6d136626544e08dcd11522d2c70b897b068a1bfa70bc9c109fa2654335866f1c3d37360dc89c102920d7c49989c516da26cc4dc8dcd1c2e34e2713c0e5030d385e4ca83450dfe221c3fc8b110afa251448488c70b6e17142e185bf136a16ac2d68e170e66389c52f87bf0ece0e3438e82791c570d841b282db029d389e35789bd0cde302c4d84e17928a242446383c314be1d9c1c68e170e39387e4dd89b10ace37d26e6c97b16da26cc4dc8dcd1a71385e340866b0cde26ec708cb7d136137362db85bf1b5e26d25b6c5a71371292e33789b0914b1274272481f870a133e0e083de8827251c00a8019002e21f20dcc1490372349c0dc8149099e0ccc0dc81490826133e4d08597133d104e0dc82d302920e2c1af89330826284c1de881f0fd21fdc267481f877a207c41e89f507160d7c4998c65120e07bc5108889112e2b2c39a8bed1a6522261af8bfd114920f62ce8a12903f284c1af8933144e0e2c16986ff0c0b221c44287f9099f2b2c1b1857f0e69117e21a883c882706e41af814912660ef42d6859711b624744ac8e110dfe286c20987e90fe62b2c4508e170e69104e2cb8959123a236c2d6827505a60e2c1af8c65070e07c420989851c361cd44538b110ff222941b1836109362db2209c5970826225c5658b770bfa280a209c59716d50fae3b3878d102a0faa13ac5970b4e27ca0dcca4b04ea26b450081b906760ce43028a468373292c13a8a0109fa26b44ba88f7145615f4169814907160d7c49984130b5a117c52384cf0fd21fc43f987f716a622841b183610e3a09e42d587730f861e946ab89930e0615944f78045024a048c0dc8dcc8f4b064c058814e899f280422f84cf148d18166ab8992899f0e2c16982f901960d7c49985ad12ea24e447b85ab18fe14842928a110ad21594201899313de03340228df309e610c430283870f221f7463281f105a60d8c1b08e1f1969117e572838b05a60be40658387140219ac51a835f126616b44ba88f70b562224292878d0ff6108c3d283630dfe27bc65a80ad111e064c0c580d916a601140924413949609d4515857d02920e2c1af89330826227444b87f70b5616b416987ed135a31940f8838712ea23dc713879106ce1f741524413940226b427e8c93148e15f41c5835f126616b438e85ab0d02207c3f787e90fe220843be8b53082609c43428a350c7608340f2c1e50df5104e5008975127223dc3b3878d102a355c4c987030fd615944f78045099e0ee41f5ce2914be10cc22f852b0c5e0fac20944cf8332063c092445f899e10cc22f4e29833a16f452f481f92ea24e447b82d318ca0e1c17c81f10f22032c3ee8c7f0a42149450885690aca100c4c989ef019a01146f984f308620a9471383670c0b1fec40f87b908be18142954e27832a32d2649cae5071628043358a3505a60be406585250846324a152c2a504b909d6525857d06be0524499827513420ef4199879792ba237c49082d307162b0c44e88970fda1fdc56582f906c61ccc39a8b4702de02b465b81970f2d38963df814e95870b4c1c5871d09362b0c6ec817102ee0d8c710c2f91c1b1fb43fd4dd98b661dcc4244d4d95ca0be213aca4b0afa0b4c0a4838b06be24cc1de8d4d1336250446182750662383439a88a9114e1fb458887f90b5a1c741b183610b5609e43c687a50f9a38844d48dd90ad21c1a710c33d1c41388e00b886e9c4309e471180d905fa075c7104e23801202b417e8e218c6207ea706c3310b7e26747068b0d1351383619e83ed9c1a25e213ac8c312820b4c1c585ad07da1cd445488a70fda1fe463282f906c60d8413a81d7015a16ac3c887730fba1f0c70f814e87db16b4482894105a60e2c2e285c307da227444b87ed0fee2b2c17c836306c21ccc0568dc487db16fc4ce85c30b8a16b448288c312820e2c38e85ab07da1bfc5f689a887db0b4c443888516be1fe45658c6506c21ccc14183ec9a9b0d7c49983331a99387605680d89c0f005c4454df99c0e263a6a6cd4d0afa0b4c1c585ad1bf238745b5c5ad05a60e2c38e85ab15862dac39a88a9114e22ac3f687f910ae2af4632836306c207c46a38b6d8f2238825b5c6070b7e16dc169838b16da388c04c89551b5e31fc54f893d0196))) (q (ReplayFast.packedGroup 6 0x1fbc3f487f10fe62d7c410877d16a6228440285ad0e3a28ac2d38a011a4e13f4340897711f20fac4c985691676147c07080eb083a109444180710b83080431d43eb9456169c5008d2709fa38dc4f785ab071626b44ba893911ee01142e087eb103e22d41dc83bb058a0faa2e0ca2b0b4e280469384fd1c6e27bc59d80cb03822172068ca2b01a20e1e2d38a0081a30e1c4d68ac3148e0e2c169850f06be24cc4ba893911ee28ac5a085690fd6264c2dc85c10b7a03442d58e43196a297c1dc8dc496830e2c1698b4105f10e1e4d68ac3148e2a840f7838b05a60be45a889ef0a1e0e1c315835f126625d449c88f714562d042b487eb1326034406685ab0f2237cc43584f3086214ac41d8b110d0e1c725a0c0cb167737ec6934ac394560cec2d38a011a4e13f46494797800a052452487570f2d22260e080d88f2f00144d68a47067629243358a350dfe221c5af83ed972a07bc5c98a42867310c4722416d89f6153428f414b8aa21482002c2d302921c54002814b1242237c4ae89a10eae28a41c583bd06660fb44fa87970e6a2d1c3998cb7067205b444e889711421fb43fb877f1a920d8c1ef81971c66070a0b6c71511be2574199838b12421c742ce868102da23d45508da714411e5e199838b05a622a445388ad0fda1fe43bf8d4906c60f7c2ce85af031632d21f6c333077a0e2c38a850f11121e5c2be83ed1a6522262878333077a257446f87150e6a2d0445488a714421fb45888aa1158607bc2be888886730e2c16983391c021fa43fb8363032e167459d425d83ba09721f6c2d30afe31fc1b180cb1c410c8e3f682f88297052c19183ed16d7169c4cd43ed8646052c0028715077a165c4cf8b6b0e6a2ddc2db899d07da04646e54b6b8a1e1c546c48331066a37444bc43238296001419183bd0b4e2dac38a85970666362439a8d6f96ee16dc6b74b6b8b4e0ce438a85971c2a0ce45b587150b5a165c46989151c35380619c8b5c9adf38044f94a5d94ba0be25b5c5a712a10c8e0a5838b000a1c54169850f064616ec2e283bd1c8e0ccc2d68b6b113a225c3f687f705f235bc1b14e478b761c5419c8e4716d5392627d84fd1a65391e19c88a10efe207a191c50f0e2a0ef42cb83230e693916279852a9ba315a43844dcd866a3732563c13f028206040e741938f720b4c274852b1ace374c3ce83f1032607746a7414b8296052400287571355052e002814902961d5c4ff83bd066637344c88ac70b76374450e4ac786660ef41c088f312e21c5416987351152229c45687ed0ff21dfc1c38d4918ca0d841ee81f105862b1a720c4e90a552fc6086855d17e138661a98ccc9b071564531414b8e2a0b4c2878e191c8228742dd83bd07020ccc39a88a9114e22b43f687f90efe319417c838706c20d8c6c283dd03e2051c0a58d829c870ce45cd83870ecd38fe329831504521bec5fd850100813866287857d077a390419187150e6a2ddc2db8a0f1c7e1c5439a85c5168e1ccc4b889350afa0b4c19c83811b0a371440388050fda1fe45cd82f91c320d82720c0050eae05226e8c5b70b7e374271fcdaf132138f62b48c029c6f15946fa4dd19bde283a6e5cc7f1b922ce26ddc4bf092136a671b8588800b052400287190ebd06e63448638800b001445487ed037228a44d08a270cd6288434d8da8837300146e589a9066606e26c0c8b10cf906e60dc80051b9627f46dd80050372372c4d489fd0e2a37426bdc7a506c532be28582e90df506e60028d7b037226a450d8e3b06661c544b689310a1e22b43bf88a70ff222a43f682d3070e0ef41c08dcf195e0d8c1b08c6505f201fc0a3814b03e2360271dc8ad0efe36161de87a9870234120dcc00511522d2c6bd8c110a1e06e44cf88ad0efe229c3fc88a90fda1c541698d41077a0e045ca836306c20f7417c827b028e052c14f82c701b21ea43f341b9837200126bdc0051b0a143c2be89a906471c541998d88837322a45a58d7a800b00140dc89a1144e34e42db8323130e38ec6d78d329c77268471f85b711c21c541de87330d5638ec51243238b6e38f469985b7144e0c8c71fc66514450c8e27d8a2512be1bec17482e71126113c2a481150646196c36386c9003138f608c8a2709fa162c6e485250cd62884211866f13c534e638a8d3883731c540dc8d389c7713f437d858905d20b9c246890e9c73113c3284e378356163a71ac22b0ca538ce3c787c6892f125c3044e2f8456196a6fbc4770ced37ae11283269bc719445044dc982fa02ec078438987121bfa0dcc0050e2a16dc2dd81b914362ce40a283bd1bf2371616983811a0a0d8c6cac7f9100906e60dc833d0dfe221c3fc85bb0b6e001438a82d31b2a267c59c8145077a38c26cac1b9067a1bfc44385c30b8a16ec002850f0e2a0ef46e2891d12b236526e2c7f90b6e1c541698b39028a38c20dcc0050b7e16dc1f681b9127a36bc4aa41b98b7e16dc0dc833b1af6170c2e2850f0e2a365213bc2d304ed247e6d78984837324046d78918800b1c540028a271a7227d44d0895d11be248438a82d31b8a284c2e585cd123e06e46bd88870b3615fc3fc87671c5e297c6f187329b8b268419d89f512ba248438a857d123e35ec4438b5f0ff20ef43998b4707020bd616982f906c60d8406781971b89001638a800505ea34e21c4c88f10ae351a17ac5bb123a) (q (ReplayFast.packedGroup 6 0x4400788e10c1e244a75cc033005e3ade27e8524990b153c27d8c849d6b004c008800f0aaa15bc2b588d910f6234420588348c1f004c008800f0b4e183c27e889a9d6709a404a4eb1808e048a757c79b11093ab61bf88989b9f0eec6e74e9181f204347484eab867a391a754c6ab0e6d3a862ed87449d2b0e2c44c4e9383f231a61c782f68327003c008801318d2003c00880131d2a23540c988f905ba21f41c08e929d0b0ef46344a5784d219e2307c0130022003c30741938326003c00880130e9a22543aa88e10df2183e019802f0b4e3a120c9c0330062295c3078ea1110e2d7c0098011001e064c445833105a20b74172887d119a3a541c088f511aa2314723834f11813a8630783311d41308638a8c209d4f19ac4454ea58cd621ba751c6b316e13a860098011001e064c74fc6ff11153a7632e88789d3719a44684e95806600bc37c85248c1f00cc01786f9001e004c008860f1d0b149444d4e8389c611d2307c0130022003c16e887d0c1e0dfc1c98e95112937f62f28a868c43179c04a460f8022003c00982dd10fa064c445833705a2183c723887a8c1f0044007801305ba21f474988f90326222c19b8065005e00b46fe860f0042155c31081391d063a140e746218a72042c31087408c1f37f40098011001e064c4458065005e00b437f888511221df43bf860f027203e46e985b706421d12307c1b507be0edc3a2860f1d0537f60098011001e064c445802f005a04fc07c8dfd11b21bfc19088850e8a1df42db8dd29d270b944668715077a004c008800f0326222c19b82d1117622cc37f8887110a2d7c3fc8acb1a920d8c3998735168e15fc17a4e919ba62362311c1c107be201c5a58bd48c431b0c74843018c42188c3b14193802600440078301112a1d5c0c987030e0a15647494e958e421a2c4764dfd805e00b46fe4e87866a21ea180c193006600b474a855908ea1c0c38481931d0e235437c83170a8618441804e9583263a1c46a8ab5118a0d4438485550603169c470419385a2004c008800f11b2064c18088951d2a3a6c46a82dd10fa3a7443d893b11ca1d74381856b11a2102c1c988349d3b0d4c74481929d371be42b08c849d2b3a541988193066a2304744c56f0e110c060c987590e0a064c3ac87230602019c0328e889d3315ac3814e978eb21c1274ac2dd11913a4e0098011001e0d4455a886e863f0c7c32d4e91812a1b2c4764c6985ca21a20c9c8e10df2004c008800f18d2064c44a8e8f8b4e2352745c40d080e29a20c9c8e111b23a2c47c85bf0df231a446a82d11166004c0088023001e0b74172887d119a1c541c083bd16ee373445488a70ff20d840c983629d1b13042c74e8b80ce01943a5872305ba3a2617283ac9d0f1be42a78c8483a7074c0e6860f1d0b068c3a24e83834a073a531c54b14c53a0634a869300e139fe076830c9cfb01b403586a89cf70ff425c845a9cf310e421d8a609cef0ea41d58070906b13a406a88350a2d39d61fa845a9ce7138c30e4e7186ee0a2c1be4ce3968a0dec15a8ce29cdf0e5c0de83e49cdb1bcc17b4e6b834a0732734c7111ccf0dc44e74e6592be005c00a88929cc7188c16a879c9cc30e64342871c9cbf188c16a883e9cbb0d341934e5b8be61b3c3a4443189e610c42984e5984460d441284e57819a0b5c17c4e55883e05b2729c017003200fa2e5c5cb170137766ee85169ca31acc3294e4f805e00cc2934e4d884a18e2725ce0f06c1391e06a8c110fb60be20edc1db03f5390e2748e3f8a5e38ce5e686fe9c4305c46ec4e1b81aa048a70ac1251be71eec4204deb819637ea6e2c49b1c0936263fe88a095af145c56b87c896bb0cd45ae4d4587f612fc2294cb78eb21c0a65ac5e30bbe362a649c4030196145a353c6a50d4d2d0601780330a4e235259dc0a3014e1872531c4fb0a41292e01d80390a6107ae47a8a148293157c27e8df48257154c53140d181a227144dc814903d6292c2db85bb0b7e26dc4da85a71366153c63f8a9f1b9604ac3844a4b877a0e1438a89b9132a1cd445388ad16221dfc38e85a70b2e1a044d989b709fa292c4d88ac312f615a428f852101c203ac4a388c90cda26ec31d841d084a21f4100807095870cfc70b4a4b8b2e26dc2d389b309fa38dc4dd89bf15861acc5254ac38cc226f2525c8c91c7e2d0a439c2e71bd52176141871c8d6321cc358414981a205244e1875703d703444ca89c10cde03444e08d4101a226c44e089b9138a1bfc4428acb03d625ec1de87150e6a2ddc2db85bb136a26dc281862883d703444e089b903d626cc37f88910efe221456589c50e2a251448488c7132a0ef40e083eb0e6a2d1c1f183830b8a0b0c6f048218a3e1e5e1fb849f085107ae06889c1132a351406889c11a8203444e089c5132a07ac52544cf8b16372429241eb938226e456e81ea87d70ef426741eb8e2a108c0b689b5077a2dda068c0050f2e26b419989ad1586291c1c5835f126628ac0688a35120e1fc43f98b5f16a6215c45088050b5a1c74521868103d60fac4c941eb9a4e28ac2d38a0109fa23e42b48b3b0a3e03843308a3d0d661bec52d867903d6243a1f5ca2b0b4e280447b85ab12ea1a143b389390382207c45a83b90776297c1f587eb0aca16f470489ee87d728ac2d38a011676032c11b812681a326b45618a4707160d7c4998a2b01a2) (ReplayFast.packedGroup 6 0xd341a4802c80cb1b143a140319cc20e6457a4023801e004c00880231136046474788e911e200c444a806516963a7c00780130022226c0098011001e3b644378ec30aca2ad2032c8ed1152201c00780130022008c44d81190062225417781930df613ec46c806500d2019c19783b71a0a074c4704067801e004400981190046226c018889505de3a3c474802f00ce088c115835d059e1a2c35987570dc101a600780130022008c44d81931d1e23a408c8031112a1bec27d8eb900d2045c048848f0d161acc33b4065801e004c00880231136064c74788e9023200c444a86fb09f623644548eb910b60bbc017837f070221a4032835d0446035c19783770263069c08b40d7876e0f2c76d88f880cb003c0098011113600bc72787010e4500ce36a861a80630bbc74788e9005e004c008800f0062019444e80331101019674788e911e2004c008800f16963a7c0098011001e3b644378ab50aca393a019c06700ca0bbc38c83b50326004c008800f14ca3424387871111f2216c43483cb15122a1476781611d6500c60098011001e1a0444086b316f21acc033801306ba32146bf865304560b3c3718ca508ce393a016cea51115008e06a893b11ca0bbc08c802f11e200cc01680130022003c011838f1da62d7c402888701ae21bc1ae82c5116a19b4470887f0ad63a0a011c0d5127623941778119005e23c445d80130022008c0078031045e07dc1ae8237106620dc53887f305f60bfc379837f07220e4c44a81311276239431a86810eae1c8211bce8f11d20354018802f05de0464117835d049e08dc28b424f927623940098011001e13a4010840711a108de47880d51276239401881f7049e20143da802f05de0464117835d00260044007840b10fe10342b5870111c2183c0e08895024e1c8c1bf823707c9103649d88e5006200bc1778119045e0d74009800f0022102c43f8033005a11d427188e10b4e3b0c44a4407806600b4224855908e1093e49d88e51176008c5698b5f05f60bfc37a83910a2e04c62068b2a80633a3c474802f11e2004c008800f118a0d4444580d7110e223c5a9803081af004c008800f005e0d4444588f10dfd00c646280d51276239445d8033005a004c0088023001e2b4c5af813105f6035c0f98031081a102c203876710fe22cc3c28021008e112409384710382154c470403195a6088c49d88e5006600b40098011001e00c428b84e90cd2008443f8449049e11bc36c86588263035449d88e51176008c37a8517081a102c20381310f062e4402381bd024d22ce45d88b300462e443b387630f0a03ec7584ed3871e07e417f4eb5886a3a6e27885b90a553a5e08a85ed0a853a4622a85489d1f24ec47280130022003c0178e8f06a22352747c93b11ca004c008800f0cc221ba743c0f9065d2cae20381311721235632e888a919b045419747078b9e2e02310c4f10e0d17ee26682c10dc504c6459802305ae0b543b1402f805e004400780130c42222c76988cd0022003c00985fb10fa0e04310888b12762394478802d00620edc37f866b112223143bf8255012b0b041ee402f806600b40098011001e00bc010813110fe235404a84d9088a11ba46ac0130022003c3108ed3111502561e483c7012904c60098011001e1884445893b0cd22392017c011001e004c310888b1276239474d8b2b11aa004c008800f0c42222c47886ff110a1df42748193005e10bc2988e8701f223a4194832b0456111c1e48094805f14a446a8033005e00b4237847109c613642bb813111c204e407c81091d22126404a85b711f21b0c1e387488e0f171c297412183820482310c0130022003c74788e10c423a5c44a46219d1e23843ae8e8f11c2004c008800f0c4221fc2b5870a8c4323c459588d51d1e238431088f90022003c00985fb10fa0e4c49d88e508161c1c75a856f0dea21ec06a8517106e20c43f9889d05fe18c468446218022003c00985fb10fa0e4c49d88e50ea6188446682d31d6a1c2a310c19307961d0c193874505761882747c705001e00440098e8f0eae2252747ce8f1657004c008800f1daa1c1459587570c1e2252762c3c10f15074e007801300223ae442d83b71db623e41e981d307a23b1276dc7130b8e1cd276ac013001e004476a888a9daf1d343a24ed3927623940c9865d0cd623a465988c49d3b13c42dc852e8263064c0328131039e068c1944e879276197447248f18026004400788f111363a1c445893b11ca3a7419880130022003c478889b1d0e222c2fd887d0676231401680311da53a1e19880130022003c2fd887d1d0e15a472748d18cda2342478ced711e20cc476d4edd8ea21c122fdc1930bf53b6e0098011001e1c143ae875711c2169c44a4ed9805a00c472c4ed786623b5649d88e5005a00c432e88e91daa24ec33588e49dab2314769c22304a13b4627485309d9f1b2c2f787488323063c0c887349d9b04342ab8b5a9d970ae41164ec996222012763c3a306213b162f280948c4317943104ec38eae1c0a6cbc38f1b2d09ee1c782f704f60f72760c26906f93afe13483cd06f93af61c983dc9b8f07d46e340d78722035a5a4c6ff16920f7a75dc5cf086614aa5a0c3931c8d074e287806700ca2d043a787230e820eb40e987450c360f341e784bd012938262de8e0894bb297438e4bcd8dfe2f34298460f8026))))) (q (q (q (ReplayFast.packedGroup 6 0xdb405380a30c3604744bb8bd91d4e25ca08ec36d17b225cc05380a501461c3430d85b7023a1cc435586e6823b076405380a306da186c2db8b3b09d222a441887b9169614bc295842f023a15ac4a78b8b12ce35fc4b5411d89d224fc294850f014e02844b785790dfe047453685169867079c1be4a8b8a121bea1b6cc31127e0d0c0ec86ff110a0db42748c330eaa07645ec8973127e1bfc448877f110a1df456586fd06da020c04280870b3a256c27485290a1e23ec04b8977184e3bb430685791dde2ecc1898a5f19ae259c15186ab07ba2e141c2850b1516252a777c93f17b225cc37f888716be0db42d785b1012e021404188b9010e1d9c1ca88991dde1a14141896312d62e0c4b3866512862c8c2098ef181aa0bfa776c0fd0ba214ba619c90b186517de25a85f692171df4565890a9dbf142c5454bb391f6025c1df83c114bd2e3e101831086db2f644b9870d18650c4e47d80970e0e297c1df86af19ad07665ec8973014e028c0428083010e255c0ec896f0aaa2e3a0ecc1d912c6255c5ec8973010a020c0438eed12ae029c0518bb30c2d07664ab893f0a1e2f644b980850106021c1b6831303b21bbc387895b12d6175c2818589091a311c5a0841283b3255c5ec8973014e028c0428083010e07642a98b8f9dda185a0ecc1d9129d10262468ede83b324fc287836d0626020c042808712ae3bc477a895b0a062f644b981d91de6251a0ecc6ff110e2d7c5888ad311f6025c45c8393171e299420485b103b13bd65ec859d12e53bc65ec8973010a020c0438eed8bae30662ce895a86db0dfc49f895717b225cc05380a3010a020c0438c1906da3bb437f888715a62d7c2ce895b0b6216bc2eb86170aa6253c778894712ae140c779c96b0b1212346234ef191f6025c45c81d9171d3bb61bf8eec86db255c5ec8973010a020c043870f0e22256c4a585d70a060db437d4eef8d023bb65ec889912e53bae38883850e390c4e49f8331067a0d144a3894304120c4a5ecc75b17b13ba624685889767154c5d94d3b8dfe1c5469d4bd997b21c7a773c7c503853b8e05380a31dc6185a772cb7912853b8e2eb8c2712ad3b86660895a9dbf09ac42c4e47861e02e44454b8f867a391c06a8b8e9db3037c09c4ed584fe0f7275cc0a70142108c2374eb382c60dea1cdcb5f073605dc17f4eb190521342753c0850106021c2d3859d12be176c4ad4ea582c6163a6b0c4f11ac23b6a74fc0a50142088c1a782529c5b0b547164e8f89fe342a746c4030c713a1634086e2984f309c4a78e8112ce19a4741cc5912c5309e7408c271d06258c4b380a70142018c2398475085e0fd42158e850dfe2214565877d0a5614cc37680f90e6a0edc10c832f044619ac4a14e83814e028c7414e85814a028c05080850106021c1988bb9127e05040a180b901da2164114841304a60cec4a14c279d02259c05380a301422ae4239847512a610bc20184e91d0a20ec4088ad3111e145c37f80cb06622ee46134e8589d2029c051852b1d0716dc2df861712bd3a062948643014e028404386631cee253a73dc0ed0a4139de2398e7508e9331e1d18cc69ca70cac76583289c9f00740794e4584d619f26c5c30f061606146c54de985be0c2c6f2c39f074201c26d2c2e1061e0c2c31d863d030a129c6c5c29900e134ae2df87310a5612cc21e4d1d86ae0d640254a698c5a1a1a0ecc4050a2a0bfc17c828303b20b5c5344d1b89f6153c28f4d1189ee36920a6c583032a05c40a64ce78e461c7c1d3886e99731a641d58722996b138c2af8614995b08843294c9b8c0e2d22642c733168e06441518a5e98c722fc49e8790970b194c32884430452010a5abc62d1cd92cae07380ef02cd2ad627e8e8d16712a76061892e90f724fc00b8019002a21ea541c6f9064e0cac0d6811694f311d473d847094ef0614078493b861e02fc445403183f200c21f4c3e91c89003e0078e76921f003c65a48f9801e394a353c00f0d4d23c60078e8091db003c65648e9801e3792472c00f1b1523860078de891b3003c68e48d5801e34aa045c00f011523460078d1a8113003c044403f801e00fa046c00f0119010600780409193003c6884043801e010a462c00f121d23060078b849177003c65c48b3801e339a445c00f193521be0078b569067003c54e4071801e01c23c2c00f14f11a6600786988f07003c54141d381aa070476981271b7e1e140234193801e010402181d310ee064c32b88790f06159446a4783801e074c02080430cae21e443b865f10fd101e25384288327003c20388590326003c20386f90a3e129c0e984290a42010c01e81850e4611cc36d840683a7074c20346d98e26171c39846558ace03c2311c5670275183e24f848e880f003c044803f008602345d488930e3e1c9453b875706fe220c4458e85080e183c2ff818d10f60d0c311460f8df2162c1b6840d82fe0592203c8831d0a224c42d87130b761cd44548b4b111a0b7443e42c58d56196a127c28904d908de0078041007e2aaa0e9c6911101064e34c888081af17441e0873680d31d3c38f4067801e0104021865d10f21acc32a402f89c611ba016c00f008200fc16882d318c621a2011c1150651004e1a8870a80231b2452b400f801e004c008893b11ca00bc01188c1069e21bc1a98ea6804700bc49d88e50026004400780231192) (q (ReplayFast.packedGroup 6 0x306a4a5c94b12ce01844b1852508462ae260dc11d014a028412a4c1581da0d541874a4d80c2258c526894b186d2f161a4830a949b2e945268519188d29360308963149a04725d2c06112c6107408e8a4d00c2258c20e84ff0a4a147c00e894b12ce017c07885671573198c4a7494b823a21b455c811d010e252c27f850109f630524a5c9770e1a04740428083010e1bec5d284131896252c60c8bc51d3e22744b7893f169630425d2c06112c62e9420e8a4c973b08245ce4c1987161c7260ac85908a629525dcc56917912ae608e806112c60214041808718ae2ae42118eb912de159c31e8a4d088624fc0f781ff08262ee442c8c110a02221c5af8aa112960bb437d4aeb98b2259a08ec943023a259c0308e82823b01844b186650cce25bc62b894e80c301844bb811d0ea22baa5e4c35b0e112bae5758061179225da609c35b0e09303e1fd8d16981b078c1074c058ace14825fbc0ed0a492fd613586789593140c5644bf384360c9a2c2c7110b092f8e031895f010a020c04385a70b2e2fcc4a94bdf87be0f9415082c695d701844bb862b014e029437386b515d52e7e00d81e111152bb627e8bce91731a0c3c5406180c22f7c4ab406180c2253c45c8061129e2e7c5e2865f12cd22e6336894280c314a45cf80610d561ca445c8c41178a2bb41bc8b84917301845cf895300c6257c45c8bf68af3164c2bc895a973f25bc5cf8c0c977b09fc14283e4973f25bc03086ab0cd63b92030c061023b25bc335865d1286259c6098b7880c32f7c4ab806312be16fc39480850106021c0308bc512862bb4336894f023a104c5cf895317ea15943988ec3114e25cc5888c3b1a112e7e030806312be169c5f18972823b018c4af834d0e0a2d0c3ab8bf712a50186031895f17be18ac03089670cc2197c4a1894f06a22e7c620811d12a608445de875717ef169c4b94bdf8c5601845fb8c0512de2f7c4b3866112860d445cf811d04212f7e602896f178a2f7c4a1866d129d3016335865d0cd2250c4b38a51129d2fde05280a117ee25bc335865d1286259c1a48b2c97ef0d343848559129e197c3368967178a250a5fac0850106021c38986fb17e713f44ad4be985ba39725ecc1e1041d2bb603182e505ba03444a5494785ca330245cc757182915e637d836d8a16142442c411d814a028412a81e104a5025e1fd845480c70db4618811d12a6018c4a7855f0146029c30b8579010e020c4bb8ee30c02025c2248c2f12cd10261db8c5a812f04744a98063129e157c61e406380c615e44bb406395da25bc4a38bd912e6018c4a583850e2204744a98603012e22e41de8be90812255a5f4c11d12a6018c4a58aed12de251c5ec89730e22029c051854b0c2e16dc69e4bcb82ea0f7a5d9c519083a3142576c75d06d925ae1a887088813309c2b18b4911321bfc49f81bd110a2244565877f1db60f7424d827f1bb1018e625811d12a60db4204897715da1cf4031896a95db04744a984fd0a0213fc42c8bcb0df230124a3c11d12a6028c050833106860cdc49f89470ac62fd2204c0a3014e04744a9840912de158430b87290106021c5768601167713f46254aed823a254c47dc4fb189510265ec89730e1a2bb408e8953014e028c20489570a962fa430b85b7105f2b74398440997b225cc3868aed023a254c30188fb012e02140418087184e158c49f83430dfe2214447889115962d4c3bf873119ae035c17285cf0b8e0efc5d9879512b6210c3ef8409093616cc02c8e6f02ee05d441782c6881304744a9836d0c1a2cec27e858917b225cc4428acb19ae0edc2b1893f06861c3444c837f12d610241ba4aed95da25aa5c1c4f10b8e2e2a59dc16316712bb608e89530d56312c031c08700c613f428084ff091e2a6442c436d97b225cc05380a30c360db42ed89770e1a04744a984fd167615844b78563127e16dc1a186ff110a2b2c39a83bd0b0b312c4a5436d823a254c59d854b0106021c05380a30c3618042b0896f0abe253c05380a515d90c4e39a81990a5d04765ec89730b6216bc60788910efe04745f9855712ae13a42bc897717b225cc2c2896f0e1a22144858acb17ee046430188fb012e22e460c8b830ee61d9c3ca87c717660c4c0e18cd712ce0a8c1b683e2981f04745f9856d129e16144b78c5d181d2e0e1ca870d11f6025c443888516222b2c485871d0f2a1a141df896312d6335c5c186af12cd306608e8bf30ada253c2bc89770b0a25bc5fb8bd912e61c3408c8603012e22e43e28b91038630641a089430cc63a7c4b34c19872a1bfc44c889104fe1dfc1f24bf38af225dc2c2896f17b225cc0428083010e30622c2c57912ee047428780a70146028404180870ade185c74083590286037c63983b7077a252c5f982dd064e180437d85850a120df40f3885897ef15e44bb83c117b225cc386811d010a020c0438c7312de2fdc39a88a90f722d2c60d4c73814604742b780a117b225cc287857912ee029c30b85b71d020d640a080f90e1a1cd445487b91ac631ca740c3530146028402f8143028202e407a4c038ade300a6b1cbf30239306e62e89671836255c2ab8c199dc6306260dc11d09d23a045c58c1a98bb047437f836d86820db25fbc57912ee04740428083010e17442e6895712b6155c7714a6d8652358c19645798eaa2fda1b6ce9f1285076662e8962823b) (ReplayFast.packedGroup 6 0x159462f4f0b87a23302784c1fd06153bd6391871f0d42003a58cc8f50c3e2c62779c6531aca195a302c38b05a618124cec4fb1de628244ce8ef50ca53c1e1e8801684cf099c00b4f038da21d0a77ecf0307520eac77e4f039e061a9c3924f05878e005a781c6f901de0c42780c3a7074a01c277fc7230e3e0e9c3534efd80e2348e3538d229df70df40d3832e9df31d346734ef78eb6339a77ac6b31415267627d8ef31412140427f802103c208744ce866b0cde281c5a889de9de713ec28084ff0042198c332865d13be26745038eef83fe2d4276ac6cf0e92131432d48718e662d1c4384285850a3b52772c7430e8a0adc26480149dc703846024ee19dc2268c3328a2c9dc3197433589a49a3b28cc33589aa80bf017c68e4d8b80be362a6f4c05f1bd1339e02f8ce69b4b017c6d2400f80be003a487c05f121d1a9e02f86a691e3017c47848ed80be23b2474c05f11d1238602f88e091b3017c46c48d580be2352468c05f11a1005e02f8016802b017c00a401980be0062697c05f1a5d230602f88c09947017c65148bb80be22ea459c05f116531ae02f8c6a960b017c582486f80be21ba419c05f1065012e02f804a809b017c0264a9580be2a52038c05f00e11e1602f87848d33017c34c478380be1e0a757c4e91d5e1bfa76cc4470cb12f5e1a78bd69d931be427f8501061e07f401f4ec3869e367275cc3351cad381e02f80191c0d31ee02f85ef0be231ea753c7650ece0b544724e9f8e86257c1974e9580be0824591863d094e362a741cadd1db5379602f8de49d03385c7648eea9cf3017c34c867880671b4c0194e2380be0064711496f80be0cac32b896f0ca539d626185030b1133ae0d88cea9cdf1484292855f085139767268a490e1e287a726c70d0e262872136c67d0cee0adc1364df180be005c00a801910d136ce02f86b511a132e602f8cb90e3d365e34d871e9ac712fc1fd848e9a7b007c244826e9a43044c1974d1983fe3482660c6d10e9123e60d388f8995b186436d8616825304a4649c181039931ce0ad837a98bb19744de4c59888a150262bc3d307a2104a628c6c10e81044608880888493017c124804a914b12dc4524c4781a226ba620c287059d30de6108af71dd51ce641f88a70e71309e14a837498473bac57b8d389833122c246845297cb27440fb899691f303040b2483d80be005447c427584ea20f44fa4be3843e0c9a090c0d5066a04825d2c1cf03a20604024813e973b06141da4b698d6a29025a0c35106fa079c1164a7587a229d2575c5f3150b1b2c3a04a758d9a1d0a4bbc05f002e006400a889492e737344c8496f835a2a524b1c04904a5257e15d806292af04542a1406380be018a002c2ef0009249e174892692a7017c0be80708c0b1c54302494f807639e21c6c71107190016394800492870d0c5a0493f91ce36ca472c3331b2d21e634e8e4c90b3132468c45cb8e2230622bcc6bf195911c638985ca86db1b1432d434585ca2a1212ec27904b9093e1598df0812f12fc04b41d983c6093a098c471097211d2053c05f002e005400c8878814b040404340a1818204c2043c05f002a006400b88c4810b26a41118a388107017c5b44063802e2392030c9ff14921264507405f810e021404180a10826017c19b833512de0db449f405f80c2258c02f897300c6308c4b74063868a1bbc16886ff110a2b2c02f897300c6257c05380a5010a020c04381d90dd21b8c3a686ab12ee1cc42df85bb1dc2255a1a2cc3700be25cc030896303b218e437f888716be021c04280830142104c030896303de18dc61e411d8f7620da02fc05f0d020d1408e436d95d638644a7434595d6253c0308b7d12c5028e5af8c64814301844b180a1040630da050c0a115d6253c030896310b2105c5d240a197c625bc1b6857912860d1449f8331014602840828ed88af30db4198806112c602940508be486db0db4030896315d6253c2118b9c86db0db408e897286db254c031895f05ba0214041808706da255c660859312b50db65f1896f00c614a416e8aeb129e029c050808706da0d2c2bb8c2708ea11cc4bb8a751ce90db64a9896f0dfe221c56988850efa13a4575894f00c2258c05380a3014215e4620820306da14ac6e9842f01f211bc6498138988301844b1863d19260c3a2bcc95300c215e44b14be385ba01844b18aeb129e315c1a68953199a15e62bc801b0406222a2bcc06312be021404180870af12bae0308963174a2bac4b9806312be169c4a9841d17c6314261ecbbf05ed2bae030896318462bac4b74c3b85d61bea61bc06112c6076431d4c318a321bea617c4fb0df5306e17b82ff05ae03625d9c0cd05f52bae3318aea974b01844b18b9d83b218e21b6c06312be021404180870b6e16e44ad836d1de52ae617283cb064d2936299894b95662dda2c2c2dd021a0d2c19540f1803603c20ecc06103b10de60f7863c84331c4474a405f80be04764a980630b4e257a02fc06112c6017c5f185251766148202fc58512de04745dc8087010a020c08e858512de252c209805f01e2007410c8378929701844b180a501422e721bcc05f05de0de4078458581060214043806312be165c4ad84fd0b0a252c49f8087010a020c52684131822221c5888a6492cf170c5c0494b974a0474030896312ce07fc42c850101c2252a4b3c11d069e))) (q (ReplayFast.packedGroup 6 0x3e62834d043022d24de0498936a0cf13f480c8520a0cb08ac19350638cc226b2830c4fd20322ad43e5905f81223eaa82eca2d134a23d44de505b8cc2266a82cd05513f1415e68f8a0ea0ab40bc51d4ea18ea63a82829c385072626ba828c10910793cee79d86faa09f0ef44e3504d8ac639ea825c063107a0cb281ac50b20690306060803ea09303444e7504793b2273c2d389c8a08b0ef44e95043835e410a7c6cf8d148d410e0d3858c9b37366c5004ff9984227647fc89cea08303ac7974a7f891629fa81fc9cf0b7e272a81ec337138940ee6f88d391e952f1616e8bc4a0730d9c1b08195029d40d637c832f00c640d402042a586ce0a941b1501f8e22407a81bc01502b2097e12f8070a06b1be4112832ea06727e44f88b8b13b940c66a3895c9a3f28142d389f0918b021c68f88c4817302e401f502f8b4e288a816c677056e19f2815ca0f13fe270c5cc899084bf1b3412f8678a053057c0444f7985d23de2813c749204b40842c45023840a0c2a810c4c30f95407e1c58366a03b0cc4196501b8a8a02e4464426784ce19e26eac15502be375403850198b1240342c74dd59baa022280bcfab062140565078a3b171627b2809c6f9065e0c9c1a58a9ca023282c512900316ed403e6c883eaa01b06ac7d54be195962f82805d0030e693f3e2c68617033e3f3a804c3bd13a1401e3cb8588a00b0ef44ec5003877a27520b2c01502c94006165821f057d3ffe00b88809ffb19ac4d34ffb8b7e2892265c5ef0d96132a7f2c2df1fc93fe65d889ca9fef27fc2748a0e8f030d243c04ff586961e027f9c1ad0352022417480c89fe328947f7c5bf14153fb600c8feb802e3f1a062c0c502c93fa617382e901193f9e1a089a69fcb37941884fd18a063f427f1c50b1a0200527f0c01509823a962858ea49fbf169c4fd4fdd893e0fdc2134fdb93ae270416983629fb30b74723832a917f009445f4e3185a638c27ebc0d113b52afe55f88ca928728044ed89c51326291c16989429fab2f944d74fd38a96112a7e7c4fd1f9e16327e8c5e900320054464444b8a862b5441e81130896010a7e7cfab0a413ee67dc8d389f9b0fd42294f9f95961df439a86ed13d23e7c51b4fcb8a12142c0464fc980323f1e00a88809f8b290c38a89d49f5702ec7d54d159a2a29027e1c5090a16022a7e0c06d00de0eca7dfc39313753ef61c988989f7714dc2294fb99b222b0a7dbc26503d93ed61e683cf002d3ebe7c88fae9f6724cc38a89d89f630af415a86789f5f3e6c5244f0787a63c1a7d6c00513a93eae0be81649f5303444ec4fa785a62dea07ac13f0282060407a4fa59446274c4de87a913153e8e06889d49f43272c27489c89f3f2e2c5054f899f1227da7cec5ef0b193e6e3868a409f331d5430a4f979492283c2df8a289f2b288c2df8a089f2731d45174f918e1a290a7c7c38714553e3650685bf144d3e2e10d81ec9f13169c5104f87874e01c27c2c4a3084d3e0e4ce8df49f03226c755887a91a301c424288d098e70b7c33c868d116637946394f7f835a069c1be4f7d85da0df2774c5091dd13d2e00b8f4a9ef7128c30e4ec785be3b1a55ac4fd156a1f2c2c74d4d8a4a032c6a64f678a82150c228810b10793d7e4ce8ab18aa239ea0a3c14715613d7622486589e8f1d3477a4f3b85d20b9c0c94f2787a6179c3a44d2f83560b941be8ceb051609ba621c5f50be6310c39f873b010e33fe2fa85f319fe08ac69782e71ec2196a697c22b065e3d7429f8d1e99ff0ba400a822b1a41310e62185f30bea33fc08982e9002a0f4474f4cff988617cc2fa8cff0e860f440434cff988617d436886c51a5e33fc4404c439e763c9c6214f3b80363d1c7af83d107a63cea7afcf4705d21d243278d209e4f3d9c3a48cc11ebe32c47b085491e4e1be4020832e9ecf0f441e9873d19fe3cec043808d1ece0c9432d4d898716172c6c483629ef30b9c0444f778a9a37d2547c6c3151d31662a68c589eeb087c1974f7387a20f4c00c4f71843e0cb27b7c60d0a3d3db62218a4e9ed70d3c7b24f6985ce086c4664f678032112c7934ed98d9e3b627b2c3d31ec704241964f61889e010a7afc1151e513d76466832f1a423ca47a6803e919b0f4c4664f5b87260f7a7acc34f009e04ea7abc45119460f1c1e480869eab07045154f5392be195a1bcc40306f13d4632d86bd0d7e005a7a7c88f10ae18227a6c44f0cb53d2e00a801911053d2626481b1057a005a069c1bd01a53d1e08985070a913d1636486c710790a4e37386df05260b3a7a1c7cd0f193d062fa811507a6023c658864f1e4e152428380889e7f12341364f3d85ba0d246594f3b889e114400a804299ff08a400b86cf19fd008600c8015002e008279cc22b11d2152279bc04b08e53cd616e834917c53cce03884250a3d083e035820e9e63194c11580a4994b0b3c6524f2f8ac61482796c203061d3cae11583d1064d3ca636786d110793c9e69785050a913c9635c82cb0dc52f462748bd09e4732343a186c110793c86111832a9b87370c2c54f1f89fa2ce46e1c58902b61214038417587261c34403889d11523af41ef8d0904fe32140ba8dc29e3b19fc146824e9e370f745b282f69e330d4c1a8804a9e2f153c56a4ce5874a339278ac56512d53c4e1a482dd1b153c461a1898c9cd7187473586149e1f2a0c10d80409e1b) (q (ReplayFast.packedGroup 6 0x229c3ce87f909ce2e9a8acc933139227dc4f883850b7e16b42d58c230d0a01fa819d05918aa40ca187c0f3061a0c3c7e09158a06715f46bd89d911e624d44b889ff146629245078f97200a187c7d984e91a7222a445387b90f3a1fe42d280610a560b6416d85a901f210e421d8b1d15561db43b482b90f861e341ea87a5070606241b2825b0f3135ee2be8933208e415c7c485a70b5a16ac50085bf070a308c342870900ff234c4a8805d10561e443f38b910f7a280482b85bf1a7222b43bf88ab10ae229c3fc88a90f720ef46bd845d0ae245944c0822f038218241f084d100fe0b1a6bdd057215640cc21a86f51af614ca8c1cbcf11170b74285850915062f0444540f3817605f407951818aba2f228bfc65f138d25ce524900512e545964ff8a01133627c48b28980a2fb03444e4517b8cce268a80acf97202945e60898e52a2ef27bc33689aca2eb27444dd8a3513ee28844c483bd1b9945ce6ac89d4a2e327ec5058499144945be3ab8ef48edf07cc3b75063a0c628d28b6ca291322270c8b5d0051b9945a605c88fca2cf0a3c148831090ef005443b51658b7e3ee257dc56f15f5434e4698951122a266c4d988f506660ef48694bc183c2010255dc435157511f6048806d08fa2f027e3c3d31e0e3dcc7e350cb85b2432a6b5cd6b14192cc65988724989f313c7f4806d0921458e51281c1131945861048780a2bf0ea4873515d87a21d228adc34312f5456614a915782fe01c28aac413172a37c23b7c3dd07be0a7c0c5876ea2a7045441e51519376187c4de4cfd8d9633f28a7c1cb0c2d29ae1448a6aa29b18943138765129e38a4295503784ce40dc045428d89160a3289cc745057a44e28a5c78505160eca896cedf011136ce35a86891b6644b436f51498b4e27e28a3c3d307a242a47f650b38e2242ca8a2cfb10cf2076431f5143947e45063a6912aa27f0f4c1e890a91c0d3a7e1728e9e9e470cec4834e9f87963c8c74f4877802e006443b513da11e290289dc9d31396271c7d08b8aa2730f4c4bb513787020cdc1698d4ca26b0f3446a808aa253221c5888eeb138e22143be88871622274c4d789cb22522992899c4fd0b163eac292513187a23022897c3cb181144b689585ef09c936ce0368db2a2571ad43a051298dda2e2a53fc48d14fd449e3a190a91e0d44962f58740917b142445e5123869623f2890c3cf1f6a006488fc01511354476083803e9b6712146d9511b81d6301288cc163011935e638a8d78a22f159c28f4c0589fa301288ac6990e49444e19b89bca2231c541de838105a61fea787c5031e1d443e28182dd1b1e16146ce85e90bda020a7c5c26b1f153c3e284850b1e1d07b613581eca21b06040c1830ca21731ac38f51098ace39ea883c68d21b144160b083c906f940e600482d903ae40e2881c3670776053a880c8b321c543fe175837aa1fb0ad41bb4bc18b122f042c650fb8e46356438f886f18d605fc55a8eb6a1f3006473250f7828a38c287ac381066e0f72879c9cf05a626e25f9c2e717e543c687188c8a1df34e44d7509b843e018a14dc68f053535f638685c30b8a16b46be8b9121361cca876c4fd0a3d43ae1cf820505be0c2a874ceeb13a9439e1028bc4a1cb39845c850e3a13e438687080169e7f007c79f50e18d72099a86fc8f92141437635c8016a1b7123414650d9890a391286bc89b0b4e224a7c5c2eb1f150a6e1cf82cd04c6081414d48d585d6235286ac1751d8b0efc76250d38fda05d25ddc05d0ece20ac52f84d1177543466c88d38a19f0f241e38e06a19b1a3424284df083e12a2865c2db129d431e04d809d07c53e1e06889d09c4700547114ce5a18e33947c350c9801e1c926bec5ad1af9431e1bb837502b62f2a733c7151ccd4316342839519b5430e2e185c514be16b43b34bcb84c601c21cbc8910efe0e5c5e54c0d85123032762c5b11d8907360cf817b82f60732789cf131f822f12860c341068625e23edc7db172942fe0738eb6a17b0da414a86910406003c242826ca17730844e450b98122177463b50b78d362ea285ac0f906550416082803e9b8b03bc2924c4982ee37123fdc7fb11520d843998257189142ce1c582d306c106f60de878aa15742ac4f650b189223a92857c15b076942b6200808aa15727742d389e29fc33f8476f50a98bde3142853c9ed086a283a782c3c91e09429601f832a857f0bac1be82bf02c2005a759c2ed1d653fc6172837a9f3f3fc47cf50a38a12162c2c4815b090201c2703c0151c0d295e35c8a56984f309c10650a1812e1522748c019107a3a4284fc48b0d6e19da84ec51f0a4a03b42bd509b8d5e1e5284cc90b127d425e4b4892d11d605d452050958a1200640b08590a1270e4c4e050859fca0b7c144908494b71ad452d508b8ea2422a848c9ed135619b4519508f9fbe2892846ca2f13d219b44d3508b8bde17c43a186c30031405e2f7907f003110362069016a1132b2c3be900b13de284451e8d9b171538be3688e2ea10f26cc0fb899aa10b37941ba508389d22e2a840c4bb09921b9253fc5091b5229fc8168018a0ff1d44646507d8b4e226a664c2eb199141ee0c280c8a0df0bac837507982c20df283bc4c5176d41d626284c90cb541ce1758fb720e3089c00b506f84d60df2836cffd147d41ae0b085dd0b193ede7db80169fff05847ff4f998bb6) (ReplayFast.packedGroup 6 0x2ac627d8ab091c308ac470510f8696443a89ac6cd2269407e169901e9f4f1c447d34ee38a023b8a8cac4fb18b13d7e2948f5ea32713f42c74e2d867638b2474c22b11d13eee2628fba9e5b0b847964d3d812634f27d9c7291f652a7629d8a9c8c1f0fdc30751438e2a450c52343bb877606ec5a45191813602741f2518f877e1abc39b518b947a197451a518391de24c451c89fd144e28344e08a471f1a13a416983810e2a0ef469c88a9114e1ee43ce87f9093218943138fdb0b521e946b38d6c9b2f1d346cb517780fe28fa84fc689213d45b62d38a44a28f02b415250d3944a169c52050bd8b4e270a852c2d30b4e0e047558a4492ff278c4d88d8512fd3a863488def8c72462c31d4db58d2242f431d4da5877a30846da8e3091db1be4285850911da2f040ff90a491db142454d4387a2ee28d203fc07f0eae356403f916f0eae0e1c391871f193e21bc0c1817f0c36136c63b438780fe1d5c3bb83870a0623b23bbc7571b2d0e1e03f875715de0e1a25bc6e919f213921c3c7570e3e23b4391886f0d4214240bf87050e0610ac2c68c770aea1ddc25f84b7049211ba18bc7bd029d01fe03f83870aaa1c242818316870f36941a6838696f7199c4d543879b4a0e1c3a88b7a870f0e1c6f7909700fe1c0c2ae88b91d232c9c6c489d922da27fa6c4cd8913f522e63a0874521521b0c45c4def9b4a01fc2818559062f150c18b86fa96f737bc4ec89ff1452270c5248fa9200a2dea6f7cda500fe37bc1a88c47964e311c0028d8913912c9e5938a009b4b01fc384855d1b4a140c16e90d29b4b01fc384855d1b4a3b745938d8922da27626c4c5a7139e36244c34b27964e29226d2c07f0a063a425e2c20917892eae27a8baa9af7080c6d2407f80fe3a846bd513b8eba2c926bdcd7b00fe0e1c3ae8c8b0e0615ac6c08a40a12f463c6c04d7b80fe35ec750c34d05ba300c8a34ddb959630d21bcc0d510621fb45cc837905fd36662b78bc882f7186c0bd858c9af701fc1c3875d1d4202c45778c8b0e0a0cc46c08d7b13a6239c494896513f226f451e835b131535ee4ea8d7b18a9360634486390c763f746c04d7b870a26344df82d316ba1fb45219003212d31564ee866713350d6e1de8d7a81631d7474c407f80fe28a41ad8a3b141e29244ff84e91f66401455d89ed230601fc4ff8a0f09d228ec514893511e627642be89c305a60d6c5248f971f66401469c88a9114e1ee43ce87f90b52018431286271c6202c46ed435b80fe2ba4520407fa0b20d6c6cc893318aa0e1c6a7807f139e272c4ed85bf20222acc89d407f870e31541ad8d4f1b3215f41a6870900fe42262d38a2480ff24cc4fa89f1140227741c283bd0b7e404455d9089114e1bd444b87f90b5a16ac1c6807e9a9f1a2431c863b1fba082c101826c86b731546cc9047070e24cc2be838501a242841ad81190e1246442d388df1242281487989b91456278c51286890c7644440f78d4ea3230e1449989f513e228044d983bd0b7e16b42d5807f16ee308c13c88a70ff242ca8c7c6890c7218ec7ee820703fe09b26cccc551b31353e21a84e90fda1ee43ce82fd210614c43128627019e066c6a74d9998be1d446cc518d84062a6a8c5cfdd230b40b40ec867ca3070d3416e8e19228d315662a903318aa0d3416e91479116434e187858a98ab411c62a80d11cca4286499907d2142169c6c4d0f3070a237c490895d1372362451550a18b4e261a83ec9f513e228044d98981077a36146c88b76a0670d646664e9193f63ba437d82e705d2226a732c35b19992e5e732801520f90e1e5cb8387146628ec7008e218ad640ca700c65f13d935ee1c282d31af52e5e1c3875d172e0e1c710875d06a238044e889970cda3a644e34e019c420d341c2871106a23a4485088e3124a25844818a071376268c27482d31c021fa43cd8f9315d228d48048d7aa1430e1c3ae87031c420d441c3856b0fa53a863ae8ea115d2451a819c75d09c61852748c9c913ee0d341a890d31d21388671083869d23280457489fa9c431d743824d89877a35ea6bec38d1c420d8a1c3c3870ea242a45499139070e3156574908e9173140c2ac8e91035206b48508590870f0e1c82c88b91452237c490895d13ea273c51583bd070a0d344dc90f301a235ec1ad898691730e1c45c89d913fe2924802834d13863ea45bdcdcd06b6264245cc8b90a060e1c1a685a716f6280245cc3870662416445c8a2911be24844ae8a2113ea273c5158e69140a187c1de84e9069a26e4879879d02e922e645c89d913fe28cc5248a0f1f2e187c2748d39114e35e41a689c291730d342d39184870f0e1c51488df124225744fa89cf14560e141de88b918aa26e48798d7b1bde261a6bdc33501aa0c8e191817491730e1c5118a2b1442187c5148e69139e27d44ae892111be28142748d7b137243cc6bc879d114e22747fc87071a7229942d890c50d5e174445c4d7ba3061c241c38a21144615c432f89e2870f0e1c8a48a3a870f35ec819838713b227fc52490051386373408f8990870f0e1c6bd85032066169c5bdc9331392234c4a8891513ee26cc16983bd0b1605145bd8d890ff21a0c34288a71afa34e26bdd059206635ec4ec89ff146629245078f971386187c8c4c4e9230f34e46bc88a6a30b0e1c49989c913ee27c44d982d3070a0ef430f8b771152)))) (q (q (ReplayFast.packedGroup 6 0x1d6489342458de61bac2ed85d90bba180c2db857d08b609144738965014e28f451d829d208a308c39a85af0b62229c58887f9071a42cc3c887dd04b909162be85b70c06176c22d86eb05de187c12284ed89da2f4484b90031416240c4f44bd1a012281c4f289038e6a2096559908289db28d484b8a42848b15f42db86030bb6116c2ec85dd0489004e2b58012848b15ac30f82ef0eba1c2c2768825048a1a043448c23148109162b5875d0e16138c43a86e90c76005c14782450419209630f8a3312c22494471835b120513b67a58a35148611ee344887487e7066c0ee85db0b6e0fcc4fc8a0913a6462451e43f3833607742ed85d90bba16dc27689cb1f4237c44ed89c90afa0fcc3ac917287e70a744a488cb121a27647d98d67138e10d48418bd1086e20ec3dc82d505ae22a42d7873507821dd452f88250eca11ec20283f29acf15ac4ec8fb30eba21d4340870b1a12225c565900b06a21a24425c9970cc22742276c19b03ba176c2db84ed0eb21c8c177871f05320eb40c182d30d163f144fd884b141613a43e48811210627a2425c56b1ce513b60cd81dd0bba17642ed85b705a6180c2be845b1096255450888d71232283c38a83bd070216bc2d88d391152229c3f6879d16221fe427784ed0a260e341b082fd0f1a075c3b44cd196ba264a425c4e905a6375c38887c90f3620fc4088897114e420c775903b0d02212c43ac75d09c621d2425cd3913dd1fee5ae898888b70b4c4a888d3140227fc1c08715077a308c69c849b114e2c443fc8d7c83bb066c2db857d08b61bac37886f30ff624a451189f911ce28244e9884b0702334451e90451a7216a445488a70f721fe424c852b06c60d841f88d670f4a07746b64cd18bde17c43a580a719a228b488f8a3699a329d463a484ba0b21fee30f87fb13a21ddc82347fb8ff6187c37886eb05de212c3bb875719163e1a425c2ef20fa03444258cd12142425c86950a19f1228ca425c2ef2142212a83ec9c913e227d450080d120fa0ef46688abb13b9447e34886cd1f621d0a3fdc7fb0be217bc89f911ea2871b9c64acc950dc144fe3a891278eee35647c9511f9f32444687c901d8b4e25da3fdc5f10bde187c4fd89f70e8e1fec67b445b8336116c50489f909d2274c2db901d230e28f282dc8a71a7140762f885ef13f2288c2d38a3b0e96029c53a8a369f330f4467b4747802a00643a34cf78ea21b0c3a14cd18ae2012469685ff035e0694668487f802a006400b887e8e8f005c44d445b8336116c3a389d90eae45ca3fdc6891f611d1e0cd874708b616dc3fd8cf71bae1d5c5774dd7941e46245244cf785de212c609c0d112e71d5c645484b92e628a23fdc19b0e8e116c2f785f10ea21fec3bb870506a6212a3fdc19b08b61d1c609879319ee1fec6eb4f7387a22a3a6ebc7d322f6279267bce011465304e3a885f10bde212c3a88851182635645174c139ab22fae33089a690cb0e041698b5d11ea25e2428c7511915212e1698a29132225dc1c08dd70d862faa372c2910dc91d1e22d874713fd1ff664580d08e8f1ddc3a389f68ff71d5c60947938ae2317a3a3c7571916416a22dc719208e16dc169871108b61d1c68f84e90f3a169c4548d3914551d1e38882d30b6e15f4500895113e227d44698d3918460ef424d85ad1152229c3ce8b110ff2139c27a8fa7071a05145c8858f0f7a13040a781890bfd116e84785ef0be2116c3a886b50e861d1c2748d1e8e8f1c44169879b0b4e225c87c8a65055e1a04370445b8ea21ad43a186b514ea449c7b9911e8337453403f8a390336116c30f874688b745340cd807f08b61d1e85b8a308bab229c610445ba29a066c03f89d7141a27f451c838105a613a43ad91430cbe1e6c4f587e909c62d7430a856d131d066e03f819b148a01fc51c8a3f0c4e189430f807f1462275c8a689fd126225b447786890baa291c88887ed08b616c41c082d30b5e07ea22dc68900fe275c8a685d5148e44443f689fd12da23bc498835b131e427c16982ef04e2239479f89a908b6425c37bc56d09c633da0fdcb910f1a1d8c3e680cf05f20bf419981fa8bab1a243aa86b50e8e1b7c33b914509c63f720cdc07f148a01fc4eb83810e2227f450684e905a61e6c44b871d09361a042d8879d1152453451c913f0336291c1de87fb147d066e1c0871109d20b4c3cd88970e3a126c2d887e916ba263c41f883b0f26219437b87fd0c0624c44b688ef0afa1ca47cc89eb086a420c298819b01f2175425a864d042a3814141838d18ca0edc80e45d58baa212c42887670eea0ee41c64f9989c615b47cc513f8e2224c44b688ef0d0a28fc3b3913f148e308469c86af0ba210dc52f513f8d6a1d5489f8746a29b01fc51389fd0b4e01fc1778a450afa01fc4eb9183228245da892c6f1229935863898d609117140c4454fd1803645e26a3c5ed1fa133fe1e88cfe9a5f06c46974c4f9ef2313a690c2e91a412dd6362912500ca2dd43a085f51a8d465e3ad8ef49a8f020c32d8087056a19fc7d884a11ac5074e19a81d285eb12d417a4bbb9a8e2eea3fdc7150ff5321604e8c849baf0cd46eb4437887610da6d2c7151b4945e61749178889713ec2254fd389f63f4a67fc6d119fd34be0478d2e99c70b7c6714c4f85ca313a842c06f210940d628490349f6f0bac7db4afd8e262bf27accf590279) (q (ReplayFast.packedGroup 6 0x25da06bc23511522274118819b09da26e437e812d06e2035c515864d14520de453240d792ba248446f86fd025a0dc406b87310e661c1c2db83b7077e297c172877714523b7c68485b109361a043b382712146289444986fb1c8a161c83748139ce209ba276c6fd025a066c276864d0462169c6b344ed846a22a40cd86fd025a13b44e285bf17621cdc4e189bf076e1a441728caf19ca2a2c86c887c89db066c4318231046a22a42768777102e2ec45bd44ed846208d40cd86fd025a19c445484ed1026205e2d38a48902716fc5d887310e6e3e6c4c883b70d12427c52b8cf712ee03e45dd44ed89da2ec45e346718eee066a1bcc681144a304c67e8cb921f108d6118819b046a26e43bb90bc846b35b4118819b10c60de440b819b046219c433384e9168218ac3bb84e90f72292c4188b2906661fb43db80611f2e264481580fb07d203540e085a50822049c40982350ec60b545ed43798726169c4d083330cce278c70c8379130d218e0cd86fd10c604b2338c671102f1ddc514467189d22d0431586fd0eee1ee441884e91f2e40ac5c583e90b4a19c4208881710cd218e1a8870910c615c44768c4a9adb08c40cd86fd025a19346b385a720fe1d4485488b521f1359e83f8751215225dc2f891391525353e4f48667134d2d063bb87b916812eee0b087a49683386480a48b58be20f3c3a242318dfa04b40cd823113f1218e62583511e1d19363a58efe846326cc4fa877713fe2d04500870d0b7e08c444e88a91a121a044fd8a7f120632bc86b423184621aac4fd8689213e295c33b86790e8e12b622d850b189508c643187b90fda27d45a08a010b7e1ddc4ff8393122a25444698bb1114e22ac4568b1110ae1dfc68485ad0b56353c4cd83330cce277470c89810382395c45a8d050c122ef4161823107822eec89284ad0c99353e3bb89ff168228045d888a71622342434089fb14fe32bc31d81ff11352d0683f875121522d043a385f10e89347e0dd860899ef04846f98dd299730f3c65c4c1398260bb40b18ebe99730584837808f0be244b462bc48d2129304e3668269226a2f46246867e96830f34890419b8dfa04b40cd85158eae339a0cdc19b0a2a024c04886fd025a0b947f08b41148114560cd85150126024437e812d0b4e0b947f08a251683122c35b8a8b1532023228ac19b0dfa04b44fd848b0d6e0b9454c8a8b1d4a02320cdc19b0dfa04b428a85ff126e06ac0d781b10f49252e1768ceb1ce22e7406447a585ca0ca45a0832e8a2b145423d89b28a2b066c37e812d0f4a292451985151f360b945458edf112a3c1446a894b20dd14564ff8a291f2e16a451d8a490dfa04b41728edf0a2a22a452089031516225228acedf13fe1694172861f141e13a44b8893511e620c43f687b91cc61e74030852b05ae03e421c8763172209c485188951e0a0ca419883531da614548154bc786a633344f647a58f4a1bf409685a705ca28945458edf21ae09ac782837d11aa252e0b090dc92071cd439883b70d5623523d2c19b1f1e1c3437e812d13e227d44fd82e515161e944538b1114ca1a0476f90d721c609ac88247a58e1a2ddc5d883b70d563b7c46a889a89db38644f7419b8dfa04b483f87512152066c2f8901712ee005400b90d6893305842c5445b891a09ac044419b8ea241fc3a28ae91f6a0f3c7e4405f833626bc03f845b0bb2017c6a789d488b701fc2ec89d313a245fc02fc75d0ad6138c385805f1ced096e2b58708833744ec0cd42458e221c54524419b80fe176c2ec85dd0b6e26f44d98413138a1c540cd861f22a2116c4df419b80fe176c4e285dd0bb2104c14e89b5137a16dc4d984e9128a231c87788a90f72420c4d88e1912f61c543dc879d0a563bb4865412d825a289c0cd89c113ae28e44fe824509da28345238f8d147227f42748715077a34e445388a90f7214ac51384990b5222b43bf857d08721fe44fe84e9126225b447785a5107e0b6c16c87630ed22e443e083830f4a0d94139825b07c206ec4a744ed8c3e28c451f8db522d90916096819b138209147a38a44848b04b44fe85a7144d07ee0d88b1c825b01fc2db819b025a288c4fc8a0913a626f40fd8937147a327469c88a90f722f1c24c41fb93f2288c4de85a714761d2c65c8a36825b066c09689af22de411a096c19b03f601fc122812d22de304a096c937193a16dc23d8b1d01f206bc41e84bb099204b45078a29149240140308715129504b658e8be905ba0d3468f84ed2156197c38490a10aea35ec096822d04123fd2276c4e901f21c242b8852f1c8e20ec0f08b11045a3bac11d8e8488f742f44dc424580fe17c42f782451f3220f40318aaa848b104c62b8cf683f7066c4d981fb22de27d403f824513ee27ec6a78689213e18e431d8b230bfe108420b8203041645940d781a5011201c41ac857101ba04f2122c9ff140227d42be862b22b22c2a0fdc07f0be217bc3a3834d07a221cc7e18bce833707740cd82450bb6275c4fe8a0d09d228e42db847b0c3e18943138a31216e291c1de838105a624c44b688ef148a308c69c849b0b6222a445387ed16221fe41c681fa88f7461c52343f3869e3dc2122c1dd13fa289c4eb857d05de460c2d38a450e9a356451f41dd833616dc0ee85dd0bb2176c1f986eb048a274c6f8861f13a227544e482ef08b711ec2764245848a) (ReplayFast.packedGroup 6 0xd441a68165195e252c66d41659dba36cc27e89690f2e2cec80385ef0be23f3463b806d2326419c0b287011e0531de2148e2f1dd925a61a6835106a636cc876870118ee3c0c26785f112d13c0e1e88f029b671d446d94f0f866625e2267c4fd099d3bb62f785f1003100f600a8019007906060e781810a4122f645e90bf011536ce6458eed15d2176c7868db303b93bfe3cb867e9ddb3bb42f784fd0e82130c2c44eed9f323f1c3a2908b0be23faa772d05d13a531de2f78b72929710746d148b588a6257a368ca9b1b46083403784268b0f088c1a8896f196505ee03f822702f602442f883cf02c222d4665874b0b0e0bac63b458782c217c42c385090b151b2635d808682f7089c03f82e50796252c368801d02c63b7c0bd83770bde3b9411a874b1e56304c1a686c892970f2c65882291e52194a368c22700fe252c2f782350da238d2769c063008622061b688809d671b440458ea588861942739d10d039d2c1e1e68cc09297089c03f8cdb11a235f4660801891a31b3c22686508d93340c858460b811e022417688128a2b2c1c00b4227844e01fc7428515160e005c0d881af1961145603f82271d0a14546c488b70c161acc6bf8afb11a2056c4a58d7d0d92021a305c07f044e34bc7428d7d0c16336c00a8db502f5182e742801d003239cc35f8dd70eba182c3734e85898a13243284e738bfe3d844af494b9296336c6f9c48d1b51252e0d781b11295204e409837c8d931b24134867f02f612340214dd785620ab4329460b8c1618443814db585660adc3294afb84c61a3c33c422780fe36d457d82269a0701b46814db580fe362411386bd112619442c8844d2231089e113807f079235f26c4c5090a16336a6bec95f01062a5432942279dbe01fc11386bd0fa6194422682290119089e28a807f1afa0bac5838227002e1acc0b08c779ce20ddc1be81e71b1201b463b4d8997d20ed26becedf00fe336c28485890b1605844af83fb008535b626184bf176d336e02080430cad2e1e00c801717c52bee11487d2918b3d4c46242278ca6089c0f39079010d2bde1a88d0692bf195c4af86509127130c25f86508fa7194c26386568d530f3c1e6823480ff035c02f85d7128e01fa15fc8b30cf50a4617582bf06ea0df414890ae80bf035c058805e88b7418c51e442d8cc226aa0bdc2ed170d017e06b86fd02f6017a0eec7d303ba27920bdc0d70eba116c0bd41dda2f628b20bdc17b01ae1d740ee82b7057a0aec57d41dd82f60f1c0ee42c98e1a1cd457b8cda83bb35b406b875d03ba182c38141dd82f6024c22c80d71dee07743ae86e70dbe0aac164842d1cfa1aa444984a1094e0dd475986f905d642b2216c68d116610b40ad8f7d1af92bee1728afb065e02841be4d6d82f635b406b4d7d91aa22f40454d6d811e3bdc3ae82e515f60f1c76f8117065e0acc156837506fa1b840ad889288b7035c57d834d1116312a0bdc0d703ba35b40bd85d90bba388c43b8661014d05ee06b8ef703ba35b46be875d08b605ec4b44d818cda26aa6becc0301ad0a1e167828705220dd26b6c0d71acf1d746454d47803e368a0eec0d70eba2bec6458b251b0207742ec85dd1fda0f1c6258a9d2069077606b875d19162bec77b845b03ba024c0bdc4db0526130c0bd4cf7851e20ca0eec0d71dee116c3ae8c8b164a360457d81dd078e3c147e441dd9dbe312c08b903480bf077402f4ce584c623c433e4cbb917218e4250807098af06441ef48b98c7a0a5c31c45fd8bfa058476f906f011117f6047809118ad116e0b0808f05ca0f243d2837d1ce23b7c1bb8109214641a4044845b03ce42e45f4806d0769035e06b85fd0bd61d4445c870296832d04517496990fe388c33688768f1723ac49689690f15311e471892512c21e2a5f1c043007e15223b7ce310ede0d82431c10d06a6218c6ce4bc787aa412a5bdc2cb043e094a433ca3b0cbe28ca2fec5fd01ae219c03f85ed0bd20d345e385390e1117f643380d716f617f4672908f1f5117f65f1886701ae1d5c4b98b010bfa1f4c8ba4b7b81ae219c03f8c4716f63ea482485a722f9311e3ab8d5897c7035c433807f0bda1ddc65d8ce51f522f8c70c8c4697c7219c7d480d7009e36242ae8be299cb46047484cbb8a06425c0dc8689195e156420b90f0997343f41bd4c8f8dd21b7c15882ce98e70e045ae4beb87d625ea5e3cbc715552f8e887810d06a63f4407a4bd18ab225aa5e3c08316392eee4e3866d132d2dee2f685e906a225ac29c909b06560cb417382e907aa0ad415e8bd101152d065f58a36951717a42f680171a8d23b617283c717c5228e1e383c900c60caa449c299076921f608688a290cf251c06b486381060caa338c03f00820caa326c41b0c7108de2458fcb0b1d035e11b89fb01ae45bc86982378dfa04b406b823705be09ac3268c730d6e005c0b0837b220e3792326c6b904d231ca11bc6fd025a035c16f8caf151608da2c3c5f1225913b634e8cba895b01ac105883286f337a434e8cf084630b7c6f28de9061a082c074807083371a445c440d781ae19c482b40d78336035c3bb905881af066c37e812d01ae08c43558a250d12427c31d8a570cee19e487c828902c2116c468850b05da126467581af20f508d6031883d191d08c611885a70dfa04b40cd80d70eee1aac5208689213e295c33b8679095a))) (q (ReplayFast.packedGroup 6 0xd487c85eb004200f43a385b7046a37c47a3841305a6223419b8381110e221444883bb1d562d7c3be877f05f2374c72080cf0876305c07f83b90f5a09ec6df487f88262b6471143af818a0eba40fc06306da3fb21d7ceed0be217bc00a80171da503161d780c5007a21fc03f44cf8072305a0b2c65d13ed031601e85eb189e415c01e85eb117a313c1d78c13025a316482c80c50dfe198c3328337099e23744d840c5807a16dc2f583af182622f40968c4f0bde17c462c83d120b2411c2748887110a03140b2877d1ba603e481a86650c8e319c2d3881f179e42944e14c67945239a44d0883f05a2401a62cc03d0b6e17ac1d78c13025a0f444fa89f90cc6197433289dd13ee266c3448a771e6a3c944c089b3099a30440e08f4e989f0ebc4efc74d1ab122f61d7887f8d9a38d2267cbd5099e169c40fc9ab14ee2642267c9a114ee261a1d7c03d1ee644f214ec66313bd0746511866313c50596442877d21562e2c82c413b9fc23ed2062c8850efa390482b40679b62268a01ec29d007a176c3aa8cb4807b13f4062803d0d6a37540338a67053a0744884887b1fc6005c77481651c0e20f40218ac900423ca44bb884f006a200487c8343075e070437f888711222c443bf813b1be23bac2d6881f0b562ef43b383b91c51074627e80c514ce019c01e86b51baa104c794897702ca381c2c58145111a221c3fc813b1be2319c7d3413b818a00f482e8f1e80cf00f489880c4807b17c42f785eb0b6e059414e80c50d6a13f403381d118f63bb4043883d21f2005c01e8d0f075e21ec0768567030204ea1d7c017007a021c053834303821bfc44788570c12133423784230cba21da148c2c107c9074627e8067053a03145c681d1082a24ac04541d189fa2e3460985eb053a149485f88bd20323acc7e5406783a20a742678415084605942f885ef018a31ec00a801700ce21da12fc6dd055619e20e8c5f1053a03142678415189e07447948291075e13f412f887f206d097e14e80c5219a097a627cee32236440404544cf852205942f885ef09fa133c83d8c7a899f0a7406290cd099e097e459825e90ff056471344cf818a0a4427e8525203203942469036852317c42f7887f018b13f45e784cf052213f481280c4980b086c19746238092188a062c4cf1ffe41847948d15053a10542118165052213f42c4858b0f960514048809309b2316460280a1189e409c1db8ddf1b2a352c83e888711221dfc062806b1cfa0564371808d05820b3c10d832b06623c5c4df4d4b88463b646a585209b2b36545134d4b9a8236ac443889116221dfc6a586810e3602546944ddf9bbe2912602c29d099e3ffc8308c049fff0a742678415052213f484d90210d861b042c88edf1ffd426e1488a72a12f28cc845c65d147541f637f91131f3641a632e89ba9db3088c76c50678352162a6cad0931b2a263a7cdc65d1822262275bc6c322b919567708a3e899f133c148ccaf15da17c42f78fed0caa0a7420a808b0bd60a44497822587a20894173832e8523195414e84150116325c2b390670d8617bc79483cd04ca08941484a77869e01245bd4655853a059427e851f0caa3adc2b38a7702fa2a247cd5039809239da81bcbef0115133e267829c843328ec4de821913a5401e1e88f749bbf377c4e144cf89fa445c2674fcb87f6343a705c4430801195627e851f0caa3ada52dcafb1e3d0a7614e90690d6a382c8038fcb0d12427c0dc8cef0c7619e452d8b39206e0762803c4fd1ba93f2e705829d1f95375677485890b1612140aa88b31ba93f2e27e900722653ed64f386691459382e834829d225d314e554863892cb197c51048cf8dea0d8a14ec16520d217bc2ed86b518a60a7463d8a3913d6199c32f89a914620b2c3448d9f0dc50a76834829d119e23767f086630cca1a245918998919f0a748348c5313ce19bc33489a50f3e28b243fcc1304690a7683485ef0bb6314c79485eb08b217c42db8fcb11ba25947da887f0afa0a7433188cf129a277c4f189b1138e223419b838105a6221c4429129077616b45af87f90efa2e5417c85ab0506382c3c887730fba1f0c707814f203d3ed633189ec92cb15f4473892912ca279c5048a23137a28ec4e98fb5014e41f444687110d02221c44285ad21c62d7c3fc877d01162e5419c85ab01520a0c5c887bd20721d8a46eca7f11ba1a047f0907d937a28ec894888ca0f737c489b84129f9717c42f78c131f9541e61a58328a0d3059451f8c53146e418e33189e89b2b27047ed8d951a0941761e582e514e639c436186c102c208d2825c04f02713c5e78b8f038e360f726efcf031bbe22327f0c65d1fc1412635380710e4a0a5431d5017946e405632e8a2e9fd7197451b4fe18cc627927e5c0a710ff198c43f4fc9859a095414b86e29f870d5474a4fb5937a0e2c51d4f9b947e275489b89be9f1f0f4c0434f87945227643d489c29ee319a45174c5389fa3dc462986fa9efb1aec3a44f718be217bc35d8f539c6a021a6a5ceeb1a953ca63a690fa9e2f2c443fc8a651e0738c44ec4db38cd219ac4cc41659e1a059254fc44308d905966d984fd02ca17ac54f8f1708a2113c7818f290df60c846654f298b1212442c5806d11f13c0e6d985eb1e2e113c2a784fd18763b7c4644e2f8442196263bc1c1131125a635d8a9282cb13f46d98bef1dba) (q (ReplayFast.packedGroup 6 0x2f1c1728f21014e197443b888d08260e8c5e24bad918a2eb47034db18e5220f4031903b08121cda42dc019002e00542db85bf0b76216a58cc8c51b3e381a3c1c7830e452b6e1698b18919318842e38ada918b23144648d918eba2cba464c015002e006446288c90bf236445748fec9b23371443d90f90382005400b8019118a2324010883d00c62aac20983351e9636c41a88dd51b2222540c9832f19ce0f52464c54f119136463868d909bab36c41a890f91e96371443d81c1118a20f40318aab08260cd400c8017002a1d5c380897711921c340108d91800a21a4172832f076e2ddc6c88f5a918b006400b8015113623143ab875d2221231600b8019002a010c462807f12b6005c00c80151baa226a6efc56b15cd37562ce88951ab23fb26e2c3531dba36c600c8017002a19c41728bc6919313ec4644d9f8dfe0d046cdc3370be1365677b886897c7006400b80150e6a2ddc57e85b710b7008442d850317c52d3e2a98b4e9a17158c6854817902e2802661c2dd1d2930968a18c250525041e08581070a2a00fa64accc31bae1afc64a4d898a7e06bc4af4d2186b20b745f88d9d034639ca68cc04b08e9336e527844f04461f4c5bc8d2119b60b9c6588d1922a5357e73b8d2d0c29352e26384729a03256401e897499fb102c3434ca78ac237ea612c4e500de0b3a5d1c503184923fe6b18676861f32ac41e404185ba0c3c599834d03f60c3c47088ff1616153c5a18dd117463b7416e913b1cba34cc4978937194e25bc1148bfb0081329e16e834d17d22c7411480f911fa032c65387b315961df4398853319f31aac6694ca799f233f42cb8991194e26aa67ec9a1194e261a67cc985133e329e19f8ca6926f349c524492f940a283c2cb8a0291c30b742c3430f869a2e8c585913b172e0c3c2ae9033179e222e2848d8904523bca187d13b069a2e8c5cb817b1dba0b7458581fb061e222c67c8937125e14e42f688e1065524de89d834d05ba2e8c5cb817b061e222c2c5492f85ba0d3449b8c9d17d22c741149169003a24ba67ccf210b16163c29c84c1150530966bf844f1afe2e3461280429997281427489f4996b16fc5bb8ab31c812ffe6cd803d170b2ffc53589f0851b16744fd41fb83f60d346bd41fb996a0074592875d19962c2c1a682dd0b0e07ec3288653170a113c1fa844d045615d40278639051a071446041fb964a1d7465a86d303f52ffe5358bfe999732d42568879083a13fc6e28070996b32d45924cc39bae2c0a65ac75d0eae336c49582e30df6142c5cb4b9d81260b3a20dc6510d7a257a0fdc6390d7e1af459184ad082e106c00c804f00e22c2c1a682dd221a32d45ce8b05022a07ea65ac1091969071608481c5196b03a409c4c838a3214747f94b9d980e105c2ba4a5d872629720e7ce71173a0dda0cfc183033e073a629c54f12d5313e3898a189857408c0384c17841601c25d9c4230aca149c065863d03de0bfa5cbc2751abd0c8e1c98322970f107c2934ac9912612420dec3dd07be0b0c0de4a83835e17e240ec775103a13a46e9852b182e002c21e446f8886105c23745ff8cba27e22fcc5f9007a17fa535c4eb09d2280a533ca3b1466258e32e8a44919b07f410d8250916b0cf416b8bb2910713fc280888288d721fc31c8093056211ac36f487f8c7233e4374846b88d6367a3a3c2df061a37a4077829700e1176e39186d30e4904b63ad8cb4818b29ac79f403d818a04b401e85db22551b2e34789170dc11a7e105863a8bfb135c66745f1907a018c43f44cb99960f446a540c5825a42a409684cb018a3fb2265c03d0bb604b41e88744825b1d5401e40c58be2320a01ec0c5025a00f44b4807e851b006445a421987f6114a0afc8110a6104b6096828d02be140c533415f82be1d1c703812d04320a3222bcf4111990a3651f815f825a140c062815f1cea330c1468c2b1591103634f86e2851b031428184bf0b1108661e986b51985057e0628747025a140c146840d19861d1422b86d3022a2b242a1821918a61104231858b1ef219040af8bc1065d086609680c50e8e140c14681151592103422b803d0432132c220858b02be010c7b48ee0899705947f0905482cb05944fc4457818a04b43a38503051a3df4206c50320cd0a3600a8b868433031476b412d807a313c2fe8219025a1b141468c4f0bfa031401e8219025a1d1c6a542198bfa313c3a380c51b2a2e5c365848b0e823ba47f4909f051a34042858f1d19fa103434086dd0db6132c22b821912c61bfc4438b11212e3bac6044963866235044b18a82981319744e84219a2260862206c48b0d96024433f8a6703b2142c206428d89162a5c1468db0972f03143a38c4f007a36546048ee91e0e0f4c5cb8976881b10347ce4db1849e194a6cacc4f018a45023edc7db0dfd352e66586c51f1d17f66278747018a0f2c76785fd046934560a783669a1f0cdc4df4c7b944619745104c4f989e00f489e4c679336316616e8fc2989f1d1c0628ed7150e3f1a144c28904dd304e10483550615220621d8880974f0b740849078917b00ec01c8ed1123122062de8e408e8f031475b45ef870a2e9a2f5c1b913a90ebe419820700e1031601e85ef0be203147768063002a005c02183af110201fa1d7c5f10bde031487c803d0e8e407406285ef0be20ebc0538c7b002e3bb400a884f1002) (ReplayFast.packedGroup 6 0x1cd25f5c331115a1dfc5f58db7177625fc33689791b0a26826dbca211b6e27425f5c9b917d626ba064c0c901112b3e40f8acf00292a3e54785e71dad39ce2dd8a249c5300542fc86c31525025651b8e29137602544e84e299c4e38a4734c661132d38a64df809585a6025267dccfb150d184e4ed82d31389043e64486bb188a184c00a81b10e8500fe087803e9c4f275438b8a1890ff1d5c38f446b90fe11ac31d4d838ab211246c184c91225356e6ad8e9c98fb171c69c4aeb95d629d463e80149aa326d46a885bf007a2712711c01f2319381e0d885f888d711ac6f8c28f059d37a616786e285c70b8417180889bab03a41a5830c81c7038c0444b219642323a6e2c4611f09179e2f285e69b6334bc2fc4d9f8a1a30ea1acc3591d11366e07c88c89a4f13242fc4883982e0c2a2f3c5e700290bb617680888f9313140d7801482bf057c3e447f1869e3d8a3f5c01f1de50a8678a89ef054228d436e865f14791b764228a428543322c3ae89730a1e0d4438487eb02323c5402683350542095436e863a854328ac5248f1513de07fc2d685ab110628ac0e08a49072625d449c88f71a4e366c3f88b5f0fda215c402889d1c1234141f282a11896276c6e785cb0f2a2ef45c84d9b83de13f45508c4b13b5036e1358639196e183c72240ab824a049c05580da9a8f1f4c32b8ef31f9a351a5e0c01f00362f0431d46b98d6e1ae400a4d958a0e1bea0d1c1a303420cba6c5c2df06f532de33c84c30cf931e627d8bce8a0f141c282808898df0e4c7784c5b878e3b0261fc09101260f525ffc5f500292f8e3458a1881cb03940444bd79dd23b7c0444bc798de073a5d6c63d0c76129c6c54af18a122bc25d2c26b21fd2c6635783c30e652b9e28084ff1dde0222542c443082a11b24bbc44f127715042ef89138a8a36242a048c58342185a105c63b0c72082c2128070913703bc29048959d0a257a43dc6f9127521de2508d6310ed02367b0865b011a020a285c50b0a120222204cd370e6102360d88c78811713c4204408981120234045801490ef19cc32848698a4e149427d857a90cb1acc34686e310b7127433b484f82aa163a422c2231ca120f64fe859d1435207e35f86bd00291fee48785488f9f171c50e476186963672396c55f1be91b2634d8b228be33b6c55986208813171c3e78eda8753072430b43a587a20f4c76c8014858b01246c7810d17ae06945d2423596f2336c1118a4f152a06b4195844f1ef107ae39882a90e69066e00a85e51509064e2aa8cb6831b0f4c00a409597fe1e6c3f482ef07020bdc04a8865210d029e0f5899e812b1fec4fb40638eae00b2021c51f0a42129c4a9402d87461c8a010cef307fa195a00cc5bb1a71005e1d48720802b00847a5801700320054021802d103e029a010c02d014e2314703801700320054021883d00c600844bb870d1b3e221456582c50129008601680a7002e006400a804300c60b140c988771fda231470380211c460d040c688851596006400b8015184221a40cd8b93041a0e941b44193918a381c010866b1c45063646286ff1c0d02566108733081221a201ac55f15cd00b60108e23118a19947034021802e006400a804300c6195c053872d03261b2404a8f4b0032005c00a802d118a381c37f88910efe221c5af827b0ff20bbc01e895b045e00d401084f1046a21a48aa8717070238c441f82f9015a1d82010c6c9118a381c39686ff11221dfc00b8019002a17c444d8193012a3d2c021883d00422be40c690f910f607043d48f5b10d23be444a46c9845e23146cd8e068ce307cc688883e8be302547a5803d12b613ac4628e07032608bc00c8017002a00d441e8063046a21a42f88ad90e2e0cdc01683810dfe221c4488b5f107e1dfc8aa82f904f61b240678844832702547a5803d12b6006400b8015032625dc338859d113519c60c98977012a3d2c3388021007a005c00c8015107a2be44894193812a3d2c11a88c5076e02547a5822f1c0e20f400c801700c60054434832d0be20cbc1a7802d0702064a338c22f0be202547a5801700320054338823510d11e0e3c1871e8ce302547a58019002e005401688c51c0e19c444a83b7107a018c1c0832d065e0d3c0c9c1931f0119c604a8f4b007a256c27883b7045e23147038019002e005401a883d00c61c3c6cf888716222d7c3388869070a3bac1968ad90be20cc41a79155005a21ec141883f1cae1b24422c761014d19c604a82351e95025600c8017002a20f4031867101292006422849b172216cc1418ef088f313c42e3814d08f214aa04ac019002e005401a8801109e23147038b19169602544bb872b0e5b08bc2f8472b866e05d2338c3b7077a316c434409596322214565867121f2006400b80150e5a0254355872a8e5b0ef46ca40958ce243e458c88910efe23147038fed0d16465c20983370eb61c9c370837f01291cae00c8017002a30846ca4671918a381c6cf8bad1fda005400b801910b61cb44428acb0e521cac81d8bc711221dfc44788570d560b94345867106620d3c43d81c107c617ec3044bad910a2b2c3948bad0e57216c4428acb0e562f8a5e3c885159625dc3868bc717c71cbc5f14bc78e1a22145658729175b20f4031903b08121cd242dc8c51c0e216c5d689770e1a30fc6cf4bad90b636c44548b4b118a381c394883d175a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x28ba7c0c6ab11913de601e807f008205ec1138f7381a2043a7b6c81f1c72044a7b4c34f1ed1225652a85450a82042c44a4a5594aa141a083c44f08a2041a7b4c10d149e3c8422780e69e7f28bc342878a862717441894d4f934e3cfc1988341066628fc4df8041199a353c51b4f3f934e0cfc4c64f1d89b21b7a060c0c1034e006a060c0c1034e0072774c54b08a21502734c0af111135663ad8d589c0f25bc1934a538aae294a6e5c5cd07821cd2596c8e11659360e1a8823496eb0edc66d406596ea019268fc88b0d1224cc062863a99fb13047034c3183de2ff236dcb7d0db611d25adcae71be90846108858717dd2aae1a682dd04520c9c55585eb835a045a087c10f139236442f54a8b971a02222f5c9cf012a27642cb89cd0bd6010408789c916b6153c63f8d1b011a372c545822b1ca241825adc5eb021e27244e7809513b2165c4e684fd13aa24cc774848d1d0a36a42fc475983c20832087c50f021e180c04a90468d9b171468f41938a06339a087c9cf2276043a08ec517023a048a087c9cf0bd6043c4e58555032614144ec859d139a2d6c2f58113022a08a43298f4513a9043e552856f01621b3461889d90eb21c141a887591e3a043a618c97d135e0cd402689c709d217ac4658949121a16742d885af139a00f44ed888b186222740ba8d091b063b143c8890b10d620b467e8b989b0700f44ed8d090d0209c44ea8f3f126530c64d785eb0fda30c46c18c6e986326bc41887ed173231bc20181ef0c7a3f5207ac55d01e917ae2f58f689097107477945eb9862265c4e985eb0cce271a2f5c84b084617aa618c84b12d630c4073841d0bd530c642589d50d1230c431c484b93a639a44e8884b0aca45fa425c96b1096274a734c9c900fe27347348593139d39a64e989d122fe15ac4e8896b1cd13da604a89d900fe27347b1c59d13913c766c689d48d9b3d3c3668e279e3a389a7a7c9d9048a00f448d46cd9e9e1b344ed4f4f9e9e35627b0c669138d3d3e3ad8fb29e97088c174832e896b12d415187949e930b8c1884f418a0e1614783821f121d3ce62ac8b0a9dfb3bf41018166969f178c0858b4e9e531abc7944ca9878232a2794c3bf0e653c7601e8fc49e2f0d3c2ad82c48e9f0b5c06782fa8d9b1d3c0cdc19b0d99054601f815101913c3e2b185211d1e0382783c5571b1d35260b386fa837b0cfc0de42f59a920bd22f7c7110bdd03d604680f4995f1c646574ed382ce3b4a526c5bf14993bce07386fa8ff7141c3fd4b198e2a2c62637c33518dd222e281888a85631b14052425f8562097a43ec2e710f9182e0ae860a9bab141c80d497785ba3752282c50512ed0dce1b982ec98b70b9462d476185ba1d82280c6c50ced0ba67b680e682cf13fc17440e785ce059a044c0e70111055e0ab808882a30544044415d82ba0222089c1130111037606e808881c3038404440df81be02220b1c163011102f605e8088818f031c04440bf817e0222174c501011102ee05d808882cf0ba404440c381860222054c0a90111007600e81668037006c0b341178036045a778c981130a16744c84eed836a185a771c093011e17e4898446581d6119252cc04914b13b7e50e8a290b72283a76cc55512d53b4e36883f91b453b4651481c11321252e174894b01113b3e5c589e09d83054c8374a759d82066e53a83d303353b063a986cd8e8a1d0c36685e6925724ac5fd8088995f3bac8234933995e2fbc0444927924e2fcc044415982b20222122c2451266276275bcd4120a6226253ec4e914fa1bfa759d06f1e922a6274cc2ed0df539d62458f049a4313a44854cf38b5e0e4c448877f110e2d7c5a590d50f2a2ef43e2880103850bb617582ec953f105c54f4a95802a1b1c052477b8aa61dea07ac10d06a6013c7e88d2101e920962e388251db5218e0768ff48ed705d41c98cf2811b0d4c086808d0df21dac283408d86a615746c78a53011a249c73a408d8aba294c2288d8f0362218c54a82e705d20232748cd7d0fa63a141928f389ceb3d8429f8cb09cb306c46be4d8383de396267dcbb917bb25ac2b2804d0a9e37f23f8c81f0cb108461a88210844f01fc5bc8bdd00fe00f411386bf103e00f411185870fe232748334ce79b062dc25eec07f19ce33ec2818b2d86a22f745f7804d042339641088b2c99f7339c03f8cfb009a37f61a882231cb22cb43f58211851e084267dc09519ce00f411380b11d21339e470807e98a315ac0264c4f84461962626c185052a0c241d64beb879e00525ddcd0d14812d966278a42951f2a9c27d8503012a2e5a2c3c6f90b0d25ce4b98f0f12f525ce19a833f132921fe2f98c5090b3032c8b0406580ca1b1462681b10bf241dc42c47779bfa063454747578e46442c290457191ea2d946c2410f9776274204ac75710fe1a2c6738ef512e633ec74c8e7512e61d5c77a870510fe1c0c67d85710ab22fac1988ce70d461a2c3bb8a43007a322471382cf021e3e4c04a4e7d9bfa2a3c644818c9ceb3eb44df4cfb92e621fc345877721192fae3ab87030e0a25cc43f872306fe3bd4673868b0eee43ec2a785650ac215a467d900317d536de1de89cc99f725cc3ab887f0e0615842b286a30eee36dc67d8a349b6f36dc4d68cfb99120b3c67d8c250d7607726dbc6610cda27bc4f38c890d7631147428c2497d71ca46998beb1c4e) (ReplayFast.packedGroup 6 0x23c2fc8b069c770e9479e4e2d8aca37d4211816703c218f2228c5070ca2194c22890709c4338ec00c41b7878206dc7ad4e158ca210bc66e4ba39c2a1882596c54f0aaa423c2aa854f0aba2cb413a817b021e035c5d180d0965b09d42818b2d01ad37f63598678965b360c5964dfb8c56349432e884514792a365468cb90b16163c2608014951b0584546485d873221747364ddf8df2147a6d8cdc9039d357e06c8009228d3576556844908e60c7436b865899c32ccc0bd4c419b6a31043714b319b4618f431c81e10da6194a32dc65b065e1b3c0c646a79dfa2cc435380ef0756149431b841d1e912cc66ae8ce11661357677e852519c310948644ae595ca0bfa2e7c5e70b9d321e43e8f4098af168c3c64aff818e1bea3a9c75315fd083e3a08c870bcd02fe37d88fd10f602fc1078e4e94eb3f3431e4753812a1d4c53a8561007a315a659c59d1335315e520828d143130d64c280d513e52ffe33489b097d701046fe48398d82173e5f58744805f193c51f802f13f620e44f485cf1e2a269c3308a2e9743143c03f8274849309246af402f8c9e28fc017850f00fe167450c45c989e2172407e852e95bf0f04670495780922334271856d0dee11d41fa80df020a04fa061c0c3017e04fa483c5df2329228e2f1895691170f0462b4875869639fa41cc5cf0cbe28ba3d2c1ab0f49195e070813e8c9f40542e745f38be62ffa2e7c02f146d0c663aa80b5991a179c3a0402f863202d4017431986322de21d8c5df0bc6005201acbb71c72044c01a431987620c6402089bf0d7e207c017845d144a3e3c08782e50792165c50c888b02c230ec40943b1863200bc3ae8c8b01690c660178f71147d02d67c289a6806b196411587fa805f27a425889e9006a32cc5058ba1016a110c328895f0d561aec521802f00820c645128ffb01a22ec408788ab05ca0f2442b832906a626342d381c113f618242b284cd15090c666ef83b1009500be22186510d76290c355895f1966282c5d08d4f147e00bc4c68cf5144a138c2b6831908da2a143e589fb0b3a41ac50c43199742353c2e786fe805f110c32886bb148628fc6598a0b1f221afc355895f1742353c08c86570dfe012c50c888515962ec43988a250b6e00bc3e590950b9d02d64f480b512be2e84327804b131a0c644df883910ea28fc5d08d4f134e30444438b5f145e241c4ea48759bbe043c7c78a2490732ed41e4860a8caf1bfc56686d886332ed45d08d4f008228fc32b86ff110a2b2c18c860b0b9f06246598a0b1742353c4d385cf148600f435d8a190b2e3c9c51245cf89361c6c448877f110a2b2c4ea8d39077a173c1cb83dd05863cfa18cc3b707920f4c18c8e27148630d432c4657808228fc5da80e7006a32cc5058ba11a9e0ca41db81b107a606a45218e831432142c2c5464f976a039c5d0864f01be448a327c0350c9e2ed4073865706520cbc11580151072138c2b681c908e604cc30b85dd03562864064859d02ce27ea41cca250b2e423c50c80e102ce40a406446579742195c3d683d31f451eb640f80830cb1193e073864f11460ca2327cbb501ce193c197822b0c160052327c31901730f243f840b581ce27a45d089a7085e02e405a83b10c9d195e1d88a3f1742106e20d89a687631d746ae40b5806a32cc5058ba11a9e269c70c8a25023228fc37f8887110a2d7c565877d1d36286401e8a431f223fec5bb8a7d0b5a14cc29583b7007202d4001819901fe13cc19487ad06961e8c3b289bf01b238b205cc9e91742269c05c83b10c9f28fc20dc66b145d0ec66598a25008226fc7c7810f1fbe165c50c84fd1876058c6d8858a81732e8402580e70d02138c1d880b9147e21d42b5875d1b22005423a81a51ef610aa05cc5b709c610bc01a8cb314162e846a7868101721b7c3aa86ff14863e444428acb0efa1cd429583b709e20cbc50c822b0bba00521d8c4e31742263421780e7006a32cc5058d4f0d02388451f80b90dbe1b8c3aa82c10dfe290c448877f076227ec2af841b076e32c4194832f06ba08ac0449167059d106e77683e287631bfc448877f09d22f3453e85b101fa173c2d78f3f077e3c0a05cc0351742353c35586bb0c9e290c7c8832f076e2b7a01accb314162e846a78681006a10bc22384430762028405c8a3f008226fc20d88750ad6138c3ae87c90c29106e5128a831f1e043c7d68b3902f502e607c86ff179a2214278877d143214cc01e85b7148602e47fd43b18212145408240b989c613a427889fb1432157c30b81a10a2a02e46fd403599662e846a7841b0212012c32886570d561aec18e8f91148603e45058839006a00bc1d888c92086286241cca431f223fec41c88c90dfe286451f8b431ef132ce2248bb5196604547b64cb388922ed42838aad0a8a27ec2a9908897432e845288a0a97432de435d8f910e32290c3558681196606242348351147e0d244df834f131a0cc437f8885111e126c5658b530e661cc41db83bf0b9e3d2c79f80f9174132ce2348351044632ac00a881f05961b8c3708f5d09c61d7c2fc8f0a88d3088c65582e919663c840d68015103e0abc5bd8e2f08d21b8a7c7cfad1f1e0bbc301803d01a13e3e7da8a431f3a282c7c78a1918a6089a7dac03d1f5b165c50c4f9d8c063fec2d389fb06be389c1a88dd1131a38ec8054f8f8b3a314c4fd4f858cda)) (q (ReplayFast.packedGroup 6 0x1f7412e859d01b1029e5888711071605dc2e5849b004e18b43fc82d31cc2397c3b987910f861e9c3ee8d5f054a167458887110b62172c3fc82d30a26033c41f814f032a029a12ec3c3078a097468a40a7a1663e9c053825c8ce32c4438885a30b96126c31687f905a619c44bf4abd9c1e42ca4bfc1db107d25ce2ce89148253047c0948a3f0a3220f63aa819a825304a458887110716172c24d862d16be0b4c19b883f157a09dc42e8b571c0904a6588838b0b96126c28c8603007a047c31687f916be0b4c094883d066e2e5455e82f904ee0a0c2898dd90f1a245433841298a321d5428789730bc2152c57c8619034204a453149738a32180c01e811f12e62c442e5849b0c5a1fe45af82d3066e2e5455e8277050637643c684f1123219c24b9ca1b09e2283249bc9f70b3a2852338c5811a22075c80f45199622172c5af8671154207bc01e851917fa248a338c03d023e0cdc6984519807a047c5af8b110a32286c2e586311729146601e811f0c5a2c4438885cb1cc2165c24d8d310b46248446f878d16be1c441c582d3066e2e545ab8670823f146408f8b110b9600bc3fc87c10d0224da0edc2831e86076a49bc7530ea23c3457486b50e860edc0d890b304ae19ec77f84c11a3638a228cc7c10a32017c38c8d91126d1f0628c805f0f82287c3e6c59d14011f0628c87190ea62e5a28cc05f0a3200f436e80628a3300f45af838b05a601fc27e897300be15a43e68992823f146401e805f023e2d7c1c5871905a61f042b48993007a1f3615080628f832804593856f19a117be7428e588a33047c02f87190a32287c49b859d0ac2280228cc11f16221c643a985cb0d022e5c31c841d0a323bca08fcb5f16221c2419885cb18622a82053c07d029d017e3fc8b110e220b4c68483bd0d0242cc7d3825700be18ac017811f1bfa029c4fc807f0c3e1f344f940a7877a1fe45888d0900be18ac01780a705a613f42f785b70d0242cc12b8dfd16be0e2c177835f1a7222b43bf89730ac215942b487c092e71c24290833119b1029e5888d090d021fe41de90b304ae017c315802f1bfa3e9c4b9862b16be1c4416982ef06be029c77285811aa525ce6298d911622342434087f9077a42cc12b805f0c5600bc6fe872905de0d7c6998d39115a1dfc71e8f150f833e9432f897e823f2d7c1c582d30a1e169c5ae859d023e37f403f411f96be1c640538a131b323bc202fcb110ff20ef47d381711a12126c169838d0c5a2d7c02f8abd1c09017e5888d090d020bbc19883330f82017c4cd8dd112e5017e5888d090d021f0419a83310ff20ef47d3817109360b4c1c6871918c6366408f8e651ba227dc5cb8c7f00bd318e6318e028f830cd419887190a1e169c3e08ca71ace261a653cd99172e288403f8e19046a31fe5278b790c720fd46b247c186660bbc4b98c03134118b6316896d0f8225d468087530fb3165c4ae47c18f822544316896d013a026c5af871107160b4c1de83e110062b2c3ec894118fe032c17c8335177224f263fcc7f12aa2ddc76d895d194e25623ecc07700ea01cc02a805100a623d41998961154207bc269878a8c5b2d7c1c582d30c5a032c19b82f88f9b160441f462d96221f6419b862c8c9f19a44a6462d9622193c4ac859712ba2d7c02a805100ea01dc02980730f9a311c3e089510e220b4c550862d107e13c453189548c5b18b42e5464f8f9a1f044a88b110b96193c53f84fd12652a8e32e893e8f9b2d7c58885cb0d020cdc3e647d98d02172a3e6cda715411f065af85a712ba1f044b687cd01aa300c49e47cd87160b4c17c83310f9a3a2449e47cd87160b4c5ae47c18b3a25642d3895d07160b4c755893d0f8213a476689548f832a8c169838b0b3a2c442e5868116be2b4c388883f0f82033c17e81ef0c5a37744b047c18e220b4c41f8b110b9601d403980510ff21f343e087d9029e097480f47cd8e220b4c41f805316be1f345ca81db8c5a076a551cb110b3a34042e5807500e601443fc8b5f0e220e2c169833b077a0be48598fa7019e144c0a7883f0f862a8c12e4f8f807a24727c2c5071bd93b2e16e85851d9636727bdcbfb01113de61a88cc29ee3058c1bd4f6d8cca26b27a4c063135a0cec5234f398cc628f25fbcefd17ed29be1688a6e909f142c0c2884f091a03225e9d06520a20ca236dc295030a01c222dce5d02f6091218ac4dd084211d20ecc1d90126183a05fcb930d22461431c860f0842105c04981d90985018e04a80bf00c60c545938b4308462adc2b28f190db50e1e1e48014817f116c18a8095164e290c72880bf0452059a05fc0631afe110c18a80bf1d323f5a05fc0631e72018c1c39033069a2d0c05f438780c60c54515834d168601fc5e940639e92271418a8a2b00c629241c381fb0b2e287c560caed00fd018e4f789ad15823d244e280630d4e3a845214f4994860e1c17789ad13de1a2426988b10cce3cfe6fe8a3c9e4f310433c4201840201c268fc17b1a3d3c2e04a8b269da7070419f81249cff113c7794315954a02c44f789ad062a199c51e4315816215543ae8041070e1c146a38229062a3b4c37d4aab98960b945fd816704d6130c65b8e7e817f0d3416e8aab017d3c0e1728ce0898719e433e84c3091d39fe6818e6d86ea0f241e380149c9f024c047860094c303f407d8a609c5b38b43294b078126) (q (ReplayFast.packedGroup 6 0x9246cb89388493161c48e84f1007200ec2e385351022223c49682491262199432e8905124a1a242e742498b0e24741248921012a18de2cb8934849300ec2c3891d09e200e42e385350f7222a429481770b0e24b429486430d561d7431689250cbe198448889050ad6138c6cc870b04921b9a316c75d0d1206e436f84db0c1e19da2e5c5c70b72018c3a989208b0f161c49885cb124200f449c803b007216fc2998811111e1974492892d0d12199448285cf9646223448445cb8b0e24c401c803b0cc624442e7891509d22f34332865d120a249449686891646172a2e7c5871262052432e89248b970cdc48445878c86161c6c8807e8b0f190c03f803d127224842df85870f7222a469c8b3b021d161e01e8939124216fc01c803b0a65160658182af162915a62958a028787142c0ac80c887130b741118f3d069225ba180c91b0e2e287217ecd511371054e135826302ba054c241807084f302447364195812a286a093c7cf141d027e31e83f51535026e3628b7880ef17cc7b34051813e01444b683c3032a256403f812712e2340438684fd013625544ae8077077a312c4a44195824e25c43ec809f80a225b40ca8d671281026e028896d032a25041a8805112da2c3c04d895d078601444b6895100fe164c4ac409b80a22c244b640778136027c03b885316ed049e028809512d902765e0850681331d5418c8c8d0d82173a03ac00715c101ce0ab807080a301444a283010dfe22443bf91910702252413c89711dee25740288945060206544a0809d0132026c37f8073111e224403b8b530efe25548c883e307020edc4a482e51d8624f409380d5185e2542039c301071101460ca89410692014417e895d060201cc16e809d0136027c447889110ae1dfc304919107c60dfc1db88750ec225444aa859300e901de2dc80758b7e3402039c3010dfd01562228e470a8207f42834051927a06544a083010132026c028896122c2032c5aa4051927a0c0404c809b00a203e4029cb63024901460ca894100ee01d4039805500a2014c5b78aa28a270d24661430180ee01d4039805500a2014c1e18301127d0f0e0ca894100ee01d4039805500a2014c422878a86030cdc4a28331032a250432e830086cf303c073433b982a07f40b342fd832a250417e864f0603330c4b042fd832a255c4a042a181ce10546ef41d78e9a39f20cac07300ea014c03b805100aa065449f81d70cca25b20c0c4fb0ad236bc5f881a50301075e0eb809512e109e61c9919083af01cc03a805300ee014402a8195127e075c198833f127a3334333894c83af09e44a28195045e075c8c890c706fe0e141db894905be2ebc5f481e1045a024c1598e6c83af09e44a2807300ea014c03b805100aa065449f880b10ae199c4a680b116161c640eb8565052f00f45cb427980e601d4029807700a201540ca893f04f21984623427987260ccc8c888070fda1c64039807500a601dc0288055032a24fc333894d01622ecc11cc07f172d065603b807500e601540288053032a1e2a10ac4150a3d076e55b8e2d0da62df20ebc95d12ea40c42df8b2d12a906560eb81db12e208544b6819512c21a240dc863b040619bc4a6841716fa25442ce89590a1624ca0cac195042b01040edc1db042a134c4b04215928a075c4b88e51042a08e41c98b1b10120ccc8c8423983ee027404c83330471076e11788b103b6084c14b8dfc84ef1a246fe41db845e22c40dc86371bf9075e0eb89610d22076c5c4825d97261a4431c9185093e43220edc22f03ae25843488b93116237f20ebc095032b19ac4b64177923a1b6448c4129820a0322067ca35016f018c6fd8a46814f2d340384063814e1d746458062814f029c4b58062814f3c2c2b4899300c6029c15089c4814f02547858a2b1492165c5768a1e80fb293c5bc85871de61b4c1fa8638801341044604007823e04a405b8a47000e2d7c1c582d31e920be405389ad1b7a3c8c014862d162231242e540078252047c05b8a4705de08bc0bb8009207a001a004c177045e04a405b80a7005218b43fc8b110e220e2c1698a2b0b2e172c141849b0ee6076c3e1883f019e01f400481d7220505de09480b7023e291c5af82ef207a09da067c0a70ff242cc7d381d7019d02de58885cb0e22126c0538283005218b43fc82d3077a42cc7d381d702e21e4443580b7107e033e2c0807c816f0a0c534407d814e2c442e582830e220e2c24d862d00521e443ee87730f861fe416982a5016e053c03e81951579001e38882d30c5a029c0148b110716172c24d81db107e0a0c3c887dd0c061fe45af82f90a2637640678581000e0a92067c0a71622172c141849b005218b43388c56815f04e409e856d009d029e5af82d307160bf4013862d1622172c24d8177014e18ac7028b5f172a0b4c3fc8b11071a04a408f83bd148d029e5af82d307160bf40bb802718ca029c28980af019e0cd406c40cf96221c441c585cb093604a431687f905a61e843d387bd0ee6398413c838d146a0d9c1e28581029d029e5af82d307160bf4588871102ee172c24d802718ca047c316883f014e0cf4066893114620c0487240a78e220b4c41f8b110b9600bc5af838b05fa05dc24d802718ca04a408f862d0ff20bbc0538a31124a28d4702833b04f20e3469f884506ce28b405686270c4a1db43b887c30f4e) (ReplayFast.packedGroup 6 0x33fc03b4039806e24e412489290816178477484cb125900de2058079126200dc48280391232267401d892116ce102c2a58079126237d41ec403b80f224c401b8905068200ec0298900807701e4498840b0072267448c8037120a09244948ded16cd00e603c8931006e24141a08039124238cc08e403980f224c401b890507b2102c01c82c51222157c21181490c7a247401d87131f0100ee2058249125237d432981e102cd00de1248929006e2de4355803b12023da4205834f1986242403c8931066e1bfc0918884807700dc03c8931068600ec2058079126222143d98c110d6e242201dc037007614a4124892916f21aac2058123959630840bb8b3b121900ee03c89310686092449482230fa6102c48c899d046a336c18d8e590a86152c0298920806f01e44988925006e19a44884037849224a411182e90a5a14d4223803712020d3c4b78bd2806f246403c8931081600dc01c803b0686014c49086ff0abe2214447877d16a633740918deb123914d61248a4f125114b61248a511251102e03c8931049224a401b8039122a14b4482853512020d0c37f8885111e1df45a988bd0246102c0658909044645845b78925022a161c488881f1eb914d629a852d120a24541248929110a1df47b488bc8b0f01e433489308a6b14b44828079126214d448886ff066219a449283371986242229ac52d120a01e449886ff049224a403c8931066e24241118b6f14ee32ac828452d80f224c42968af300f224c43378911122a0924494877d117a3a8c4964533903e3cc2296c079068224c2205c0370072386a1ecc66b12490b1603c866f126104962248a550255047e224855b112901ee468810480f301ec49080790efa0f6448c811d807200ec2998e9d0b7e0b1203cc079122202c41248929124204740208908823b047448a87b300f2244401c81211c32240208ec7b300f2244401b80391e2a38f4482890100f63b4c490407b80f202c44884079823a0f6448c8037007200ec6c8892100f224e401e87511dba24746ab833109e2172c480852d10821eec0e0812480f301441ec8919023a09244948d911242025449a807b00f200e4457803b0b7e1c34299883b0f722c4445485ab1762047c49280410b5a24247308788823f025449a8249125207ec484811f021e0b9467085971239047608e8901122a2bbc04a875d126a169c49042c59f1e24e208ec45d07b2046408e83310e121c143ae8574823b0f6448c8915049224a408e8925058a13a401b803901aa048c3d9877d149504761ec8919122a13a41248929006e00e4205811d01aa242433688e112090f661ec89250a6a2c0448885870cda241229ac0950eba248429a854f126a169c48a4535926a14d44b589048a6b0f644928249125214d448e866d0326244229ac75d0a690f6612489290c6e2a3c1ec87010c9e2484451850512763a4447480e70ca60cbc7a2892c8c9f18dc1ec8701069a24241248929011a24046c18905151e00dc01c8ed30f6a0f5c04a8913126a113c08f80e70b2e043c670891c87b31c0c5f683d88c6f2c3c38483d98aaa248448a80950b4e24d2162c1fb121109261248919058a0f6458089110cce322c48245cf991217ca029c0370072070402942c5926218dc12489190b9e04342ad82c50ef619944828a59039219c400a42c5849224642e782c50a0e193c369c34f10f90b162e782491232156c3328905069e0b12338c66514ee24122e7c64f1202173c484833d006e00e432e8c11124a223c5a98123125a0354344891516fa18de33189108b9f2f544478b53068600dc01c865d0246216449243d987b224c432782491232173c4848671124a18dc49a86e71202458406583d90da624c401b803902462d4c4478bd48dcf0d2443e8507179d1b4e49883410d922412338c3d90cba24c231bc3d91262197431b89150ce2249431b83d90e321d7c2e7890905ba092448c83d91262198c3328911120a154c1048349190e35ec7ec887b1c8e087c48785428ce300f42ce891c8c6f0f6438c85cf1212092448c863707b224c432e89250ce2223c5a985cf1212193c35bc2dd006e00e41049161182a032c09189008c6f24c41988343068224044828c870ec236bc39f875e8b9f173c49c803d123a1d543a686371241173e2e789210eb60f6449883370492246449a8671110e001c48689471896247427d89728ce30f6470945cf87b224c432e89250492173c48a899d125a1bec0dc841d01cd173e39483d90c0624c419b865d124a1d7c34d8249123200e437f8887111e2d7c5a981211202173c327c6651209173e1a7887d0c76141c0f78c4b172a24321ecc3d9124a092448c865f0cc224445e8890487ef1e14135914a87b3193c1ec85cf0e52092448c8aa701a2043c49686890372134c45886790cfa1adc1fb860f0a063a621ecc3d9012a24d21ecc3d90c9f1d4449c43d987b21d7449043d98c860f6448e807f049224642a78b0a87b316ec1a6824912320f6448085cf120a35ec28388b71f7224322e7c2491232161e6298915012a24d42d38ed9124114d62cb89208493092449c85cf0ea2161c48e84f1007200ec2e785cb0a6a21043dd824912721d4c49080371916241433389110f263b4c48045cf9262197449285cf0d1224b22e7c5cf126a197449286631222161c48e859d16fa24522e7c65d124a)))) (q (q (ReplayFast.packedGroup 6 0x1dc2097c75b143a04bc0588a1b09c615b41a780490dee29dc52c81cb0392005426384471f92285c03883150cba24da097c0b1143603e40868a03170a04bc4cf834f0dee255c21789b7066e2f32097c0b1143627cc5018b8501f2138c2b683411c862f342db842f08e604bc30b43538d76160414940b5816a3972069c75106be1e943a0401381a6004c0ca899f142a19b44f08f0d0ea6193a0cac19506a6284a1abc17f18b50d4e009899f01a6285433680b113c1065637e8353032a39721a9c60300260d4c08780d101a628540208a17002619844cf435394321bf40ca8a1d080a26dc1c9806301a628541ab89f30026267c172856116860d4c4c288fb1406364c1db8661142e1acc46a8d488ac3004c4cf80d31b722852202c06306ae27cc301804114320d345e78b4309ce13ec72481671406240c559877486af180c287864e80271bf40ca8013142e0d5c5cb8753143a034c6cc896b165a15ac0268bea80270d5c5cb875d080a004c4f0440581a6197c50a43578ac224444db88e1122226dc1ab840501a631c450a49118232034c177891117ba285a488c0d3142a0d4432f84048ac32ee44c244058dfa31b438440d381a610143a88062830338642ae896b009e060407a440581a61d742b080d30c9e10140fd81db16621ede20e881d1de5101632784050e5215843db80d1021e20e450c489f9162309a41cc68915551ede2b08a17133e1bf4585866718d9193e2028b968adf2f242b78b968ac315844f98405143a034c2d3875d142515862028a1d0e5239745dc898506a225ac2898b0f0ac226dc5018a130726364c1db8db717e611ae1728d48880b1bf40ca40d381a6025450e40d39222018c645899f11b61c145778b25066226144db839308d6284c0588d91154e27844f98a03008a0d6c087864f113a20c43db87ed173216bc0698e5718de10143b6464f9222018c4f989b71a1216c424d862b11b6286402884d304e2367c106446b8e061c14198899f1222018c37e88db0c06169c4f98c6d17da280c699864f1a121a04235464f8e1a0e4c0e085ad0b56227444b889f0fda1ee456588571cae0ce40f58adf1c12193c1244741821e41fc41c87409223244450c47a587961d0c2648f991d3e06bc3d249118ea61a245758ae90d6a1d0c67e8676921f024c04785f8921b2dc46058aad0d7a3622393c6a10e4d242642a8292920b28ec511898b1f72269240cc81b0469017602e881880a70b9c029490181ce044c7294873878e21ca468c42314f237d225dc7511526309425d8292917b0b7c1358d488267108c5a18e3714f2149c5738132829713ec0a548b781261b046f448af83fa1e0244ac2dd10e921f6044852090d703b44358e7a90e303b45e7834b10d73cb40b348598d8e19fa429c41d05d9213e07683550ace01248848ec9027d0cee37c833a9083289c2db85bb0b12286a40ec16709f6008611480209023113c6b94809991e12dc5ce84e48fb31f640b34801850a0142305c4250c151fae3558b788fbb1f744f141338266012a3eec66714451f6610e87ea863b039c18e80c8881b01ac67b840c8f9f066c520418d87a2063231fcc4d0c7d1ef64d68019132d1eee1eb87b5903e3d4a3d9c0e706551e6687789c48f2b159c293479386d228623c8c9b7198e27321bcc20906920de2305c69d0c8112666f28cb881e3126407884fd1be51266078801f02c2023c17283c910250c160b0808f1ce20ddc409884f076903c60b08b3901e20bb427e81b1035e1e446d440f189fa0bb40488499036236a4248806d02c20df430581e719d613f40b08ab50a4a06bc0d880f1060a0cb2078c4fd02c22ad428f8525035e06c4078813706591e460b083771ce21214837884f00e11e3e28581630b1d1e3608880c88f13289c5068f8d0b7200f450d4785a23a150a18bc31700ed12f625e8d4a8eeb3b3c50b477382ee01da028c0511c0900de01b805114c11dc6028803719e512d6028803709691dae02880370ed51db602880371b8d1cae02880370e5511e6028803708f11da601b805110391d9e01b80511d150c8e01b805106451d960288800837b00dc02881bc899f01442674763806e2eaa385c0371aed0d6e01b805106b5074e02881d28e0300dc02890d48dcf00dc0288ec48d6f014401b90c28ce3014401b8870828f00dc028814682eb014401b81748c9f014401b8ea6829b00dc028814c8c6f00dc68845eb806e32122e5c051129d161e0288dbe85eb014401b82f48a6b00dc0288de08a5b01446ec400d806e0032205c0370ed90f6601b8764860300dc3b442c5806e1d8a124c03700a2297a11ac03700a21e620bbc051006e1e520a4c03700a21dd2091c03700a21e3a040c03700a2020208ec0510ee50176028805c80f701443c6407980a21d9a03bc0511721019e6d9806680a70cac2f583268077275c4e58a7d139100e61808f4e806f102c03c8931006e1be401c8341066e0d0c48289090676240201cc40b006e01e4498899d09ce00ea01bc03712720924494840b00f224c4029890100720cc41a08337120a242411182dd10c62b647b58f2b03fa01ec00a40398072246401b8939007a24742788079007624c2029c037127200f448e8039123213c403c8931068600ee7198a4a807300dc49c8079126200e4490803b12020d0c029403b849224a420585511b5e) (q (ReplayFast.packedGroup 6 0x313c262818c8003002c000805c831f0f740c783e4816b1c6472e8d0d0eaa1ad405a41dd8aa60772216c2770d6631020eec449176a141428381130a89053e0ee814f147107761178ee0829f0ccc51688e70aea02545118a3b20aa165c2d585ad13f2004c01e84fd147a10b40ee87e916be1fb43fb8805113a29947308681005e047453f8b3b17de1f0c4e99045015238c46e7814e83bb28b404a8a3b0aea288c2cb801320aa27e427e839303ee0ccc11782ff019614842b281dc8aeb116c022408181021f9a2b8c4230abe138c5ad8d188adf3c5c2aec6d30a0d15662a68f8289ab36c42904207840e37fa25dc27300ed12be45487b91705116e6c880f513f2359c07a899b0162199c4ee42199b9611c40bb41959126086207ac0f5227606520fdc1c9021205020cac1fb01ea1d74645819508b6143c03f817b154a155484686b31ca235fc365824f18322a5a0cac1fb08b6143c07a875300c601fc0bd8195021e12bc25d8d470452368436883f50ca21aac4df87c10ba912ee55380f4895f359c07a445b816203d2208c2d306b60cd4015883511ad017602e841084731a246f742118d5a084207ac5a701e9065668f807e8327053c3df824881eb03d428781950472064c03f41fb8b3a004a0cacba10472143c078803d02f6018c020810f08b626e207ac8df0a1e06544dc80f5130e12bc031823902f607ea257c50f04eb00f413a40f581ea1d4457740f58a1e018c257855d12d603d2257c1951372143c078823902f6043c22dc7c120b508e6287827483f70d6c0874195832a07ec0ca8f790fba26820cac04109a9011604a8005808a02c4022845b1322399425d8a49032a08e402089c3000a1dd222dca29032a08e402085588473011405881950471089e0ae83768423372c0f58248808b084402290908423084411381950add084602289ed009a116c848821110cd116e02089ed008a219a113c045146627b40ca8d8100fe211411340d781ae070a216cfb3167639320cac0451466065451d842d0aca3802216c0451466065451d896b0859065671e8991008a28cc25d8a491b2228a425789ab009619b44f6856504a22d0c55b834d1aba270c507857113b20b9422d857509fa059c0ca82291e0a194c65886ab1b3515d671e84af008a28cc4d5866d13da12ec52489911b2228a45a1834d138615c462589d8895f38f402288e117b9116e5998e4c84b712bc093c1771b81035e09187c6811b06c40414045808a364406b808d141e049c02284bb149244ec601845b076e401457b8f031a8e06541148da10da2100c1fa825b2055116e0228127180644ec3ae80d7011a12ec22d8a491916351c1148da10da2100c1fa902b0ca2376c4164127808a364425d8a49024e401406b808d1476283c4f689ff00fe20940ca4127811a12ec3168a49024e15d2316cb3b00fd15d61728575115212ec5248a41008a1e9422d807f0e621aac31647a59b2201122baca3b011a283c06b89ed0f7230045c540458aea011427e8c4b01ae02343d68a3b214e12ec3d28991141e28a47cb8a49021e09148028d39149a22b407c877f1f0e144c1a682dd1af6394a3d6c0450f4a12ec04689911f2e2924781810f200a34e4456877f00823e1a022c4bb032a1e94768808d1322283c06b89ed14921eb4289834d05ba35ec02089ab1ca60cfc02280f917451ff60ab80c88f5b12ec0ca8a4914521e944c889c31c4227642ba8839148115d604687a5132228a406b8575161615664e18559172d1e9625d8aef1c7a08e4020807d0f491c260bd8b9684b7194441686ab15961b62099ccdd19f21b62046c13303f60234547899113862a9c514825b0ab2153c74b87ba8ab312ec524870913fd096e5538b9702662a3c1eb854f1cfe244a046c08d0267035c4f681331356199c51d4133954e360c1a88b0f0471035e0998aa704b62e5c2818ce701ad096e099855909f637d2099c13303b6096c1a68351097602c43d2c0d10eeb2e5c0bd89d884b712ec0998e19132229245a1825b13fe28a40fd89c3172e1c260bd916b021d04ce0588a290266159403f8d5482671c2478c88d100fe2e5c2b28132897712ec3a98a410ea22c0457486b50e86243c0d88e2909b22144149477183c208b2381c3cb11a912ee42887531f322da425d45f58ea61aec4b4890f097514de3a886bb0e061d04549887f0bea14dc3d647418ea22c5237ec08f079e204a170c2e1171d0dce0bf80c081e303c41b987511a6503c601e806301e2043c37e87410082001417e4741807a2b0406846fd8dfa035c42286568dfb0d4407884fd17723c540268b7b0cae2fbc087803d00c616dc37d8ef305ba2bc424682fd028a345c3558da481e305ec32b84fd01e216dc78f86b918761a3c13190db0cf6058c24586e598b600521b9c5b70cae2ba469986e5021e05ec381856506e51b9632b85b715d22c943fe4657944a282c2df85b900c600f4009437381e213f478f8c3b0d721a3c13190db06e619ec7b888a50dc913564f189651445111e6b48d3713b50a3e26f847484a70d3c082832a84a3111c26c8472826301241a784d500e204c420a82510436041432b425184a20a3c12944d5883e135423a464f9a5a2a0c2fc81a5028116062dd85b71a6a247c4f94561872a2ef444c44058dfe22145658ca9110e2c442d884e912162d2c3958d09077e) (ReplayFast.packedGroup 6 0x3e429786f509ea13cc17b876d143221144cf4065833a101403289cd07960b946588d48880b00d45cb419b806a06745cb8065139a0f2c1728a190d8a23544954065806a06641af8065006a067450e80131436066462181970dfe221c28c89b705ba066c658822920ea2a0a0cec19d06db1d3458a419d806a06641e580658e7e019450c41998026286c0cc8223133e0d04622801314362b8401a8a1d033208a420489cd0a3226dc16e819b806a35245cb4199881227346228a1d032e1c344438b111dd6286434084cb06da12fc28041939efe3d12097c199033a374a01ac0350336287a01ac035143102d62ae8f06806b1dcc50a84e1142e00d444e8b4b032500d63b98a1509c2285c34486c3016a065c00985e10a1e00d43018a1b11b616c43c18b23136e0e4c2028d09140616bc02882830cc6278427185530c2a04bc61a8ae48f07004c50d8773142a138450b8665133d138634486b3108a194421684e111fd1cee009865d14351b0e4338a1c8d5b207462545e18d5a267c0098a1b0bc2278450c88450f851ab60098a1b0bc21f92308c563069621aa10ac167042a1ab22f0c9f30bc22854211884c8bc3004c50d82330bc2211450c45e193e6076c15344099aea29ca1bcc4e30eaa0d4a01ac0131436065c37f85b7081200d40cd8a1f0bc202d43088379142e1cec50a84e30026393c50186c3110e22145888acb218a34e465481eb139a0b943c189f30abe2a143f384c50f920054658832f06523d2c0d5882502ce0c72412c0e101120d723f3cd7f14311e0e0cb80131436280c46d8a6b0b620baa39dc1970026286c50181db13e6334c53e43798026286c33283788d63059c10a867a8327004c50d81930a350de635889b70c22267c0cb80131436066c50f85b70dfe22145658d39139a0de428d46b1933e18442f080b5032e004c50d819b143e00d4501860311b610144f9855f0cba2d6c50a46118026286c4f087c313c210243f38b79133d05260a486b08bc3004c50d8a1d0bc20cdc3c145e1943a066c50f85b70e1a22145658d39105d066e3aa819b143114fe13488ba8a730d2c59a80f31d8d11b637086110dc500d60cb80131436178450f85b7006a34ec4e6403587621b0c17280350026286c7ba832f133e08ac41240358bbe0ec436184090026286c29f853910fa1cec01a8265142a285c089866313c2138c20b846c90fb0b94736837386e60df2433d197136e048c417cef713991b0e36183d10d860ae404981b10b6e004c50d8a1f0c0220bc4e681231a7226dc454858516962f544c2482f878e1b0e0d883b7081216dc2f3895b193a287c26286c3142a1cee0098a1b0cd619744cf8c4f142d1b0e77b8e4d167a064a204c6c30026286c35585b70e7610244548b4b10cd1e0e8cb89b68e77004c50d86ab0b6e1cec7268197105d1cee39d878314311cee39d887d0eb6397243ec73b143e1aac2db873111522d2c4284867832e1bfa42dc4f5107d214e037806d0ac6185c24e8f331c8a059a261cbcb09851b0e50f86c30bcd11fe15e81b1099200520a9c4e30dbd01ce134826302a6005423f8d3d00e51296252885a90a3065c386484d8372286241cc013143619bc332866b13c2285c0ed8a14906b1a0c03c47e7802619bc50d47e58cde27823e3c167162e19ea3e1c663142d174e33489e0854f267c0098a1b0cd628520cbc0131436065c1a0899e832f065c1538a150026286c16e83431f862612153c1970662004c50d865d142e0a7e16e8f3d064a2dba119c65d142d065e0098a1b066e26da0c9c0131436064c4cf83410dfd064e0098a1b0dfe004c50d8337068626dc62c8984832312b4647418b8806149a0b7c37306e9048e1c082d306be004c50d83370f86287c2238db702e6308469c8b47015a0f7c1ee8191096a0a8c3d08123109a1fdc44387c716be1fe42e982f905ea38c40df81c11c3902b61c082d3100e20143f687f905f20d8471882a7032e02b40b7819282e70e0416983371152229c45687ed0ff21dfc5ca82f906c238c41ef827b07ba08cc0b9829f03161f923e1c35f0fce16dc3e148258cca285a3fbc013111a286a3f3c01314360cdc37f8887000e1eb450e47c7939a221c0038a1d0f8616dc3d687c68fbb1f7c16347c78026286c19b89cd05a60e044438b5f05f222443bf888515961fe450f84471b6e17441ee83df1c6205cc2f580ad1c491f0e0098a1b066e1bfc4e68887110a001c5658a1d1a721f0650f874d0f821d0c35a8a188f831d343e08ef5136d1f060c683b70026286c3a689cd066e0e0444688910efe0f741608be307991eb676b8a87031915961e582e50d82349c54181ab0ac91dce50c8013143619ac32e899f108a285a05ac0b512351c3600986ff1435146e32e8a1485d71bfc442870d121616bc3b941ed85d607b20edc51b03b61dd617486fa8a37108c28d82dd05ce368a28dc6fb03b7146c57384230eea1be43d681db0a4e159c1ae451b95ce108c45c863d0eea1d643298b7d0a36108c46086d501d634623d6ce07084622e431e822304521d643d2c167179d0c96192896e8eeb108c0b382030c791c8635986e28da306bc46246ad82ce147c290841f01ca01c233dc16710f918b64298a6e8bab10945fb43cda1022a1a1b5c3cf079a0054360868b150e130433d836b0e4115966978c33065d017662286bb162a))) (q (ReplayFast.packedGroup 6 0xa44cd80410d662bec10684d313ee19b44ee80b1172d0f8e55380950e11034e1e5874101a50b9e04a800501ea27ea108c50d17dd00a604a8d670e11009e013802905fd05e608789d681b3018c523402d8dfe2214565802903f207cc0fb87bd005a221456580d90f36187c51e904515f90366448877f110a2b2c4438b5f09d618dc27b84f90fc60f6420587a702f2276c1c08bdf05f207040df80d882f316ec57e873104224112016c8851596211436e900315f9004e016812316ca004c50d82e7136e1dcc50a8179143a1fdc4438b5f066e1bbc1f1837f1bce0bda1f1c02d02462d943b98a1502f20da450e439d8c1e18e21c8c3371d250676377839119bd048e17389b7024627340bc819c85cf05e450e802d05ce111c5b2838f8d162e2218ec2dd06562e7c72942e782f23d1c50e4179805a05e448d42a780f23ac20c9ca731cb901962f98a72805b01944e6802d143a05e60c982e682071a245be80db8cee229436f40358b960b5c42d402d8026286c0818a170cba00d40168065139a1ca450a81791a66286417286910df6036c283417982f226dc3fb8885159601944e6802d0e6a1cc41db86ab14320b94481868b0cf22a040398377024333bc780410382f226dc3fb88850efa2b2c03289cd005a1ca401a81031a661cc43558c4b09ce334c2b44103854e01944e682e5076e040c4c2810d19623652081c529005a0a9c1df8035142605e44db87f7110a2b2c56f888f10ae2d4c4438b5f11b607045b08249046a1ebc0818065139a064c4f941038242161c081838f1d710a9e01a8a13005a05e44db87f7110a2b2c56f88910efe01944e68b770e6a1ccc5a38a030b6e1aac13e8985032600d450980131436236c0dd89f284fb043413e850719623d5c5db427d821a0b946c78549089e3d5c6ce832f196204dc18e815d11d106ee19b81c11a0a0f8c1c782a30a6905e60098a1b037626141a18af3006a284c0dd89850382004c50d8343005a236c5658adf02f20efc1538a1d0dfe223c44888570efe2d842b0817704fa16b424b8076854f00b45658179076e06ec03289cd166a0a9c39886ab073a02841db8065139a2cd41778791074606ec16f832f03d20acc2028b35210a09bc0398a80873b05e41db8065139a2cd4177879103760b7c202839d1d8d10160c980f2854f2b2c0bc83b700ca273459a82ef0f220e8c01681bb05be1ca415384050a72064e0c98c4a880b00d4699839d83c63652153c30d065203cc0d38b2a82f300d4509802d15be06ec4c280650e6a1ccc153817914390a9e01a8a130382004c50d8343005a236c37f8c9b11220e543bf83e3054609f62d586b682f300d450981c10026286c1a182ef0e321bfc448877f07c60f7c25a827d0ffe05e41ce41bb8376267c41c8405069601944e682a704621a945c442a7854e06ee0dd8209142a004c2618a1a83770d2c03289cd05be30541858065139a00d41d18b9680cb004c50d8123136e019450e81bb06620d041a1899f130a132c27082dd0f023f0c0098a1b142a19743348c6b142e11a44f044e18026286c09189b707b601b41048a150cba19a450b89e110de11a2265c0131436048c4db82dd18262854261c65d0712285a1edc2dd001e25dc6154273877a17ac1ed87bf00f209cc715438386960b74007897711050dae11488fd0a0e2c4c06f41bb80ca28740098a1b005a0ef459f8013143600d4509819707060dfc1de872911b616dc69985c50b86181c37f888511222b2c3bf8c2107c60a8c124858713e61e4c50a865d142e302c2e94197877a2b7464d8d3880cb00b41de8013143600d45098197070a326c59f402d805a00d45cb8065136e064c5e7402d8f8201944db8a1f0e9a00b2097c1bb025e0f7a0c9c19302cd08ce392837f1a99019650f8123139a01940ceca1d14321ad43a6836b0e8501960098a1b143e06743318065143d067650c87190246273417789e110a2221c5888a650d021ad40ce8a17020214040088a950ca20f3c2218d631a0608ca0cec2e713c221444438b1114ca1a040ce440985ae0c020cec013143619740ce42e78e321012032c065142d08ce66482ed06ee0dd40ae826912b506765be8a1483370d1453982690be5064e50c81930466066c4db8123079627320c9c233076e064c50b80131436287c0ce826b05ce287442888851596335c35586790d12146a173c19d04d608cc1e486b9158906760c98a17139a067439d8a148467004c50d82e7142a064c11942e7803e06744e68cc920de05fc47884c3084a06e20cec19d143a1a2417382032192109470f42e7824626da0cec0131436065c5708007136e066e0c98a170026286c41c865d11ba267c7778a14803705fc00d419380ca143c00f80351426004c50d8a1f03260edc0cd8a1d1cba065c37f888511222b2c3bf87351c923a644e68e170b01066e0c983b70026286c01a8a1f03361bfc4428acb0efa007c79d84e7133a39242958737085e1aac5db419b86620b9c114896e8327287c00f82e7196208a407c83270662067450e819b139a23541358192833b004c50d80351e76139c4ce8e491c7d066e1988013143600d450986ff110e2244003877f136e3cf41a5899f158626120ccc1ab0df901960cc85b71886280c0098a1b006a06740cd89b7143a0e4c0cb86ff110a1df44438b5f1426236c2d685ab00ca) (q (ReplayFast.packedGroup 6 0x312a060c81304de01ac060407f87960b9401e80cd04ca01fa066cf7f003501fe04c8a4100fe29cc06681150d820052066c2e5007a0f2c2028ab90662011437f88850efa282c07c803d02463a74512407f800a0b9401e83cb080a2ae419880f90b6e17cc698803d02461bfc442877d1a8624ba00dc37500360df201cc039177600f47d7403980fe397435a803881570bb41134095800a258a01cc00500fe004c3878a450156033451980390cee0fec32e8651147500e6002807f00261c3c0668a330156291472e80390a02422a01cc07f1cba00e405580f502360bb4009870f1d7e17cc50785e706e20254260848f0bf22a0c25283cf01e222143be810f0026334c74d40f1800a01fc009870f148a033451980ab0cba03c43348d1d14760cc423489ec823701fc0558095007201ce33c80730ced043e194832f045a090437140f580fe064c01c40f1800a004c38786ff1489033603f80391cba29cc03f80ab0cee13041ce40ab8d12001403f80130e1e28cc52280ab211502c60028d1d148902ae002807f00261c3c5228b791a39025603f80390e06397203fc03d048a01fc04a82ed02c609ac055867f1cea22ea055c03d048a01fc0b086b8812b00f4122807f02b622cc53f407f80fe00f412282ed012a2e942858a8c812b025401e8245015637941d0848507ee1e3a055c03d048a0254055803d048a0bb45eb823718b600540d881af060902ae54c8e7520dd025601e824505da025424586750ce60df47d88386812b163401e82451d661e3a03fc48d0a12163a03ec269078e4002023c005148a08bc4c88343141e23cc01e812309e201f45148ed11dbe1bfc442888f112216642ca85930efa2d4c42b877f0b9214bc6508e9b0c1203ec217807f14762e2c21c82a709a20a044138829105605dc16287a30f0e189c10b825903be011c16a80aa80ff1aec627407d8eaa1f3a031c4e30ada179c30a405f8d76083a022c005147d010619b915a80531bfc06c4005816200a4087804100be03440318095000a03d4014810f0e220104022807d1366001c1de8805114e165c6c28d6f1a7101f603f804119f601f4645407f812a01fc05880cd1772017c031804100520014829810f0e2201144b58f150a9e03c408d88c7137a25ec4d889b50f320ef455d8435114e165c37a84f5149a2c443fc80fd0b5a0e341b185ab062d046e0148301021d033602f80b1008207c2058c11b0089026e01e812280ff01fc04a809a808302540208ac1000a0f8c022409b80be2e5a022c04500be026c014810f012a001407a89f503020334786853701610606022834d00be025400280f513ea03c40db88a9063a3c3404d85f503010c76014831d021d06de02f8095000a03d44fa8029021e01140db809b13420cfc3f6834d137223d45508a2103de2d441a887b70c790d4602f800501ea27d40db809b13420cfc3f68029021e01141a689b9154207bc47a8a2116a2001c45380f103020c7669c8062808b026c0db811900be00a4087831d1dba018c0228a05012a001406880f501e201044fa89051a722d0c454845f13c5011602f8044863b017c04a800501ea27d418e803d02461d442788b0d14090c7602f8095000a03d44fa831d013600a408780d1168602c450284f11582004a18ec09b00be00a408780411dba0342022cb0f13ea03d4022409b8136017c04a800501ea314c4fa409b80be00a40878095000a03c41a8870501361d44289806313720c0669c8007114d026e02f8a21012a001407a89f501e200a408783850e22281404d8a2311be1c145a1875113c6018c21a83bd059234e404586830d0a22a4453852d0f721fe40b888cf1715026e02f830101362892180c05f0052043c0318095000a03c469c88a7000e01044dc41b7812a06da0f8c0291ee506de02f8987000a03d471e89f4830300a4087803d02461c5c02f811b140a288c4d089e3137213c456d8a21030216dc5748656830310d401e812309e200a4087852b1076289400380050e96363208dc03d024602542cb8004816300a404a800501ea02c44fc854f18be018c82280f513f2153c02f8029021e060458589bd1f4a001c40240b1812a00140588029021e153c62f8b0f00be03361a680d0816303d462a405f808a03d43a980630052043c6c883bd0162017c4d98041008a03d43a9806300fe27e40098ad10aaa15ac4f8828913b9017e058804501ea36442ba805f1b32260202fc0450052043c3a9806300be20141c283bd02320cd41ee82c112d631445e140b1808a03d46c880b118062602058c04501ea3644014810f13360c744d9875300c6017c40280b113ba0ef41c2833307ba0b0c1ef88a710760b4c4698711036e2a9c4f88b470ed60c8c11a81f1019a046c2188300863b2a9c0208d91008a03d41ac834d13e21d4c014810f00c60ef403f831d002603e42f84289886a022a069c1e3051100a678180d3005110160f3837303d100a6014804482f713ec1728bfb1876044a014c17b080a1c6401484471556111c014817b00c6004c38986810422225c56588fb00520b9403180f112063522223c029069a111c3468de50e8d111e01482e51a9222f465b8f0510fa2c72202ca2507c7165c00942e783b61ab2108c5970e3a0e4c4dc417b8eba2cbc014c17b012a00a4002845b172d00a604a800502f60b9c1f1821101ea) (ReplayFast.packedGroup 6 0x1bdc3ad8413098a185205fc3311a82030c889803d017e40f406e9069018a26fa06ec56f136a26e46a88049135e1e6438a83bd115222ac3dc88570cba26ec15989b3196a374c21780f908e629642668cbe817f29dc02487770ade193c3d6403d8ada159c4dc89b3017e271401e8593024502fe4df8d41017e41a4062c68b09da3c0439240bf8d161ca42ad89b50ace26cc274856d13720bf44d787990e2a0ef44548cb50f722d2c6e9806501f219243238b930e7213b405f81ff018a0b441d780dd0785030e15880c30ada159c06389b881870af44df8047207a350406189af063a1e641de80130b6e3b6c00c89b5016a26e215ec9bf0562350453b911311520c145a589b900ca1a245be80c78b4e26ca061c9bf008e40f41588d4100920cc406189b90ade26d432785a7176226cc35580c714b6004a061c9bf008e40f46a08a7700920cc415a81fb09c61bdc15e89b508263f2421f84bf098a0c5c54c83b701863b6c6e18012863b26fc01e8d4114ee0124198831d0f3216dc5b682fd03f6138c37b841308ea10fc25f847d213e3f3c215431d8562444c6a088a9060a2d2c4dc85a700ca2d6c4d94319808e26fa182c2bd1a820d0c4bd89bf22260cc445488a7115a20c4588877f0cc626c4024856d03f6104c02384d7068625ec2b68d41009226fc15a89b505620cc481e8d2d0bfa11cc201843f097e0c1454c8105027e032c0708b1f13650c5e073833111aa041409f80e1178d0c164d79053077a3bac3408617036a1b8c16083e0857b35041a1897b22260cc433189b1009215b40fd84bd08250ad608686d30a0e3c1c52983b1043e0fcc15682b5057a039c1fd867e856f198c4d8406394ee1d5403142b38846159c573851e8563270c19b81e6855b04341a7832a854f1c5439a428f83820d0c30485fb07c900160028788850f00144204281800a21a201dc005007509d600290ce84df00146b54265800a424a12cc005213909160028fda848700148364241800a250a042c005010908de0028df8845b001459b4227800a15ca10bc00506b9084600289a8840f001451341f1800a23ba0f4c0050ebd079e0028a4483bf00144f541d9800a15ea0dbc005141906be00289fc834f00144e0419b800a263a0b7c0051471046e0028a30820300145138a450b4e27f207acadf03d605da063c9c30b2e26e2032c6ff0cba0cdc4dd40478236011c4ef883d018e0192055ca230b2e28ea032d097007a048c2cb80f11245011e02386b502de004403286b5008e14040cc8005008e05bc00886b517ea14044ef883d007a04043bc86510562110c354860f1ac60bb4055874910ca340c24e80f50f920694121824112560a3c2bb80df19a906660ca865082df011c28086b50cf200f4728824f00de358c6bf4047807a1a3c023816f10ee39441278a96832703fc21c840b0f6105be00289df018e299c01e8123018e20f42cb816e8303262c32e898882df001463d8a2681e3197451140879dd6165c4e7404791661ad40b78087023620f434089df018e1ad401e812305ca29cc1e587031dc616dc023819301e222743dc8b4b0dfe0cc419480f91a8606020c9c9df0236031c84b4181940e19746f140f1807208444958b96808f0f2c17280390f9213141978329002a08b4198834f19d63ab40234087823620f434089df018e00e435a8b0701e21aa40438749035606bc1728a89108a0ca41bf833111323472078c6b501e105be539819b06ae17ca08dc00513be291441e803d1a61043e024856d1ced031e0dc80c70d6a1a2433b803d0c1e130453940c78d6a1a2433b803d018e1a2431d81d90371033612f86e2818f1a2453d40c1869e01243274095948201fe017821080370f2c172803d0036023c03f832f044a0acc1ba837d15fe05fc00e401b808a0b9401e83cb012a03042028ab9019a0ddc1bf83310df6031c00d803902363472066c2e5007a0f2c04a80c1080a033437d80c703c6006c0d38fb71daa2d02063c0c7021e2a22063c3cb17e60d3c54e8a7306620b9401e8405019a078c00d803906fe031c08a8045008e046e0178898821f0f2c5f9834f153a29cc172803d080a03340f181a7018f1b047db40c1902603040b74095818e026417283cb06520d2419782230662006c01e8123007202540178211113a2d2c37f8044812b28cc04a8a3a818f0b9406386fa81eb0a1c37140c7800a006c32a82e5079600f46588813018e043c137837502fe03d2087c3cb19620b9401e806b01eb00740cc86bb14e5006e03f82e507960cbc00d81e9068a0acc137806f00d60b941e5832f075e03d200dc2e5079601fc197801b03ce0acc1b7881281e33a14539401b85ca0f2c1be817f00fe0cbc520803d118203c4087811b01ea17cc00f8cb103c2006c3208091013a15242a1846308a9046e520807f01e205fc460809905ca0f2c194832f0126089415d82ad0a0e060437186410946046c27284610a890606181889e8237128c69484e4821f026417283cb065e043c07a82bb121e29ca087c2e507962f0419740f5845a1aec3288a73098a34bc04340f1800a05fc460809905ca0f2c194832f200e088c1a4834f043608f432083b501e209d40b382070af61352078c5f30a0e150c539854908c61b04554407f87960b9401e807f06e60dd203fc07f07960b9401e80c1056e29cc18c890f0a76))))) (q (q (q (ReplayFast.packedGroup 6 0x5f616e817d185e06da12cc4fb05ba0cc4558804d04b20e8c00782790a4a22bc3cb841902260314195821f08ad09e616e8c4d07a206b423c808884b30b74198830d04971c94077886e803b13ec16e8331094203bc076819b009a0cfc108824b07462e245c6830b222a0b8c67182790039092e25080ef04b21284076819b067e084416e8331189a3dec0d6c21b17e60cac12581ad055e0f52250c4fb05ba0cc418683a3001e0eac0a585210a4a066c20c833f042222bc4938113190605a4064417d81b20cc402182dd0be20edc1de817907462d14186817d04b3445402240438a520cc420285f301de03b40cd833f0422010c12c83d1008a4454216800e84b303bc20283a321d62e2439182e300e2128420c8f6f0189010e076840503b209643cb83d1002643ac0218b888be7101429482dd06620c342908525001e1e5c2538013018a1c7c0d5860d1a4e19dc02245ed8452014a2f4c4050a421494306849f018917867418a0a8bbf01c429081850e49177620a8e0a8b6b16d408e884885331c7c3918299018a120454891568bb3116c062422d845a19e2171c2e31e1202222ebc42d0cf9174e88688c08b9f056c2e488d902c51726218867683ff07fc10e81ec8aef155c1d885070aee1e122ccd02d1c8a005420984650189165622d8e450b0115ce36385728b2316dc062458d8b1a19da2c7c67715f6163621680708b1710146038c910a79162602380448b0f055424044d78092135c2b68d2d0c2d1606209857d88b615ee23180c48aef155c28245758d5639e22b9c45b0ced15c60ad80128ad713c438986d903d60c4c69585f7103115a6202872c8acb10e4162455d9e020dda2acca4f1f9a18e22a2cc910a0e1514662811288ab3c1c18b854b14c6228c74785411926115426d86168aab177c18b854b14c6147c7478aa917de37522a7c66703bd12be0ef81b70a7a12bc36c453d82c61202107c745041e1b040c641919646138c0c8453b903e2de471a801509b637c437140a5903e2de43288e35014a3f342268ca48a73171c8414231869608c21fec54707fa115229bc473098e39da28dcfdd1975146626d84630c3514360aa80c287f70fec6dd423b881a1b8c11d875886fb0bb400a85151b6a0df2285cb0508d21eea165cd950df62ed429e8cb084431afc11082cb0cb2142637181950c71140e0b187250c9a3c02280cc910902058c27fcc29018913f627d8dac870717541c144f58a0e363a1bec16306f9138620886fa89ab1d343d6856517f1034e6c58cb901a512e656f8b47049109e604780d304f1115e234844700290dae16e834b0ec20ae42c2810d193a0daa1e8c0c5201a004a1e5cc970f96417c2404307992e127c3cb902109024324694817f190108ae17283a310e9061e0d3833316f2084200bc6810632061c115818d07a201743a683cb002e0b3a115c36d030f061c58a818d0d9e2dcc2628650830f011c18c81870e7a063434084e10ca212e459184ad116d061e18c82dd030e310c72d87491982115c00a41878632011c34084d5045608a435d8749030e18ec27041878b6e0b743288e85085e1f2400a832903560694198830706061bec0b383fd099e114c0c3802f09da305a270c02f1481135616e86fb20263df2267ca0f03ce29f44ff44cb88922ed47c244c3885e2eda25ec1c1099d12963a685cf0f590c5e2b8831711822df2251c6ff034d12761148e0680ab154c1d8805500290ae62c282b90ec1124e2b184050649123e1d880b48643389c808407397ea01ca02ec74d00b90c6e18d8320838b0d2c0e243518bbe0d42246c06b19c9122e2be8600803b15f400e44878afa124a242c57d091d05a62be81688027163c00944818b16004a23fd0290025058e0b1801282b30564009447d890e004a0aac1550025056e0ad801282c3058400944798902004a234c5ed002511962ee801288c71764009445f8bae004a22dc48b0025111e2f4801288631234009442d890a004a209c50b002510462818012880b13f400943f58e2611e21f9c0270ec90f96344842c87c70e0420843db8dd621721e7c09319290f36713900a87971d341e642198e260862098c56702610c963ad8756814f157c053432186420c92129c0e704a50546073815080af0d2c765403780ae00da1e1c7131b950ed61a58956873b1c4c464402b80561d9a1c6c56d0bf90e1e015870a86e70ec47e9437186960f6a1b7c5290ab10d7627d87d886b313ec7bb435785ca39b21a8c4fb1dd10d3635e8f1c868b0d24466431d8da63d0218bc56708c90c3e27f8d0a860b1a5434f41d183a2081a15ed11302dd0ace81e80d8855b3c4402241fb9a4a03620cac3f51b89048e024856d03f6088c02482b2807b0cdc01e408d9d86023415640c58b12004a061c58d002500f66a08331068625ec0ca89b5018a030c09189b1009200f4159c2e91e422dec1874123832a048c4da4195868625ec6a08331021a1b4c283856f136206543319112832b088c790832d01ce113c7a6847f0a91048e6a080c30cc626f406ec81f16f103166a0822322260adc6a082230189030e0619113066e0adc19b80c5868600f44bd40c38a520cdc1a1897b0212350419882231e423d9419686f905d240f41db81a90362293c21781950116164400940bf84360cb201ecd4114ee01248898331018600f405f81fb09c6) (q (ReplayFast.packedGroup 6 0x76600780fb007a04d462586ff11221dfc4478857110a2b2c09381d90b6e0614234814b1a7208b44be414b829613f43cb83d0845b1ae4345872506fe0a3a0ecc00f01f600f42db85d50dfd01a603480d8830b288433489e2826f125c2da4127824e120406285511b921e5c1404135801e03ec6258135026e028e4e280d90566184c4ed8a35145622341c08717110e00b40514137826a312c00780fb0e2604dc3458185034e06dc08d8179000a0b4c1c083bd1a7235844538c1f0459061609b868b026a1c4c62580fb001e00f412586ff110e22145af8acb08f240240cf8185005a30f20c2c2d10df504de62580fb001e011401e8590826b04d41438a42826b312c07d800f0d161c941bf8185075a32041458295035a149428f80cb03b204d409b825501a23f540bc89af007a2b92143c04501f6312c1e581d9001e00f437f888515960a1c2928797080d0a1e00780fb007a0f2c28e80eb10de0f3417e903f05a608ca129c42d0026054e2e781610d7104b60ad85f50a4a147c07581d881f7075c07d854b09f60c9207dc0fb025a42dc129412d8926158c3ad812d09c618740e581c910de122c264815284a735640228069001e092c19b80fb050e124a125cbff137503ee07d90b7049503ee3ad855f01f5092e6ac80451ab2092c202800f00820c1a125cd59008a003c6ac804104961e5c129830794860a1e37f888515963bdc6ac857a84b326d42e3879884a73bdc00780130fa22ea40bf86a30759092e29287d118d62ea205bca35016e290a0c2c18502fe14943cb801283670f240d9423f95ba15ea0d6c7970cf904e622f8127880a208406240fb89c639ac30e81830fa10076202818502fe17d4292400f9e8e092c007828701f63d7c02980ed07460dfc00e812705ba0d2c37f888511222b2c3be877f027206b411f847907be27bc5088a2b036a3ad474e8a3d01f221148254139803a0a1c12580fb1ebe049c37f88850efa2b2c1a582dd074604e4250823f876e067c2f98d5b142234e44e5419f94560ef44e7413981f60d2c43181270496003c1438f5f00a603b41a383ab0746101412985250d420c1c2fa80c5033e23e44878c9d02720cb411f804e835b1a5c202842d018a004c0d586b90ced049e125800f050e03ec7af805301da0d1c1d1837f003a158c82681ad0bd209643e385270df2013c3cb8863069607848c28143064e290c0da83b7101a15ea07dcf470b72465c125800f0966395422e849507460dfc143801d0dfe221c442888f0c1e203c565877d10ae181c07d89db142228ac1dc83bb09e217cc0e08ca1024e18222dcd1970496003c2598e55083e0e8c1bf8287003a101429283d1085a1bfc44286011596290c1de903f079912ce16e8c2f232e092c007849507460dfc143801d03b21f1c0ea82530dfe22143be8acb110e203c30786070b7203ee38985db077a03ec2598cdd139516e64ed89ef142228ac1dc85b91d363a7419c8433006d183e442889115961dfc30384791eaa0f7a129c4050796094c2904607930625f463e899281f70f041df83bd0492272c411862101f60fd2300c8910efe458c1ef43cb880a0f2c29045e9880a14942f484a70e3d17f66b688588bf72b742edc6d90e6216ec502424b84961a9c14387250bb61a8c16e8311061a0d245ec86531dc117d60098c9709010f2e20283d10796147a2f9c5b90b7628422f8c9e5140e3ad451645d5910a2b2c1e6459195ba0c822bdca0b20063b6a23ec47d0af509660768563209a096429344a1910a2b2c521847995fa3b6c50244078b220f321c1cadd15f90a1e00e804507060dfc1d18347050e3d1c0078053033639540db83a302f20dfc06c84071ab2081a203c3bd0e2a403c5bb405381da014a143cf471ab20a1a1f5c81d02dd0a1e0bc80d9077a1c5416e8207050e06dc0028b77115222b43dc877f07d6066c431834b179e139c0b3852f03c242d21eac65f02dd0a1e10380d905ba13ec5588bfb151614940cd879707d60a1c8684383808a1a2c3924347801e0e8c77e86a5084a0abe31f852485131f1c038425987f2101a129c42d07a108ae5fd8a8b062106b619d904c80870b740fe81ac803b010c198801d218209e45e7417d86363c820b4c3bd0be1010e021919705ba0cc443180ed112a05a413c81fd0a4a106408280c9033e04e411f825282d3010c0768053003a175403340ff868226b2034ca350cd227ba029c41f0f29010e00e82dd0662003c44a830d061603bc0388205218100760be82dd0662014c07c801d10c6225414a804317b20caa021c01d01da2254431814b036e0eac007822b023205f402980f905ba0cc4177822f109e09e40fe83470a4a1fd420c87ab0152032407f818902d2010a00ec2dd0662066c19f821122be0074007807101de0c3200ec33103360cfc108827905ba096418682af0a4a14841d184a702f2007404d80690942076212cc19b067e0844198817d00a603e416e832b04363dea00ec33f042205f406c83bd051206dc00e8258851303640ef817d00a603e419f821116de05bc144804282fb0e0c0cd833f042245841048bc501de348c007405382fa014c108833f033603b444a8567170e003a029c33102fa457c16e8279055e03bc0388e5505ba09e4157884f00a63dea157c30d0a4a107c007417d9e8e05f213cc4fb02ce0cec029c21b00a5) (ReplayFast.packedGroup 6 0x10141b4884b055d002e47d80fb003a081c06c8135024e1c4c001800b02de1a440ef81b71d6a1ee44548120824f10140934135803a0112066c3bd07020b4c17b8f1b0fd20b045658ea90dc5007600e8d97000502061728efa805b301c779401d80061a6c5be8081005a00740668135026f3ce44f74135801e03ec01e8af3001e03ec00181d10d3600f4565877d0032274c4e38eb5133a1bec16880e7083a08ca066c081005a000c00780fb007a1bfc44380cd16be0fb44ed40cd801e03ec00e8081080a000c34d8725026a327c38f8885159604dc2db846908ae111c1e686b909ca033209bc405090203140bf90de826b00f437f8887110a1fe456581351a7202de4e98663138d0206001869b16fa02dc040800f01f6000c01e801d005a23ec34d86ff110a2b2c3be8137029e051434d87130243176c39286ab0241053e09b86ff110a1df456585f3147a239c4f38a090e262b7c2ed8725120613c42fb833903d63c040b38235084a02ec11941378dfe22143be85f3026e28da0a2c9ef1d6a284209bca0b185a27a205dc2d5081102de00e80fb03a1020601680030d36003c07d803d080a1c941bf8f01084a14940658ae503de182a034c2b7137900b6001800f0d36007470886631379007600780fb007a000c0ed869b10f2361c0f7802d001600743ed803d13b6273c38985bb0dfe221456587310d56194c3288855047500b6001800f01f600f44e289b9001626bc1de8383003b1a6c6038d8710f2076c202872520920a5400e817f0bbe37f435984811f76093c32c400b85ce000e00185890006011c517802d001e03ec01e800b0006011c18c8e271f26289437f888716be2afc4ea8319070219ac169809b0a1e2d7c41f8391172a0be427c84f703e618dc20587a700d21bfc3f1838111221dfc5ef4069837e39a2016c003008e003c07d803d00061bfc442877d00d2007c79d899d144a007c073809b1d363a7421780f9044a00b2034c16700061d343d68b150d760634262831f0df500b6114865a8053351454c400b9df2000e00780fb00d202dc00189c501b20acc30989db146a28ac014888716be2e54005802d0809002e0078613056627144ed83810052221c5af82f90196002c2a685208017003c30982b3138a276c1c080fb0052221c5af82f9019603641c88b9511221dfc44788571fae08bc5158a11005a373c1c088f70a1e1c642908567132607043d48b9b026e2f7c1dc85bd0101000e05b806908ba003c07d800b080a13ec0b38003034e046c0bc8045036e0ef416980d11ac2187c0b7821d1ca1000e20287131c92059c37c803d133a000c37f80d1110a2b2c3be87351a860edc10d8e86801702dc03480fb001e002c0d3811b02f2081c38a83bd029e02ec2dd8735115222b43f6877f11ea3614108856f033502ee034814f0a9a003c00581a7016e05e41de871502360f2c29080cb07a2116c05d85b70e6a22a43f688f5183a08440cd82a1011902ee0b684150a9a14841e58e55090205147d580bb12a605546d282610ae9053e007800b034e02dc0bc8381077a1c5416980fb040e046c0348005036e034469c8d93114e066c3fc8245028a053c6b0861f0eea05ba0a7c5670796004c240845b0bf22a0c0d28a58806b19744e9400b80d2002c0b684151de5002e00780fb007a02dc034845d0dfe221c4428b5f15961df40a7871304b211e42ed8abf2012067c154872f0e26203c69c83c313963a6c27885f71cbe002c01a856a829f003c07d803d0dfe223c42b88850efa2b2c44387f916be02dc034850f0e32053c09a8799157e076437686ef1cce1c5434589cb13a21c94297819d07220dfc07c813715ea0be40da81c117ca032c311897c83b3003c07d803d0dfe221c05b888515961fe409a8069029e1cd480481d90cba41120ecc6fb01ce075621885dc826b40fc38a8134829f03ec19041358b6e0bf481f8481077a43da05bc0b7189603ec7248167080a139c3898135120609ac453868b101e391465b84771e0a160c0a2906e826b003c07d806908ba0d7c6258e49008a000e202871302ce0754273803d133a1bfc4438885101e2b2c3be890b03d61cd4398831319ba350c12482350016000c1ec881b016610f4325883e8017002c1f7814c806b187c01a41278d161c941298f008147058c487881280d3003c07d8069080a049c05184fb080a139c389813503be06dc0bc8207077a034455d835d02dd04d6202871309f6059c01e899d0dfe2214565877d0bb611e466e86ab209e10bc21a8bb72089049e07d806909f639240b384e7001e049c4e280d913de2844446888514861df4135868b17163cfa093c0fb024e01a427d81b703be3924273813511521ee45c583ea826b1014389816712060112093c0fb00d213ec0b38e49080a1c4c007803d0dfe2214565890308f20edc4ce877d0c4203e45128cdd085e176c35586f9065e2edc10d89bf0be227a44d3865f029d01a60938068805b1c5c0164127989604d409381d90236077c00780fb02f2081c0d38e2101a2066c7b483d483b3003c07d8c4b024e00f40c281d9138e2b7400c41d9801e03ec6258127007a061437f88851596006433489d082972fbc1b386fa824f312c09a800f01f6143c38c81270b6e052c0ec819b03e2069c08d8179040e0cd40e083811b0a201c40587ed10ae2e6c63281f9026d))) (q (ReplayFast.packedGroup 6 0x167c2bf872506fe0f741b284b5097500d61c780808033221456589f500322e244e4400d8102060c001800d04b6097401d80d1006a05e201dc03b09c2096c3458c911d422e4c31c841309da461420b83af08b6056439284810db6033e0a885f8806b000c040800d04b609740c1803d0076138437f88910efe22143be8acb110e2d7c34589db1392273c4d7903f139609b409789d3231e00d201dc25b0d16039c2189185172500d64e485a913a6232c4e5803b0b4a220421c8249046a02ec5c9807903de31a2006c0810306000c01a820701b206bc08d825b02f21c541de800d034e0b4c6e6819b024e033c1998211108a05bc153861f115209bc2b7814f8cbe077a067c25b02f20e0416980d9077a1c5410380cf02de0a9c30f88a9114e22b43f6879d0ff21dfc2d4827b05ee13bc3b74127806a060c10380d90102096c0bc83bd000606bc00681a71b9a066c08d85b7000a10446c7855b03be0f54067c25b04c205e2006c0350102096c0bc811b01b2060c00182dd051605bc30f814f019e125427083bd054e22ac42b88a902de1c540d7820703e206dc13784e9196a2aec21b82db05b210e4006882b09a21b3430481c1024d053e16e84e10009049e15388a90f7205bc38a81af040e07c40db826f09d232d429782db05b2064a067c0810d164322037c661042100d604080cf0102096c0c1800300de0ef48048127007a09b401a412784b60ef4145803480df020412d828700de049c0328887110a2d7c3fc8acb18121c5458c84b90fae08ec834412780de190c040868b029e0d041a1865d134626241b8842d024e04ec0248677068a1ae420981ab0025053e12d868b0dfe2214565828f181101be13e808104b6060c001806f007a1bfc443888516be1fe4565826d137a274c1c08715029e34e2136c25b0d161acc13085c901ce1bec2088413207e130c01d406f8102096c345828b13a60a641a08343134a262c1b8806f085a04ec024834504d9049e216868b024e030c35c81a9174d0a6637f888515960a3e61086ab024d0a2e34586b3024d0a1e0c18a210306020412d89cf04c203c2093d0c900da049a13ec08104b6060c00189f7139217fc130c68b0d66211433b80d1085a432212dc68b02a6096c21682531c8a104a12dcc5b05ca3c045d2837706f6104c1e48263002a01c422d8570837f0dfc65c40818102011205cc9f5139200644548b4b0dfe2f5401e834118ce2602040c1bf0172060c52180811c4e400c12d83210e6a16dc130425b93aa389c4548173169626fc37f86c91fcd02060f18183144a000c4fd8a4311d602e434d8a0b010216fc51b8b89007a26fc37f8a7d110e2214448843b08722d7c565877d0efe463c097825b046a269c05d88e50a69020634d80811b0d04be5df812e84b71a6c648825b082634bc28185f90982004a130c41101721a6c27084ff01cd078e2088c4a814b087c19540818c72312c20982290b82078c5da8653014a328c040425b8d3614046488412817302e4022425796be2b4c5ed80d50c6502e605c8a428497223c5a9888716be19a40e940b9817206fe0c1800313f6164c51240b9945e02e47f540b395be20fc12d80b3097a182205cca2f030602e437f8331007a0b7424e81bb88261bea05cc1bb037e22145658d390172104412540b98376060c442877d1596000c505832122e2390407c842f0cd227a433589a7044602e47a541bb830639cc5178feb04ae10440c181bb04c200f437f888515963084125cc4b13a906ee3218257049617142e185b70306000c355872f04c200f44fd86ff11221dfc4758149137e0a8c0dd90f5131a09f44ea426188222f3a12bcfef0495095659488d6849728940c1cd590306011211dc2d30702392c5ca41d1a08a274c4de86710e660a8c87a41839ab2290c85b8ef703060744001919713f608ec11942439412262c11fca77091d08ee2758f930476221c6bc89d483073bdc8cb81d1030608ee37f80650579060e3ad91970476221456583cd0b6e0a642098ba90fa2007c437817f0306030c28c849083a3000c77b81d1232e07744fd80671ed2010437f888716be08fc4e889bb13120e045bf423f9c4e3d841de86ff110a2b2c3f5873283a3465c0e88ef7047e35042f08243201108fe11f833100820cdc091824a845b27dc0ecc66b1335074677b822d1c4e07648cb8d410fa20dfc0e88ffd2011074671389bf1ffa07444e8422d8eb61c7c11686d516f107668cb875b000627dc4e489b3077a05cc69c866b217616dc4cd86ab03b1037619880411a823c8408480dc848b2de411186ab065e03e41ce423b993e1c9a119cc5d137508b63ad87230e3e21bc0c185190c361194567422582c2119424041d9853230e420941d18dfe05cc44382a718422d7c3fc82f4837f000c4fd415589ba10840aa4145866a0ccc0a241a580820ad46a0419d8822117c2a0416d83862ef2093c699024e01bc8644155885a12a2095c4110255053e17a8c20828b084415a819a80430084209413588ca0052093c6990b1904865fa850681f7117c20880c4803b12fc061400f882614f2005c36d074a063426c83528007000c6cb8003001604d43488b7c8017007406c80fb040e003c0d38003026a1a44005817905a60e0438a83bd0242006445387f906c2095c33e8cb7180e18e421284848243002c00181350d22) (q (ReplayFast.packedGroup 6 0x292437f88850efa2b2c4438f971fee283c03084cf03d6397c41f8d2106260fc401b87688163000c058402b800611ea00ec14500890006000811b03b205bc0a780010b120764000816f035e069c08d80d90522007401584e709d213ac0db855308be363c06ac335033500ae19881af034e000c01c861f0f36225c0f38661042200ac12d862f1a1100ae01c80cb01aa066c2b680490dee08fc09f842f036e03e40af401d8006138c0b7861f035e079c37a82d305aa0b5c17882f302f21984108801d0d0a21842018335033615b411f838d20710076001803902de198410880d909c6187c0f381f100561a0402286830c5e051428b81b7105a10dc19a8acb0dce066c2ce87350ada1bdc81c81530b6e0072015c5b100562182148c00300720764000811b02de187c0d781a703ce0a441508685073207e417b87ef0fd229c43cd85110c690a86148800103b2046c00181af034e079c14580030072079c06c816f0c3e07c40db826f09d210dc1504291800600e400081d902de046c0d786610422138c30f81a703ce0a44342839903f2398444e885f0fda18d417f840301aa066c2b68cce8523000c01c8001034e0b5c16a86f503b205bc08d81af0cc208440f385b100560994148823f0336035428b883710621fcc44e82ff0c621c72148c0030072079c0d785b10dea03640b781b7086e000c16b82d50dea084406c811b035e079c0f8802b0522145c41882a18b5e1c02148c003036e1bd406c84e3035e079c0f880cb01aa066c2b680490dee40e41a7813f08ea10bc21f80f9085614c424a87b90e010a2e2ce812188be04840e640018002060e0ec81648003000c000809b03061674519425d808e28da12bc047148100060ec80010275075e0ad88b302a5000600180010aa6076412e81831dc2138c51981d7066e012437b86ff08ea1104443842b1622001c2ce84a713a21044129818c83af000c519859d0399000600181d904ba060c51a8ee109c611745198a2d000215b419b80490dee40e437f8475097e34b421f888708562c44003859d031a030c253815313a100060018a07146626247cd833d0b62221c44285af15a62c445af877d1732075c31286270001075e00180391466001c4e88989140e2b4c5cc84e90b3a2d7c2d7883f05aa0b5c1c383e707d216dc00781d71f16090e0f78c6e839b104422f855309c6185c0e6848080030f6c000418383b204ec0ec818304ae197433585290232090c4d2425784ba060c19b856d09c6076412b8ee100921bdc81c84750a6e34b421f842b0dfe129c30b88910dc60e4c0da877f0521095e00181d92115060e12e81d9030609b432e898b1822221c003859d03c6274a0c1c03904da19744c58a09067a1bfc274888715a62c4412b8b991cc2060a136c0032115097611981d983b2046c136828b04ba077a145c00304da07640d7829903cd09b602281d983b2011c1364213800e27520ecc003042627fc50089b3066e27dc4fd86ff110e001c4e4828b03b227c2145c9b3066e1bfc442877d051619a44ee428f80721bfc442877d15960c4c1754213851e084c136428f851e09b414cc59d03750a3e1368003108a02c2145c6b31c2a06ea143c9bb04da2114335899483771acc3288e51088608a407381ba84db26fc19b826c84fb117c208854284db064c4df8039005e3ef2091c34f024509865a78ded103e114202fc75500bd0976422866d0421096e01c8ad684770314218800e8257117c0954213908a019a0ecc6b3108a312c57d8507042608a40f641d780821bfc4438b11032607560178d088327000c520418d800600e4519802f14c9060e2d882d505ae00aa01cc003007104be330866d02de24340ef41278b7e29f437f842f110a2f84328400180020e1a090c4110c5103c61fd857081730ae43b885848103104422b805d8bb212040b08014806b10140ea40199d4a0bb2006c9b309d226d2005c4eb19d1000e0018d970019000e01a800d0006011c51740038006020400c803d00161bfc443800d0032026c2758047094a31d426a8e27107e164c879400380060594005c00d0e9a017400580668103075c0064035806a011201dc5e50bce063479a4035808e003200ccf47001b000c0c1800d0032081c2c981ae8033060c0068003003235c45004019800600640c1803d0dfe2214565800d01021a2c3898035007616ec57e8731076e1aac67780f10b2602e2078c2e500e6157201dc0810006060c345800d003200d401e86ff0102003438988851596221c3fc868b03060da401d87310e6a1aac0cf8a8119da3c0201dc183003226e400687130102000c2e3857f140a00ec4e7819f1c6100ee1b4868b18960e9c780850709da146c7224035806a164c4fb85ff108a076201aca2113721c4c01e86ff110a2b2c44387f9006a0ef4718857f1a7100d64fa803d0dfe221456583c30e26273c01a80f1110a2b2c39881eb0c8605246908669140a3a8c4f140358b8e281407886b30242312a00cc00d000600640d781830b26081a00cc00d0006006450081831ae1006600c8341001a02040c18003006a164c4d0879f0306020400c83411342288442280f0806b266c3cf884502c9006600680810d16060c00186ff0032164c001800d03061bfc4438ad301021a2c00c8aaf110a2b2c1e188910efe1fe4389859b006a273c0cf82a71842) (ReplayFast.packedGroup 6 0x79c1328207034e07c4287816f0cc200d445488a7115a1fb4588877f053216ac2d680cd00f2047431887e10f4e0bdc17f8bdf05ae222201ac16f0cc208440f38207006a001469c81f5049605e41db86ab008a235403e80cf8b2e059c172817b03ae073c738807100ba004c218845b019d00d6103816f069a198432f861f034e00d402281a7040e0db40bc84fb06d2069c0f3828711421dfc44e885f040e0db40bc81df0a9a084413281f501ea0edc3ef82e50ade066c1b281c117be07e40c58634806b0db40bc84fb03ce07c4093804480331acc1b8801900690dd6422804486e31acc06d436d83ce001c1de8d39100a1ea411b4127824e0da62db85bb03ae1202093c6830d0a0d3407a85ad00ed01e614c85ab0b5a01e201cc039024d02ce01c80b283a300e40e84367807217ea001c003099d0ac600182b08203000c08040f5807203d214bc003052d02ae00180aa8037000c00d4273807209ca056c039015905ce01c817286cb000c6d8436380060fda1b0c0390ac10d4e00190a6869b00e44b3431380720c4a1a3c03915bd0cf601c8f28866b000c593432d807232a2195c0391a410c9601c8eb6863f00e452e41cf8006073a183c0031fed0bf6001881685f300e4481426f807209ba17ac0031e250bce0018f9685e3000c7d442a580720a92163c00320550afe0018ff8857b000c80242b580063f02157c0390ce101860018060855700e4757414d80720532154c0390bd50a8601c8e62853300e4730429180722262143c03914c909ee01c843684d300e417a425d80722d1a12dc0390f39095e01c8b7684a7000c479424b80721cc2124c0390e6507ee01c836283eb00e439a41e9800607a20f3c00303cd07ce00189c283d7000c4c841d9800627fa0eac0031475074e0018a28831b000c5244185800627b20c1c003141d05fe00183b28253000c51940cd80721c7203dc003135501ce00189d880cb1a1441a4011800600e40398a330022011c01780cc802300445704031880a0312008c00300e600c450380650c0628cc51a8011145a26ec47180010a1e1bfc02cc0391622342424d8007101e2d7c442889116962b2c3be877f0e561c1c6548f29049205dc4118843108e1f143438059177a0a0c2d981c3116a0fd2018c073145e2b84001800109f601cc0328011145a26ec519800713a200c47f04065800601cc5198a210b2e000c01c807314663efc5108a35002228b44dd88e30002101403d8a0700ca22642d68cf5110e224451785ab032e1a0402882830d562d7c3bf89d1177a0bfc5fa85c903ae0bb463b80cb025101ee5708b11031a000c519800702d62742039c003002201cc03d809b0cba02aa03dc00300e60044000850f0cba28ec51189bd147a01ec570800314762c440038d0913a6165c0b5802e82f71a34129408198b602020b5c08103ae316a03dc03911ce288c7ca8a090dfe221c4428b5916222d7c56585ad0b5639840f5807b00ee20540b586f10dea13cc3b181f305ee19a4207871b0c6905ae01c877d15960c4c84c4073802201cc32e825c80e7197403940998d7201f2039c073002228f45708039002226f447386030002143c58880071cc234244e98a370d021a0c04c84050a5a08940b586b90b1d026600889bd146e001c4e9800100fe28244ce8031027501fe37f811f110901ce0018011211500c6001854b05ca228c48386b9002a316c1e3826906ea05ec5fd8d0302fe09f424282be802300c403f8073002101fe0088031008e02640178ae30072414c38e407395c600e404d804700fd00c60018257002300c436e8010806300441438031108a060a01ac0350d6610141a6858f00e62fd424080e5150603220c1c6ff110e2c440ea4095908a0c82018c0310021016e001803911e6276480282d3070205cc6108d39168e02b487a802b07be0a8c25a87df058e016402d827b1c1a09ca008c0110129057e608897882a71a0401781498d66051633c86cb0dc20aac167409580720a1c0588fbd00021014340802f0d661724779401180221b7437f809500220a1c4438b11108a075208fc0390efa2b2c27885c70db2242c18981eb029102560188011800600e41438095146628d400880cd9f7e2262008c0031466238c340802f00ce3a8c50385c7023e138c008849b0289004639089a304e207d416780cd002227420a2c5a300a1047e0018a330b2e288204ac1fb00720a1c04a8fbd0161025614380b1005e19ac0338d7f0886039c37f88c30d661a044438b4b0b2e001c0ba89a1132e0edc45d84e3188100de35984e31e4d00ae01c888a8003000c0158001020100ae0c1800300024284000802b006e169c0c24037800619a44f64031908a064a015c001007a000c01c802b13fe00044fa89f71366234c37f89fb110e22145a5804716222b2c50080310b5616b403c859715be1cac1df81bb0d6e09245c089f88057000c00090a10072000c00086ff110e2c44015809b008e0252015c001005609b432e902e805700e400086ff110e2c44015803714ca0a6401740378006190c00086ff111e2d4c4438b5f005611744798a29028a02c401b822f023e074c4c84145800628a447986ff111e215c443888508ba1bcc37a85a5028a132c4c8866b049505160018039145229243be8acb1f2e283c03081eb1a4202ca09fc21315c100de00180391452)))) (q (q (ReplayFast.packedGroup 6 0x223c5a984050a1e180c3158095117e0202064c6650cc6266204acc3b1e1d02065058a3700b301644434079805a004418b850f0c0618ac03c86ff110e22144488b110ff22b2c3bf8081118e07cc4d789b520a6033419683bd1692126c1cb808584e60f72040c0db110e2d7c55f800713a601644e54079805a0044202845f08a900e637f8887000e02da016c02d03ce081c2cb802d020200b410380d9034e10140648c4b02f100b601c81d3010200b42ce89f4805b00e4016801103ea00440168081007228ac0f4808500f21fac1b3407983b60d7443c83d700f2121c4088e98810b020401c8a2b03a626e44e7819f0c0a1bfa040c03903a626e41c98a2b11be00b404089f50dfe0a44443888511222d2c2d88b5f000e2b2c3bf8175139e00ac1df8157140a332c19582eb02ee0d843e283f30385020601c8a2b03d200b4202808101a2312c4e740818022076c43c83af01021ab404a4081880a00440ed83d7079e020201cc039010a165c2c981d8818f16744d94085807202142cb818c810b004401681db10f200e40f485bb0dfe2214565824b0d562de471a89090ca100e609682fd005a04b404280c703b200e4068815700e5031e016812d0dfe02140f480c7110e2c4414386810292423a0abc4110f7611a40df412d802200b40428061080a312c7d14085810a0bf4042802d025a07640ab80398072060a0abc02d010a04b40f9822f03c6016a096c845211d0216008802d10f210141d7812d031a2714422839305221bfc34088870c72001c04289da825b00440168879075e10140ed816b0dfe2214565809502ae04b204ac6ff110a2b2c04a416b802221e41d7840502d507d60308a24837f0584240418b8cde01ea0b5c3d70af2020622b85870029018613b88b109a500b60168101005a0cd404081b1002218ac016808103161bfc4438885111e2b2c3be88570b4e0bc40ea8593067a01840b581928317062c4fa41b1944619944d040e593f219944cd4081805a020408040b383de134c0224081805a0cd401680e50166288c4dc81d311be0e4c37f888511222d2c565877f0e560cf401583b7144a074c4fa89b90b3a1bfc442877d110e2d7c58885b10b5e0e4c14888df002218ac0eb805120de316c04083db0506104c02e8a0519960aac3a785b70a560b542e540b3802200b4072862b0316169c0ea81930dfe221c4428acb0efa223c42b833d00c2164c0eb81b080c30d340c182f3060e018472090830496169432580b28363164c040418b8dfe22443bf88851596221c5af8b111366076446989f9050e16b41a68393067a0d1c2d5817700a21e841b082830382306a072c18b045e1bfc44380e5033a164c2d3805a833b076400389c8831726e40e98075139d00b60168011034e062c0b7804504221a245be854e8317081c06c80c9026305e4098804480f31a240dc8c07084a01e2064c1e7000e229c1b6402d805a03247b68a3c819300b4068850f002218ac051818b0dfe221c44280c9144626e40e988df00b22812064cacb0192055e0f4815702ce392417c418b805a034447d80a282af040c35583690495032651b8665134d028e4cb866513a500b600881e9005a028c4e281f3137226d467a86ab020626fa051c02d0dfe221c5af8b110022028c0c68a2b000e0e4c14389db0b2e1a042c584051922301c3168163002613042fc8a830362073c06440a3805a1bfc442877d045e00440ab80a303a607541a9818303263a6c098805a8147055c01686ff110a2b2c4438b1103d20044003818b05ca04c47cf8a25076e0a1c2cb86810b16324460380a282630b94098418b857e2754355810282af1bfc4438011084606e40c98b11050e1a045be402d80220dbc016806881cb26e40f989af20a6065a016c01106de00b406dc15d03a901e617684fb0d12036c1d78c910d72055c072878c805b00440f4836f09f600b41728131144a01e4212841d031623042cb808483170b9427d8c91096e044c166807101ca1ff203cc4fd05ca1bfc4438b1100f21a0414340799922301c32081ef0b2e01e2016d05305221a04016415d8cc60612098c6890df632440b3408582b617d203cc1630502162c0658457037e2b9200cc213110d00460088589010a004406c8019034e046c0f381f10002099403c81790262084433681df008a157c3598e5115f608a410a413180220dd2093c66d03bd021600c80010022046c0b7865f03be198402281e704ca069c06c82110abe04c40bc816f03e2021406781b709e2171c07a819b024e0a1c164889d077e0f043f687b905423ae42e58cdc8263079c0f8838b00f1049e27180cf05ca1a04093809107921b441b28527082a107c2428e4502ce04be0ae80c8824f138c34086b917ea1b8c1668214823b1b5c30b40f589c6012481c81311a5a453a067c405013308940eb857d0dc902162a584fb11461ae404c83b10896005456a84bf153101f62a584fb08be067478380c5039a025a03cc2d3000e0ef440288a7054e3af4124876b005612d415181f703f21f7201ac5cd054d0066008858903d200440f3826501b2081c0d3811b000200d403e88a71622001c0668179008a1a042cb8079003101f600080110236036401a81e7040e01f40028d3902f2011412586ab03ea0edc17c8e35019d01f602286431ca204bc04240798d0201147518370806b) (q (ReplayFast.packedGroup 6 0x6201cc4fb0aaa1152006c00d00d2003406d8039001b00b4008862b062e00344e281f3135e414c02d400d801a00b400883170012180c030809503060af47414061819e0632006c02d00220c5c004800d0043031c0f9400d802200b42a9831700120034010803784820632010c011062e006403a802080333d8c039400d805a003451e8665047e26b2006c011005a154c004800d00320086169831709c6075415e81d9070213ac01090f507be0b040da861703261a2435c846c8043201c401825b159619146104019805a00440068007114e00642db8d388033154c27186170396230427a85c109da01c2006c9d30cca08fc4cb4009805a004400680090132018423281bf006e0082004c00d0032079c0d38179000e0364004819b005a02b405980110102024445382d303e20ef4610876b0d5607bc53a86508167079c0d3817903e202cc2a5835b035d02ce20888a280130064008802d034e02b40c481e702f2001c453880501b2180c08c8009035e16c41de8ebd1a7202cc610408182f2076c0d7812b01b2079c04083e3033502b60068533015902ce7ad84b51dcd02b6006881f005a38d400a801109b60f5c231865316f206643288229018611340ac840d041a20ca040c4e303ce001c453880501b215b41de8d391eb616dc7764019802200340168019013201840838011006f058423282250186104c1ff84ed15921a240ff803680c3020404c80610042018440f87b509b6118c059848110f2056c206807080c3018425880d680c3138c40f80d1009611bc2768061081a01c40ad8571015a1202068c1db103e034400a82211c5e1a24460869d01e10346655846308fa0874007408181320204068810780420892068c1c908ca138c2b686168103002404080d10f69035e28a841281a30264231802101671204062815b0a350206271856d153e0202056c463092102062588080813310441eb850b044a02066be837c8033006403cc0d1031900660168603002218ac00c88c703e626bc82983bd00b6143c37f829111220e5c3bf8285093614b202dc3bd03e6231c4d985af0dfe0a44448839701650066006864300f200640c18073057a016c0b98d3918420cb412e80ad21ea0b0c157401980f200b400686030022414c00c80810dfe0a44443888516961a045af800715961df455f89cb138e25f4395863b065a0efc0f7839b05ee0fcc37a8ebb02ed020637f8887000e06ec4ea401981020064004c879080a158c00485210c763c3c07582008103138c0ed856d027e1a242b980370442005423283a880f300b4006812b00f2016c337818480f300b400680110102104422f812b0f76228c08a854b0a921bfc03c844f110e2d7c003897d04862a6a040c4110aae24ec083827c80f30674570400d805a0044040800d008a00ae34481d70b2a295c13a801520de104c112400d810201e40168011001a28040c688f7138a0e4c2d786ff052222442d8877f14861a0431585950b32295c028842d08620054138828508ca01c41db8ec1001d00360408079005a00ac46389b303e626f406b89b5001a1bfc442889115961df43bf85b106260cf4175839505220a144df83b703ae055c04c40d780560204016812d137d00ae03c802d0022052c0b58a370326180c31589fb0dfe0e4c443888511222b4c5888b5f15961dfc12a85b1050e0cf4015849b141601440ba832b06c2046406b416b829628dc0a58193029605ac8314175931a01441418c6e82d700b403c814b051627ea0a5c081005a004434481d70b2a295c00a814b11ce075437f8b4b0e5608941db8157a0de104a0a5c02d00220204096807902961bfc4438ad3005a0044344859503ae055c74682c6829718ac344816b14ae052c37f416b8c06057e46989f100b21bfa0a5c6890b2a0054232814a82af316c00a8465039204240d9414b83ae221c5a58ad304aa1cac1db906f08260172087c4e3021d04b60eb845f08221202040c0810227063406c80d1938a033e03a89da810301e401686030102069c0b781af02f2025e0f38007114e20141c581f10b620d6c1de8c2100560f7c12e86af01ad025637f88910efe2214565888720a60a4404a88c7136626f44d789b5001a16c419e83bd019d0256003809480331bfc11c80188103020403c802d012e07cc0ec8073057a1bfc1c08173110e34e46108b5f0ff209a204bd053012e231c4d989bd135e26d400683bd0dfe0e5c148888511222b2c3bf8b19019f0a1414740978c0601d404ad0531f42274c46589cb139216bc37f827b0522221c4428891169616c4380828304fe2d7c565877f06c231bc0c7833d01ad020603c802d012a020404b806881671dfc4004097805a01e404a813f005a01e404a808100221a2403e40958822117c0f981d900e60b4c1c08eab1e0e07aa040c081137a26fc01680950cca265204ac09500210206208802d08be020404b8019016628da04bc02d047e0732040d053082200b422f80790102025c0518007100a229c059802b03a102ce3328f0702bd025e008802d012b104427186891e4a154c2a288a30d72052a040c02d110e0a2c0ce407d8822117c2be80c5012e10c42a4811521c2044a03cc02d00f2036403e80cf008901f60f38011034e07c40bc82d3077a02cc3b54079805a004418b8137005a004403c80cf032626fc067807d0dfe) (ReplayFast.packedGroup 6 0x32018c001080a00c4218842d151639ba02cc0592315016e16d82c480b3016437f900911c62744443889100822c443bf8eeb00a30a1424d805080b3197447389d3208a0e1437f8b4905222214448804100ca2b2c3bf82a907b901061de8396807b00042af86b0807300e432e8f88807345245114037800208140fe8288806b31e4000403385de000200ec5a10b4601dc0a3801c80571134082401d8faa0a9200cc69302a900461e28034801b09b40944007844a15f400a40038ba20f1415340018006000400380030562000419b80dd1a82010418c82e905ca088c4228b791ed20acc4d78a4f0fa61aac61b8fcd0d0218e40174007830e1acc0224001800600040238319066e0112000c0030032069c06a8011003206dc0b780d9034e003400183330422000404a801d008a06bc0ef8007107614e40158238800f079c003859d005605e200ec0450d12301c648816701c23cba000c01902de0044001800d034e0ccc1088001003a009e0ef865f023500660018041003200444de800d000635040138095056d009e00c8232803b158c07a4019866e000a006c003001a069c06a8011001a001406c81a703ce000c00c833304220c04098810080330044006816f0236053c0008005040e03640d381e70006159c199821114ee03041808179008a165c202805c8023000c0088019003a069a00cc011000606946874011800600340d380d5001a081c0d381e70006165c0808daf17ce13142a8810d066211a41998ac7042201240468aa91bbd003601e800280171a2435c86e28013230467880708007000c02380450006011c0c980030632011c00d813e8007004400c800300120034019802705ca002c5bc8223149e328c197842f01f209145e680d8806701e40c1402780b601843218dab110a2b2c3be8027005b04cc0c14027823e01e2012cb79149e0d3c6518d06801b004400c8009001a22a45a586ff00c100360898259004a00340104025857a3b6c0c140118022000c17380110006076c00c802d103a21e401283af16f2293c35586bd103e15647e681c70df61a0401985250c7a0b442db80cb03de009c454879904960c7c0c640278fda2d2c17d84a2804b076c40e8bef12961bea00cc011000600b401280270bc600e400c8037160a085c17680238792008a01bc019002200b40018025004e0f2466d4019802200b40018009004a009c01c85e300b2018400c86ff006e221c582821716be01ac0348681064a07cc0ec81eb05a631ca035c1150f6501a601b8217013a045411480e706523fcc07b806d00d6109c1068640806f00dc37f888515962de43558b750491016627185530892049479b40398bc6023c13085570392042c2bb8547013e0784329811d0c31009e1eb881f002a257c28a8b711c7215e46eb8011004e1a742138da2804f1424008402589f6152c28280250bc6150c0d0811103ca32b431d402587ae14546ca83d70a2a152c28280bd14c5003603a8f62800700240168011001a000c0f3816f008a009401081e7034e03640db84f10b8e1a24132835f062e077c21a80270072066c5c1827b011620ec3dc83bf16be203c4548eb90db205343558df680730f2404882e50ac607240848f5901d6073c0d5885300e212341878484804f06dc18b81df086a13c42e3868914ae0d7c35c801517ea19dc255816708ee122426080a9095e2e0c04586af1076203c0a6402583ce23ec010c59d035d000e004802d0c06004431580390006036c03480250b3a01cc0108a00804b04dc012807f1411009628786030c56008637f888f00422d4c0128059053900861c98887110a22445888b5f15961dfc2d18287004e0f0c19e82190b421f140b68076800700e4004802d00220c5c01083170006016e3e6818c80070c5c005809904a607540c181d90b8e3a0c13d800300b60efc1e084390c9608d405d82aa81330c5c039859d062e180c315815e812b138c2b6810f0dee01241a784c7062a3f2403881cb09ad00e60598069012a002404c80b300720034016815d0192023c04880110dfe221c58882e5022a0f241438329065e1a0410d823d0ff62aa432040958072025401640b3805a00e400680b3016a085c0478115079229b205ac55309c6178c1d440b38aa602b617288a3022a0f246028506812f279c33789a4807300240168011012e00e404c4097812e0024016815d015a167465e40ad8072004204bc02d0aa60044271800d0012025c0568217009611cc2228441002a21cc48040ad815a064c2ce80ad062e27ea056c55309c61a2426986b91e4a19dc3718015097e091c2394097805a004418b8009012e026603981d4812f00b411f800d0cca0b94086877b002a0f1c19782bb0a7e269a03cc59d13e101ce2ce89f880b71bfc566824a801b002401686030022003402d81e7034e03640b78179000e229c04b83bd035e3b6c18b81b70a96026202dc079015a07540ae80ad03e6016c1c082d303aa0034004802d00220c5c0ec8eab00e607ac2f18665016a01ea056c009005a02b44de82b700220c5c06340ad80ea016a04cc0910bc6228c08a83fc80b70024016805b016d025627d854b11450206332807a80e7060c1de8e82801b00240168603001a079c0f881a701b205bc0bc82d3000e229c04b83bd035e3b6c19181b70196298a030c1af0b3a079a02dc011062e))) (q (ReplayFast.packedGroup 6 0x4c03380130002000c77080418a6600961e48ba680270094009402b876a0002012c059000200ac4278003004a16740b2402b8056004e0948003004a09b2003c00105be075c02084130026001c21684988057000401583b500b1010600081d7008100ae015805980020d5400182df027605f46834049800207f47c5404184d62e946f2868d0bad00ae000884f009201cc53b83450826059484480010006075c0158b450792005422d8012805700040018de502f6000e015804700060ab40018059008201d403d802b0b3a026a020c00110e2010202cc04100060cc404e40418082019c0008003008200ac16e83311dc214cc25883d317a5010602c804100c600aa020c04100b300ac436813a80830004015884f052d00ae000805900060cc416e808321820104034807f1af601b4027802b17a635f418d81c9038a02bc46080710c9a037a015c0011af60b7435e8c3f0ca200ac194406d800235ec271856d0a662a7c0e4810901be04f2034c0030662016404180412182019c00082dd066215b4299849d0392042409e80df088635fc6a7404180020164001833100d2020c86082dd008201fc036804f012623042e980e9028621c4113406d80f64304036809480830004001833100b2020c03d90c105ba0254076804081070a7c000406980020b7402c8003066201cc8608d9d0572161461f8c9d0452141c0868b1301050166001806900b203fc03d80010006025c86083311dc201843328d7b095a138c2b684ed132e01c407481cb015e185c08285b7198a1a0461140978682269203ac341133500ee00082dd01da225443185630c2223f415a829503c23cbc038803b080a072c27183270c2e01d464e405980020b740018331013e025c32e80590131027e000806900060cc41da813b013b330c00040998686262204bc3431315023600082790abe1ac444d821b03fa029c166824c806f000413c82dd0a96228c44d8037061605fc166824d0436087c1b9406980060234034807b868201ea034c003011a01a404ac341011f2dac4d04069800643040348ee0811b0004001808d03aa0d0c0f5865d18b204a2046c00105ba000c198808f0002000c289813b109e0232047c059007102361a1818080ab118c09a4017800201543bd4003802e000c04680870325023600b800300b701cc05840178006016c0478087051a000402d8017011e0232049c1e916422022047c00100b601fc43c807101de023c5718001019a0dfc17087a4811f000402d86810c76080c3d2408d9c46104c5e7408780fe09dc1278e5080b7005c0338073000500762d185a100ee016c00e4085800213ec359854b06a2226c45188b312be113c133867a810700043b085850452020c06f8ff28103101402e402f8002104c0fe887a802f00040018017005e38ec1bc407f895a000203ac093011e122a029c00100a601c2017c001002e138c00181dd00e600cc03a804b0dfe2214565802f07ca12b4276846f0a6612c4038849100fe167450089c918fa27c203fc4650a1900be001801700fe00bc64c829080ff00cc03980790b3a08b203cce51045214cc6bf84430826119423f848080eb0004001801709c615b4299808f03922e9c64e8616806701cc2af803300960944000855f05ba138c01e82290a2a068c36886170bde32c2039c389000101ae7288229007900ce00081db05ba048c03540178066000c039809b002e2b8c043407383d2000c03986ff110e2c446578681211e1acc4228e350dc2245c167407383d2000c0ed86ff110e2c44039802f21d101ce00086b3108a39446bf8e350452110c14981670112119c230852280db00040ed82dd109e01ae076834b0083127447e403b8002158c0768895209a149c15a83f90851000e00180470326000c035806d00d60104001809b062e00ec659866500e500ee001803b00d701040088003013601ac3328597134101b601d806080d7000c055809a80d300041a582dd10c603b41018e5302ce149420e810480b33a5400040418006011c020403b800200ec3aa820e808300bc02c865d0082274a02cc9d100830e1414840038006016400cc1d5010200043cf81928023144c000400380b201e40018059002201b403980010a260c5c03040118006006402080110dfd01463bd80828083000c7b180010006016428985970cca032418b89a080230ef44438885112201045888acb0efe3bac238801116320a1424d878a8033000400180590c561e7c00c80a30dfe0ef4443889100822c443bf859d1dd6234c0284019800201643448b7d11b9000e02c807f0006290c0008a3d0f3e002c064400380d6006447389d3208a27e41c2806914121bfc2d78b49110e221444880410ff22b2c3bf800301090066000866300ea199403f806b00b2002c4d38001001608241a483b522c221ec17a864101e617d2005c00109c61a2400c81b9060a064431d841700e2080c07184130b02054400a825f001501fe035833503d201ac02c806900021bfc443888516222b2c65782bf0d021aac190879f028901ae000806b00b215a4289806080d701640358079947a00042898f6c80eb23744f4406b80d601b64e98a23070a065a035c00100b2144c0f4806b0dfe221456582bf0d56040c190406b80b20d64064406988220172032c20b00010186064809680bb2f3c000405980b2) (q (ReplayFast.packedGroup 6 0x3400881b70026007c00a8cb101f2045c1ce80910d56114c5db4015800208a41db83c9011610bc7a8401388d6002a008c8fb00150036001800d000201ac022400f80060034009800a801b000c00482070016165c05c400b8006002400680d902f20ef41c280050422002c003819b02360004321803303be003c0db8081023e05a40458897100603f421990c50b4206f2007c0030002002c04280448017000c004817901b2001c0cd8001040e001410881e9067e054c74040078006162400180450016001c00086b3001d002e003800500020094064803a800f000c00380010146010440f80290089001e001800902f207a4103800501b20464000823702a6308a002c0730003000c2c480030012000400280208003000c000816f000a004408080c10422002c2a74005800600040b780450d1203045be854f042100060048003000a0084000400580060004002816f008a000c08d800700dd003e2b18095013a149c0b3826b00a63bfa003c003000e197c0ef80490079001e00180090b2e081a000c003000a00040228003000e0402000c003000a000405e8044800300140008011080a05ec04c80b68003000c0b7811b00de000c00a8001000a05bc0078045013e0062007c00f0aa601d402380ad11da005a00cc54b09f602a428f88b300e2127c72280ba802b000c00288fb0201000600280150032000c2ab807500460094061810d0156015c000804f076205042a38ca30106072c1b18044803302bc00ac003018e0402002c00302de046c03780030236006400d801d035e00140bc8011004e00ac2db8047005e024c2be80c5090210c4050802d014a0052016c047035202fc23f402b8012000c00681b702de187c06c8d39184622a434286830b621ee413780771c820b6c16c8564804f011c00d8019003a00bc002801102420134021812108be03ec03e848108620564459401d8012000c010401b800600140b78003023600ac0a74019801a0024001800502f203641de838502de046c30f8019003606dc2e38d611db6308c16c88a9114e1a1402387b90ff2023400e833903bd006e0028047006d006600181790022001400c80d902de006c023808c8037000c00d81b70a1e180c08d81df004e16dc0184027801200341de83851a72308c45488a709361a1429687b90ff205c45c586f503f5006e2a580ce803302c404e4005800605bc08d810100de000c004817901b2081c0f483bd070a00640cd81c1006a06dc0028257184622ac456868110ae1dfc30483e1099a0b0437440198006046c059814e8027001c022401180060112007c003004d003600181f08013079c001c0030036004c00681eb0686002400780110dfe2214565877d0059004600680090006076c028818b0309003e004805b001b0034004800f00060354053828d001f000c03a800d10f2026401c80b51a910036006841b001a003c116807b011e19ac7c4400f80c60022006c0730013003400c803f002203942ce8011007e000c07280610026430400680750b4e06c400386ff110e2b4c02a800900fe02d4069815b02c62304662400989c6004c0258003013201b4004869d062a01646628c8f0c1a003a02ac0130006001c03a80cb01e6019402a80d309ce318431e406580ce0022008c01100190026001806d00d2002201fc00d000601440308423062e06c401c8597080a149201cc09711820192006c00d007e059401c901700f7000c2ce80068073003401f8038802f005c00a403f8006006c80b8ee10276000c04f8075008e0124066808d03d200fc03d8097011222cc03884150906137c254403f800601d404c841f0d1a137c36f86b901a2022401f812e81a3000c04c8483095100b60c68003014e00b403a87bb07920b2a053c07500ba104c02c8229014e2ed441980d10ca601a4651837681ab004435983e503720654328409b81821a2400381e90291014602880d50c16230404b809a80ab01d465c80550901018e0018075185e004c6a4826b045217b42fe81ed00c60d5a014c075185e35240148bb681a3058465587f120e6110c0b140cf839a04e205ec075080a05ec0eb80991fe2303406840bb817a02ec0388263035902de2028075008e012405b807b0476025c0678ceb00e210642418d13080217e401e845881470f2405140b980ea101437d400181720002069c0d300010356591800081a308ac000404380860002067c2e30001033613c800081930dac00040c795620002061c2b9000103063cf8000817b1f1c00040bb8d62000205bd0e7000102d617080008167213c000405780ae0002058c33b000102be18e80008113022400040ab8ec20002054c89b0001029e711800081472e9c000409f8536000204ed04d0001026e7f2800081333794000409781de000204ac0ed0001024e16e800081070c2c000407f8622000203dc30d000101d616f800080db0e7c000406987420002033c3090001018e181800080b3080c000405184120002023c349000100961a580008027000c009801b808e006a009c00100a2000c16f801300b2018401280010026000c16f805900a201fc031402580020b7c1a58231175a1a74012853a80c7024c34e823080b33f0c00040518026000c00084ed0461008e000834b05be16146ce810d00460142029c00110c6225414a83a100a5010602080008027) (ReplayFast.packedGroup 2 0x2003402f80030012001c0d7859d00060114000800b0012000c00381af0b3a000c0228003001a00141088001023601e4093400d8006001c080400b8136021a003c001000e076c40e805c800f000c2c48003001e002c06c80070002)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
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
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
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
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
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
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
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
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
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
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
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
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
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
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z967 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z970 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1005 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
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
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1216 := (m.sepC 24 (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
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
  have Z1359 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1362 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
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
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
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
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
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
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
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
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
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
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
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
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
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
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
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
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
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
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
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
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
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
  intro h32 h44 h46 h52 h53 h58 h59 h64 h91 h113 h120 h122 h123 h125
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u113 := negOk (f:=f) (i:=113) (fun eq => h113 ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mp eq))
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
  have u27 := (R u91 Z1322 91)
  have u96 := (R u32 Z1587 32)
  have u110 := (R u46 Z2329 46)
  have u116 := (R u52 Z2647 52)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2458782 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3613,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z878,Z4122,Z878,Z878⟩,(R Z1687 u113 113),Z2434⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3841,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u6 Z1074 6),Z1883,Z2753⟩,⟨⟨(R Z498 u27 27),Z3943,(R Z498 u27 27),(R Z498 u27 27)⟩,Z1296,(R u121 Z2100 121),Z3097⟩,⟨⟨(R u70 Z670 70),Z4021,(R u70 Z670 70),(R u70 Z670 70)⟩,(R u32 Z1482 32),(R u46 Z2283 46),Z3341⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3656,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z931,Z4140,Z931,Z931⟩,Z1731,(R u57 Z2496 57)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3879,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u7 Z1118 7),(R u70 Z1941 70),(R u120 Z2793 120)⟩,⟨⟨(R Z550 u44 44),Z3963,(R Z550 u44 44),(R Z550 u44 44)⟩,(R u91 Z1360 91),(R (R Z2166 u110 110) u122 122),(R (R Z3206 u122 122) u125 125)⟩,⟨⟨(R u71 Z717 71),Z4040,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1513,(R u46 Z2337 46),Z3412⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3724,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z982,(R Z4160 u53 53),Z982,Z982⟩,Z1774,(R (R Z2593 u116 116) u122 122)⟩,⟨⟨(R u65 Z405 65),Z3904,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1163,(R u71 Z1999 71),(R u120 Z2840 120)⟩,⟨⟨Z578,Z3981,Z578,Z578⟩,(R u32 Z1393 32),(R Z2217 u123 123),(R (R Z3258 u123 123) u125 125)⟩,⟨⟨(R u32 Z758 32),Z4060,(R u32 Z758 32),(R u32 Z758 32)⟩,(R u32 Z1544 32),Z2389,Z3445⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3780,(R u70 Z272 70),(R u70 Z272 70)⟩,Z1037,Z1826,(R u52 Z2651 52)⟩,⟨⟨Z451,Z3924,Z451,Z451⟩,(R u121 Z1251 121),(R u120 Z2051 120),(R u120 (R Z2907 u116 116) 120)⟩,⟨⟨Z622,Z4001,Z622,Z622⟩,Z1450,Z2261,Z3317⟩,⟨⟨(R u65 Z821 65),Z4104,(R u65 Z821 65),(R u65 Z821 65)⟩,(R (R u32 Z1611 32) u64 64),Z2414,Z3546⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3617,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z886,Z4126,Z886,Z886⟩,Z1704,(R (R Z2460 u44 44) u64 64)⟩,⟨⟨(R u71 Z308 71),Z3860,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u70 Z1089 70),Z1890,(R u120 Z2780 120)⟩,⟨⟨(R u91 Z506 91),Z3947,(R u91 Z506 91),(R u91 Z506 91)⟩,Z1312,(R u121 Z2107 121),(R (R (R Z3102 u116 116) u122 122) u123 123)⟩,⟨⟨Z686,Z4025,Z686,Z686⟩,Z1487,(R (R Z2323 u110 110) u125 125),Z3372⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3690,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R u91 Z939 91),Z4145,(R u91 Z939 91),(R u91 Z939 91)⟩,Z1742,(R Z2511 u53 53)⟩,⟨⟨Z368,Z3883,Z368,Z368⟩,(R u7 Z1130 7),(R Z1952 u110 110),Z2804⟩,⟨⟨Z554,Z3967,Z554,Z554⟩,(R (R u91 Z1371 91) u123 123),Z2170,Z3211⟩,⟨⟨(R u71 Z726 71),Z4045,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1525,(R u46 Z2342 46),Z3418⟩⟩,⟨⟨⟨Z187,Z3746,Z187,Z187⟩,⟨Z994,Z4167,Z994,Z994⟩,Z1780,(R u52 Z2600 52)⟩,⟨⟨Z417,Z3908,Z417,Z417⟩,(R u120 Z1193 120),(R u71 Z2004 71),Z2845⟩,⟨⟨Z596,Z3987,Z596,Z596⟩,(R u91 Z1403 91),(R Z2222 u123 123),(R (R Z3263 u123 123) u125 125)⟩,⟨⟨Z772,Z4079,Z772,Z772⟩,(R u91 Z1572 91),Z2395,Z3477⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3811,(R u70 Z276 70),(R u70 Z276 70)⟩,Z1045,Z1832,(R u52 Z2661 52)⟩,⟨⟨Z459,Z3928,Z459,Z459⟩,(R u121 (R u91 Z1258 91) 121),(R u57 Z2067 57),(R u120 (R Z2911 u116 116) 120)⟩,⟨⟨(R Z630 u69 69),(R Z4005 u53 53),(R Z630 u69 69),(R Z630 u69 69)⟩,Z1454,Z2265,Z3321⟩,⟨⟨(R u65 Z832 65),(R Z4108 u53 53),(R u65 Z832 65),(R u65 Z832 65)⟩,(R u1 Z1644 1),Z2419,Z3563⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3623,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z896,Z4131,Z896,Z896⟩,Z1716,Z2469⟩,⟨⟨(R u71 Z312 71),Z3864,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u70 Z1097 70),(R Z1901 u69 69),Z2784⟩,⟨⟨Z513,Z3955,Z513,Z513⟩,(R Z1320 u122 122),(R u46 Z2122 46),(R u57 Z3112 57)⟩,⟨⟨(R u7 Z695 7),Z4030,(R u7 Z695 7),(R u7 Z695 7)⟩,(R u32 Z1493 32),(R Z2328 u125 125),Z3378⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3710,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R u52 Z958 52),Z4150,(R u52 Z958 52),(R u52 Z958 52)⟩,Z1748,(R u52 Z2554 52)⟩,⟨⟨(R u1 Z379 1),Z3896,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u71 Z1146 71),(R u7 Z1968 7),(R (R Z2829 u53 53) u56 56)⟩,⟨⟨Z560,Z3973,Z560,Z560⟩,Z1375,(R (R Z2194 u44 44) u59 59),(R (R Z3232 u59 59) u64 64)⟩,⟨⟨(R u71 Z732 71),Z4051,(R u71 Z732 71),(R u71 Z732 71)⟩,(R Z1530 u96 96),(R u46 Z2348 46),Z3427⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3757,(R u6 Z255 6),(R u6 Z255 6)⟩,(R Z1001 u116 116),Z1789,(R (R (R Z2641 u113 113) u116 116) u123 123)⟩,⟨⟨Z433,Z3916,Z433,Z433⟩,Z1216,(R Z2034 u56 56),Z2850⟩,⟨⟨Z607,Z3993,Z607,Z607⟩,(R u91 Z1410 91),Z2253,(R u120 Z3295 120)⟩,⟨⟨(R Z790 u96 96),Z4083,(R Z790 u96 96),(R Z790 u96 96)⟩,(R u91 Z1578 91),Z2401,Z3508⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3824,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,Z1057,(R Z1849 u116 116),(R (R u52 Z2673 52) u56 56)⟩,⟨⟨Z468,Z3934,Z468,Z468⟩,Z1271,(R u57 Z2076 57),(R u57 Z2926 57)⟩,⟨⟨(R u46 (R u6 Z642 6) 46),Z4011,(R u46 (R u6 Z642 6) 46),(R u46 (R u6 Z642 6) 46)⟩,Z1468,Z2269,Z3325⟩,⟨⟨Z847,Z4113,Z847,Z847⟩,(R u1 Z1656 1),Z2424,Z3569⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3641,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z924 u27 27),(R Z4135 u53 53),(R Z924 u27 27),(R Z924 u27 27)⟩,Z1724,(R Z2484 u110 110)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3874,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u70 Z1103 70),(R u46 (R u6 Z1923 6) 46),Z2788⟩,⟨⟨Z527,Z3959,Z527,Z527⟩,(R u91 Z1353 91),Z2145,Z3158⟩,⟨⟨(R u7 Z703 7),Z4036,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1499,(R u46 Z2333 46),Z3385⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3716,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z972,Z4155,Z972,Z972⟩,Z1760,(R (R (R Z2588 u113 113) u116 116) u122 122)⟩,⟨⟨(R u65 Z396 65),Z3900,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u71 Z1153 71),(R u71 Z1991 71),(R u120 Z2836 120)⟩,⟨⟨Z574,Z3977,Z574,Z574⟩,Z1389,Z2203,(R Z3237 u59 59)⟩,⟨⟨Z746,Z4055,Z746,Z746⟩,(R u32 Z1536 32),Z2383,Z3437⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3763,(R u6 Z261 6),(R u6 Z261 6)⟩,Z1005,Z1797,(R (R Z2645 u116 116) u123 123)⟩,⟨⟨Z443,Z3920,Z443,Z443⟩,(R u57 Z1234 57),(R u120 Z2043 120),(R u120 Z2895 120)⟩,⟨⟨Z613,Z3997,Z613,Z613⟩,Z1417,Z2257,Z3302⟩,⟨⟨(R u1 Z800 1),Z4088,(R u1 Z800 1),(R u1 Z800 1)⟩,(R u32 Z1590 32),Z2410,Z3521⟩⟩,⟨⟨⟨(R u7 Z293 7),Z3835,(R u7 Z293 7),(R u7 Z293 7)⟩,(R u6 Z1067 6),(R (R Z1875 u5 5) u53 53),(R (R Z2748 u113 113) u125 125)⟩,⟨⟨Z474,Z3938,Z474,Z474⟩,(R Z1292 u58 58),(R u57 Z2083 57),(R u121 Z2944 121)⟩,⟨⟨(R u46 (R u6 Z653 6) 46),Z4015,(R u46 (R u6 Z653 6) 46),(R u46 (R u6 Z653 6) 46)⟩,(R Z1478 u125 125),Z2273,Z3333⟩,⟨⟨Z863,Z4117,Z863,Z863⟩,(R u65 Z1675 65),Z2430,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3614,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z880,Z4123,Z880,Z880⟩,Z1693,Z2435⟩,⟨⟨(R u71 Z301 71),Z3854,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u6 Z1076 6),Z1884,Z2770⟩,⟨⟨(R Z500 u27 27),Z3944,(R Z500 u27 27),(R Z500 u27 27)⟩,Z1306,(R u121 Z2102 121),(R (R (R Z3099 u116 116) u122 122) u123 123)⟩,⟨⟨(R u70 Z673 70),Z4022,(R u70 Z673 70),(R u70 Z673 70)⟩,(R u32 Z1483 32),Z2302,Z3351⟩⟩,⟨⟨⟨Z35,Z3663,Z35,Z35⟩,⟨(R u91 Z933 91),Z4141,(R u91 Z933 91),(R u91 Z933 91)⟩,Z1733,(R u57 Z2497 57)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3880,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u7 Z1120 7),(R u70 Z1944 70),(R u120 Z2794 120)⟩,⟨⟨(R Z551 u44 44),Z3964,(R Z551 u44 44),(R Z551 u44 44)⟩,(R u91 Z1362 91),(R Z2167 u122 122),(R (R (R Z3207 u110 110) u122 122) u125 125)⟩,⟨⟨(R u71 Z720 71),Z4041,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1514,(R u46 Z2339 46),Z3413⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3735,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z983,(R Z4161 u53 53),Z983,Z983⟩,Z1775,Z2594⟩,⟨⟨(R u65 Z409 65),Z3905,(R u65 Z409 65),(R u65 Z409 65)⟩,(R u32 Z1168 32),(R u71 Z2000 71),(R u120 Z2841 120)⟩,⟨⟨Z579,Z3982,Z579,Z579⟩,(R u32 Z1394 32),(R Z2219 u123 123),(R (R Z3259 u123 123) u125 125)⟩,⟨⟨Z761,Z4061,Z761,Z761⟩,Z1549,Z2390,Z3446⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3787,(R u70 Z273 70),(R u70 Z273 70)⟩,Z1039,Z1827,(R u52 Z2655 52)⟩,⟨⟨Z453,Z3925,Z453,Z453⟩,(R u121 Z1252 121),(R u120 Z2054 120),(R u120 (R Z2908 u116 116) 120)⟩,⟨⟨Z625,Z4002,Z625,Z625⟩,Z1451,Z2262,Z3318⟩,⟨⟨(R u65 Z824 65),Z4105,(R u65 Z824 65),(R u65 Z824 65)⟩,(R (R u32 Z1612 32) u64 64),Z2415,Z3547⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3618,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z889,(R Z4127 u53 53),Z889,Z889⟩,Z1707,Z2466⟩,⟨⟨(R u71 Z309 71),Z3861,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u70 Z1091 70),Z1892,(R u120 Z2781 120)⟩,⟨⟨Z507,Z3948,Z507,Z507⟩,(R Z1317 u122 122),(R u121 Z2109 121),(R (R Z3104 u116 116) u122 122)⟩,⟨⟨(R u7 Z688 7),Z4026,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1488,(R (R Z2325 u110 110) u125 125),Z3373⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3696,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R u91 Z942 91),Z4146,(R u91 Z942 91),(R u91 Z942 91)⟩,Z1744,Z2541⟩,⟨⟨(R u1 Z370 1),Z3885,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u71 Z1139 71),Z1958,Z2806⟩,⟨⟨Z556,Z3968,Z556,Z556⟩,(R (R u91 Z1372 91) u123 123),(R (R Z2191 u44 44) u59 59),Z3225⟩,⟨⟨(R u71 Z727 71),Z4046,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1526,(R u46 Z2343 46),Z3422⟩⟩,⟨⟨⟨Z188,Z3752,Z188,Z188⟩,Z998,Z1783,Z2606⟩,⟨⟨Z421,Z3911,Z421,Z421⟩,(R u120 Z1196 120),Z2005,Z2846⟩,⟨⟨Z599,Z3988,Z599,Z599⟩,(R u91 Z1404 91),Z2250,Z3291⟩,⟨⟨Z778,Z4080,Z778,Z778⟩,(R u91 Z1573 91),Z2396,Z3488⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3816,(R u70 Z277 70),(R u70 Z277 70)⟩,Z1048,Z1836,(R u52 Z2662 52)⟩,⟨⟨Z460,(R Z3929 u53 53),Z460,Z460⟩,(R u121 Z1260 121),(R u57 Z2070 57),(R u57 Z2923 57)⟩,⟨⟨Z633,(R Z4006 u53 53),Z633,Z633⟩,Z1456,Z2266,Z3322⟩,⟨⟨(R u65 Z835 65),Z4110,(R u65 Z835 65),(R u65 Z835 65)⟩,(R u1 Z1649 1),Z2420,Z3564⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3632,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z897,Z4132,Z897,Z897⟩,Z1718,Z2470⟩,⟨⟨(R u71 Z313 71),Z3866,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u70 Z1099 70),(R Z1902 u69 69),Z2785⟩,⟨⟨(R u91 Z516 91),Z3956,(R u91 Z516 91),(R u91 Z516 91)⟩,(R Z1321 u122 122),(R u46 Z2124 46),(R u57 Z3117 57)⟩,⟨⟨(R u7 Z697 7),Z4031,(R u7 Z697 7),(R u7 Z697 7)⟩,(R u32 Z1494 32),(R u46 Z2330 46),Z3380⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3712,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R u52 Z964 52),Z4151,(R u52 Z964 52),(R u52 Z964 52)⟩,Z1751,(R u52 Z2557 52)⟩,⟨⟨(R u1 Z382 1),Z3897,(R u1 Z382 1),(R u1 Z382 1)⟩,(R u71 Z1148 71),(R u7 Z1977 7),(R u120 Z2833 120)⟩,⟨⟨Z567,Z3974,Z567,Z567⟩,(R u32 Z1386 32),(R (R Z2195 u44 44) u59 59),(R (R Z3233 u59 59) u64 64)⟩,⟨⟨Z735,Z4052,Z735,Z735⟩,(R Z1531 u96 96),(R u46 Z2351 46),Z3432⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3758,(R u6 Z256 6),(R u6 Z256 6)⟩,(R Z1002 u116 116),Z1794,(R (R (R Z2642 u113 113) u116 116) u123 123)⟩,⟨⟨Z434,Z3917,Z434,Z434⟩,(R u57 Z1223 57),(R Z2035 u56 56),(R u120 Z2887 120)⟩,⟨⟨Z609,Z3994,Z609,Z609⟩,(R u91 Z1411 91),Z2254,Z3296⟩,⟨⟨(R Z791 u96 96),Z4084,(R Z791 u96 96),(R Z791 u96 96)⟩,(R u91 Z1579 91),Z2404,Z3512⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3825,(R u7 Z285 7),(R u7 Z285 7)⟩,(R u6 Z1060 6),(R Z1850 u116 116),Z2729⟩,⟨⟨Z469,Z3935,Z469,Z469⟩,Z1272,(R u57 Z2078 57),(R u57 Z2927 57)⟩,⟨⟨(R u6 Z644 6),Z4012,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1471,Z2270,Z3327⟩,⟨⟨Z854,Z4114,Z854,Z854⟩,Z1661,Z2425,Z3570⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3645,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u91 Z926 91),Z4137,(R u91 Z926 91),(R u91 Z926 91)⟩,Z1725,(R Z2485 u110 110)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3875,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,Z1105,(R u46 (R u6 Z1925 6) 46),(R u120 Z2790 120)⟩,⟨⟨Z528,Z3960,Z528,Z528⟩,(R u91 Z1354 91),Z2147,(R u46 Z3178 46)⟩,⟨⟨(R u7 Z704 7),Z4037,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1500,(R u46 Z2334 46),Z3386⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3718,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z978,Z4156,Z978,Z978⟩,Z1763,(R (R (R Z2589 u113 113) u116 116) u122 122)⟩,⟨⟨(R u65 Z399 65),Z3901,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u71 Z1155 71),(R u71 Z1993 71),(R u120 Z2837 120)⟩,⟨⟨Z575,Z3978,Z575,Z575⟩,Z1390,Z2209,Z3245⟩,⟨⟨(R u32 Z749 32),Z4056,(R u32 Z749 32),(R u32 Z749 32)⟩,(R u32 Z1537 32),Z2385,Z3439⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3773,(R u6 Z263 6),(R u6 Z263 6)⟩,Z1006,Z1798,(R (R Z2646 u113 113) u123 123)⟩,⟨⟨Z446,Z3921,Z446,Z446⟩,(R u57 Z1235 57),(R u120 Z2045 120),(R u120 Z2899 120)⟩,⟨⟨Z616,Z3998,Z616,Z616⟩,Z1421,Z2258,(R u120 Z3304 120)⟩,⟨⟨(R u1 Z802 1),Z4089,(R u1 Z802 1),(R u1 Z802 1)⟩,(R u32 Z1601 32),Z2411,Z3522⟩⟩,⟨⟨⟨(R u7 Z294 7),Z3837,(R u7 Z294 7),(R u7 Z294 7)⟩,(R u6 Z1069 6),(R (R Z1876 u5 5) u53 53),(R Z2750 u125 125)⟩,⟨⟨Z478,Z3940,Z478,Z478⟩,(R Z1293 u58 58),(R u121 Z2093 121),(R (R (R (R u121 (R Z2945 u113 113) 121) u122 122) u123 123) u125 125)⟩,⟨⟨(R u70 Z661 70),Z4016,(R u70 Z661 70),(R u70 Z661 70)⟩,(R Z1479 u125 125),Z2274,Z3335⟩,⟨⟨Z868,(R Z4118 u53 53),Z868,Z868⟩,(R u65 Z1679 65),Z2431,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3615,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z882,Z4124,Z882,Z882⟩,Z1695,(R u46 Z2437 46)⟩,⟨⟨(R u71 Z302 71),Z3858,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u6 Z1077 6),Z1886,Z2771⟩,⟨⟨(R u91 Z503 91),Z3945,(R u91 Z503 91),(R u91 Z503 91)⟩,Z1307,(R u121 Z2104 121),(R (R (R Z3100 u116 116) u122 122) u123 123)⟩,⟨⟨(R u70 Z676 70),Z4023,(R u70 Z676 70),(R u70 Z676 70)⟩,(R u32 Z1485 32),Z2315,Z3352⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3670,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R u91 Z935 91),(R Z4142 u53 53),(R u91 Z935 91),(R u91 Z935 91)⟩,Z1736,(R u57 Z2502 57)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3881,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u7 Z1124 7),(R u70 Z1947 70),Z2796⟩,⟨⟨(R Z552 u44 44),Z3965,(R Z552 u44 44),(R Z552 u44 44)⟩,(R u91 Z1365 91),(R (R Z2168 u110 110) u122 122),(R (R (R Z3209 u110 110) u122 122) u125 125)⟩,⟨⟨(R u71 Z721 71),Z4042,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1516,(R u46 Z2340 46),Z3415⟩⟩,⟨⟨⟨Z161,Z3742,Z161,Z161⟩,⟨Z988,Z4165,Z988,Z988⟩,Z1777,(R u52 Z2595 52)⟩,⟨⟨(R u65 Z411 65),Z3906,(R u65 Z411 65),(R u65 Z411 65)⟩,(R u32 Z1174 32),(R u71 Z2002 71),Z2843⟩,⟨⟨Z580,Z3983,Z580,Z580⟩,Z1395,(R Z2220 u123 123),(R (R Z3260 u123 123) u125 125)⟩,⟨⟨Z766,Z4062,Z766,Z766⟩,Z1550,Z2392,Z3469⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3789,(R u70 Z274 70),(R u70 Z274 70)⟩,Z1041,Z1829,(R u52 Z2656 52)⟩,⟨⟨Z454,Z3926,Z454,Z454⟩,(R u121 (R u91 Z1255 91) 121),Z2059,(R u120 Z2909 120)⟩,⟨⟨(R Z627 u69 69),Z4003,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1452,Z2263,Z3319⟩,⟨⟨(R u65 Z826 65),Z4106,(R u65 Z826 65),(R u65 Z826 65)⟩,(R (R u32 Z1613 32) u64 64),Z2416,Z3548⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3619,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z892,Z4129,Z892,Z892⟩,Z1710,Z2467⟩,⟨⟨(R u71 Z310 71),Z3862,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u70 Z1093 70),Z1895,(R u120 Z2782 120)⟩,⟨⟨(R u91 Z510 91),Z3951,(R u91 Z510 91),(R u91 Z510 91)⟩,(R Z1318 u122 122),Z2112,(R u57 Z3106 57)⟩,⟨⟨(R u7 Z691 7),(R Z4027 u53 53),(R u7 Z691 7),(R u7 Z691 7)⟩,Z1490,(R (R Z2326 u110 110) u125 125),Z3375⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3707,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z947,Z4147,Z947,Z947⟩,Z1745,Z2548⟩,⟨⟨(R u1 Z373 1),Z3886,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u71 Z1142 71),(R u7 Z1965 7),Z2823⟩,⟨⟨Z557,(R Z3969 u53 53),Z557,Z557⟩,(R (R u91 Z1373 91) u123 123),(R Z2192 u44 44),Z3226⟩,⟨⟨(R u71 Z729 71),Z4047,(R u71 Z729 71),(R u71 Z729 71)⟩,(R Z1528 u96 96),(R u46 Z2345 46),Z3424⟩⟩,⟨⟨⟨Z189,Z3754,Z189,Z189⟩,(R Z999 u116 116),Z1784,(R Z2620 u59 59)⟩,⟨⟨Z424,Z3912,Z424,Z424⟩,(R u120 Z1202 120),Z2011,Z2847⟩,⟨⟨(R Z601 u5 5),Z3991,(R Z601 u5 5),(R Z601 u5 5)⟩,(R u91 Z1405 91),Z2251,(R u120 Z3292 120)⟩,⟨⟨(R Z786 u96 96),Z4081,(R Z786 u96 96),(R Z786 u96 96)⟩,Z1575,Z2398,Z3491⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3818,(R u70 Z278 70),(R u70 Z278 70)⟩,(R Z1051 u69 69),(R Z1846 u116 116),(R u52 Z2663 52)⟩,⟨⟨Z463,(R Z3930 u53 53),Z463,Z463⟩,(R u121 Z1261 121),(R u57 Z2072 57),(R u57 Z2924 57)⟩,⟨⟨(R u6 Z635 6),Z4009,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1460,Z2267,Z3323⟩,⟨⟨(R Z840 u113 113),Z4111,(R Z840 u113 113),(R Z840 u113 113)⟩,(R u1 Z1650 1),Z2421,Z3566⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3635,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z898,Z4133,Z898,Z898⟩,Z1721,(R Z2482 u110 110)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3868,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u70 Z1100 70),Z1905,Z2786⟩,⟨⟨(R u91 Z519 91),Z3957,(R u91 Z519 91),(R u91 Z519 91)⟩,(R u91 Z1350 91),(R u46 Z2135 46),(R u57 Z3118 57)⟩,⟨⟨(R u7 Z700 7),Z4032,(R u7 Z700 7),(R u7 Z700 7)⟩,(R u32 Z1496 32),(R u46 Z2331 46),Z3382⟩⟩,⟨⟨⟨Z88,Z3713,Z88,Z88⟩,⟨(R u52 Z967 52),Z4152,(R u52 Z967 52),(R u52 Z967 52)⟩,Z1754,(R Z2566 u58 58)⟩,⟨⟨(R u1 Z383 1),Z3898,(R u1 Z383 1),(R u1 Z383 1)⟩,(R u71 Z1150 71),(R u7 Z1978 7),(R u120 Z2834 120)⟩,⟨⟨Z568,Z3975,Z568,Z568⟩,(R u32 Z1387 32),(R Z2196 u59 59),(R (R Z3234 u59 59) u64 64)⟩,⟨⟨Z739,Z4053,Z739,Z739⟩,(R Z1533 u96 96),(R u46 Z2354 46),Z3433⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3759,(R u6 Z257 6),(R u6 Z257 6)⟩,(R Z1003 u116 116),Z1795,(R (R Z2643 u113 113) u116 116)⟩,⟨⟨Z437,Z3918,Z437,Z437⟩,(R u57 Z1225 57),Z2038,(R u120 Z2888 120)⟩,⟨⟨Z610,Z3995,Z610,Z610⟩,Z1415,Z2255,(R u120 Z3298 120)⟩,⟨⟨Z792,(R Z4085 u53 53),Z792,Z792⟩,(R Z1584 u96 96),Z2406,Z3517⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3830,(R u7 Z286 7),(R u7 Z286 7)⟩,(R u6 Z1063 6),(R Z1851 u116 116),Z2742⟩,⟨⟨Z472,Z3936,Z472,Z472⟩,Z1286,(R u57 Z2080 57),(R u57 Z2928 57)⟩,⟨⟨(R u46 (R u6 Z648 6) 46),Z4013,(R u46 (R u6 Z648 6) 46),(R u46 (R u6 Z648 6) 46)⟩,(R Z1476 u125 125),Z2271,Z3328⟩,⟨⟨Z856,Z4115,Z856,Z856⟩,(R u65 Z1670 65),Z2427,Z3581⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3651,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z928,Z4138,Z928,Z928⟩,Z1727,(R Z2487 u110 110)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3876,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,Z1110,(R u70 Z1935 70),(R u120 Z2791 120)⟩,⟨⟨Z530,Z3961,Z530,Z530⟩,(R u91 Z1356 91),Z2158,(R (R Z3180 u58 58) u64 64)⟩,⟨⟨(R u7 Z706 7),Z4038,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1506,(R u46 Z2335 46),Z3388⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3719,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z979,Z4157,Z979,Z979⟩,Z1769,(R (R (R Z2591 u113 113) u116 116) u122 122)⟩,⟨⟨(R u65 Z402 65),Z3902,(R u65 Z402 65),(R u65 Z402 65)⟩,(R u71 Z1156 71),(R u71 Z1994 71),(R u120 Z2838 120)⟩,⟨⟨Z576,Z3979,Z576,Z576⟩,Z1391,Z2211,Z3246⟩,⟨⟨(R u32 Z751 32),Z4057,(R u32 Z751 32),(R u32 Z751 32)⟩,(R u32 Z1538 32),Z2387,Z3441⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3776,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R (R Z1027 u5 5) u53 53),Z1799,(R u52 Z2649 52)⟩,⟨⟨Z448,Z3922,Z448,Z448⟩,(R u121 (R u91 Z1246 91) 121),Z2048,(R u120 Z2900 120)⟩,⟨⟨Z618,Z3999,Z618,Z618⟩,(R Z1427 u96 96),Z2259,(R u120 Z3307 120)⟩,⟨⟨(R u1 Z811 1),Z4102,(R u1 Z811 1),(R u1 Z811 1)⟩,(R (R u32 Z1609 32) u64 64),Z2412,Z3524⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3839,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u6 Z1071 6),Z1880,(R (R Z2751 u113 113) u125 125)⟩,⟨⟨Z481,Z3941,Z481,Z481⟩,(R Z1294 u58 58),(R u121 Z2096 121),Z3052⟩,⟨⟨(R u70 Z664 70),Z4018,(R u70 Z664 70),(R u70 Z664 70)⟩,(R Z1480 u125 125),Z2276,Z3337⟩,⟨⟨Z873,Z4120,Z873,Z873⟩,(R u65 Z1681 65),Z2432,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3616,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z884,Z4125,Z884,Z884⟩,Z1701,(R u46 Z2439 46)⟩,⟨⟨(R u71 Z303 71),Z3859,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u70 Z1086 70),Z1889,(R (R Z2776 u53 53) u56 56)⟩,⟨⟨Z504,Z3946,Z504,Z504⟩,Z1309,(R u121 Z2106 121),(R (R Z3101 u122 122) u123 123)⟩,⟨⟨(R Z682 u110 110),Z4024,(R Z682 u110 110),(R Z682 u110 110)⟩,Z1486,Z2320,Z3359⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3689,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z937,Z4144,Z937,Z937⟩,Z1741,(R u57 Z2503 57)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3882,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u7 Z1126 7),(R u70 Z1950 70),Z2797⟩,⟨⟨(R Z553 u44 44),Z3966,(R Z553 u44 44),(R Z553 u44 44)⟩,(R (R u91 Z1370 91) u123 123),(R (R Z2169 u110 110) u122 122),(R (R Z3210 u110 110) u122 122)⟩,⟨⟨(R u71 Z723 71),(R Z4043 u53 53),(R u71 Z723 71),(R u71 Z723 71)⟩,Z1517,(R u46 Z2341 46),Z3417⟩⟩,⟨⟨⟨Z164,Z3743,Z164,Z164⟩,⟨Z989,Z4166,Z989,Z989⟩,Z1778,(R u52 Z2597 52)⟩,⟨⟨(R u65 Z412 65),Z3907,(R u65 Z412 65),(R u65 Z412 65)⟩,(R Z1186 u56 56),(R u71 Z2003 71),Z2844⟩,⟨⟨Z590,Z3984,Z590,Z590⟩,(R Z1399 u27 27),(R Z2221 u123 123),(R Z3261 u125 125)⟩,⟨⟨Z769,Z4078,Z769,Z769⟩,(R u91 Z1571 91),Z2394,Z3472⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3799,(R u70 Z275 70),(R u70 Z275 70)⟩,Z1043,Z1830,(R u52 Z2657 52)⟩,⟨⟨Z457,Z3927,Z457,Z457⟩,(R u121 (R u91 Z1257 91) 121),Z2064,(R u120 (R Z2910 u116 116) 120)⟩,⟨⟨(R Z628 u69 69),Z4004,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1453,Z2264,Z3320⟩,⟨⟨(R u65 Z830 65),Z4107,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1640,Z2418,Z3550⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3620,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z894,Z4130,Z894,Z894⟩,Z1715,Z2468⟩,⟨⟨(R u71 Z311 71),Z3863,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u70 Z1095 70),(R Z1900 u69 69),(R u120 Z2783 120)⟩,⟨⟨(R u91 Z512 91),Z3952,(R u91 Z512 91),(R u91 Z512 91)⟩,(R Z1319 u122 122),Z2117,(R u57 Z3111 57)⟩,⟨⟨(R u7 Z694 7),Z4029,(R u7 Z694 7),(R u7 Z694 7)⟩,(R u32 Z1492 32),(R (R Z2327 u110 110) u125 125),Z3376⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3708,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z951,(R Z4148 u53 53),Z951,Z951⟩,Z1746,(R u52 Z2553 52)⟩,⟨⟨(R u1 Z377 1),Z3895,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u71 Z1144 71),(R u7 Z1967 7),Z2824⟩,⟨⟨Z558,(R Z3970 u53 53),Z558,Z558⟩,(R (R u91 Z1374 91) u123 123),(R (R Z2193 u44 44) u59 59),Z3231⟩,⟨⟨(R u71 Z730 71),Z4049,(R u71 Z730 71),(R u71 Z730 71)⟩,(R Z1529 u96 96),(R u46 Z2346 46),Z3425⟩⟩,⟨⟨⟨Z190,Z3756,Z190,Z190⟩,(R Z1000 u116 116),Z1786,Z2639⟩,⟨⟨Z431,Z3915,Z431,Z431⟩,(R Z1210 u96 96),Z2016,Z2849⟩,⟨⟨(R Z602 u5 5),Z3992,(R Z602 u5 5),(R Z602 u5 5)⟩,(R u91 Z1409 91),Z2252,Z3293⟩,⟨⟨(R Z789 u96 96),Z4082,(R Z789 u96 96),(R Z789 u96 96)⟩,Z1576,Z2399,Z3501⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3823,(R u70 Z279 70),(R u70 Z279 70)⟩,(R Z1053 u69 69),(R Z1848 u116 116),(R u52 Z2667 52)⟩,⟨⟨Z466,Z3933,Z466,Z466⟩,Z1269,(R u57 Z2074 57),(R u57 Z2925 57)⟩,⟨⟨(R u6 Z638 6),Z4010,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1462,Z2268,Z3324⟩,⟨⟨Z845,Z4112,Z845,Z845⟩,(R u1 Z1653 1),Z2422,Z3568⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3639,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z911,Z4134,Z911,Z911⟩,Z1722,(R Z2483 u110 110)⟩,⟨⟨Z315,Z3873,Z315,Z315⟩,(R u70 Z1102 70),(R u46 (R u6 Z1920 6) 46),Z2787⟩,⟨⟨Z522,Z3958,Z522,Z522⟩,(R u91 Z1351 91),(R (R Z2141 u44 44) u58 58),(R u57 Z3124 57)⟩,⟨⟨(R u7 Z701 7),Z4034,(R u7 Z701 7),(R u7 Z701 7)⟩,(R u32 Z1497 32),(R u46 Z2332 46),Z3384⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3715,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u52 Z970 52),(R Z4153 u53 53),(R u52 Z970 52),(R u52 Z970 52)⟩,Z1757,Z2586⟩,⟨⟨(R u1 Z386 1),Z3899,(R u1 Z386 1),(R u1 Z386 1)⟩,(R u71 Z1152 71),(R u71 Z1988 71),(R u120 Z2835 120)⟩,⟨⟨Z569,Z3976,Z569,Z569⟩,(R u32 Z1388 32),Z2201,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R u32 Z745 32),Z4054,(R u32 Z745 32),(R u32 Z745 32)⟩,Z1534,Z2382,Z3434⟩⟩,⟨⟨⟨(R u6 Z260 6),Z3762,(R u6 Z260 6),(R u6 Z260 6)⟩,Z1004,Z1796,(R (R (R Z2644 u113 113) u116 116) u123 123)⟩,⟨⟨Z440,Z3919,Z440,Z440⟩,(R u57 Z1226 57),Z2042,(R u120 Z2893 120)⟩,⟨⟨Z612,Z3996,Z612,Z612⟩,Z1416,Z2256,(R u120 Z3301 120)⟩,⟨⟨(R u1 Z798 1),Z4087,(R u1 Z798 1),(R u1 Z798 1)⟩,(R u32 Z1589 32),Z2409,Z3519⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3833,(R u7 Z287 7),(R u7 Z287 7)⟩,(R u6 Z1065 6),Z1852,(R (R Z2747 u113 113) u125 125)⟩,⟨⟨Z473,Z3937,Z473,Z473⟩,(R Z1291 u58 58),(R u57 Z2081 57),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨(R u46 (R u6 Z651 6) 46),Z4014,(R u46 (R u6 Z651 6) 46),(R u46 (R u6 Z651 6) 46)⟩,(R Z1477 u125 125),Z2272,Z3331⟩,⟨⟨Z860,Z4116,Z860,Z860⟩,(R u65 Z1673 65),Z2429,Z3589⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3654,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u91 Z929 91),Z4139,(R u91 Z929 91),(R u91 Z929 91)⟩,Z1730,(R u57 Z2490 57)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3878,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u7 Z1113 7),(R u70 Z1938 70),(R u120 Z2792 120)⟩,⟨⟨Z533,Z3962,Z533,Z533⟩,(R u91 Z1359 91),(R (R Z2164 u110 110) u122 122),(R (R (R Z3205 u110 110) u122 122) u125 125)⟩,⟨⟨(R u71 Z714 71),Z4039,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1512,(R u46 Z2336 46),Z3390⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3722,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z980,(R Z4159 u53 53),Z980,Z980⟩,Z1773,(R (R Z2592 u113 113) u122 122)⟩,⟨⟨(R u65 Z403 65),Z3903,(R u65 Z403 65),(R u65 Z403 65)⟩,Z1158,(R u71 Z1997 71),(R u120 Z2839 120)⟩,⟨⟨Z577,Z3980,Z577,Z577⟩,(R u32 Z1392 32),Z2214,Z3247⟩,⟨⟨(R u32 Z755 32),(R Z4058 u53 53),(R u32 Z755 32),(R u32 Z755 32)⟩,(R u32 Z1543 32),Z2388,Z3443⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3778,(R u70 Z271 70),(R u70 Z271 70)⟩,Z1034,(R Z1821 u44 44),(R u52 Z2650 52)⟩,⟨⟨Z450,Z3923,Z450,Z450⟩,(R u121 Z1249 121),(R u120 Z2049 120),(R u120 (R Z2906 u116 116) 120)⟩,⟨⟨Z619,Z4000,Z619,Z619⟩,Z1428,Z2260,(R Z3313 u96 96)⟩,⟨⟨Z814,Z4103,Z814,Z814⟩,(R (R u32 Z1610 32) u64 64),Z2413,Z3545⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3840,(R u7 Z297 7),(R u7 Z297 7)⟩,(R u6 Z1073 6),Z1881,(R (R Z2752 u113 113) u125 125)⟩,⟨⟨(R Z495 u27 27),Z3942,(R Z495 u27 27),(R Z495 u27 27)⟩,(R Z1295 u58 58),(R u121 Z2098 121),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨(R u70 Z667 70),Z4020,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1481,(R u46 Z2280 46),Z3339⟩,⟨⟨Z875,Z4121,Z875,Z875⟩,(R u65 Z1684 65),Z2433,Z3598⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2458782 ok2458782)
