import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1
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
private def s2458313 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3350935) (lf 155653) (lf 155653)) (node (lf 93469629776035) (lf 15436144742) (lf 93469629776035) (lf 93469629776035)) (lf 140200551866543) (lf 139103053717709)) (node (node (lf 385055) (lf 3277107) (lf 385055) (lf 385055)) (node (lf 129204361715875) (lf 116560447045686) (lf 129204361715875) (lf 129204361715875)) (lf 56630687948871) (lf 13134568226422340206660)) (node (node (lf 30238650343447) (lf 3539287) (lf 30238650343447) (lf 30238650343447)) (lf 33538661834773) (lf 7315628109) (lf 59930565173323)) (node (node (lf 6241394717) (lf 3383707) (lf 6241394717) (lf 6241394717)) (lf 32439015923739) (lf 121510599237781) (lf 140203773485287))) (node (node (node (lf 1597587) (lf 3293453) (lf 1597587) (lf 1597587)) (node (lf 8412526040113556504708) (lf 12483436602) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 1441185969646010400) (lf 8523603999)) (node (node (lf 270353) (lf 3440955) (lf 270353) (lf 270353)) (node (lf 7315365933) (lf 136351925076026) (lf 7315365933) (lf 7315365933)) (lf 8486466157489704943750) (lf 57731273252903)) (node (node (lf 100615985488019) (lf 3457381) (lf 100615985488019) (lf 100615985488019)) (lf 846777897163456660) (lf 5302214727) (lf 130857655943338)) (node (node (lf 1302559) (lf 12080685108) (lf 1302559) (lf 1302559)) (lf 4094124077) (lf 999917878962077846) (lf 811059))) (node (node (node (lf 581639) (lf 3227927) (lf 581639) (lf 581639)) (node (lf 127005875298467) (lf 16644186232) (lf 127005875298467) (lf 127005875298467)) (lf 1630403) (lf 1144036915530088654)) (node (node (lf 10403094675) (lf 3227973) (lf 10403094675) (lf 10403094675)) (node (lf 7449468971) (lf 128657088397396) (lf 7449468971) (lf 7449468971)) (lf 7969930299079227113608) (lf 130857387475110)) (node (node (lf 6789122479188201341064) (lf 3244397) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 104465954168982) (lf 1712209) (lf 139104127639781)) (node (node (lf 12819095707) (lf 15436128358) (lf 12819095707) (lf 12819095707)) (lf 103916399665309) (lf 51133398212635) (lf 208915598770236))) (node (node (node (lf 9887797121271134814212) (lf 3178789) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 1044936280432214152) (lf 138548666662936) (lf 1044936280432214152) (lf 1044936280432214152)) (lf 117111747322053) (lf 6778806339)) (node (node (lf 83418980840616371454885892) (lf 3211601) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 1450159) (lf 139652607492186) (lf 1450159) (lf 1450159)) (lf 129206509461699) (lf 16712016103)) (node (node (lf 102814874558611) (lf 3408249) (lf 102814874558611) (lf 102814874558611)) (lf 12416639157) (lf 1794243) (lf 61030076833839)) (node (node (lf 88521290481808) (lf 12080701492) (lf 88521290481808) (lf 88521290481808)) (lf 4228309039) (lf 6241869853) (lf 1720444884026638398)))) (node (node (node (node (lf 548871) (lf 3514795) (lf 548871) (lf 548871)) (node (lf 55528894341157) (lf 16644104312) (lf 55528894341157) (lf 55528894341157)) (lf 860289795624386718) (lf 1135028616763703452)) (node (node (lf 1302673) (lf 3473717) (lf 1302673) (lf 1302673)) (node (lf 1053937981860438178) (lf 126456051843126) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 98531217821735768159698950) (lf 13134568226422339960868)) (node (node (lf 47832446984211) (lf 3490139) (lf 47832446984211) (lf 47832446984211)) (lf 11363464596172608782356) (lf 15906480331) (lf 61030076801067)) (node (node (lf 85837127663781805736280084) (lf 3506559) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 11584834534455803985946) (lf 1761367) (lf 140203773485231))) (node (node (node (lf 73733) (lf 3244303) (lf 73733) (lf 73733)) (node (lf 56628540137507) (lf 14228267092) (lf 56628540137507) (lf 56628540137507)) (lf 1597507) (lf 69825364451407)) (node (node (lf 1319057) (lf 3350935) (lf 1319057) (lf 1319057)) (node (lf 11879686309) (lf 117661166649416) (lf 11879686309) (lf 11879686309)) (lf 44535120453641) (lf 61029808136231)) (node (node (lf 7896026202252887867526) (lf 3457383) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 31339772698647) (lf 7449731143) (lf 59930565189677)) (node (node (lf 6375612447) (lf 12483338298) (lf 6375612447) (lf 6375612447)) (lf 68723570860085) (lf 119311441666201) (lf 206716307046456))) (node (node (node (lf 1630343) (lf 3408153) (lf 1630343) (lf 1630343)) (node (lf 12416508069) (lf 17046839422) (lf 12416508069) (lf 12416508069)) (lf 55530236715075) (lf 1144036915261587614)) (node (node (lf 1269907) (lf 3227975) (lf 1269907) (lf 1269907)) (node (lf 11879702699) (lf 119861129461846) (lf 11879702699) (lf 11879702699)) (lf 8560262142083443753096) (lf 66527500755017)) (node (node (lf 7969822190145161576584) (lf 3211631) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 1515577) (lf 12396576851988690042896) (lf 139104127639725)) (node (node (lf 14966841503) (lf 16644087928) (lf 14966841503) (lf 14966841503)) (lf 139100905971885) (lf 1558296054712582170) (lf 1711436585126035516))) (node (node (node (lf 1286277) (lf 3162407) (lf 1286277) (lf 1286277)) (node (lf 58827026571307) (lf 109963242962996) (lf 58827026571307) (lf 58827026571307)) (lf 7822338331541218279556) (lf 6913024035)) (node (node (lf 99516339626131) (lf 3342673) (lf 99516339626131) (lf 99516339626131)) (node (lf 3557187619) (lf 138553766936676) (lf 3557187619) (lf 3557187619)) (lf 1053955576194228418) (lf 1908965)) (node (node (lf 120409073901723) (lf 3506553) (lf 120409073901723) (lf 120409073901723)) (lf 16711622839) (lf 51132995510293) (lf 69826438291503)) (node (node (lf 2885984291) (lf 12483354682) (lf 2885984291) (lf 2885984291)) (lf 8523341855) (lf 68725718605901) (lf 2089213)))) (node (node (node (node (lf 9518817198302440767492) (lf 3211529) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 15369281699) (lf 17046757502) (lf 15369281699) (lf 15369281699)) (lf 1144019320927797406) (lf 6376087639)) (node (node (lf 1433735) (lf 3408183) (lf 1433735) (lf 1433735)) (node (lf 3020251173) (lf 139650191573046) (lf 3020251173) (lf 3020251173)) (lf 118211393167559) (lf 127558718357668)) (node (node (lf 84023517546404981246148614) (lf 3375457) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 103916265447589) (lf 15906480325) (lf 13355938164705535279146)) (node (node (lf 14832345243) (lf 1089543) (lf 14832345243) (lf 14832345243)) (lf 103916399583387) (lf 188022327394326) (lf 1958125))) (node (node (node (lf 1122437) (lf 3522835) (lf 1122437) (lf 1122437)) (node (lf 11745419427) (lf 14630920282) (lf 11745419427) (lf 11745419427)) (lf 5033746499) (lf 105785658223678075989245982)) (node (node (lf 1543675923) (lf 3506497) (lf 1543675923) (lf 1543675923)) (node (lf 8707709976289488486564) (lf 128656283091016) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 12101424440460528091144) (lf 13208337187768711561254)) (node (node (lf 31338296188951) (lf 3309929) (lf 31338296188951) (lf 31338296188951)) (lf 11437260579666835947558) (lf 14966989007) (lf 68726792429613)) (node (node (lf 4228112407) (lf 14228168788) (lf 4228112407) (lf 4228112407)) (lf 4094074909) (lf 136903762026649) (lf 206716307046456))) (node (node (node (lf 13490135177) (lf 3162395) (lf 13490135177) (lf 13490135177)) (node (lf 11879637129) (lf 109961363914776) (lf 11879637129) (lf 11879637129)) (lf 55530505183301) (lf 6241787937)) (node (node (lf 46731190509587) (lf 3457353) (lf 46731190509587) (lf 46731190509587)) (node (lf 12819226795) (lf 136353804124246) (lf 12819226795) (lf 12819226795)) (lf 58829979639883) (lf 15638257893)) (node (node (lf 50031738740763) (lf 3482023) (lf 50031738740763) (lf 50031738740763)) (lf 3825655833) (lf 941365585509941392) (lf 16980484301)) (node (node (lf 2214846489) (lf 17046741118) (lf 2214846489) (lf 2214846489)) (lf 1135011022429913244) (lf 14832853147) (lf 139104060407996))) (node (node (node (lf 1679517) (lf 3162411) (lf 1679517) (lf 1679517)) (node (lf 10994520702001000833058) (lf 125356405981236) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 43435608825923) (lf 59930430972003)) (node (node (lf 117110136316053) (lf 3473749) (lf 117110136316053) (lf 117110136316053)) (node (lf 3691405331) (lf 138553901154406) (lf 3691405331) (lf 3691405331)) (lf 5167996997) (lf 16712016073)) (node (node (lf 981886983818403986) (lf 3375485) (lf 981886983818403986) (lf 981886983818403986)) (lf 136901614280857) (lf 1531274456545656852) (lf 17114718443)) (node (node (lf 3422871587) (lf 14228185172) (lf 3422871587) (lf 3422871587)) (lf 69823216705583) (lf 6241820701) (lf 3162371)))) (node (node (node (node (lf 1204359) (lf 3178765) (lf 1204359) (lf 1204359)) (node (lf 12148121765) (lf 12080783412) (lf 12148121765) (lf 12148121765)) (lf 4228259873) (lf 6376054863)) (node (node (lf 1695919) (lf 3178809) (lf 1695919) (lf 1695919)) (node (lf 4094042157) (lf 119859250413626) (lf 4094042157) (lf 4094042157)) (lf 127008023044291) (lf 61029942616163)) (node (node (lf 118207768879251) (lf 3514795) (lf 118207768879251) (lf 118207768879251)) (lf 103366442524836) (lf 5436465227) (lf 130307900137643)) (node (node (lf 12684861589) (lf 1187973) (lf 12684861589) (lf 12684861589)) (lf 103366643761306) (lf 14564384967) (lf 1941713))) (node (node (node (lf 1105927) (lf 3277077) (lf 1105927) (lf 1105927)) (node (lf 15503581351) (lf 15436226662) (lf 15503581351) (lf 15503581351)) (lf 13356277955) (lf 140202699612367)) (node (node (lf 3422740499) (lf 3424579) (lf 3422740499) (lf 3422740499)) (node (lf 4228259887) (lf 117661971955796) (lf 4228259887) (lf 4228259887)) (lf 114912455614661) (lf 130857454854310)) (node (node (lf 10330428900450345582600) (lf 3457387) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 11437260579116744491030) (lf 14966972615) (lf 15906726117)) (node (node (lf 10805829783) (lf 14630821978) (lf 10805829783) (lf 10805829783)) (lf 68723570810925) (lf 1117012018962530456) (lf 136904768684216))) (node (node (node (lf 630801) (lf 3391773) (lf 630801) (lf 630801)) (node (lf 828759099600830600) (lf 125354526933016) (lf 828759099600830600) (lf 828759099600830600)) (lf 97926681079912863791333380) (lf 193520355377184)) (node (node (lf 46732801155093) (lf 3244363) (lf 46732801155093) (lf 46732801155093)) (node (lf 16040583343) (lf 126458467762266) (lf 16040583343) (lf 16040583343)) (lf 12175328519692063703115) (lf 16712016103)) (node (node (lf 10404369013426501156891) (lf 3506547) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 8120639541) (lf 1745043) (lf 9298226494919463764140)) (node (node (lf 270365) (lf 1187975) (lf 270365) (lf 270365)) (lf 4228341815) (lf 1810525) (lf 210015244632126))) (node (node (node (lf 385041) (lf 3178801) (lf 385041) (lf 385041)) (node (lf 102815948431523) (lf 138550545711156) (lf 102815948431523) (lf 102815948431523)) (lf 56630151028807) (lf 59930430971973)) (node (node (lf 7822230218758660702340) (lf 3408215) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1482805) (lf 139653681234026) (lf 1482805) (lf 1482805)) (lf 6241787981) (lf 1925227)) (node (node (lf 4093878299) (lf 3473789) (lf 4093878299) (lf 4093878299)) (lf 33539064487979) (lf 14832804037) (lf 16040911055)) (node (node (lf 87650737709102135901454371) (lf 14630838362) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 96114251522628260181950494) (lf 68725718556701) (lf 3227907))))) (node (node (node (node (node (lf 286725) (lf 3416479) (lf 286725) (lf 286725)) (node (lf 1351717) (lf 15704342535) (lf 1351717) (lf 1351717)) (lf 140200551866527) (lf 139103053717661)) (node (node (lf 647199) (lf 3375413) (lf 647199) (lf 647199)) (node (lf 129205167055019) (lf 117659958689846) (lf 129205167055019) (lf 129205167055019)) (lf 98530627489893313900199942) (lf 13134568226422340206628)) (node (node (lf 47830836387863) (lf 3359067) (lf 47830836387863) (lf 47830836387863)) (lf 29140480991253) (lf 14027432139) (lf 59930565173291)) (node (node (lf 4093878293) (lf 3408255) (lf 4093878293) (lf 4093878293)) (lf 94902964506261946789871642) (lf 119311307415701) (lf 131407411994831))) (node (node (node (lf 1597603) (lf 3326221) (lf 1597603) (lf 1597603)) (node (lf 1368103) (lf 13422362641) (lf 1368103) (lf 1368103)) (lf 1441185969645944864) (lf 52232909938767)) (node (node (lf 401425) (lf 3522875) (lf 401425) (lf 401425)) (node (lf 11611234469) (lf 138550948364346) (lf 11611234469) (lf 11611234469)) (lf 1646665) (lf 61029808365639)) (node (node (lf 118209782145171) (lf 3359079) (lf 118209782145171) (lf 118209782145171)) (lf 1499191) (lf 6375989323) (lf 1941613)) (node (node (lf 2214846491) (lf 12214255621) (lf 2214846491) (lf 2214846491)) (lf 4094124061) (lf 136903762043093) (lf 24831082546))) (node (node (node (lf 1122439) (lf 3277079) (lf 1122439) (lf 1122439)) (node (lf 127005875364007) (lf 16912449553) (lf 127005875364007) (lf 127005875364007)) (lf 1663171) (lf 1004422578034032798)) (node (node (lf 1220755) (lf 3293509) (lf 1220755) (lf 1220755)) (node (lf 4228243495) (lf 136353669906516) (lf 4228243495) (lf 4228243495)) (lf 8560226109437932765320) (lf 1908841)) (node (node (lf 7969714099905612644488) (lf 3309933) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 101167352037526) (lf 5436465229) (lf 130307900350669)) (node (node (lf 14966579355) (lf 15704342533) (lf 14966579355) (lf 14966579355)) (lf 139100906021045) (lf 1558297154291458122) (lf 208915598639164))) (node (node (node (lf 1286289) (lf 3195173) (lf 1286289) (lf 1286289)) (node (lf 1400875) (lf 139648178307096) (lf 1400875) (lf 1400875)) (lf 125907840344261) (lf 6778806307)) (node (node (lf 86321931657363) (lf 3244369) (lf 86321931657363) (lf 86321931657363)) (node (lf 1450157) (lf 126459138850916) (lf 1450157) (lf 1450157)) (lf 129207314800843) (lf 15638257865)) (node (node (lf 120409073885339) (lf 3424633) (lf 120409073885339) (lf 120409073885339)) (lf 101717107974297) (lf 1794195) (lf 69826438324303)) (node (node (lf 88521156264080) (lf 12214255623) (lf 88521156264080) (lf 88521156264080)) (lf 4228309023) (lf 51133398294605) (lf 17114587327)))) (node (node (node (node (lf 286739) (lf 3547567) (lf 286739) (lf 286739)) (node (lf 10773132750418740527108) (lf 16912449543) (lf 10773132750418740527108) (lf 10773132750418740527108)) (lf 1144019321196298414) (lf 1135028616763637916)) (node (node (lf 1433745) (lf 3506485) (lf 1433745) (lf 1433745)) (node (lf 1053944579064430763) (lf 128655075131446) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 113812943986883) (lf 130307497435301)) (node (node (lf 47832447049751) (lf 3539291) (lf 47832447049751) (lf 47832447049751)) (lf 11363446580124630417428) (lf 14027432133) (lf 13355938164705535475786)) (node (node (lf 10805813403) (lf 3539327) (lf 10805813403) (lf 10805813403)) (lf 11584825526706189451290) (lf 52232641372183) (lf 140203773452495))) (node (node (node (lf 172037) (lf 3260687) (lf 172037) (lf 172037)) (node (lf 56628540203047) (lf 14362001425) (lf 56628540203047) (lf 56628540203047)) (lf 4765294659) (lf 69825364451359)) (node (node (lf 1450129) (lf 3375425) (lf 1450129) (lf 1450129)) (node (lf 12684992677) (lf 119860189937736) (lf 12684992677) (lf 12684992677)) (lf 57729796874309) (lf 13208364209916567371846)) (node (node (lf 7896026205551422750854) (lf 3506535) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 34638307680279) (lf 7449862223) (lf 68726792478797)) (node (node (lf 2080595991) (lf 13422362629) (lf 2080595991) (lf 2080595991)) (lf 68723570860077) (lf 136903762043033) (lf 25233924152))) (node (node (node (lf 1122313) (lf 3424537) (lf 1122313) (lf 1122313)) (node (lf 11208532105) (lf 98966247473176) (lf 11208532105) (lf 11208532105)) (lf 46734412128323) (lf 6376104017)) (node (node (lf 1220629) (lf 3260743) (lf 1220629) (lf 1220629)) (node (lf 12819243183) (lf 125358687682646) (lf 12819243183) (lf 12819243183)) (lf 1663051) (lf 66527500738633)) (node (node (lf 7969822190145161560200) (lf 3285391) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 3825655861) (lf 114912858317001) (lf 16980484325)) (node (node (lf 8191210140627843104918) (lf 16912449541) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 139100905971869) (lf 1558297154224209946) (lf 16980484317))) (node (node (node (lf 1417349) (lf 3211559) (lf 1417349) (lf 1417349)) (node (lf 58827831877675) (lf 116560312827956) (lf 58827831877675) (lf 58827831877675)) (lf 8412670170696942895236) (lf 7181459523)) (node (node (lf 117110136283283) (lf 3375445) (lf 117110136283283) (lf 117110136283283)) (node (lf 3557187603) (lf 139653278580836) (lf 3557187603) (lf 3557187603)) (lf 1053962173398212802) (lf 136904835899593)) (node (node (lf 120409073868947) (lf 3539321) (lf 120409073868947) (lf 120409073868947)) (lf 136901614297241) (lf 186923151433796) (lf 13503516619794991923246)) (node (node (lf 3422855203) (lf 13422362631) (lf 3422855203) (lf 3422855203)) (lf 34638576148527) (lf 68725718605853) (lf 2089209)))) (node (node (node (node (lf 1204357) (lf 3260681) (lf 1204357) (lf 1204357)) (node (lf 99517413499043) (lf 10200743953) (lf 99517413499043) (lf 99517413499043)) (lf 4228358201) (lf 6376087631)) (node (node (lf 1695879) (lf 3424567) (lf 1695879) (lf 1695879)) (node (lf 4094009387) (lf 109963645616186) (lf 4094009387) (lf 4094009387)) (lf 127007486189767) (lf 129757741613220)) (node (node (lf 84023517546408279848181766) (lf 3408225) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (lf 103916265447573) (lf 15906611405) (lf 13355929156955920744490)) (node (node (lf 10805813397) (lf 1106053) (lf 10805813397) (lf 10805813397)) (lf 105015911211163) (lf 1540282755446259734) (lf 1958121))) (node (node (node (lf 1220741) (lf 3178773) (lf 1220741) (lf 1220741)) (node (lf 12282290339) (lf 15301640209) (lf 12282290339) (lf 12282290339)) (lf 6644359235) (lf 122610245099727)) (node (node (lf 1812111379) (lf 3522881) (lf 1812111379) (lf 1812111379)) (node (lf 1433647) (lf 136352864600136) (lf 1433647) (lf 1433647)) (lf 12101532526851584983048) (lf 13208364209916567142438)) (node (node (lf 10330428900450345598996) (lf 3342697) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 11437260579666835947542) (lf 13893198023) (lf 13429720636300764741676)) (node (node (lf 6375596055) (lf 14362001413) (lf 6375596055) (lf 6375596055)) (lf 8389107765) (lf 136903761928345) (lf 16712016089))) (node (node (node (lf 7379382255801213173892) (lf 3195163) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 15637880999) (lf 116558433779736) (lf 15637880999) (lf 15637880999)) (lf 55531042054213) (lf 193520355475536)) (node (node (lf 46732801122323) (lf 3490121) (lf 46732801122323) (lf 46732801122323)) (node (lf 16040452267) (lf 138552827412566) (lf 16040452267) (lf 16040452267)) (lf 58829979607107) (lf 136904835916005)) (node (node (lf 50031738707987) (lf 3359091) (lf 50031738707987) (lf 50031738707987)) (lf 8120639543) (lf 1761493) (lf 16980484269)) (node (node (lf 270367) (lf 139271) (lf 270367) (lf 270367)) (lf 1135011022429847708) (lf 121510733373595) (lf 2089087))) (node (node (node (lf 1679533) (lf 3195179) (lf 1679533) (lf 1679533)) (node (lf 10994736874783114616866) (lf 126455917625396) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 47833655337027) (lf 57731139264549)) (node (node (lf 117110136348821) (lf 3490133) (lf 117110136348821) (lf 117110136348821)) (node (lf 3959840803) (lf 139653412798566) (lf 3959840803) (lf 3959840803)) (lf 6241755211) (lf 2040041)) (node (node (lf 1286173) (lf 3391869) (lf 1286173) (lf 1286173)) (lf 16711622809) (lf 1531274456545656852) (lf 16040943823)) (node (node (lf 6644097059) (lf 14362001415) (lf 6644097059) (lf 6644097059)) (lf 69823216705567) (lf 8389369933) (lf 3187075)))) (node (node (node (node (lf 1335431) (lf 3195149) (lf 1335431) (lf 1335431)) (node (lf 15369347237) (lf 12214255633) (lf 15369347237) (lf 15369347237)) (lf 4094107681) (lf 8523604055)) (node (node (lf 927837191354318982) (lf 3326265) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 7315267629) (lf 125356808634426) (lf 7315267629) (lf 7315267629)) (lf 127008023109831) (lf 57731273482311)) (node (node (lf 100615985504407) (lf 3375461) (lf 100615985504407) (lf 100615985504407)) (lf 103366442524820) (lf 5436465223) (lf 130857723322570)) (node (node (lf 14832345237) (lf 10200743941) (lf 14832345237) (lf 14832345237)) (lf 104466155389082) (lf 14564384919) (lf 1941681))) (node (node (node (lf 73735) (lf 3326229) (lf 73735) (lf 73735)) (node (lf 15503646887) (lf 15704342545) (lf 15503646887) (lf 15503646887)) (lf 13624713411) (lf 140202699612319)) (node (node (lf 3422773267) (lf 3490115) (lf 3422773267) (lf 3422773267)) (node (lf 7449485359) (lf 119860995244116) (lf 7449485359) (lf 7449485359)) (lf 114912455614601) (lf 1071984270166769830)) (node (node (lf 119307817394327) (lf 3539307) (lf 119307817394327) (lf 119307817394327)) (lf 105015777091751) (lf 16040714439) (lf 16980484331)) (node (node (lf 12819112095) (lf 15301640197) (lf 12819112095) (lf 12819112095)) (lf 68723570810909) (lf 1117012018962432152) (lf 2072701))) (node (node (node (lf 368669) (lf 3440925) (lf 368669) (lf 368669)) (node (lf 1044931881714614408) (lf 126454038577176) (lf 1044931881714614408) (lf 1044931881714614408)) (lf 112713432342723) (lf 193520221159456)) (node (node (lf 46732801187861) (lf 3260747) (lf 46732801187861) (lf 46732801187861)) (node (lf 1450033) (lf 128657491050586) (lf 1450033) (lf 1450033)) (lf 129206509478091) (lf 15638257865)) (node (node (lf 10404369013426501148690) (lf 3539315) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 66524279119897) (lf 1794263) (lf 1957999)) (node (node (lf 270361) (lf 10200743943) (lf 270361) (lf 270361)) (lf 4228341807) (lf 6241869909) (lf 210015244501054))) (node (node (node (lf 647185) (lf 3211569) (lf 647185) (lf 647185)) (node (lf 129204227498147) (lf 139650057355316) (lf 129204227498147) (lf 129204227498147)) (lf 56630687899719) (lf 59930430971941)) (node (node (lf 7822230220957683957892) (lf 3424599) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 31339638579237) (lf 138555109113976) (lf 31339638579237) (lf 31339638579237)) (lf 7315529805) (lf 61030211084387)) (node (node (lf 6241361947) (lf 3506557) (lf 6241361947) (lf 6241361947)) (lf 33539064487963) (lf 14832803989) (lf 16040911023)) (node (node (lf 11208532131) (lf 15301640199) (lf 11208532131) (lf 11208532131)) (lf 105015911309487) (lf 139103053766869) (lf 3260675))))) (node (node (node (node (node (lf 155655) (lf 3449251) (lf 155655) (lf 155655)) (node (lf 55528357404707) (lf 15704580202) (lf 55528357404707) (lf 55528357404707)) (lf 140200551833775) (lf 1135028616763703500)) (node (node (lf 647215) (lf 3391797) (lf 647215) (lf 647215)) (node (lf 129205167022243) (lf 119858981978166) (lf 129205167022243) (lf 129205167022243)) (lf 98531217785703672605851654) (lf 13134550210374361710628)) (node (node (lf 47832447000599) (lf 3391835) (lf 47832447000599) (lf 47832447000599)) (lf 33538661720085) (lf 13758980293) (lf 59930564976683)) (node (node (lf 6241361941) (lf 3441023) (lf 6241361941) (lf 6241361941)) (lf 11584834534455804051498) (lf 121510330671253) (lf 131407411994799))) (node (node (node (lf 873787397950718084) (lf 3162383) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 30239724199971) (lf 13422960712) (lf 30239724199971) (lf 30239724199971)) (lf 1441185969377509408) (lf 69825364451415)) (node (node (lf 663569) (lf 3277117) (lf 663569) (lf 663569)) (node (lf 12684992683) (lf 139650460008506) (lf 12684992683) (lf 12684992683)) (lf 44535120453701) (lf 61029808365607)) (node (node (lf 118209782210711) (lf 3408231) (lf 118209782210711) (lf 118209782210711)) (lf 31339772796951) (lf 7449731147) (lf 68726792478821)) (node (node (lf 2214846487) (lf 12214902838) (lf 2214846487) (lf 2214846487)) (lf 8389107771) (lf 119311441764505) (lf 2039929))) (node (node (node (lf 1237127) (lf 3326231) (lf 1237127) (lf 1237127)) (node (lf 8486322024707295297670) (lf 16912621692) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 1613893) (lf 1144036915530088606)) (node (node (lf 10403111059) (lf 3342661) (lf 10403111059) (lf 10403111059)) (node (lf 7449468967) (lf 138552693194836) (lf 7449468967) (lf 7449468967)) (lf 8560262138234951729288) (lf 66527500755045)) (node (node (lf 7969822190145161576596) (lf 3342701) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 855785096552431766) (lf 5436465225) (lf 130307900350637)) (node (node (lf 12819095703) (lf 15704563818) (lf 12819095703) (lf 12819095703)) (lf 139100906021037) (lf 1558297154291458074) (lf 1711436585126035516))) (node (node (node (lf 1417361) (lf 3227941) (lf 1417361) (lf 1417361)) (node (lf 25841543503907) (lf 100067638165556) (lf 25841543503907) (lf 25841543503907)) (lf 125908377215173) (lf 7181492323)) (node (node (lf 99516071190675) (lf 3260753) (lf 99516071190675) (lf 99516071190675)) (node (lf 3691421747) (lf 128658162139236) (lf 3691421747) (lf 3691421747)) (lf 129207314768067) (lf 16712016101)) (node (node (lf 102815008776339) (lf 3449251) (lf 102815008776339) (lf 102815008776339)) (lf 136901614297269) (lf 981902380739608722) (lf 69826438324271)) (node (node (lf 1335331) (lf 12214919222) (lf 1335331) (lf 1335331)) (lf 8523341879) (lf 68725718605909) (lf 140203706269886)))) (node (node (node (node (lf 548883) (lf 3383707) (lf 548883) (lf 548883)) (node (lf 10773348923200854310916) (lf 16912539772) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 1144019321196298398) (lf 1135028616360984732)) (node (node (lf 1695889) (lf 3522869) (lf 1695889) (lf 1695889)) (node (lf 1417261) (lf 136351656640566) (lf 1417261) (lf 1417261)) (lf 118210990497987) (lf 129757943210180)) (node (node (lf 84022336846697872777953286) (lf 3318163) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 11363464594523139899412) (lf 15906513101) (lf 13355938164705535475754)) (node (node (lf 10537361557) (lf 57349) (lf 10537361557) (lf 10537361557)) (lf 11584834533905444192282) (lf 188022797295686) (lf 140203773452463))) (node (node (node (lf 303109) (lf 3293455) (lf 303109) (lf 303109)) (node (lf 10846928735012479320070) (lf 14362484822) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 5033730115) (lf 69825364418639)) (node (node (lf 1712273) (lf 3408193) (lf 1712273) (lf 1712273)) (node (lf 15906218149) (lf 125357748158536) (lf 15906218149) (lf 15906218149)) (lf 44535120437257) (lf 13208364209916567371814)) (node (node (lf 1253401) (lf 3539303) (lf 1253401) (lf 1253401)) (lf 30239992635415) (lf 14027448523) (lf 68726792478765)) (node (node (lf 4228112411) (lf 13422862408) (lf 4228112411) (lf 4228112411)) (lf 68723570860061) (lf 136903762026697) (lf 206716307046456))) (node (node (node (lf 9739988966106397196292) (lf 3490073) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 15637733541) (lf 100065759117336) (lf 15637733541) (lf 15637733541)) (lf 55531042021443) (lf 6376103969)) (node (node (lf 29138736029715) (lf 3342663) (lf 29138736029715) (lf 29138736029715)) (node (lf 16040468655) (lf 126458199326806) (lf 16040468655) (lf 16040468655)) (lf 58829979623499) (lf 1621361843598311496)) (node (node (lf 1269787) (lf 3309935) (lf 1269787) (lf 1269787)) (lf 31339772813337) (lf 14027448521) (lf 15906676941)) (node (node (lf 1318945) (lf 16912523388) (lf 1318945) (lf 1318945)) (lf 851282596235411612) (lf 122610379350219) (lf 16980484285))) (node (node (node (lf 1679493) (lf 3227943) (lf 1679493) (lf 1679493)) (node (lf 58827831894059) (lf 117659824472116) (lf 58827831894059) (lf 58827831894059)) (lf 8412670172895966150788) (lf 7181459491)) (node (node (lf 99516339658901) (lf 3391829) (lf 99516339658901) (lf 99516339658901)) (node (lf 3959873587) (lf 128658296356966) (lf 3959873587) (lf 3959873587)) (lf 1679437) (lf 16712016101)) (node (node (lf 837756402579759250) (lf 3187075) (lf 837756402579759250) (lf 837756402579759250)) (lf 12416622745) (lf 186923151433748) (lf 13503584176538449985582)) (node (node (lf 6644080675) (lf 13422878792) (lf 6644080675) (lf 6644080675)) (lf 34638576148511) (lf 6241820749) (lf 2072825)))) (node (node (node (node (lf 1335429) (lf 3293449) (lf 1335429) (lf 1335429)) (node (lf 125905692565667) (lf 10201735192) (lf 125905692565667) (lf 125905692565667)) (lf 4228358177) (lf 8523604059)) (node (node (lf 1433759) (lf 3506487) (lf 1433759) (lf 1433759)) (node (lf 7315234859) (lf 116560715481146) (lf 7315234859) (lf 7315234859)) (lf 127008023060679) (lf 1062977070777794724)) (node (node (lf 84023517546408279781031942) (lf 3440993) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 103915996881045) (lf 8707854109071898132676) (lf 13355938164155175485482)) (node (node (lf 12684894365) (lf 1187845) (lf 12684894365) (lf 12684894365)) (lf 104466222637226) (lf 1540282755446259734) (lf 1958065))) (node (node (node (lf 1351813) (lf 3195157) (lf 1351813) (lf 1351813)) (node (lf 15503515811) (lf 15302008932) (lf 15503515811) (lf 15503515811)) (lf 6644392003) (lf 140202699612375)) (node (node (lf 3422724115) (lf 3547567) (lf 3422724115) (lf 3422724115)) (node (lf 3288719403) (lf 138551887888456) (lf 3288719403) (lf 3288719403)) (lf 12101532530700077023240) (lf 13208364209366475784230)) (node (node (lf 10330428896601853558792) (lf 3359083) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 11437233557518980268054) (lf 14966972619) (lf 13429788191944845393964)) (node (node (lf 6375858207) (lf 14362386518) (lf 6375858207) (lf 6375858207)) (lf 8389107757) (lf 1117012018962530504) (lf 16711884985))) (node (node (node (lf 237585) (lf 3244315) (lf 237585) (lf 237585)) (node (lf 15637880997) (lf 117657945423896) (lf 15637880997) (lf 15637880997)) (lf 55531042086981) (lf 193520355475488)) (node (node (lf 29139004497941) (lf 3162443) (lf 29139004497941) (lf 29139004497941)) (node (lf 12819226791) (lf 139652339056726) (lf 12819226791) (lf 12819226791)) (lf 12175256455500821782594) (lf 128108608659657)) (node (node (lf 10404224882845128286226) (lf 3391859) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 66524279136281) (lf 1794261) (lf 139104127590605)) (node (node (lf 2214830105) (lf 1187847) (lf 2214830105) (lf 2214830105)) (lf 1135011022027194524) (lf 14967070875) (lf 69826438225983))) (node (node (node (lf 918828892453732484) (lf 3260715) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 10994736881380318609451) (lf 128654940913716) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 56629748359235) (lf 59930162520133)) (node (node (lf 6641530511650192507012) (lf 3539285) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 3959840787) (lf 136355146301546) (lf 3959840787) (lf 3959840787)) (lf 7315497035) (lf 1908937)) (node (node (lf 2214830107) (lf 3416479) (lf 2214830107) (lf 2214830107)) (lf 1116994424628740248) (lf 14564368581) (lf 16040943791)) (node (node (lf 3422904355) (lf 14362402902) (lf 3422904355) (lf 3422904355)) (lf 69823216672815) (lf 8389369885) (lf 3195139)))) (node (node (node (node (lf 1597575) (lf 3244301) (lf 1597575) (lf 1597575)) (node (lf 15369412773) (lf 12215001142) (lf 15369412773) (lf 15369412773)) (lf 11806195463340117327904) (lf 6376054815)) (node (node (lf 1187857) (lf 3359035) (lf 1187857) (lf 1187857)) (node (lf 4094009381) (lf 126456320278586) (lf 4094009381) (lf 4094009381)) (lf 7896134315035445444742) (lf 61029942616135)) (node (node (lf 118208171548823) (lf 3391845) (lf 118208171548823) (lf 118208171548823)) (lf 101167217803412) (lf 6376005711) (lf 130857723322538)) (node (node (lf 14832607389) (lf 10201636888) (lf 14832607389) (lf 14832607389)) (lf 1548349) (lf 14967038103) (lf 1908945))) (node (node (node (lf 188423) (lf 3162391) (lf 188423) (lf 188423)) (node (lf 100617059360931) (lf 15704662122) (lf 100617059360931) (lf 100617059360931)) (lf 1614019) (lf 140202699579599)) (node (node (lf 10109040946669330530323) (lf 3178821) (lf 10109040946669330530323) (lf 10109040946669330530323)) (node (lf 3154468903) (lf 125358553464916) (lf 3154468903) (lf 3154468903)) (lf 128107668906183) (lf 127558852591782)) (node (node (lf 119309428007063) (lf 3178861) (lf 119309428007063) (lf 119309428007063)) (lf 105015642742935) (lf 16040845519) (lf 15906726093)) (node (node (lf 14966595743) (lf 15301910628) (lf 14966595743) (lf 14966595743)) (lf 95509714816837451367415836) (lf 1794139) (lf 68726792364093))) (node (node (node (lf 630813) (lf 3522845) (lf 630813) (lf 630813)) (node (lf 1044936279761125512) (lf 128653061865496) (lf 1044936279761125512) (lf 1044936279761125512)) (lf 117111478853827) (lf 6913040483)) (node (node (lf 83417800140907063963435012) (lf 3342667) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 3288719405) (lf 136354072559706) (lf 3288719405) (lf 3288719405)) (lf 129206375243971) (lf 1908967)) (node (node (lf 102815008792731) (lf 3252619) (lf 102815008792731) (lf 102815008792731)) (lf 8120639513) (lf 1761475) (lf 69826438324327)) (node (node (lf 88521357631641) (lf 10201653272) (lf 88521357631641) (lf 88521357631641)) (lf 4228341791) (lf 6241869901) (lf 1720444884026638398))) (node (node (node (lf 385031) (lf 3309873) (lf 385031) (lf 385031)) (node (lf 129205167038635) (lf 102266795671606) (lf 129205167038635) (lf 129205167038635)) (lf 47834057990211) (lf 57731139018789)) (node (node (lf 1237015) (lf 3473751) (lf 1237015) (lf 1237015)) (node (lf 31339638579221) (lf 139654620758136) (lf 31339638579221) (lf 31339638579221)) (lf 6241755205) (lf 61030211084363)) (node (node (lf 2214830101) (lf 3539325) (lf 2214830101) (lf 2214830101)) (lf 33539064422427) (lf 14295802005) (lf 17114718415)) (node (node (lf 11476967587) (lf 15301927012) (lf 11476967587) (lf 11476967587)) (lf 105015911309471) (lf 139103053766861) (lf 3293443))))) (node (node (node (node (node (lf 286727) (lf 3482023) (lf 286727) (lf 286727)) (node (lf 55528894275619) (lf 16643981319) (lf 55528894275619) (lf 55528894275619)) (lf 140200551833759) (lf 995415378645057692)) (node (node (lf 9961593105864873607174) (lf 3424565) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 837765199746654370) (lf 125356540198966) (lf 837765199746654370) (lf 837765199746654370)) (lf 98531217821735768226848774) (lf 13134568224772871192612)) (node (node (lf 47830836371475) (lf 3440987) (lf 47830836371475) (lf 47830836371475)) (lf 11363464596172608782372) (lf 14832738507) (lf 61030076801099)) (node (node (lf 6241624093) (lf 3473791) (lf 6241624093) (lf 6241624093)) (lf 11584834534455804051482) (lf 990910679573102740) (lf 140203773485263))) (node (node (node (lf 1089541) (lf 3211535) (lf 1089541) (lf 1089541)) (node (lf 56628003266595) (lf 14227767313) (lf 56628003266595) (lf 56628003266595)) (lf 1441184869865881632) (lf 52232909938719)) (node (node (lf 1187977) (lf 3309887) (lf 1187977) (lf 1187977)) (node (lf 15906218155) (lf 116561655005256) (lf 15906218155) (lf 15906218155)) (lf 57729796874311) (lf 56631493189671)) (node (node (lf 7895918115861830975622) (lf 3424615) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 34638441930775) (lf 6375989319) (lf 59930565189709)) (node (node (lf 4228128799) (lf 12482723845) (lf 4228128799) (lf 4228128799)) (lf 33539064504349) (lf 136903762043081) (lf 25233924200))) (node (node (node (lf 1368199) (lf 3375385) (lf 1368199) (lf 1368199)) (node (lf 11879637157) (lf 17046683665) (lf 11879637157) (lf 11879637157)) (lf 46734143692867) (lf 1144036915530023070)) (node (node (lf 1237139) (lf 3162439) (lf 1237139) (lf 1237139)) (node (lf 7449600047) (lf 139652204838996) (lf 7449600047) (lf 7449600047)) (lf 8560262142083443769480) (lf 57731273498697)) (node (node (lf 7969822186296669536392) (lf 3162479) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 104465886920854) (lf 5436448841) (lf 139104127639757)) (node (node (lf 14966579351) (lf 16643981317) (lf 14966579351) (lf 14966579351)) (lf 139100906021021) (lf 12765570287955624935450) (lf 1711436585126035516))) (node (node (node (lf 1679505) (lf 3309861) (lf 1679505) (lf 1679505)) (node (lf 32438747504683) (lf 102266661453876) (lf 32438747504683) (lf 32438747504683)) (lf 125908377247941) (lf 6913024067)) (node (node (lf 117108257235091) (lf 3293521) (lf 117108257235091) (lf 117108257235091)) (node (lf 3959857203) (lf 136354743648356) (lf 3959857203) (lf 3959857203)) (lf 981897982156300482) (lf 15638241481)) (node (node (lf 120407194820755) (lf 3473785) (lf 120407194820755) (lf 120407194820755)) (lf 12416639129) (lf 1744981) (lf 69826438291535)) (node (node (lf 2617548835) (lf 12482723847) (lf 2617548835) (lf 2617548835)) (lf 8523341871) (lf 51133398294557) (lf 17114833145)))) (node (node (node (node (lf 548899) (lf 3178761) (lf 548899) (lf 548899)) (node (lf 12148056227) (lf 17046683655) (lf 12148056227) (lf 12148056227)) (lf 1144019321196232862) (lf 1826911)) (node (node (lf 1302663) (lf 3359031) (lf 1302663) (lf 1302663)) (node (lf 3288703019) (lf 138550679928886) (lf 3288703019) (lf 3288703019)) (lf 127007083520195) (lf 129757943210148)) (node (node (lf 84023517438318590189256710) (lf 3342687) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 11363464596172608667668) (lf 14832738501) (lf 109411845445267746617638954)) (node (node (lf 12684861595) (lf 1105925) (lf 12684861595) (lf 12684861595)) (lf 105016045559979) (lf 188022797295638) (lf 9372022478413690945710))) (node (node (node (lf 565253) (lf 3326223) (lf 565253) (lf 565253)) (node (lf 10847144907794593103878) (lf 14630469649) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 6644342851) (lf 69825364418591)) (node (node (lf 1204243) (lf 3440961) (lf 1204243) (lf 1204243)) (node (lf 15906349229) (lf 126457259802696) (lf 15906349229) (lf 15906349229)) (lf 12101532530700077023300) (lf 108202919607636519910162470)) (node (node (lf 18143619768341) (lf 3211625) (lf 18143619768341) (lf 18143619768341)) (lf 34638307581975) (lf 14027448519) (lf 68726792429645)) (node (node (lf 6375596059) (lf 14227767301) (lf 6375596059) (lf 6375596059)) (lf 4094074925) (lf 119311307448473) (lf 206716307046456))) (node (node (node (lf 9740205138888510980100) (lf 3522841) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 12416589991) (lf 102264782405656) (lf 12416589991) (lf 12416589991)) (lf 46734412161093) (lf 6376005665)) (node (node (lf 46730922074131) (lf 3375433) (lf 46730922074131) (lf 46730922074131)) (node (lf 11745452199) (lf 128657222615126) (lf 11745452199) (lf 11745452199)) (lf 58829174300739) (lf 1621361843598295112)) (node (node (lf 50031738724379) (lf 3342703) (lf 50031738724379) (lf 50031738724379)) (lf 66524279136309) (lf 14027432137) (lf 15906676909)) (node (node (lf 2214846489) (lf 17046683653) (lf 2214846489) (lf 2214846489)) (lf 1135011022429913260) (lf 14832853195) (lf 16980353213))) (node (node (node (lf 1417373) (lf 3309863) (lf 1417373) (lf 1417373)) (node (lf 58827831861283) (lf 119858847760436) (lf 58827831861283) (lf 58827831861283)) (lf 1630279) (lf 1876069)) (node (node (lf 117108525703317) (lf 3424597) (lf 117108525703317) (lf 117108525703317)) (node (lf 3691405347) (lf 136354877866086) (lf 3691405347) (lf 3691405347)) (lf 5436448843) (lf 15638241481)) (node (node (lf 981871590655615122) (lf 3219847) (lf 981871590655615122) (lf 981871590655615122)) (lf 16711622837) (lf 186922681532436) (lf 16040943847)) (node (node (lf 2886000675) (lf 14227767303) (lf 2886000675) (lf 2886000675)) (lf 69823216705591) (lf 8389369941) (lf 17047716088)))) (node (node (node (node (lf 1597573) (lf 3326217) (lf 1597573) (lf 1597573)) (node (lf 125906229436579) (lf 12080021521) (lf 125906229436579) (lf 125906229436579)) (lf 4228325409) (lf 6376087583)) (node (node (lf 1695903) (lf 3522871) (lf 1695903) (lf 1695903)) (node (lf 3288703013) (lf 117660227125306) (lf 3288703013) (lf 3288703013)) (lf 127007486173379) (lf 1892455)) (node (node (lf 100615582834835) (lf 3490145) (lf 100615582834835) (lf 100615582834835)) (lf 846777897163456660) (lf 1695823) (lf 131407546245323)) (node (node (lf 14832378013) (lf 1089553) (lf 14832378013) (lf 14832378013)) (lf 104466222637210) (lf 14967054551) (lf 1941737))) (node (node (node (lf 1613957) (lf 3227925) (lf 1613957) (lf 1613957)) (node (lf 12282355879) (lf 15435874321) (lf 12282355879) (lf 12282355879)) (lf 11880144576919061954627) (lf 122610245099679)) (node (node (lf 1812127763) (lf 3391811) (lf 1812127763) (lf 1812127763)) (node (lf 3288719399) (lf 139651399532616) (lf 3288719399) (lf 3288719399)) (lf 12101532530700077006856) (lf 130857454854342)) (node (node (lf 10330428900450345598984) (lf 3391851) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 11437260579666835849238) (lf 16040714443) (lf 13429788191944442740780)) (node (node (lf 10805829787) (lf 14630469637) (lf 10805829787) (lf 10805829787)) (lf 8389107741) (lf 977398781112287384) (lf 136904835801273))) (node (node (node (lf 368657) (lf 3277083) (lf 368657) (lf 368657)) (node (lf 15637717129) (lf 119856968712216) (lf 15637717129) (lf 15637717129)) (lf 97926090784102505085681668) (lf 1585318752055590944)) (node (node (lf 46731190542357) (lf 3195211) (lf 46731190542357) (lf 46731190542357)) (node (lf 16040452263) (lf 125358956118106) (lf 16040452263) (lf 16040452263)) (lf 12175328513094859710530) (lf 15638257893)) (node (node (lf 10404368998033204142098) (lf 3424627) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 3825639449) (lf 1745091) (lf 139104127590573)) (node (node (lf 2214830105) (lf 1105937) (lf 2214830105) (lf 2214830105)) (lf 1564735) (lf 999920078253801626) (lf 210015244632158))) (node (node (node (lf 253969) (lf 3309867) (lf 253969) (lf 253969)) (node (lf 129204361732267) (lf 136351522422836) (lf 129204361732267) (lf 129204361732267)) (lf 47834058006599) (lf 59930162520101)) (node (node (lf 7822122132367603810436) (lf 3359063) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 92484965266054652776169490) (lf 138554169589866) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (lf 5436448837) (lf 16712016073)) (node (node (lf 1946378261) (lf 3441021) (lf 1946378261) (lf 1946378261)) (lf 1531963) (lf 14564368533) (lf 17114718439)) (node (node (lf 6644129827) (lf 14630469639) (lf 6644129827) (lf 6644129827)) (lf 69823216672799) (lf 68725718556749) (lf 3219847)))) (node (node (node (node (lf 1335443) (lf 3260685) (lf 1335443) (lf 1335443)) (node (lf 125906229502117) (lf 12482723857) (lf 125906229502117) (lf 125906229502117)) (lf 1441185969646010416) (lf 8523604047)) (node (node (lf 139273) (lf 3391803) (lf 139273) (lf 139273)) (node (lf 7315234853) (lf 128655343566906) (lf 7315234853) (lf 7315234853)) (lf 8486466154191170060422) (lf 61029942616103)) (node (node (lf 118209782161559) (lf 3424613) (lf 118209782161559) (lf 118209782161559)) (lf 103366241058964) (lf 7449747535) (lf 129758144315562)) (node (node (lf 8117414157133615939732) (lf 12080021509) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 4094124085) (lf 122609976533143) (lf 1071986469257216176))) (node (node (node (lf 319495) (lf 3211543) (lf 319495) (lf 319495)) (node (lf 127005338427555) (lf 16643981329) (lf 127005338427555) (lf 127005338427555)) (lf 13624729795) (lf 140202699579551)) (node (node (lf 10134659219) (lf 3195205) (lf 10134659219) (lf 10134659219)) (node (lf 4228243499) (lf 126458065109076) (lf 4228243499) (lf 4228243499)) (lf 8560262142083443769540) (lf 1071984270166769830)) (node (node (lf 119309428007061) (lf 3195245) (lf 119309428007061) (lf 119309428007061)) (lf 104465954168998) (lf 8781650092566125297862) (lf 15906726061)) (node (node (lf 10671579287) (lf 15435874309) (lf 10671579287) (lf 10671579287)) (lf 103916399665325) (lf 52233044189259) (lf 208915598770268))) (node (node (node (lf 630829) (lf 3359011) (lf 630829) (lf 630829)) (node (lf 1044936280432230536) (lf 136349643374616) (lf 1044936280432230536) (lf 1044936280432230536)) (lf 125907571876035) (lf 7181475939)) (node (node (lf 83418980732527781374738436) (lf 3178833) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1369121227842879504) (lf 138553095848026) (lf 1369121227842879504) (lf 1369121227842879504)) (lf 129207314784459) (lf 136904835915977)) (node (node (lf 120407194837147) (lf 3375481) (lf 120407194837147) (lf 120407194837147)) (lf 11511308765289750364184) (lf 1761427) (lf 61030076833871)) (node (node (lf 88521290514576) (lf 12080021511) (lf 88521290514576) (lf 88521290514576)) (lf 8523341883) (lf 8389369947) (lf 1720444884026638398))) (node (node (node (lf 647175) (lf 3227955) (lf 647175) (lf 647175)) (node (lf 102816082649251) (lf 109963377180726) (lf 102816082649251) (lf 102816082649251)) (lf 56630687883331) (lf 59930162274341)) (node (node (lf 47830433718291) (lf 3490135) (lf 47830433718291) (lf 47830433718291)) (node (lf 33538661834789) (lf 139654889193596) (lf 33538661834789) (lf 33538661834789)) (lf 7315497029) (lf 61030211084331)) (node (node (lf 4093911069) (lf 3359103) (lf 4093911069) (lf 4093911069)) (lf 34638576115739) (lf 121510599237829) (lf 17114718383)) (node (node (lf 11476983971) (lf 15435874311) (lf 11476983971) (lf 11476983971)) (lf 140200551866551) (lf 139103053766813) (lf 3326211))))))
set_option maxRecDepth 524288 in
private def p2458313 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x271c0008349184a1ecc07e832913462e0c3d988d286531b0c19486ed0dc22fbc4dd89bf1356197423d8b910223311c3584001938e22241a4899f184a04c4000898d175e044441e87f311320d7a5d7c6c3064a1bb437089bb175e26fa612c13113361ee42d58c25136522264e38c4d133e04c44cd88890b6230c2444cc61189a267c3dc87ed1111318609883731335317e30d8c5a986326bc3f68c3113953116476856e98630ecc2f78c30911300b401589cb07663114444830e986300b40158c3098bb0ecc5ca4c5b87ca1f6a62cc47b18af186c60d8c55970e1632629c96511f531465a6858c989f260447b4c4d989a1bcc612cc250262266c1b880fd189e1ee42d889af17962d2460d4c4f87ae0f945ee89a2989b26cc098899b18970dc42d58c498de61ee2623cb7d1235311636186d90dca310e4df8b911375305e10e8c0f8dd21a3a602c47b0d552ef6016802b05ca2ef25ebc21d0dd22c5639c868e826304c460b89c6919f1474602482f805e00ac5eb4801810e20044174131962a04144d180fd181e04c44674c4187520e1a467cc4318822f745c18349025a08ec4df8c2107ae1ecc4ca898f004e31144d383a5101226bc2d68053135611ec467880d12fe306c61248cf805e00a445588cf084612cc16d86c704c208744dd4c4587ae0ffc4e7861b183625fc40688eb12222f2c32a89af0bbe15544db4c419882310e1ab899e98830d243dc8b8311a71b0c017802917de1b844d588d3137d303e58a810501fa303a61bc6110b89303e4d18c0f0f6a076c014802b0272212c40288af108e20344bf834107ae108460d89cf0fce0ffc4e583a5134d303e0ed8029005604e44258805115e211c406897f134630dc4cf8c0f0766272c3f389cf0c361f6c61fc3d717bd30de5ee8b8306ca0f5c3dc8421073a093418c4b15936603f458a8c36987b23b44ba8912962b263c013835106ae268c4cf8b8304662c5261cc7670fad30de4d98c37187226ba61dc3650f7130e6017802b0052076c09c8849100623b42b985db0ab626da61bc553136530d60ed813898671d3403a4c31861e30ae61587c297572eac5bd4c2f8e461f025c8c02f005a2e42616c4650d191d4e3a8875298572c6c4434c258fd6273a469cc2508f6234c49548098bde20245e54c29963623ba613c65d0d553096361822304761bdc37689bf135626ec23d8c238cba1ac2610c7ed1395307e11d86b8983b0ffc1cb4c1b8c361f6a60bc1db182d306624a86b6982f0d74015802917fd305611d8bb298271f5c608cb9d1221303e016802b005204e41878c031091303616a809a9817201448a480991e61f0c404897a96932d244bf4c09980622b2603c61f0cb2301628f87d6909b213440489690f55300e4ba8884980325d448e47538ea601d25ffc7ab027225a45fec91910992fee232869097f31d7435a4bf7911e26044554bf5900a258a5f9c87910a325b44284bf192c625944574bef8dee2e8a5f6c7db0a561f625f5c08702ae209c429c96f10a52fa630d8be78f562e7c3ed4be58b1a14a43eb4be3901a25fc3ed4be187860e5a5efc36906812f761b2834097b70e943e14bd98eae01d25ebc5ef0ae52f563e18bd392c22f464ba8972979f177c40189730f852f362d187b8979700bc015856e97932cc44414baf8cba2eba5e3c6150fb52f1610e831897832f044474bc397760c1a5e0c80d177f257c3d5488d901622325dccbb911d92ef61858bbb910a2ee64018bb792c21eaa5dacb9f0f552ece1b08342976320244794baf805e00b4342891b175b20344a987a2975715bc490c92112a223c25d4c8f3174f24644454ba592ea23b25d1c36f0f712226403888897431f645cfc95f173b26044bf4b978cba2e5a5cdc6ab17332df44af4b97805e00b43428b5b0f592e562ef87c2972711e43554b918cba1a12436c95d10d92276406889c971f0b9c5c6c02d00560c2a5c5c4650991234e259880911a52e26240858d0a561aaa5c3c8fb12ca2612464c95d1191188e3118b85890216325accb5911092e0e1b283429703125436f86bc90eb215c4a5887496ff0b9c1d4830696fb26044914b7b88a61a125bcc65d0d052dde172897f130a203440288831156224c1848421025e0cca5bac2b504e12dce348868f0a221d3c03a4b718d221a3c288846896c314ec5b04b6f8f1a14ec04d4b6d850a1c825b5c2350dc21af25b4c76f0e412d9e32f87250e152d964b88b63930224d25b0c2d901352d7e32f871496bb09fc1cd4b5b923a2d664ba896096af042c0848b22925325444944b55819615b25a9c4030c7e1f92403c80712412d460828332969f114c2b54b4d969223da5a5c7f500212d2640688ea966f00441048b36968f17f403a4b45878e2ca25a1c71d0e420abc28480749683088c1018200967f209c59ec0610fee206a59dc7f100212ce60088b3780c21fc44b68818966b0cc4599c95f166326044474b2b96562092597c8f7101a257c3d34b2d91aa2cae4b688de96531d243a38074964f0fbc3ec4b2587661f02591c22904562c8600880870fea25bc4134b1f904e021a58ec7bf163720144bb4b1988761c6a58bc36702912c562ae855f00492c4e11a86bc96231254587c23b0d792c362ab855901e20094585c20f06392c261a987aa960f08743484b0596020874581c34906322c061a9835914c9) (q (ReplayFast.packedGroup 6 0x25fc48e897316ce1c343eb868719ce1efc21684f1052616fc291818700c213541e88818994302ac053834906aa3282670ca3d0cbe19bc68786c30d8a3382687cb0d0d05343612086c09a17090435e458180ce018c2c04d09924215ca2c0c5810c0d2eee5dd8cfd8fda29025ddcbbb123a200c4b08cd586ba1eaa5ddc7a501ea04b433e8a3d0cbe1a0c34386c50d96111451c8a2519aa15dc2dc40f581ea04b451e806700c61c8c3928a450fda1f442c086070ab616e218ac3df178d03d651e839d19fa29045dd8725148a03d418a83130786341c5108d0912c620144578cf506ba327e1ef888583b6108207accfd14820e7409680cb0cfa19bc03280631332286407a835b003e0c3c11088851006258464f87b0977733f4520839d019619f46858a1906b62eec1874d0b947a197c18a83131a0e1a0c48e880312c234261ae87ac9a0f02ac05386c304c133f60968063133233f451685a3018603da459c98b0842202e40588b299fb0e743f68cfc9a0b1d743554cfd819619f451e865f0cde02b4055806700ca29143ac872519fa28a42d68a2519ce25c44bb880d100a25fc48f86830d861b1c51c879f1246340e3ad8a491a03186c3eb4cfd8bde340c2b6467d840619f45208d0119f9340e61487c69a0319f43da8a4099ff0bb41994cfd8156029c379826096372c6c48f4cf78156029c1b482608cfb19f4401896119ed33ee36287a6993f02ac0538c9e99f31d743564cf7840602ac05387a7193f1b0c64f4cf58fd22922228c4510d0133ce0ed813299e30414677c3d9066533b63928ceb8bde1efa674c5d90fa1339e39287c099cb197c39384550d01338e4478981108d33864918a3899bf27544ca809d019e035c59c4cdb8fda291233ec2030156029c33e8a3919b6290437087b504c133762d385a3144a114c5144cdb8cfa28e410180ab014e022c03286dd04b6088c11a823b0512098433786dd124629241a48a1d015a02ac045808900ce01943d5895f101a223c4bf841107ca0cc43ec82ed0eb628843cf87590f9a0e5266cc75b0d6d335e1eb834690d7004443587f592de1fd266ac0ad014e1b8c24a84c2969703540eb81328fef1fdc2268b4a99a7076459fcb3f010d334614e8ccf852e107a665c46f0b21331e0828590924702b4055806700ca1ddc3f487590f3d209e14e8297084d1abe17283328cfb25cc4768203147a197c33e8cc70f6a29043d3895f101a248c4bf86af1432081c6658a490eba25544ea89950156029c04e86ad0d56088c12d86f5144a11d423c87d70fb20b0c0da8087104e1fdc3fa801105d61e8a666c7150e1a13d426a4ccb8fd2291440dc72516491abe51e8cc70f6a29043d3895f101a25fc491891d0cbe19bc05680ab014e019c0328361143a32ec52487e9148a1d64392881b0d02289422286f50986096c3cf846f04461d6c3574cbb8eba2eba40dc361143a1ed452087a712c62014457895f101a248c1a48973123a197c4ea8995013a1c943df87c10d02326427e83b7076a28a40308cbb1032206c3b0875f0fe61fdc412887b010e0b7c664c1d307c61092663c973123a197c05580a704b2098411187b30dea290451287a712be203449186ad0eba29243f48a450e4a1efc2ef8c99146215545144cc586de0982661c0d5061119f610180ab014e1b0c36286c70cfa09845208a2506de16b42d98a191452330650a8cbf81b215ba65ec39f084132ee355847b1973154c5164cb786b20b9c1cf8306996b1bd42614cb38bb615aa658c6e30d6d32be11d8346995b20640304cab87660d643e18ca997a61eaa653cb1d12c532964b08ca3900625cc6474ca184be08ec50e4c9f84c232761a487aa993703642b64c998d96114c3404c9792c21e9a64ac35b0f552cee3f98b3a992711ec2c64c9192d22ec42b64c8f87661f0a646c0d90611322e2298681124215aa4a6c0870ed620b4486894c91ab09ac13785c50b86053c0a984d3099a2ce21e8c96d11a90f3e1e8806f079d322632e865f15de1dbc57a4c878f8625c4406897f164d321611d825e8a1b1434285868c99071dec11f86b89843126c6104c818eee28e263fcad50b462b1a63ec61515b92d1e2ff8b4698f7124c35b4c758db61ae25c7c3590f552c365ad87a6846308c412e400180022e3c5868c74984b08cc1a14b0d80022e3c1a48b0d135e2f2c476880312c21e9c61286c3000204c44cd80fd132a009c5d9823b137e1b144dd821d063a03b45b94c79930a31de5fa87a691a325444684b0d80022e3c5868c7586b2267a5d0cba10f4d2c361a481311336263c0138b0c984b0d4c4d14b8f80022e3c6124c218ef21ada5c7cc75000230844cf8bbd134603f42a989b30f56257c4b0880d100625fc4428b8f134e0d041eb83ff1836273a63ac0011842267c5de89a302620d9c4cd4c738e461a32638c241068531be308865498db11bc3604c6b8eee1ae2634c0fd18cf08ec1a14c6587b2088c1984c6387de306a630c9c30e4a26ea626c2bb0849311e4b08c4590063112618cba512c130964d78bb91795308661080010262266c4c780270f56258440188ed17962c344d74c2182620db44cd4baf87ca1f62444c2230685202640688f70b19000644489c700021bcc40448d391321efa404c3490262266c3dc85b1135e30841d9880891332e744b843298b561ee2000c99f1112) (ReplayFast.packedGroup 6 0x35d451886110b0a28d42c080ad014e35243f4875b14921f5c4c2896511f6258c2c687a708de1b2c58647cb9b5a29046ba8585146a16045188a390d8a19743e58d490eb62e7c5168611186228946a6c47b0b1a1aac683c92911f930c605680a713b2023426384c908ba12825cfcd750fd236b45208a390b0a28d43628d751462292430a87cf18611f2e3e58a3892a72e7c3eb47cb9b5a29042c28a350d8a35d451885d90f9e1f2c3f48a490c2a30c451689531ae130c66188d4d1a0e1f6a6d6c7ed1ae936ae37087b89b531efc6d0cda112ed369e05680ab0e461c943cf876f1479182e11a86b88b0b018c03385850c1536965ed8da397a61ea26a3c6c30d92351a6d0c96511f616326cfc6eb1715351e5c58a248b0b16143748d489a0f2e7c3d449538c4a25844b1895f12ea25944c08905130a254a64ecd090f6130c61eb83df1442341c1cb495392a617143ed814d07ae0dfc6a34b8b815a029c5c5497f8f4e30c42b5478f88ca1bbc34645858eb628c403180670e9616143b8876f149228e43f68a410c0e18543eb898512ca258c3d386c30d921a342328a248b0b1d2c3ad8581146202a4053806300ce17643c786d10eee1a3452487ed1482181c30a85850fae26144bf89651302258c488865503b6285464e814a8f1f022c04687e90f1d2e9e10e86d70d2123ce4798ba7061136761ef87d89b3704141a88bbb07ca34841994565803e008c2b24d998cbe1a0a6b6c33316ae0cc2414c829010d24d63ad87771ada24d26cbcca70f4d365623d85909b272f4c3d349178da21a323d7c0fd0281160651880a9014e018c03386070c1616046c9891702820d2467a85b11482169451685af144a04b46ca85d90c22365c60d81b10fae0b1c3ad89d5013a352436187af12c2257c4ba8981120a23dc2e185c50b1a148405b80871056252c4218c5b0219365e4c2897f12ca260447d8963122216343d884a70ca5245e67e8cf5142a176430a8d35122e24644c486151b2e25944b187d70eb635c46a44d978bb2245469a4d9381fa1fa45248d931b2b18542ec85a50b6228b4520858f11ee23fc4c089191222257c4c4865518361f5c3ad8d490d86105c3d84d938fd2292430a80fd0bb228546c98a2d0b1e23dc4c089111a69364e50a85d90b4636466898a409b1f304432a4d8d83b6195460587b09b17246448b44c1898228926c2c7710fc92d965b2870c9007200c6c24d89843a0c7a6c3cbd30f9136164b987be9b0715543054d818dee1ee26b5c0a9014e0dc42d88d6a9aff30ac183480d91ee20344b887c29afb076c5dd8d7b9ade19526bcc7230d1d35de1d487c29aeb019c031860a9ae70e743e14d718d861e9a6b7cc4f122135b63bb87711472199451e4d6b81e2052a6b4c8990f85359e3d58a409acb22643eb4d63994e1ea26b0cc790fad357e0ed8d5d8766356e32a8d598f86355e5e889129aab02a4053811f06d605226a9c6650d55354617283069a9f05342e24d4d8152029c1a4835306ba287450a811f0b4a05226a5c4150ca9352605680ab0f961e7a6a3c3971441249e3ad87d6900b249c40289850fad351637b8d4386d21ee26a0c9111a7f20344bf8c5a9a7b02b40538d3b892a1b7c2d384c69a731bdc69bc5a70f7134d60ed86549a6703641854d31930a224e4b288929a5f2614696c965124d34ae4c48bb10ad534a606c8c910f59254e481895312fe170c3d187d709961c1c3ad871b1479349e1a98a1c9a4b0e7c1c34d2388de2022690c8ff1232225268fc8f912ea255268ec47b1a37114c68cc58d169a15aa68bc0cb1a2b32443d54d1386ba076c3d586551817302c4b14c5198a215b2688c21d06393426627895e9a0f02240318d03819205ba5ddc1050b1d2c362638a24923b23ac082880d11ee163a476c0ab014e0da464248198fce29123f9c3d70fb504fe1b4834281eb19f451e80cb01ea28545dd8a450fda290451e867d01ea28546818a290cbe04fc51685a9144a0c9e3658b0d16f504fe5208a3d0cfa03d450a8d030b1216d42518a3d0cfa03d450a8d031452032c5dd8a45027e19bc05680ab014e276403289990fe61b0c3628d071472097c49181fb047629241108a1d0c360394012848f098611142b788eb11da203440188f712fe25842c78c1b064e1eaa3f9ca290cbe27544ca809d0f4e257c4b0880d100623dc4bf88ed123a15b42b7868319ca17c4226872900c220643f487f31492231c30d87d70b1a1d8c3ae84849a07032c5dd8a450cbe02b405585b10b4a16bc5208a2d144a1b2c3d3895f12c22034401897f123a1a0c39187e91492186c3eb875b0eba1e7c670c6dd147133761ce87d09777197c3928bbb145216c42d78a41144a1b2c6874bbb8bde1efc3d9c9770b7f2014477856c81eb032c33e866f00ce019407a8bbb148a1d642df8a410f6628f432f867d19ba28b436180ad01561e7c3f5875b1492076c6704cdd8b46337451486870bde3422670ca3d0cfa197c30d87d712fe2034488891b0caa196434385ef095628a42d68a248f6728f432f867d148a019c032866f0eb202b405586831236247c406880512fe25dc3df85ef1452168c51687b30f3e1fac68141d183a2196249acc05147116fe522806700ca19bc3ac8a3d0cbe33845248d0f0cbe265405680ab013a1b0c3628a390f3e1d6c65087ab12be25844068803126a))) (q (ReplayFast.packedGroup 6 0x25664e4895892af27444ab4955938a25524a5c9ad129524fe4d0893e9233267448c490d93822432484c9bd121124164d48904920726e4481409b9332026a47fc99911fd239e4cb88e6808700c40214039932200e2454c0271151014e0188052809b027c026404f813e013a026c03b0099013e01d804e8137264c04d401d803a026a00dc01b0135006600c809a804b27d4012496593e200924aec9e50049256e506802492b328240124957942200924aaca050049252e4f68024927f2784012491993ba0092486ca01004924264fe8024920b27a4012490393f2009247fc9d90049239e4eb802481230244012408f811e0092024c0490049011e02380248087010c012403980720092454c98f0049024e0498024808b0114012406191520182008c8a90021226e454889a908b22a442248179152205a41dc8a91075021e48680868ffb24343fe48e5921a239a40ac90d1029207e4a5881e8fff252c3ff47fb92961fea46dc94b11c9235e4a588da9197252c46548139296204a416c95d10591fe64ae87f890cb2574432484192ba210241bc95d106d22ee4b7893e917325bc46b487392de21ca431c96f10c520d64b7883490e325b4438486992da21a241ec96d1079216e4b2885a90b3259442c48b792ea255221bc975086d06264ba8188916b25d4482489f92ea227a0fcc98103f1228e4c08902905722d441540bd916a02f2440c8b51145213e45a884e90632464418487f9232242242fc91911fd1e8e4ad87a290bb25643d1485b92ae1e8a21bc8b7086d216645c8436906322ec21b42f791020bda416c87f05ed07e642f81f8831321640c4482b90ba0622411c85b031102f641880bc810f20b4043481f9056021a030c82300c1207640e80608fff207c03040118ffe00423fec7fd00211fee3fd80108ff31fe4008488f86aa223a1a6c34d16ed322e3638c8a96af00f45ab4b23807e2c8a694c35b1a511fc601687f09bbb19746ee4c318b5a30c25a5c35716952fe63328bf89bd701246f54e0d86e638325dec34f17792dbe0248b6e821f00f408742df81460b7a06fc02b01bd038601580e0841700b4105420d805a083208ac03d0229043601e810c822700f4089422f807e08ba116c03f0459120e02084828913010424444878082121a242c04109091166017845888af00bc22b404d805201322a4c0a50a91013e014804e81bb00ac06e4d558b563552476c6e111d9128602484a0893b012424e449f8092127a235c03708d51546056855081f300cc07c40f7806603da07dc03301f5078605481e083c702a40f140538086014a5bac28f16e92d860248b60824f01140934129808a04a2095c045025511a601b846883bf02a40ef4245808e0912236c03708d9088601a822091ef1bb43dc488f820a1eac4af8981111e23dc19b8ccb8446332c35f4e59841e086414447f18cba199c3348011041a1fc44b688609caf076c1ab84209cab06743068e5380e60f52728c49b0d81393e271871a9c9b1b2c63b4963930a25944b18cfa9c97138c29f49519822196249cc951127139266548ce69c8f01440a54e45860e221e4b288869c87189455d493792ea24da720c96512c61eaa71fc4630d2938f63a1871b0a0a1a324b9c7ab12e6258271dc1c3072d38e639e873f00e938de0c287c2904b20940434e35854e0a226a9c47b1aa538ce32f876a9c6317d41dd87c29c5f0b1c16283309c5b0fdc715c6210fb538a606a83bb0611389e0c283089043018448688209c4b18942c64e238bbe2aea710cbd111f1387e2f987be9c3b197455e47f58fea0042461c90d118523064ae88c09c370ae415b83309c330a0c1ca4e17873a0e5245fc8e112de22fa70ac0510281384e0ff83949c230a241ca4e0f88de1ada706c0510b660522705c5df0f7d38260828a529c0f22643e0497392ea25cc3e04e058eb61f92701c61b1ac1380630a8dff8eba1f5a6fec54916572cac0434dfb8c2a35826fcc285072937de16d822304b137d60e686589be7118c3464c3387360e540c78b428e9f1d3c6194df1810e209443c48c792da231a6f7c23b067d37b617683ef070d103612083468817103404a840a9b5f25dc48a85f51b5e1f0a681c39507320ff46814deb87fa2d826f4c2d30511379e5ac83069bcb180c30080749bc7176c30a8d129bc3186432c851b0b19377e03880730799377636287a917321ac26edc31d0632066407b4dd9874a2a7a5b8cb71006e1a42645c65d1915375e1768dd587b20cc24aac9550f45374e108868e981b011c6064dd185ce0b9453e44e99412026a221c5d7088613a26e7c65d0cbe2bb2412c96d1049373656e85ad1555372e01981990ea5347e3d18d1f0b19251e4b689469b931f4c3f74dc1828611bc6e04dc7810e0434415894b108537161eb87e49b870b9c18349218ad624843424dc181fa16426dfc3ff068d30c63788c309b7b1fac5244dbb8e4a1efa58ec681123f2c7448f44c1815a029c237847b098136e63b786b69b3f16b46cf4db7985215aa477c96511dd36d658e88ee9b6725dc3df4db192ca247a425c965109535266a489868f6703643d98c8e9b5f05fc32a4dad8b0235d62ad8a2c912f22d444b4d4992521aaa5cfc36706852c363ad871c91f7114c2b947cb8f4e258c4b28985175d16160ed865a8b03018c033860719721f2c36e8dad1482) (q (ReplayFast.packedGroup 6 0x216a59bc207166d3f5e1dc8fd58e621f027e9c66305d222da7e8c365067d3f3e0208b3d1f9b149c7e5c1b5163d3f2619982c306693f1e23985909f8b08ec1b4825c9f870334175830881ab0ecc1ab88871b620c3c18380d5019a1e8417486830d0a1cbc398844916713f0600d801d00893efe3148c389f7b1dbc35c4fbb806600dc2c34fb988ce245a7dbc0a5013e12dc5114fb58c521f5a7d7cfaf07093ece06c8c9516b32d641844fb186ae037a7d7c1e9052209ca7d6c1ed04193eae2c78fa99a121eaa6bcc2031af13e9e1608b1e9f4b22844c28fa49203213c4804fa5870a1bfc3ec4fa3930a3e86629858e9f1f034c7c74f9f92e2228c2e14f9d8ade3e6e5d8885c991b0d5c6464bd9888a032c2b747558eaa2f627ccc041007a16427cbc665116d3e5603088e89f2717d41d687c29f2324546d78eb9195904be62988ef0b1e04bc2b64d579aae1efa7c7c10d0b1d3e362ec8cdc9f17076c2124f899aae195a7c3c6eb17f53e16239858c9f0707640c286549f0302c40874f1f83ee3c7a7bfc88706113df62d9896e9ef71a3c34986eb08d13de62a985551ccd35263b384791a9230e27bbcd771aae194a7bac5df1aed3bce1ab8ef29ee7051c0a4819303bd3dc607e858e930316cc4c04f6f914624427b6c7bb0fdd3dae39c868c9e6317bc7984f698be2036c2b64f678da21d2c3474f5d8bc23d727b2caf50cbe2b9a7b1c98b10163d861ef8f5f873e395a7aec14f0b893d6e45a85ca9eb3088c6364f578cb213e432a4f5589961c6a7a9c6b715993d367a687aa9ea314a425743a785ce0e9a5f5c2e706120e1c1c280d3035e2faa7a7c0d91a293d364b48d8b1d25389e3a087d0874f0e9c7134f4b8a022cf275ec35b192a03644b08c031d793d263a086929de70b9c7794f4784c61c727a2c3ab0f820a541c24f438a8a11dc25a4ea585da3a927a0c3df1e793cfe27d8b3e8aa3140c2a84f3d874a221279dca190032007400d893e9e7304bc32a4f3797a235da711c5ef1c453cd62ef86151aee22643ed49d389ae237403089d300213cce0d580b702ad3cc66548d769e5f06d430c8b1e9e5b02cc06f4f2b803625625decbbd13453ca674a80de9d7317cc75c4f278162163a792c75d15dd3c8e2a286589e43186c2a98ad09e3f1c0c1394135805600a409881349e3b119434a4f1b823e051a78cc0b70b1d3c5e0d386549e2b214465647098e1209ca789c0d30ad92f963168be49e2314a42c64f0f8c5a315461c4eeb8c3e3baa782c8251e0a2c7a786c45309653c2e36d8c189e13114c4bf4f07904a2c7c7658d1501ae033c782ccad08961fd2781c6630cc21fd2780c61b0b1d3bfe7658c9a9dfb194425b4efb888a1a4277cc825163e20a43fc8cad1d96112a77bc1ff050d3bd63fc81ab10aa055a779c39f18113bc61ec8a9091e723cc2b64eef8f5625845d2882510522c7c6568ecb08961fe4776c0d31a29112e225856a9d030ccc7178e81021d3bae46786529aab287450a8d5514593ba6229868890eb055c43a82729dcf197c5674ee58cd6216a604c0d91cae30241844ee384f61c72770c39f1dbf074c2104edd85ce0e9c76dc0db06113b6600e8019008d3b5e38684f50e293b56368868e9d3b197c3b28e9c97d70b045f54ed38eca1f62768c5e31ce93b3e440898a9d9b13dc32d4ecb8be217b459e4ec98a32135a763c5ed1d713b1639a806112893b0e51b89ff167d3b0625286529d7f19ac45b4ebd873e0c224a9c9530f513aee2ee8eb98a8e194a286c50d0aa13ade08f8340918f231c45e4e8f930a26244778c531d1e216a691cd230f553ad6404895e9d67362c3294d239a46257a758cb870fad3abe2ed856c9d5b306c72b8eab9016262a754c6e50d1d3a9e41b88549d4b0fbc1994ea38cca1d7445b89830fad3a8629d849c9d3f1b4c35b4e9d8d062c7c3938b3c9d370fcc1f88b3e9d331fec41c4e9782a62ce274ac83710393a4e05280a10cb13a46565861115ad28c6518801d0032006c4814e8f9b16163474186529d1b116400888c49d0710cc28d856d0ad6034c25284f71d053a2e32e865f15b21e0456d4e8985ce22da46ac8a316c623543864e6b9cd60552743c7f910a905d60d280b702ea0552742c65d0cc639ea741c459117a231c59d866909093a0642088289cff278473ec8b7130539e633186610cba01042b5856d08a6034c73c4e7b8082148473cc4850022233273bc5ed1ceb11542b54e738cba22da738c611152d39be537861114d939b655d8611157139ae4298b1e9ccf399c734c6150c362b22733cad50c222b82732c2ed0661398e2ef8adc9cc318f431f801c9cbf14c429c84c698670a146194e5d99f62b3272dca8b0e4a2a1a67cc1c302dd2e5e2ef8ae096ef1d3c03a8a1188ce1a4a506c2d305ae0802504c23f0d8128161428e390e39280671c871a93fb199467c49e993d227e61ef87da93eb2be43928aea93e3373c392868093db0e9467349e998b629f24f2c65f0d0127861f787da8c8b00d4019831c8c83191404b864093bb1e4c3cb871a93b3071c09349d7838e04aa4e6c5df15ad271652b81051509051607881449373177c48149998092011c3604993951a25640ff833e931f16b44c0c6df0f7125d62d6896f8dd61ee2153c71b054e1c824b6c6c5172d00964da802492cb26c44b2495d934a25724adc9cd12b5) (ReplayFast.packedGroup 6 0x300c18480d3060e25ac405895f166206842c48997004e4214199841f039a043c14b88631d9620fa7fec375133a165c08e8095134a01a40198031002e00540098143039a3ff40dd81b7214e27443f290b1197a42bc48250b18b2e0dd44ce811d006200cc0a181bb00d23ff485389d10fca154c4d88013002e00542ad89030bb606dc04a89a5069622bc4568bf517a242bc4d48d7712b61f9c81950af80d600541cd90ad8ee20a22842c9a50696005c00a8013084232f41ce9084a14f0dd44ce8597023a154c4d88013002e005401880330286156c48185db039a06844d282e50696264401383e50c2a316c4c289831316221c449885b116a202c76d8333066207cc2e185c5197a10d405b8e8702a9165e00b80150026165c2a98964994b257c5ce89a507ca16241ba834b1c5a1f645f690a7194942ae2f78c8ea1531b7435c50a7934a0d2c4af8b3105ca38bc4b08c0307ca0dd44cb8991004e3a0458f80d31d96427e1d783088b2f26942cb89d107ca0dd44ce82e50696265c4c88017002a009c009909f0b5632944ac87ab12be25ac5ce8b31101638b43ed87d917da19347178421163e42961d78ecaa13f004c00a8017134a165c4e883e500d2077c1ba899d05ca0d2c0198031213d32962c4899d05ca265c4c88017002a004c2d589590f563bb44af8b9d166238b43ec8bed1d01165e1ba899d00d2077c2cb8ca4a1470e5c3f383d4a1430a0c1cd48cb8fd2256a2cbc0330062165c2ce814289632074432820c8913265c4c88027021e20fc4218ecb167a204c46585471d8e113c225804d0fea12c41148527091132963f48ca4a113149c35550298b120dd44ce89a505ca0d2c4cb80330062005c00a8027002640a419980fd028616ac2d2895913621eac4b0896b1806202c18383090842107c43182970162074c765883f021d40a600b80150026225c4b590330b560dcc8144863934a0d2c21081d3083e16241ba899d05ca00cc0188017002a004c07e81430b5616a42d28959135a26c43d58eed12c2257c0878c03166220fc183833110c60a5c0f390931e120832652c06903be0dd44ce89a505f201ac00b80150026256c1ea9089214216ac2d2895913622c242f78ca4a1430dd44ce89a505ca0d2c0198031002e0054009909fa052050c07e902312b20ccc44b896b1611408e1ba9022a0931e2c8245089934a01ac00b801500260f5c1ec8905072a42243f2509d90da08ba84dc2d90821426614184010735425e1d9841ea12b0b941a583e302160cca76dc3b11db53f1e4c88027065e079c7e3509385b6088c01880350d86096a848c7ab17e21082847c62d211b11dc2c6508b839a050a65ec34b07b232f2844c2d301361e1c1445087934a1624172834b002e005400980fd025606fc19981c507b242161cb89048ce719cc3d441b9806600c40098147029606e40954fc79f8e1fd2714c44d0ff137de5e98b0898132ed462d4375802e00540098c0912b2269417c812d06ea0b941a58031006a076c64a895f12d62cc44058e29066237dc2124e298026005400b8e2912b62694841c3e521031fa44e84f3f8c222eea714c017002a004c6048959134a32544b5880b12d2362c4b08c0317a2076c172834b076638a41838e57104e0f841f1906703b6265c4c880271a261f2432d851d1e7d30264d28c0907ca401a83fc3b301b217bc6c15067802e00540099067137141f630c8f229813004c00a80170fda256c1d981db134a0b941a58c0908422594457855311262d444da4fcf875e3f3a6c1c309110e25dc647406d80d201b46c18fbaa0f71d8c41243f787ee0ccc0d987daa0f313f43df50778166055283ac7ab20e734242c85071806e00d43748694895b04e42568548a0df18543ed906d8b8a0f5c835c14d072d41a63ff88a497930ccc5e48308a0cf005c00a80130bde15544b25065869e3cc2831c52520c310b426a4f178c3a3c5a82fc10b0b1d41766848bbaa0b71ea482ccbad12bd415e1ce8972a0ab183c3f24ee187ba3b82816c0fd023e40b2715c3f31c5513e627b84f90ad5414e8288421030205f42b65051830e060c2b6504f8dde1a42826c1411339412e1d287c0a0931e3404d5047875225ca822cd930f81410e65387aaa08308241d78306a07f0fd471787d8a07b0a0c38e503b86ce267281cc3e5066140de5e886750f7d40d63b78f0a8ceb2e9445b86750ad540ce3d58958a06303f4817c1cd028140b62c789b4a057076c21088af17ea3352814c069006600c40a58147023a077a813c6610cc62cea78dc03300623c6a812c3571231408e1b9899ca04317bc6bb501f8b5640761b987b8a037052c0a381b903bd406639d871a9f8b1b847e250178fda256a80ac1db193630f432a50138fce256a808c97b1b1634d2807c5b31b0140365d4856aa017036c804c455089a2ce2803c7eb13a140163768690a0072eb44b8500182821ed40a14fff839a19527fec1bd03bd3fee30d89e89b331cc41da87c88e8b08246cc47438e8a1d0c03a4ff982121fe27fbc3711feb03c418d475980e201bc3ac4ff38b223fc668386b09fdf1bc426444a1888214bc2504fed88fe12045904feb87920f2c03a4fe9887212827f3c397054a0e6a15ec2bd03de09c27f2c21d0d1d3f8e3d083069fc30d945c1833f017e0ff40934fdf87fe0e527eec4f108ad3f6e3318fd985d2)))) (q (q (ReplayFast.packedGroup 6 0x1b6244805b06ea267403480330062004c0ef812b0822050c0a082cb05aa06e43da89ad134a016c4e883e5091201b20dcc489136a016c4e8861b134a0f941ba899d05ca0d2c0188017002a004c01a85b312b21eac12d895f0dc62e745988c4f121a1f7c19886a90b1901b60dc85b480b712241ba899d05f200cc0188017002a004c036890500b60cbc40984030a8d204e17c8013002e0054036890500b60cbc1ba899d006600c48008813012a004c00b801500da241424489d7037e42bc3f2481385f2004c00b801500da241402d832f09120dd44ce80330062151e0959000865f01ac03481df037606dc851405b8026005c00a89a5091226d41ba899d069600cc01889590f5625a46c5805b065e25947dd85d90a8e050c0e688130ca9151e02d8013002e005419789651f7625644d28489136a0d2c3d5895f16620be40358069210e1f3c1ea432f8026005c00a806d12b2269424489b506961eac4af8b3112d6202c02d859710d6313c4b08c03174a0b944cb8991004e3b6c19783350b1e164465e8f2f0a8e3294069856b1f8e113c7e78306865f12244da8013002e0054036890512b226941a587ab12be2cc44b5880b00b6165c1eb886b212a25a46c58c4f12c2300c1ba899d05ca265c4c88069006600c401380fd02120cbc0a18df1039a077c0db8de10caa0e5c58f839d10c63b2a2cbc9a506ea2674172834b00d200cc018833301fa165c0a1486b934a0dd44ce82e5069600cc01883e11c363f2421280fd2115016e4d28017002a004c4ac834b0f5625ac405895f16620b9402d83e11c36232c20f405b934a0d2c1728489136a005c00a801312b21eac4b08c0300b626c476d895f166242544b5880b1ffa0ccc1988109199e21ac0f3830711970ecc465486b8f56257c62789971322009c77786190b1a3fb423e886b045d333e1d78ccf060d3ff6244805b0b6a128c4d2834b05ca26d400b8015002625643d589b112be2cc484a89691b16313c0368905132e26440138cbd02120cbc6f8858d08de3ff44868fed002e005400989590f56258433488b69ffb00dc0188017002a004c37184c30a82194c2f788ca9e8708e435f4df187ae1eac4b5880b12ce24a44b08c03174a265c4c8806b002e0054009860f0c22162c7978903194a15ac6f889c10fca41243c6878102d20a241cd4df19322009c6f88669085e1fd26f8ce050d6932f64d2834b05ca12244da87ab12c2300c76d895f166242544b5880b189e2e944cb8991004e0cd42c785910c223cbc30c88531052056446480bd194a15ac2158b23090932964cb80270c9a3b2c1d78863904e0c1a2a3c997004e0c24852856c817b034c05e405b934a12244da8017002a004c4ac834b0f56257c5989095189e0dd44ce82e5132e26442d789ad03720f8402d800b02120cd42c785910c3211ec84e882880b71eac4b5880b12d2362c4af8c4f12c2300c4cb899100b63cbc8468b1e80b7159c4cb8991106a151c83e8df100b5151e0ec841501be0c2202dc8350ace265c00b8015004e004c02d80df06120ebc59e85550a8e240c308865880b7016c1d882df084d204e30883cd8aaa240a0dcc9a5002e0054009895906960f340dc4597839a077c0dd81b721090f361d881d9212106e624489b5134a0b941a587ab12be2cc419981090662159c84a89691b16313c4cb8991002e0054013801303720ebc2aa89030c223aec2c68b3d103a11dc2398b1f044a1fe20dcc489136a2694172834b0f56257c598833302120cc484a896b1016259c468896118060dd44cb899106120f3420f406d934a12244da8375133a0b941a589971322005c00a801307b20e7c0dc896500da16c42d78959135a1eac848896112ce257c4b581d903a6300c4688b3110160c247328333083e02c41e6d0931c36037c4198839104a204c0268f4280db004c00b80150372259403683cd12b101b63f3806c837312241ba899d0b2e06e41e6837313910f3617c806b00d20ddc1e6839f134a0f6424489b506ea26741a5803300621eac848895f039a2cc484381428b2f005c00a80130b2e2e3c4e48ca511222f444314ca586ea267424489b50b2e2e3c4e485b3135a26941ec82e50696005c00a80131cca0ccc0849013073e265c4c880270bde35dc4bb897112fa23bc443885b113a202c829856b1b8607cc1c2844f088e0a4459c4597802e0054009896117a2165c431c7e72042256a2cbc9a506960e7c4b08c031b8612244da83d912be2cc473281e7044642541728edb12d6202c6278567132e26440188017002a009c009803512b216d420f82db052e386c777861904b616343718481121912261ba899d134a0d2c00b801500263ff42d589590f5625ac405848913520f641cf8cbd039a40a2244c9a5002e005400985970aa626c404a82f900d601a443181c1038606dc0b489030bb612241f289d10fca32943f483d4994b01ac00a90ad0729122600b801500260dd44ce8ffd0b5625642cb8553136226941a58eed05ca1eac4b08c031db625ac40589691b16257c598896711a22e942d489ad0342162419984890661218e4d2834b06ea26742cb85531362005c00a80131ffa16ac4ac87ab2106100c65289d08913218c1d78488a1070be44d2806b00d20e5c1ce83d521060dd44ce85970aa626c44d2834b05ca005c00a80131ffa16ac4ac87ab12c2) (q (ReplayFast.packedGroup 6 0x15042614033806626a400a8013002e191449f839f05ce35744ac85bb1362409402d8ff3129601a401a909306820cfc4b08c030612036411b9067133900d64d480150026005c322893f073e40c46ae8959204a00c401a83d70f5625ac405826101370b6c20f4069a062005c00a80131aba2564812803700621534261846f0922124c4da890d0f5634248404033a06200dc0198031002e0054009803500d20c5c49f813b004a3fcc4a5902d0136153424884c2a05b005c00a80131aba25642dd89b1204a016c849834112d22ff4845409b80b60ff41fd809a9fe740c400b8015002635744ac85bb1362409465e89bd00b600c401a86cb08a61ec44b0896b1802202c12e823b04c2243416d865d16f6311406c8305133a40bc7f9413b802a004c00b8035206235744ac902500b600c43d5895f189e04ec4d6825d0476243423d9080827716ec00b8015002635744ac90250f56257c627903100b604ec2378591210203f44e083410686090c24983fd013504ee2c4805b006e00cc01884c3098a15342dc813b028203f408d902d1e02026c30789d10efe0fec3f25081a04a32f44de805b0b223774409c0fd111101ae111825c80d30e740359081002a004c00b881300d224fa826c6250b1d01a62dd89b1204a005c00a80131aba25643d5896b101625a45fe895f189e01a407e908b213901a602d8069006600c41a083d707fa395c0ef904ca117016c00b8015002603f408f9013123142165e88d7280d700cc01a806b00d20c741ea5031806600d48189084a0cf046c04d5031a04a005c00a80131aba256436187b112ce23444b08ba5180232f44de85bb1362264401386f50dba26b448684530cba1a045bd829f040e311406980d901b640c427d8501089612dc59d880f009940c64cb8991004e2cf465688111676013423a84b2a00f073470a4d5d9aba401a78dc5ef193535760098015002e405c00a8013002e191449f85bb136217bc647897712f623bc6298d8b1aba009478d8c9b1231357601980310c36326c7808655206226722ddc017002a004c322893f0b76154c84589b5123242944e881db0c361fb44ad90671ab942963f585baa0530fa459f4fbb8c4a1f6a2ddc017002600544ac90291232191449f902500b600dc01881db214a154c4da87ab12be25a46278d8b214e256c2aa89030c22344c2c686590bb211bc2a08fbb0b760d0426183d721220e743cb87d0a14f40943d5896117a2419c64750a58026005c00a908d2147154c01249b99372323a849ccbd137a016c67d8def1381423607e80150026005c81287ab12be313c8465029802a004c00b8645127e00cc01890290b4a26d45c7895f189e04ec0a080fd211b0f34843c6110b1d04ee02d80690276077c0dd8340a05301a401980312035409600b801500260d248438965204a25643229028a04b0d2400b80150026191449f9025211701a401980310b62406a843d08712ee314c5fa908b1392424c84690a3200d3c6e78d805aa1270054009801706921914812893e9e3716ac78d508d8692016c03480330062423484950a38692016c1a080fd023e427678089b4a12700c401a86f304b93fce65e89bd0d8e197402d8341067e03f408f8223136a11ec7f9508f8bde15aa846c33d028206ec0ef5087a10e27241a48017002a004c322893f0fda42ac4ad4fc580b600c401a8fc4a1170d2465e89bd00b600c401a8cfb138208ec6b8825ca05f016c019803107ae0cf48178422a10f0d24019803506b2421618e89a0a1071e1c31c87e4a0e3069c0d487daa0931e4c3f2502986b224fa811cca91649404e0ed80d9026532f665e89c9006e00d48024ffd97a222b23d7c7af0b2132f600a8013002e3ff449f835919793ff602d8033006a3f3e1b0831c997b005c0098015006600d465e839d063e24fc1d9895b0e9641c265eccbd0e4641c26f8c2c31be13f1e0f881e7060d37c615b841e997b005c00a801320e21d2c4b9895a994b0bc445b49d7967a21ec16f49a583b6344c435c65b0a3a1522431c0b1167112262238b3886eb114c2b7405b802e0054009837512b221ac4d2848900b626840198031006a2c244af896b1662202c431839d083e108416d81cd03b626741b6814104b203f41118336919711ec2a4486b8026005c00a89a507b2241402d89a110260dd44ac895b161225845e88033006a0c7c8338d7290c7016c4d08033006a0c7a409c033006a165e1e1831e8a8f11342b5448980b626841a4864486eb016c4d08033006a0dbc18e432f8bca1f0a0dbc4551d2a0372036c5e50ad9016e4d2805b13a20f9403681b710c6262c4058596836f12244da805b13a2204c4d2406d891226d402d89d10c3626941f28375133a0b941a58997132200cc01880270a8e0cbc5c789c90b6216cc4d889ad00da224444a8893174a300c42f8d8b115e2614829858f211e3b1c66787df01fa042c59e8141163e0734626406d934a0b941ba899d0a8e016c4e8806d07ca0d2c034803300620ccc07e8141039a077c0db88631316202c8424863934a12244da805b18be2742197c9a500b62744244832f1369151e24489b500b627444d2834b002e005400990230a8d204e44987b5930a317a036c06d03760dd44ce8031006607140a08489136a269402d89d10696005c00a801306e6151e4ac87ab065f257c0dccb9d18bd) (ReplayFast.packedGroup 6 0x445e4c2898311de44565e8911398e615aa888c5e501b2443e6478c2900d9337e2f2856a8d13114c3658c9906ea1f043df86890cc2198c2fb829d19bd44361f28b50961f1b5c587510b975e2872884c31d017e376a883c29b083d094e1a38253068144163d38b5b0d09440e2fd8580a20302b40538465098543fe0e78420a1fb258487dcbd117b543e63928682a1ef20dc06e4d278152029c1a48141022e349a87ac3a9061143ce39787bea1e317a43df50ef88f643ba71bcc0317a20eec71b830e994f17bc65350ef8dea28927cacf950a9143b64708548a1d7186c40250e99ffa1082873c5ef163943963b88a3c963b114c58e50dd9cfa3eea670c5890646338486e50e192c22c2286ec0a9014e022486e4ce1898229240458089011a0d241b68f3b015a02ac3bb87e90f3e29143919022994302ac053823b06ce097a5c5c6d5171513062608a390dba328217bc7fb05ed32862608a3919c203f465087ab12be2e74627861b0fae1d6c87050e3963e0ed459e50e18c36383e707858ca1bf11143464cd999b21f5a650c0a9014e328286ec14b029202fc0954c73888a31cc3df4ce199c2186c2c784c11472314c42f898512d21f5c3ad8c1f161228727e2cb2f0b1d33862608ce099430d240a48ca11429130605680a70c363f144af8c4f09822024512858d08de1b9c263480988f62022869c6e90f3d3f162c487a70d2e02b4053808d0d861b248688a248983186c51a8cfb12be313c8698a1521ae02a40538feb1926163c2608a2501fa15f47e250db836220a2869ca3519f6257c62790d321ad43662a48658a1af019c2c684c121ab10f423650d399f6257c6278b9d0d8a275404e808b0112265404685590aaa155c7f5858f11fe28c408180ff03ca3eec6fd82c71fd943462638fe90991433e1e18394a19b008407b50cb850a1c7a864c319218f0efc1e08074a18b0c7418c868f0d22066428882af00e9430e400894ea1831b845d150bf8b8a21fc4c450bd8ac615844ae45138a26067403a4f03916a170c2e287db0a4a06b40598177058e207c4148b1f10ae1fe4781815505e622da6fec6150f4e25844af89691bf625fc45a8b9d1b16115422985c50fb63bac32981ad058e37f2735c5cb0b8606b40bd8e6aa1771b7485cc2390d71114639784509277287400d8019003a2572440c65f0e5209ac3898389110224ea85bcca90f8642d63269090a1671f645f6907105762c7a858caa31baa2a3a857c99b14262082856cca505de1fe2853c061128a1cca7f1c6771fc5429607580f302dd428e06d9067187a15b246bc4d711ae215a84ec5592127155c48c508d818e2762845ca150036007400c8918a1030b941a58330a0cf07642f88654a0770cfc1a181c5024d128626484a1098903e606180f8a0670c740618ddaa06310ac2c64feb8116022404685550b1a1844518401380263faa7e0c0131f811d5600987548e87004c3a14ed980263b625bbc01316ed28160098a049867004c619409180260242500c0131401023e009808e808b004c02240938026024a023c013008d012600980489333004c4cc4de5802637923a7c0130e9d38e60098e389bb7004c6ed475380261d4a5a3c013168d2dce0098b7280eb004c03a4b4380262d0a594c01316512d160098b44a05f19745d6502d813a265477fc0d903b626b409c8eff1022013a815c6250fad409632f8ff3a0b21e9a7e5c6e30d793f162d781429d5f14142734e4186ce05026f3c35d2055357672088ae997b063c0b64c45930a0d4c7204c3585460a1a59bc34f05ca379c3d4451d8a3a3f2a4e8c7810d8127261b7831a9383186c32949b587661f224d0c455089a2cda35dc013008e012436186c5121a1dbc35d4997971211fc26c883086171644293858e80b7004c023804505ca0b9c4ae8dbf120900ce10382e9061500c608281328027016c01980132075009e3c2903c802700cc02d801306c2268200bc731002b0ed43e040138026005c00a8031138240944cb88af00b6274401389b5068e0f5c72b49b58062270411d805a804f004c00b8015004e259401889c10aa626d48468fc5139127460098017002a009c4b2805b006227040968553136a26142aa8903073a0e7c482823b13a20d1c1cb81bf024d274602d83d707fe3eec4e849bd837e05ba4d8c9771649265e5fa8fc5206507563b780698dba307a013c0d9197a26f48128027135a300c4b08068804f4094034896112d22ff40134069802e0054009805b00660da44ac90250f55009e06c8cbd137a265c0138ba5180601a476d81d5188900c60098017002a016c0198361127e0da44ac8367123200c44d88cbd137a409467d8961174a25a45fe8c0301b226b40348edb188a32f44de8997004e075622a8453167a20440278c3480d3036465e89bd132e009c2b7845508a61134034880f195a013c0ea8138935b0ebc104830e806332f44de8017002a004c02d803306d2256467d895f189e15544818031135a154c4da8cb588f600de308858c8063005c00a80132146004c00b80150aaa240c019805b06ce24640ed8cbd137a0da44ac8cfb12d2362c4af8c4f006e00c4308858d0cb211bc2a08cb49a1303f41a349a992be2e745e3499d81b23aba4c8c2cf073519161ef83168b7704941a343178eba1f6209dc54105b61e7a034c991004e0bac1748b3a806b))) (q (q (ReplayFast.packedGroup 6 0x22d42e14dbd81ea36f2344d0db01ea29243bb87eb14821fa4522835d0f6225844af8c01174a2f4462786dd0d6e369c2378fef0d1228a286dc0f514921b2c3f58a409fdf154c7f58a2c9fd3198c0f38682903303d4524913f10313f560658fcb873a0c6a7a8c0f518ea29226abc46f092a16445164cb9892a3f2a63ac77718e930c60828cb897432094588c7690fb20b0c8a14a3d8c36313c5ce89d5013a265417582e918361f5c5f2858f0ff20b1c86d437587563f52088cd690fb103d605680ab01ea2e843ad8375022228b458888ed06d228e432e87ed148a1bcc3cf8cf70e46080c34187b9100e168c4bc8ceb1451044651e8a2506ea2e843ad80f5015a02ac05388ed06d228e432e86c708f61bcc67b879f04be080c391822302221a0a51ec58906ea03d451e88ed186128f651e8a1503b6186c5d0837514521d6c05680ab0dee1fb4522879f0bde1c8c6ab86549b5319542ed913c947b03d41ba8a3d228135ae2d88daa9657186c2f78da8947b03d41ba836b0c36162405680a7011a1a5c3f68a45147a28a42f78d1d144a16cc3788fef1fd2131a51ec5b1189119f6766882486eb0dd4516861b148219f451c86c50f4e2e843e9875b0eba28f46b5895f189e2caa766c3e91835232e465858c965743bc2c644ad88aa25fa1baca410cfa28e436287a712d2362c4b08c010cba0dd450a81db226e1a0425684fd1d9912b6520867d14721b143d3896b10160dd450a835d03b62584600913716f2209c5d087690ece275404e84ad0c421f54043842510fa0b7a256ca410cfa28e436287a712d6202c1ba8a1506ba076c4b08c01226e2de4413895f173a2e843b4876713aa02744ca84ad1ea232b2256c67d1472197452086c50f4e258460091370d020dd450a835d12d2362c5fe8ba10ed21d9c4ea809d22722cac0ed86591f0612b289cca410cfa28e436287a712be2e748a45137948219f451c86c50f4e25a46c58375142a076c1ae896b1016257c5ce8ba10ed21d9c3ae87d313aa02742d287ef0f7638cc39a893d1ea345244124e3385360a8421345a58a0213ec32d437581ea047c71980f5023e290433e8a390d8a16a42d28a2506ea28a2719c0a9014e2c5a33ecba10eb61f4c33e8765147a1b746b5467d8cfa28b452080f517421d6c89b87a712be2e740458089011a38cc3ed861522753ba6212842105320b7a719c67d145a290489c83e917421f5407a875b226e1e9c4b48d8b12ce23444b08c010d2e275404e899520ce3ba48a28a2508a63b1c7a88801104a253c656829f1c6632627a8c5451ea13ba67748f0b14493ba6600808b011202345bd8ee90f4219d42ed913a86eb1e9c4b08ba506ea03d405480a701963902791c61f1e454526310914787d21f6a8a2cba10eb63c2a33eca41098203d45d0875b226e1f4c36e8a41015a02ac3cf8d6b0e4628f433e865f1a1d44de3618c1e974303d45d086c3162228b489b8a410d8a130451c8ca1047628542dc86bd06ba11bc3d5895f189e3faa89bc0f511da03d45d08b11145a186c361866f00ca28e43638a2506d233dc6189137145208845f785b30fda285452281db0bde363c6804b118d8619bc0329145162229041b48cf7226e0882588c6c30d8a1b2c51c8b111449451636180ab014e451452086c514720d8464251458d860d943dc85a7144a1b1c8a0c8ed1471404e07e811f202628525d0cba114821e9c4af8b9d2281450e32e86aca283022c044808d1c0645025d0cba101ea0f5c1919145130a26246298d8b22863c0407e8bdea28b022c044808d1a024506516855b2281450e5168d5503b6450a8a0ca3121af18543eb502d8aaa28c25d0d141147219745d08a41228a28b430d87df130a23bc425888718a634b464986ad044628945168a39205a30c4514502d944a186c07a866f0116022404685671e0203f486b8b830b663cec50a8357205945165d08a4101ea0c8c2c48d5503b61f644c48d8b2287022c044808d0ab6154c5188a290c2a176c32a514181ea23b45d08a40a27f1b646d35135873a080c18c49b18bbe36ea07aca1d015a02ac0458089011a03d43ad913514821bcc3cf87ed0e4629144d88a1906de44dc469913d946244ce2b1856111fd234e2ef88d3221526c61f29133136144de05580a704c207ec12f5135943a0d4c3d5895f173a317c044808b011a28741a987ab12be2e7489e910b8c2a316a6b5c0ad01561e7c39d87ee81eb287407a8a4106a62ed488540f5943a0f943ec86f3143a0f9405580a7011626144c48c531b1644fc8998a1906de098412f820f048a44d45168d6b01ea28a2899c893226644dc65c8a28a27f022c044808d0c36185489eca2d2277156c51851398aa628a289bc0ab014e0d2c172908116a2088c50a837304bd35ae6b58bbb142903d662986f30152029c8998bbb0b1a163c50c8a1508de03f45d1836f1b7203d40a051358de628742a98a29226628645d187ed0b56291450a85ef1a6944ce44988870156029c1a582e52102088c12d825f04060dcc6998a148f6b314c3da513183021082897c625192544b63ed81b18362163a895c3b70bf317e43e1444f8bee113c2b551298152029c031814b029202fc07d512786d61ee2892c353066d448e1119080a24303f45ee511f83fe0e6a788c52b1e212f966278b9d17c9447610b831ea2370f9c88cc7690fb1) (ReplayFast.packedGroup 6 0x320467a8217194216342c7846f01fa130c5ec814099eb03d451a869117b20c72640ca4114521eac4b48d8b01ea28d450a86df03b616d251ec0f5146a03ec2f7872321be15aa50cc0f5146a1ebe3d7868e8dbf007c10b8dda8b6b022c044808d194236a22bfc3b30879130660c8a40887b0d2c6a840678982291436f80670afe260a033c43d14821ebc3f58a49015602b407a8a350dca1e7c3ad8d670946019c68085b48aff10f452084c1148a2f446478c19143110f62bf8a2d00ce128c21e8d66926b177c5ed457f89821e943f7857f0f4e259c49480f5146a02ac3d780ad126a434a2bfc7af015a02ac36186c919021e7a260ccf50fda29043d78d670946019c86a87a712be2e74260857f0fa20f0c51083df183616d621e8a2c8aff29046d691030b1241a2260c0f5146a022c044808d1e761ba4260443d887a154c23444c181ea28d43f68a4121aa1ebc05680ab01160224046868f0f3e080c3ad8dfb146235d43f68a4106b243543d3895f189e258460187af1ace128c2c4861b09823e1451e85b50afe337666e8306a1ab03d451a87ed14821ebc05680ab0116022404686c30d1e1e7c108875b1fca3cec1ac87ab12be2e743eb861b103228b2834c5b50981334e0e98cd2a00b30444e04e9b9f263a6a800c6150bbe194a7f5c72b167d36d62d58db386e21ee26b3c7c91aab03d451a87af0d1932860458089011a184489e458381ea28d439187410b05325e1ff833e91db164c5c38c1a8f9303d43748a348f8f047c1b183428f6f17bc65147af81ea28d4391874b0b07291407dc5830f9225dc5fa8d67183203ea2c1c0fb0b0628a42f787bf069203d451a80ab014e25dc5fa8c19148208746b8826081f7160c51485ef0152029c0458089011a3cec07d83490f6e0d2c4da8357143a25dc50a8d5511da23bc62991290b6615b451c8a25019611ec3d747b7811a022c0448f3b06b2290207dc0fb0b0628a42f78db481f7160c51485ef1b661f1c5108c971482023404580891e76160c51485ef110e314c6508c9b0ada15ac50a80cb088a3fac516808d0116022479d87bb0152029c03280632266158c3db80fb028203f47808a4907fe0f54709833e8f6f03d451a80a9014e02241b58a1d02560ecc1728143060e1edc10186909fd728b405480a7011602240468a31210e03f48004ca1811a022c0448f3b0b0628a42f78c9b192e29042c18a150b5632823e3cc971482023404580891e76160c51485ef07521f1c4bb88ef110e2dfc10185ef01ea28d42b584452009325e2c18a29171717bc82140fb80c603ec05480a7011244a464b81408b0703d451a85831482154c5168b8b1472367c512847b011a022c0448c191e761b7c7f5902d994623e2693c6ed1df933161d9834d87ca0d3462d4c1981ea28d437680ab014e33122c1cd27011a022c04485831831364630f8c389a4f03d451a8557205a084447f80e71a4e3642816d02d06923646654808d011602242c18d90895f12bc3258c92a05b03d451a80ab014e1ba41304d4781e2200e1b6831c8b0703d451a8583171628e46a388028b0703d451a821d205a160c18e831f0692415a816c0f5146a087437486909717155c5c580f5146a1b5c04685590aa623fc24e8b129a7f34fc4b84cc5843a3312811c3a90f813d461d289729dfb16c480e4b8b81ea28d40458089011a367c5c58465148216bc5d38c199832285271bc3e5210106de2ef8d9681eb03d452487eb036d36f632e90e699430dcc8944c978b5604aa491c0fd210d1a261e187d08cff41a41de41b781ea29243f481b71482325c5e88ba518021a2450a867f148a32840db86dd0dea0db451c8a250cba1b7c3e1839d1fea28a45bd8453040615cc06583208cff29140458089011a3cec650892314820d641d98dbd0dea289433f81b70f6225ac405896711a225845e8872f0e621a2404e89950f8638c44108b3d10fa2044618804d1df936f60db8a410f6225846018bd10e5e1cc4344809d132a38dc183830f0f861ffc17585ef1b4f20e406f4d91964a3cea670c2850e39328649180f5149202b405587230e4a43943cf4923948206dc40147c98dbe1efa0dbca410d12285407a8a490cde02744ca86c30d8a1b2c3f48a39144a29146d38ca1124636e463a8a1d092a123c11a8353145a1aec3d58ce1015e25842d78ba517a228a42f787c91b3226d42b6856b076e06da6abc0f1063d34f65d2856a99ff08cc19f4ca787b233fa4d2c36d0b5e03c4723468981ea292434489a5148a022c044808d0aa615545168a310c221fac2ef8d909863108421382b905bd306679d835b2045200e3d389610dbe200a4d2c0f519e91a2607a8a490fd203d45248a450fd628a42f78689147202744ca8a4119f625844b48ba517a2362c60c87310e5e44ac59e88e1169e269260cc6891472329c67d46df8116022404685ef0bbe40b451446898d12289437186de9033157c2ae88fe8dbf1b7c6188689144a03d4524812d0cde1ddc60c46df8d12289436f8c310cde02b4053806710324354261481981ea292440c8c3114521a245128d3d145a23b450e81050fce355c52288f90bde200a60cc0ad014e019c35b8c19091e16e423684c898631a245128c3104763d42618cdbd1482022c044808d143a30c489b895f189e154c2aa8a2d210e28c289bc3510f5543be1728334a1b7)) (q (ReplayFast.packedGroup 6 0x48c1a34a0d8422283273dc021024d39063c687e49bfb1b142ed8dfc9b83197464c4dbd8da21ae26d6c163073136a63ae8a74946b1bd451a4d9f94ee0d4c5324d8d9d3203726bac0510985218643488609acf101c2028f3a9acb08a41054d55888e28726a8c2db04bd34fe2e485c3035e41da682c5ef0c3634744c28983131223bc6298bd11b1615ac2b6858d0f7e1f0c4e08455030612043988f948aa314b42a8433987de0bb419c4d039a7e1efa67ec0bb02a933de6ce8899209533d611a825c99e72e746ce4cef916e260c3f04cdd9aca36ea66dd04b198322644fc4ca1973a228c3ed87d70b860b1c292894c990327e45334c7b85da306261aca6705da2992616c6110ca530ae1a58cee9833400c3df4c0d838a10225ecc06f0c192f0e0ed8351026d2ee65328a4b14ce2ea61a883d91e792c7603180191f812c1e11b833e949303641ab8cf28f47347c3d1848108fe225c6b644c580c6006c00e801912b511b626284c70a1611b2522cef314c12906165825e947b07145b04a39888a131251ac05104bd0b5e16b808980c60222516c7250ee22b3a50cc6c7143128a63638dbc944b0d6c7d94a2186a244324f8c6f913e11d1639487448c13018c0c680748c0b18140388608943b1e848564a198cba2c724d0c02d134128560208fec93ab26fc761499986ba36324cac35720fd1f263a68fb88f5f10c473d468b886a3a122c0c6651a0914763bd90ba8963029428e414380823f3209ec42d1fb903ee14a8f1e81eb0b3c77b40ad83fa30d2055c4c50a5e1322054c0630036006400e890c814f31ec04ec0630032007400d8998811b08ec577408b80c63032044c01b1db1019e5ea87b080cb2bfc7808ad280c7019c51280f5146a1bbc046808b011202ac79d868b00c60d641ab8a41147a2852031c0fb148a33f4046808b011202ac79d8067144a03d451a8063145244042378b8f12be313c7f74063811a022c04480ab1e76027434580a9014e286403282e70f5628844b0895f12d2300c6278bfd00c60c3c06580d9142a050c51680ad1c82022c044808d01fa04f47809087149228c464b81fb226502b60338a25015a02a40538dc1098d050e046808b011202ac79d8067144a02a405390130b52050a032c08d011602240558f3b013a2f0c031c4b10d160234045808901563cec1cf8a2101f629141ce80f5146a019403191330b02340c71382888963286407a8211146906c630e81b0813b1a2c046808b011202ac79d8067144a03d451a82030d22119451487af09620c0c67b8a41013a17c468a47af811a022c04480ab1e7603d451a8067144a1a442328a290d1611144458c03176225843d58a41147a3302258c68b01ea28d40338a2504061a442328a29011a022c04480ab1e763b6c258809d148112c61018cf6813b03d451a8067144a080c3488465145211143d58961174a15ac046808b011203d451a8067144a080c348846514521eac4b08ba5088a176c518855b145a15bc07a8a3504061a44222808d011602240558f3b00ce28942328a290f5625845d28cbf0bb628c42f6895f12d6202c627868b013a265489981e50f5e209c25847af83ca0234045808901563cec069832313aa26540e9864d0b1a3e3c237883f1a161fd423f8a388d1703ec522808d011602240558f3b01ea28d450e834b05ca1f2452087ab12c22e946018b0714523554222856b0bb21ebc046808b011202ac79d80f5146a080c3458cdc960f0234045808901563cec50e834b0f9229043d5895f189e019c51280f5146a44042378fee91ff213c47a47c999b603ee046808b011202ac79d80f5146a03ec1d987230f921a3c51482030bde23fc50e8c2b087923fe07d87230f9228a407a8a350d1e080c47f8a150bde0234045808901563cec51e8cab148128f60338a2501ea28d448ec36b1ef923fe046808b011202ac79d83b306ae03641878ba91e35206622286948f93019c51280f5185a28d22dacc031b85130630c858c815713041a48067144a03d451a80ab014e087437782608b072ee42b544c189822ed407a8a3500ce28943778583145a019c51280ad014e16d42648599098516d62da8a410b0628b40338a2501ea28d4222846514521eac4b08ba501160224046855b196628c22c1c58311fe28a22c1c7c90b6a290407a8a3500ce289405680a70f56257c62785830d22130c10b846f194216322c1c5b514822c1c50e87ab12be2cc44b08ba5103229143e480f5146a022c0448065011a11142b5856f0bb6032c5189133042e1a3c18f85830786288414583d90402088c73248198b6a290407a8a3500ce28943d58961174a1bbc07d872300ce289407a8a350d1a28f42328a288b6b2c1c50e80f5146a019c5128d9f0dd628a440c8a2d0b6a3df450a8a190fda085c5228ca1123a28f22daca2d06e228540ed80f5146a019c5128d9f14521bac3f68a4501f628f43918ba50d1e244c10b85b490332c1c50e808b0112023440c855b0fce28c48858a48903303d451a8067144a1bac52280fb0e462062583cb0711ff03d451a8067144a11942ac855711fe085c82748198d1e085c40c4b0781ea28d40338a250dde30645208a2901ea28d40458089011a2f64516855b1462176c3d58961174a15ac2228b0697b330641b08a2914821eac4b08ba512be313c0338a2501ea28d405680a9014e) (ReplayFast.packedGroup 6 0x218e1f286a50cce218a0c0c3b3115e25dc4c2909708422c94647829b216606047a5514b8e420a9c07a51458ac2158c486513f8dee16b46a1513d86ba0d4c526513b86ba2972702d03b0466011a431c3b306960b943ec89851306262c443889317a2202c1988333191e2c9466783091f8e061428088629b4710147204cf384221a42635c3df18d520163ae880513f931ae2a9855518d62b4c1d287d31592399c3ed8bcf130531ae2a982150fda2b425a0c20f063119ce35c8ea10d79085689d913d12d6202c4af8b9d12c22f442a98b4115aa19cc5698215152e15545648a2b13e626cc1d283df17b6412c210841f0bd217ac8838b3d21652fee67989709683154c89d867315a6085454b83a50aaa2b245ca8b411b452dde1ec83849683154c3618bfb227e31ac5664b378502006a508c1cd08411d5635c86e30939084e10983c9063d19ce2a98755159615545648215152e15642ab80250fd22b541ef8bc7130a221c5fa8a110ce629b43d5834906ba0c740788a548ce72fd444382e706b232dc339885a9423080c1078cb714d91d562a985590aae00941088754937b1b0435c86d509391d563a58c0e8c5318a41e483cb142118a618f8cf90af61d543e842158aa615545648a2b13e626cc89e896112be2f4445a8b9d0c522b2c10a8ad5137a0e7459b83d7071e1f645f687db228a1d6c3158ad30f821f0c39185010bd61c74567872d0eca2cfa59bd13d12c222d44af8b9d0aa618a45658215137a0e745e885590aae009459b83c7031e2b4c1cd87c103fa1c8c6074b37a27a258445a895f173a154c3148acb042a26f41ce855515922f442ac8557004a2d048a28b36968307f413c8b76937b154c56a914b0aa6155456485590aae00941ca81fd168226f45694b418e96453a4dec5df20dd08562a98629159644f44b088b50ab2155c0128555159226f410a915700ea2d041ca839704fe05340ae87e900362b4c3be87e50c1e177c2e24b418aa618a456589bd0aaa15642ab8025042a455c03a913d12c2300c4af83d707fe100c2008a8300361df45a08203042e29b43f4843d07662b4a5a0cb310aa615642ab802516820a140ff8acf19f229b41728bad0cca36f45664cf981e60c7a5a0c399040206341119158842b154c3148acb137a44f44af8b3112c2300c2ac8557004a0e748278a6d042a0f5c1ff838f150610f45a09080842b0e742a98629159626f489e8967125225845e885590aae15545648215078e2cde5ca8ad2842b00943a7807522a608541528acf0d1e3b54100839b0d862b341118cf90cca381435649bd8aa615642ab80250aaa01c403987c916ee2b3410181fb03fa085c5fd915514da0e7459b8a8307fe0d1c4de839aa2b30c7c8408a6ca2af01bc13c9155872a0e64201816ea2a70a1438e90cb0f0e139a8a8c6d5014d453e34984670af21f441e2c3c7078a01d28a6c4cd167d284603a8755142145061f28a829363090420846298aa626c456a85551592450489e895f173a259c494896117a245145698629073a0e548a5c3d717433de43ed4629945627cc4d98ce70f821f0c56787230e621cbc2f5871d195a1d6c3b787d90fae2b340da86290d8a2e828a2c55315aa155456485590aae00947338c5b178e1f5c54183d70eb60e541cd8c33078e2b3c0b7875d037e103456649b18aa626c470bc7e915a526c68a0913d12c22f442a985590aae00942aa89b0945b11142c349b193621df43bf8a2d00361f042018e1693632b244d88acf0e3a1c8c7055141a27a25845e885530ab2155c012855515920a14567914113622b4a8a0c55322821fa456a49d987fe325c3f2834706ce27628a0c5530ab2155c0128285159e07fc89e895f173a45043ad875d21522b328a0c7d31ef21f5a5b2c65f19ce1c945b2513f8aa62fec56685590aae08d4012513da2761eaa5fdc6c30aa615642ab80250d921b145548acb04222fea89dc55322760d4c541513b8aa644ec1ac8a6ca2770d242a985590aae00941198343207603c4873494d8fb22fb44a651078542441a89cc16f00ea07041e282790729144e2ed8adc80c7018c28950c980c64322862c0632189004e03180129f83018c7e0475580c61d523a1c0630e852dde0318b76940b018c5024c3380c630ca500c0631401006e031801a8033018c00c401d80c600726f2c0631bc91d3e031874e9bd7018c6f54e3980c638e26e5c0631b951d4e0318752968f018c5a34b6f80c62dba5b9c06316e5014e031805296c3018c5b0407580c601d25a1c06316852ca60318b28968b018c5a25137a0b21eaa899c6c504122de41508306a2531b6c3bc910d89261afa881c0630112006400e801b00921afa880c77718ea1adc249808aa1f319743628680a1cf155c2ac831d041e0112872c1951fe9437e32f90f8a1ab0e6c863c18f02dd42ee1b38eb6a15b0d5c7e14f2b80c6007479544e980c618e431d84e89cc3018c730863f0c7a0062730c0630c7e18f400d8e6112b141fe031821d218941a63d08334a09f018c8635013833a0f4a7f7c2af055a0c827f6c6531f063e527eec06316521c7251ec06306861af451e86b89f9b10041ca82d30fc938ee0e48e3a9f73287440e4fb39a5e450a7c7c3e50fbd3c7e38f871b05a60a1a77bc0630036006400e89049db30f641a98d6c9d8714cc21f84e69d33008c27082889d0b))))) (q (q (q (ReplayFast.packedGroup 6 0x11c8d5805b23dd4af655a847b15a548861fe83fb00352f8e5ce8be3236a0c5c91052bb8d12087c5a352b997ea35c2710c5ef0f8638846494f2b80323caa81ec77520794ade27187730e350ee61dc87c297b301cc5ec52b5872e0e641688288a5670ecc53b52b18c322d5a957c3df1de14866795801b24314ab66478a74a55719746024dd19ba22a8a954cc3d0ad54a9e2f78a8088d715842354cbd86c20c6a0b6ccbd02d948ae91587d6a5434a8455851e38f4e478c95152a598b62a1a951cab1165e4a865768c93159d4a7e62d8a8aa53b0f94545529b82d20e6a94cc3e515114a5e142839aa52b08d48ea52938bde2b02914d22915d14a461f28a8ca3ab475400d528f8ee2469a946cf0115994a2e4c289e8a5131f5c4c288ef0add4a1e9418abea50b494c56952838bde2bc2940cab315fa2b449348c1b24ff2e1c6494cc199822f6a93ec96117a249ea5fdcbfb17b549ee3e183a5191e299a93cc3a50766299a93bc11b163949d63d3895f173a313c91a927515262a7454b861b192549d61ef921f13f112be56387a712be313c4b388d115aa25fc23d84aea4d72c9c93587d69ac31d746b0527387be2a4a937caf7211e2b02915c7db24de48aa938c089163a0d12937c75d245d496e2b1925a818b03140224ef19de22a92936caa30bde2a52935c61b150549a68d78afca42f367490b526787be499630d8a96a4c70d6453d526186c20c6292fc38b070a06b40ab525d959a2eec52d525b868e022411e804684e70e2c1c382bf04e5496653f8c93151111ae374846a847b08f41a35257957e2ae46498aa6a4ab036462352538bde2ae2928d16d0415493e1ec8a80a49b311c0c2897ea4970bb4546524985da22da5accb590f51491e1768d9a817f02fc02252458e360b4c38f5243958a29e465f8a60a3d71e2413b871c9f833f0411b833f068e0d9c8f5524184320c6291fc3e514f93b3e7678384a4772cdc38e416784f61c7a0afc15f02ce48ec03a523d8ede1c6a91dcee3011d05b60b6831ea4732b4c5788c93156937461ec8a8e986b374461a5237868e0cfc1b1908ca46b2b3c9158c1a9f8300647e08089068d48ce1a991e114c948c61ef8a9aa45f0f7c54e522d87be2a8a915c3df153d11ae2aa846aa4532b9c55e91c312fd489e90887c31b763762912ca87069e29c2911c27d0e3d488630d8ace9dcf3b9c565521f862e46d2725c6390f0e392a90ec7710e39486e0e28b1ca43325fc4b252179a022a5a5eacbd50f4d48560cd819d063d484e1b1831ca4232f6c54d520f8f4e25845e887c31bce2982906c2ed226d482e562897f15f54826827831ea40f0d4c3d452058ac6023a901cd2f062d48067e3822ea3ff141421d8468a3fb2a8453b82e7070d47ee09a899aa3f30d647984d2585ce34928fbcaa115ea2bbc53b82e723eb199473e8316a3e72a9457c8af314f62bf48f8c2e706b247be33291369d7b0b9c75e51ed813210226d4cda914e547ae0628126a3d32bdc3ae8af0a3cf0db418d51e593061f6a8f1cb5b13e147861ac834b1519477e2b08563012505b6060816ca3bb15842b18090a3b72bac5638ab715fe2bcc4fa8a28a3b301c403983d2a3af0ecc53851d584fe08028e9c4010806006a8e8d13d0f51473e16c82d10e3947360e481c10bad472e20384050035472604b8099081d05b60c6816c98830b9c6204c47988e1e9a8e3c6650d593d7e54e8a731ebe296a8e2cac10cca2afa8e1c5ef1579470631c85d6a37f2b945658ae3155a11ec2c04f259e4a2bd28decae50eba2b8a235c6f508d52d061b78b40a3770dbc18c51b995fe186c56951b78c362b2a8dac61b159946ce6e78ae50cca2b8a402caff15ee201457851b1a11e2b1a8d7c61b15a131e663c87daa35b197c882450b8a1611a28d5c349069e0d0c49d4cc7998e03728d4cb230661469e03a84df1401469638e873d1c7236b68278daca34707140df839a87db1b148a18b990f510fae1f583ed163d46863b086aca2eb006c8ba4d3d88a634f267ac20f19e9467e374907ea33b0bd45d6519b8f021f928ccc6d70d6d465e36b915984222dc2453c21906410fe645383f89d2f053c74b4a09892a45622ddc4531b6d167e0e1839b1c760a94144424384860d1c2dd859f14114656656919390a205528c8c1db076630c28c7c237068d46361038b3aa3171014203801ca31308dc1a2518786ce46028c2c6e3221b1e2c8865183847632e28c0c40722f3046c1a250a98eee42a22ddc5bb068e3a148aa9179008916ee20385baa2ff0ecc210517d893637ac1fd83fd013945ee4b48d8b0cb145e624c86c0a2ef132c2e15175803200744ab51738a7a072416c801aa2e32cec22380e0a2df157c2ae8956a2db219440e516b89ca3c7a8b4c3611bdd459e24c849b003201228b2c24100361e2c7285163803a006400d8024a2c31fa45784bcf874a3cf45e788aca2bf1e1c3f2515d86c22c1a8adcbd11c15456637186bea2af090c202833ea2ab1e2c3c68b1c831705040c581dea2a70ffc3f250b38eea0b843cf507b8eca41ea839d0730f4d425e1e18689063603b43a94d4b8c3617bc84b87c321661eac4af8969173a362c6a58c1aa167186c209841b1b1e306a84bc5ef0c3625dc4b8897b17ea2e746c587ab1836105c32a4f4b8bca1722430c5db1a2908be1d98df1060e333c11788610419) (q (ReplayFast.packedGroup 6 0xa1c1078802850f01bc8ee82869e0f2b4c9428bdb152d12d63d3896917fa44f48fd895f189e259c49488d112c22e94907928325824a1425a92d708f636546028c930bde1ac40d9852b151e29841148f06a433095402686c30f4e25845e8928f0fd21dc4771871b09ca36b62b1890d92b64c0498242b19d263fb212ac04d0fd21dc4361825500e205cc03783c102c64b9c6d69099183a0f5c201871b050a158c27184e512b6259448680391152239c484895d26021e9c32e855b06a625844b3895f004a48645e889291662313c22a844d1b322e2440e8a1d1ad9095612a82b108d64c3c03a4255809a1fa412a4bd98806474c00e801912c909560268bd9033a09525eccbd9251d4ca61ce87c30989265e4cb8b3aa64f034c4d053258cba2de44d08680a643205c462531794ce0d6c5275313859e07fc12253118c363e3a981c65d1a1d2ebe6ce8baf14f94bc659487d0a5c30d645394b0d87be0e7c1738b0c9c0b156c702527587861a248f380ed1651497e10c8074a4ab41d423f8b230669488e5dd8a909c0b15842b18e04a37f0d3c357519d850a08028a2c193032a0c6a7dbca4f17b62982763c51f25e13a6e8ce8b3a895f1cf4981404d809a1ba45798555095d35866568b3d104a23840e992e0895f1b0c5758afd158e1bd455b84530ab612ba325c22307d912de00582f303d2497a168c2d1072d0a961738bac8523007c07b404d8dea0a940268ab315ea2bbc14892231bfd120e43882bc8523156c934404d854a1bd4374804d0d861e9c4b389290ab646fa026c6c30dea0a94026855b24e9013636186e90dea1fbc1528e9b23660a445578aed009a155455f87a712c2257c6008b9d19ca32643eb87db0e521d943b18d3d0be20fa44ea404d955e1b0c2aa89bf146e2afc22987a712c2259c60088d119321c8c394868914e634f43258ecb096e204492a804c85231fbc36186e90dea0a9414884830aaa35848d987bb1476270c56083270f4e25844b48c011b16326414f8ec70e6a34f44a185f11041120e3618d6115610a463f786e9054a46cc2aa86f50d8616f48a287a712ce234449492d709061d741488a2708a63eda241c96118022e443dd8a3b15820c9c64c829f090617c42f68ec4a28b156c98f4e9ba36616f42ec8b470bf60a343d3895f173a451474d91bd26413a6e4af8b9d0b7a3a6a8a2c7a712be2e744b3892912c224dc8d98377228a28cc57191bd155a2b943ec91c70d5637fc30f82c308ea050c43988b9057a33328a2c95f173a3a6e4b08e9b090637fc5588d3d15813a6e5578d3d157d120e4b08c0112ce24a44af8b9d17224b5c2418f091582289c3ae82908907288c5588aa7062e16044fe861b0c3e188467282c31002209465688cd0906113492642a58dea3a6c5598aef054a1fbc8a29317244726146298c93235f156c56851458e7615849894e9b854a1fbc37a86e90d863a6c5718aad0f4e257c6278c932053156c5654e9b8d8640a43d3895f173a3a6c39d9311228940a636186f50aaa1e9c4af8c4f173a258432e90290e761f5c3ed875b07ae46bc2ad871b0fa2495c45b84df24e6004c6498453064e29b41818c46a35f15842b18c330ab60094649894aa05317648148aaf1e122afa814c7a712d2362c4af8b9d12ce24a44b08c010cba2e4496b9223168e0a343eb87db18721da493989f91d262a54763906720510a96152855b235d4c8e0ed80dc854b1ba43f782a50ab646da990d2310fb14c761cf8359083d0a962ad91b50cba1b0c3d389610e764c743e888b70f26277438e84df054a4bac03a83c70c362a5c1738a6ca63f186c554531d8b9e2772911cb470e76488a98dc0a50142196a987c4df261d12d6052809f145611ec25a531986b229a298bc9f915414c56181856e9d3748bc3ed437586ea3a6a643c75b190d4c4e2b1895926230a143c9871c85631cfc158429192c2259c4af8c01126e24a45ce89fd0b020c5c1618527028611d40da882910e622e44368ccd03de08b41f782bd0e520a44341530f8f3a1452986cfd719594c2e95b930b003509560cd921504aa0c6a8b5c02322d54c2e3ba923aa6132f6c54e530797b62a4a982cbdb120937065748af1156a3704562530389be432a980c5ef12c936b66d68074a447173c91142b1877e0b8c13e821905614bfe8338653167a146c97bc8e125ed4bf669a8a5ea5ab0f9c96a41d180c22cf44748b1f0a92074297dc5490ca54be61fe83fb1e554bde58f854903a6195a58dc72f25a62c6c67552e7a09e4b9a97ac28d00e94bce05080a308494bc628d86aaa5df146c32952ed8a9e1452975c0130fa14ba646f8548a5cf0e5c1ca816325b14b968838682a5c725a46c589611802076c2d2865b09ee43e2970c5490cb54b7e30f8621163e2cf496ec5f5076e1f0a96dc5010d014b6613e8074a26325ac405896117a20edc89887c2a0f32f44600872f20f243e296bc041007e1ac22fcc4df0a290eee1dd85f8a1e717cc8794edf967a19fc76f8b1ea5ab44ac81452d388aa1cbc34052d18a464182967c3b108414b3646284569c4f4b3410f8b471c4d4b361558741042e004c26f8f1ea597367454a52c99272261a963c0fd0685045e08b8044a58b199c3554b0d914226141c287d904c62c32961c3a905ce0e12948d29115f94b0655a92bf8bde2a9a8d5c93f12aa011448689590122) (ReplayFast.packedGroup 6 0x4dee8dc901514c14de6801927aa6df2bfc575936f1521491e9bc8a8f15a646e49238a60a6f34d441ef937919822f6c30d897d14aa202c1a88f3ca6f3268c50d8a831a0a3fea9bbcac5158e2ae49bac61b19814dce4d38a1f26e62a5a9aaca9d15e24d545795373954a2a8c54d8a7d26e3341462f536f97b619741769002a42f485c54d536da37248e29b5ca9b14e22bac55e8a5907be3bca9b4cf9b0ad54d9e7808acea2430f5c8905365840e21d29b1c01912114d865518ac515fe298453c935fa45a3bca824d04914c13fbe10f8fef0d254d760228b82a6b7114c55b4451803211429acc20301960c729abc6f302bd4d568da8cc09757114c18d83190196080c5d5535383f6011a9a8d1b719814afe95f931f19814d3e1d283df18b235c455c5217952e2a54549926d269d43ae91a875d242d30168758c04a69f186c68e534d95aa1d74567534b9b5229ea8ded1bd15d54d26560875d158d2d5e5ab8c22a68f2d1c2e7874902cd4d161ec8ef2a687036c9934bc98212034c5e453418bde306299fc1db14b94cf610e8fcea677039404743c987924a4a99cc35315154cde2b68a94a3db025c8f65335880a1f92999cf3b196e3bda998cf151e6521d620f8421056a068c43a532f9502299464d8a4ca65b4bac26f871aa5b713f496d532b94e2197453942a7968e173c153530f87b224ea951cb470f9e4a4e10c9260a51f0d8c0934e4f8f0e393a905c6650549478e7b88342a357199c33487f5142a3cbc2c650f589c60a9a76cc2ed1db1437e0dd81c50291418e5518a8f05da2eb2824cac5193629e27e0cabf25064c227a3cf3b07523bda6d6c7710e7236520afc6e902bd36568e7871d015a1a4a0afc04d0fd2057c0268dad0c6a183c57d8aef15ce15545688ac30bde34746ca4dad809a36b482449f198022f4449b89f09b5b01340af8dad0802100c7958afb15de2b9c3cb855515864adc57a8725145236526d6c04d0fd236b26e0ce39256d36b60af8ae70aaa2bec5618aa1074a35c46cac6f5156535c62f785bb0f8534f61d28bd1113e412c1c287231e8d206e55c8ced15a5114600d801d1211057e6e0815f009a1fa440d860f0c7218ec31a87e31a7a155437a845093e336ec4f88ce70e4a437c01784fd073a061c14e8395195a098c1e8870d20c61c4a228c6c30f4e257c6278967125225845e88c0123664a8c6b2920b08a236b49424d65a1ea2ab2228c2f92416339c9609285073a11447e083969a7b013440d86350c1e1fa40af86c30aaa1bd43d3895f189e25845e892a31a7a4b0494290f5079e478c3928453164a29aa40dc6f5009a37043c991530fd2057c8d986c310360be42aa8d7112c2259c4af8c01174a2f444948c4f0ab64a3c6ca920b25824a146d6845193e2339c86f92a708a200bc2298187053a2afc513881d08f621946b286b09b2b313c5718aad15962a1c23d8d9522e31ac41968bac903745c40268dc10f26454c3f4837702be46cc36192330f5225842aa8d3d2432156c8d584cb10364c3a8d5c04d0ac61e4c3ce85d702d21584824849f0a7e474c8d55219a5262bda40dc7a912ce24a44b0893717a2300490c881b14e629a453c8a17133e29b42288ce70e4a17d423d83b50e2632b424186b090371ea44b08bd110364b9e8c68a8ea2e301343f487931b82057c8d986c30bb215546b8896112be2e9469e82f922e24a3a905cdbb158a2ad4229920aa2e32f445d2915325ce26ec51989fb155a2ba455e8a870f8644ac1a98ca50f7e0a843958cad103a20dc8b8530784520cc28b8cbad1a2a15ac1779170a5cf36ec5628f0915694a3e5728ac11562114c9374d3da51e34f457b8ca314e94a3e5748ca314e134f65e88dbb158a34f455a4bf3951e2b4c5f98a60a43325845e88dbb241f2a3c53c918d85ca22da87acae319262b2a771ca9d152e324c5494dc182be01343f491b30d8615546b8896112ce257c6008bd11252313c4f68af70ab63c1c37a8dad95e22b145c48ae919ca290c50589cb156a370491c847b180a114c394861d0d620b149268b3e93db489c93691c313da4a4a5f9c1db0061057e3cb815e921b100461980908bf325845e8904b12c22f445928a66896b055c5f982de84ab006400e84b482bf155490c86f504aa013436187e90f4e25844af896917ea2f446018c4f1b160a1c0af90490c1e18ec31a8e9326163c1c7c2858f007a00042b0890d015e0f3c93d926d23860e943e087310bde29ac1ac8b7f231a3e421e7cc9315e1057e36182550dea01343d3896118062e9490c87e9079e1e742358771241e17e42b08dad26163b8c0af81bb080e4a3c0cf9233186a032c9958ac514d643d454a4dad809a1b0c90c87e90f4e25845e88daca41f1dc4907522997b629f290cc04d0fd2095402687710d861e9c4b0922918661c7414190490c7218ec2b1801d24321312914c403261615842b1895b24334c04651893ea41f173c38d4dad8ac236b212ac55504a912d6982895a84ab1e5c12a4287956a4b049834255809a1fa43b886c304aa486438e86f50f4e25ac40592e70ab60a1c00f820f261618ec6ed904906920d841eb84b5158a2a5479e8a52896b1e9c4b08bd11e0e25ac405896712522e94600932b01960c7c1ce920f25824a0c2b4847b245243e4611865d220e37c425a532b8ada15bc9608453261f470c57452e781da))) (q (ReplayFast.packedGroup 6 0x49ec4bb8bf519f61eac53892330e724adc6b387e4962b1be49ab82e7073e4eac1ac87ab1e62258457889cb1416290c6008ba5180632dc1848edb0406034c9d68b1515d14eb63628e7722663b1499253ab85ce4d5c5778afb0bde40849c58977088a216c32e8f6b15cd4ea65618ac5135e289c5358359074a2e3c173897312c22f44601889f191e3e4c18383090be60a7c3ff8cad10ae20e443884b701be4e9e0598272a4fb265404291f323f249165508aa324da32ac53351f9810a3d3c9ab904714e629dc53c8a7514da17bc332927b271625dc22288ef18a62fd442d856d0f5630d4065834900a247bc2038d670a9a062e261846f0a66164407e81410316077c0cb85d6a3df1f941a0877f0efa49da823c2e7208e0d647988af123de2bda823c2e715de2bec57a924520413d3e5618abf14d647c45604dc59f2e25824cac085266e3d3c4eb8771132a2b0c5628a53074a37146f34f4f95422a5498b926d149e3d3c53349d793ae26568fc899514ee29e466a85ef24f9275e5618ac5135e289c5358a5315820d6464a9047074a379c0ed896112d61cac39683db17a2202c7c989d7084d26561738994a3f3297c53091f9149526564ca839f144a2bea9d2ca77246644da9d1ca691ec229429d0c7411c4e1a3a9cec74127394d4e2b1856127424d4c108804506854e862b08b70806b11bc01a53998f9a38fc009525da4ba2a229bbc98511de2d529a8c533098d02163f680849c13382455c4f4197b63ff47a05337a66e2b1a042c55b01094cde53d8aff154a4d44531522d8a121a32862c21d24c13df610b90c49deb143c3464d9b999e1fc26b6c21d06de43120c6c34b06a2292a042c18d010a2a8c5788ad30fd62bfc8dc922d13f231644c28ab51126314c2c6847f0902366c6b68a8e9b3702143f58af115a62bfc9168c59156a3bd499b818c9adb290c50589cb05da366c6b68a6106923df277ac085158a2b4c5788a0b13962a8c0c6866f0b7a29e417387eb15fe46e491689f9130a260c7478c5310b6227c2f880650cce19a469280b71de9482e77d856a9b6723bc449856b088e35b2042c0850fd6103a042c0850fd636cc0c6935724164ddc54b8aa50c3643ac5c38ee2a6ef4d5c0c68db3010a1fac9bb836526ae41fa9cbc3df18b14dde9cc9396a4171ce4346868f23fe087c10b8f1e810b36cc3f58cdb031a4d5c0424cdba4da2a5c552927b0c3625dc6298ee2810b4d3c1b987b9010a17bc93d8971173a25dc477908f088a1a3439c90eb15f2482c53d4085874a2ae45638a6b26ee0f7c30d85f50be6021460d8cdb052a260c44f92c2a73f1ce49cec68d0d1e47fc10d82111e3d4e5e55c8ac7154e493c62c5395843a200a9c8c21d11de1a44222908ea48b19948014feda48a02b438f4db3831a4d5c25187eb27224e5c6d9926d154a3fb499bc365123a485a7f6ca970c36287c4d389e9130a260c4c488ef18a62f446c593370ad616343e189c109ee12041da8fec9b674d5c9c88db327224e549ab818d0fd64e449cb9399a7324e6e39c8fe4a73317bc5ed8971271e2e7417690eb15214e5e9cb8db38b6636ca9cbca9527064e561b29216a7231fac0c6939127272a549368a97154a299c93d861b12e240545ce8a4f123a27a29c8c7eb031a4d5c9a785b320394e3e4bb8971173a43ac57c866510b54d3e75585ef269e1ce4346844527154d3e2f7927b269e25c43328b9d246a2be2755cab9158e29ac52983df1ec23aac60d538d86e23df277dc2031df54e2e6db927aa71347b43f253878bde49ea9c2c3731ef94e0e9278a8114a60d4455c8a8114a63cf49c0cbf719e30bb41a88cf081ab11bc2a084be80d734b406a8c23040601aa9bfc97d10162ea20c6c7eb03194d5655e8b6715813a261739340831b156c0c68e89081d491e42d81809d13491c5518ae915fe46e432e89f9130a260c42d8e8905da29e41b28a8ea48f0dbc9bf85ef06d20dcc9234f7f9efe06020c6c55b031a103e9439354831b103c0c68aa315d22bfc8dc8a790cba35c64fc8e891305063620793571ae206343dc537f9ae22a5455e8ab914d60b9c1ef865d1cfa306a6b8caa5158e2bac53d82e70bde323c32e9002831b35c42f7818d0b664dac32e934f26e6299a6b8ca95157a2ae49bb83a50c3617d42f98cdb0e620212207c40f15e22bcc943922f261225c45ce8c1b0ab62b32207c55b0b7a35c455189cb1416290c5628ae915fe2b4c8dc922d0cba27e44c28983131223bc629885b113e362c73b80650b1a0bb417982f520ce03f423f8481151e2f745c187fb0ff20b5442b881d081e3ccc1d081a10712099c4144d71a6ae35c49369285238617bc2fa85f3158e186c1d28cdb0e621ee4042c9af144e0184474882110fa2b1c942861b13f2262c40589891b16261462983df24ae128c2d98a5303b619642118549010a0b7a6b8d3570f7235c490b9246a6eb238c2a452178ac6158481d93531bb535c69bb85b3031a2a945758ab7074a35c20c6d2bf242d03de060818d01ed2d565aa831aa6e74ddc4d38a1f152e2a945518a9b0c36341493d87d7183625dc3b483e911de314c7ed8f1326df28542c65247a6ee4dcc9bb924726dd4d3e9a78aff14c629ec9a8c2e713294d3e9a782e726f24dea9a7ca6d26ea29e295fd2bf269e4d429bbd37715294df693d8c291e35291657f922d1489) (q (ReplayFast.packedGroup 6 0x22a447393709cff1394142808e99b7400c3e0410785da39fa042c5ef174a4452026c085020e29dc5508aef15a22b0c66d804d24d23ddc32e86651d622b9c57a93a115f53dde53b8ad115fa01349348aef15863c3c1ef928113f2260c4c2889318a6163423f8f771e0226246c590671316202c47785bd1cf22bec7f7874b254608749cc87d09fdf11fc44f8ac3140e28fc4e38ae71cee22dc17a82f316761fe4656885507423ccc1c4828f04ce108c0e98a149eef0f7c5778a3f138e2a34176810b069241fc7398ae699b702140838a7715de336c32e866515ce2bd47bb87411c4e4e8423586929eef2bbc32e8ae715422b0c57d85ef17b625dc9ab939099b702147bb8cda99c7076c1a88cf119c600c27bbc107010a2b0c5508ad114ee281c4e387bb1cf217bc5ed860f0c3225dc9ab88ef10b6423c2b682f505e60bb422280cb151a3ddc57383611ed62d547be8fef23b20f4c809818f23be110a7bbc5ef17b625ec6c5897711de25c473b8453089a3a6c41988df0a92196c0ed81d901b93ac633486670cba0e942f787c312ee25ec4778c531b16423c5e5856d19263e642c78653016213e47464e879d623c02690cbbb1a4233c26b9cba517a235cc5aa4e798bde2f6c4bb897b11de314c42d8d8b1796423c2b68f9920620bd417990670caa2cec0ed8d719066037258ad01117b5256610e910883ef0dbc624410783ee2bbc92d866515ea19745738aa115862b44083860f05f216f458a86390c7613a43c48d710e8248ec8f5916b12b135c65508d7115f5336e3f48afa948b0d9c8c4486390c640e2219cc8d14c507de083860f0b7a336c3d08a4513fe2afc4df8acd153a39e41cf87e715e648bc4fc90a3130a260c629889f1e0216341c3838508663c6479981f71d0d39e65228acd157e183c5789283153a26fc64789771eee35c44778c530b1a146c73c4a458fd6199432e82f9148a2a6c54f87ed0dca4e7c9c98aa2a57f1d045868e0d815a1c72522c7eb0cca19743d087ed05f24e2c3798a451c1a4afc9cf938f269f408457b52bf95d22bac8e192be948b0be49b5934f14894e2e54a8ab9158e3aac1ef8e0d18b22a9a6b8c2f90bde49ec9c58f7712ee00bc4778c531d06163266dc10719b62a74307939d1ae22bca9ceca9d157e47cc3f38af0a447488c53152d18032007496853738fce2a8a706c5b300a21bdc72f8649038e06f4706494b8032007400d894aa6df0d2c993c35714994b4600d896499b7041c66d92d125ff1fb455151cf8e72473a968c10719b6183c3f587ed1ae22bfa66dc7bb05f24b4493687eb19b64e4c9b952d18fd647cc173860f158e4abe73e89f8a55711fc68f46a7a1de1a9c2c8527d8ac225662b18958932b32b440e8b3b10ca034c106830c820f0214577925b0cca2bd432e8aa126ae0be42de8107162a49f43e987bb1329496e0428ac3154247cc04282f924b62bea93ecafb273a2b9a92dc5bd010a2a843f48b14a32301048c842b180560ac20b8c01f02e1485e2ad921684871014121459f8392167a8d4c6c7255502f617580bc82170ccc085810923513bfe1ab8efe9dbf4bcc76f51919d264bfa781c02b1e052fae2958bea83a33a4c0e8464f8142193a74ec7631d3944e61ab919090c700fc4314e8380823a0a0b8d13902e13c3e2408f0e84871e34121459f812a167a922c6c51621428e2f890a2a467158492d51978046465a616c5db1859440636d910098570b946154ffb86ee3fea486c7891219487e36287aca3fb162410a51f986ee4aba8fbc4f125a13a6604c8e98a0c313c4830508d8b3a4232757c43b1d5d018e1578062a3e70b9c2f790031aed42461ee81d3212143ae05080a3084d2c363a0868e932f036c2f888f28c9f074c327936e9063187426cc1d30ca9103e42f88310b1a186426c437981a639dc8998207264e018465688dd132d041e0429357081e0de43f4873b161a269c50f8a9d15422a5454b8a67154a2e3c30d835912c2257c4b48c01174a300c5ce8c4f1b163c042c690670902411c08382e905d6306c1f48a14820f279c50f89a70df21eec0838a9b0d1e1a341018445060e3e342b54107a75a44cc00581071ddd411e1f387690fbd2c36042840f06f21fa439d93570b7a2c3458a4f4f8cba416467d4b0d961a29cc5368a7b0c3627e44c28bf519f629c4347868d0422117c2b1893e961b0d643d5896117ea300c65b8203161a0d641739136961b2c34579865d0d1e2baa58ac9c7140e2bbc5618ad114ee2bf493482e7073e0f7c4fc898513062624629885b113e362c78086670cd247f48338f331e323a1a1bcc40f010a0de454e8aa1152e2a7c5338b8f12be2e7432287e91549275e3b0822b238d191630d8dfe86f3103c04285bd0c8a275c539899f13be29d45368665162a0c8c3f48a7b26960f7c30d8d9d1d4626144c1898b05e60bd46298bf5126e202c780858d19aa120423f87f5002220fc43d88dd021a333404081d304d60de46e4c2df08452c5661a93a493af19141ac87ab12be2e744eb83df13f2487c91a49d7810a1fa48f94645810a2bbc53b8af505ce199445b89830fd2191457e440f810a49142078dc91329103e042924513ae49f48fc840f1e9e43ac4c18bd11e0e0f7c82391f71a9629e24cac6f9132a04b404285bd162a4ea2798c739256d2c5658a8a7314ee29e453d85ef0ee2) (ReplayFast.packedGroup 6 0x371c2c848118eb61d9c3b486a11b521ce4798903d0e361c7473f8f3a8d43186c2f78c8f202a25dc4b8897b11de314c5ce8d8b1e263e647808c5b10623a4c6e345698f4a013425f810b0fda1d6c57f91e90e723cc481e871b0e3a39fc262413f9fce0a2209ad0ab15fd042e3f58135021626146808a7a826b042c4c28977122a47ac09a813f0fd61fb44468c93169a15a42f7908f0956194a2b4c7d715fd04fe3f581350216261448a88af23d612fc69988c30ad2076c1ab80d90cde1e9409f88f5109e04e4027881512621b3a2b4c1db06ae036408280311202211c5988c4f0d42164209fc66f027e186c2b4413f993617b465f8f691796076c1ab80d912023a4c01e80ff109204e409f88111a0e40c2424c849108e300c627903108b23a3446282e9213e0182408c04f027e203c408800f08fe199c4348b3d0d6a0ebc6f8822c9a6712fc08589851b651a86350858b21dd04d625f91eb021626144bb81351a661fac68086ed1f1e23ac5be92430ad13e3e92390489a671fac6808f8f15221fb48558d32a487291c4e7847b100a1acc9218c9325621642921c8f9010a41263f68afe9f1f0dcc25186ed26a5223685591b8826b12fc8f5810b12ee261409a888d1b6736cc6808e049b674c446d94d3395fe46e47c7488d8fce4e1455a92c1191d04d63f588c301b20d5c0ed904911d623d45be8c4f109e22344028f99026a292409c80ff009e203c59d866905d21ab40f38d32a093491c4618cbf088a1fb49518aff0c8a2bda461ca630c363e3c4614e05956e24745484db3a70a2ada461ce051499201623f92c48ad33814548413f809e4c8422c410ba3d612fc40286c30fd6042c53d87ed14f217bc88b8d0082171fac40291eb097e04fc4778bcb021619bc3d287ed18a623bc8dc90492486324c81885ed0d9e11644618930827f23bc8479247088a4e1495188ef211e17bc1d98d2d18a61f0c4b88b9d1a02291c55b8af908f6111c33285910ad21ad407e8a91044604fa2b4cc530b1a18642c881b311de3c4c7cc8bcb1a5a0b941a58b231b6615a435a410b8fda314c449810aa5471b947b5480598a647ac25f87eb100a29ec3f6861b14f2324c2f78d0114d226249c28d8b250334d452548058fd612fc8f592811009218e172834b10c620ba940c7ed11de2f2c62988932502042e5218aff23724db42c6891d090211fc0858a8ea5031bb469688ef0bde423c22293851ed6323c4b88b9d1a022adc6a98af8900b47ac3f584bf0fda23bc92386ed18a623bc03291b914c2490c07e8105088a2a3c7b5813f04462012923c5ef1e36462453151eb897e1e9402691eb157d38161b48e04a3d729ac3f591eb0eb64d2439c8f31207a1c6c38e92d11cff158c73f51eb8fda2b143f58ac71a02260c5e88b250dca1c8c2b085630d1e08444b241d783ae19528d5c1d30cb1240652489010b1d042e17283e50696042a8c4cc8f1132340288ac4032211426680e910908a21fde3fb816b213144260b4929717b1407620091d3080600749b14bd98ac2481249fc5b3121b1bdc80e47f78f120a0c48684e50e411e8e2008bd88ad30f848d544bf8fda1e9402687eb0ad212fc50b899f14e629b45358a7114f229ec6828d01127e36a225fc5690fd612fc5748ac515a646e48518af10cba290c50589cb15fe145c3d2804d0b7a1e8c8f585ed0ac6496c8f48af70fae3a8c4c2898305d20bac6298937222912fe3f59189097e26cc51589f3250a491c55c44bf8fd646242b491090fee46dc8e18c8f202a25dc52c88ef18a6423c6b2858d088a1bc42a685b308de12fa3fbc5170fed496e27187730ac22db404947f78bde323c4bb897111de3f6c5ce87f6a2131fac8c485690f4a013455f8abd221224fe27187730c9f2db48ef45698fd61e940268569142e267c5398a6d14d629c453c8a7b1a0a306c68083d70eb636a42b18c330ac224fa2b4c7eb0c9e2ba45628ad32372428c578865d15fe1e9402687a323d6158c2b489850c8a2bdc91d856112b515a62b18ac50bda19745698a431416272c477888718a63f6c42d80650b1a0bac07e847f167632b42b0895b24420d041a4836b135a15a492151eba3722b4c9bd8d1d06d6403c55a464f8fd646248f5864f136628ac4f99285248f2b345658c8f0cba25dc4778f1b14aa20bc541836b201e2d3c554464fa3d61fac8c4864f236e470c80a8c8f14b225dc4bd88ef18a6362c8478d650b1a194c22286f10b660352327c64f250e323c4bb897111de3f6c5ce8be50fef423c7898c1b08a60f9c3fb523b8fb61f5c1eb875b186520be17283e50696491a327c61b0bde323c4bb897112f623bc6298fdb173a362c4178f13208e194c3278654a3d71fac8c487a5009a2ae455f8abd0cba44248f585612476260c5e88b25191e1c8c2b1930126160a141fe929aa477306c68083d70eb6158c6198964a3d72ae454082e51cfa317a8c4caf315d619748c451d9a6860c1a8c4cac70bde323c4bb88ef10b646c478d82e508a6298c5488ab722d70dac80751158b1a11fc3fc88d9103a1354394870aa2134d2456083b31a0222646734fef958e2bfc54889f50bde0b9460c47f78c3617bc647897712f623bc6298d8b1cee423c5e58f991d261fdc97b47a395a62bc454789cb1416290c8dc83e506960b943d14f77898a006405492d1003a006c8b1893b1212)))) (q (q (ReplayFast.packedGroup 6 0x5a49a9802307ae110c1cc81fd03fe1af435c846f093a1d6c7bd8fef0fb2260c5e88fef0f6a38a49584f7b80461b6465f87911ef5110e72a84431ca701c47295353a576042c36c934d8ede182a7f7ca7b15f22bac32f8feea69308ec35f532789c61e0c5b653218a6e14cc686427984f20e62988c5610ac6011a97bd24301162d8435c52c98e164b243ec43d58ab6158c08586d907aa1de429d86b7092e08d404952c59572317c54047b5a3722b4c54787b50b190f563f6856302161b6495d8023190608fc00d876f02d23f9c1cb839b03fa07fc35e849d07aa01c40ce844287ab0f547e88ddb06e204a609481e30395376e8078ddaa577158c08586d90ac2011e02380490d794a6e21f80489183230455e423f8d7208fc0ff929b2205496e5658aeb24b62a1a958cab9158e2a0492dc61b24b549d61b48deea4b73154988524795962bac8db858ca4871af416b86b6a45b14dc29986b68a771ae429d86bca40b175c22185052459480e0c69326a3ef0abc1ca51eb8cca1c328edc2e51cf9381e70387daa34b0dcc47b5191a6922afa8c4c9c3140628ec59f5121937627ec5198b3ea1870b8411b825e9f833f045784fb78bde34d47db4f1195e22ba432e8f10a1571bcc80f42d185a20e6284fc5ef0f6540f63928a749f73049458e4fa38bde29943d98a4c9f1f2e746d94f778f861f0490c872523853c463638b7a9be72f446f94efb91d21522714c5ef1be71efc64792ad0e4a29c2085c55b021536ce6d98dbfa5321f6a6d9cdff253d34ce6478a649a07294c1a88a8097b30f5c18b4b85a4061602357c34b0d5d0abe15783d4911b047c612482d808a011c1a145719f4637fa085c7eb021512be6df8bd922c5042e4168acd15721e94026810b15aa12bc567934d0cca1fb4569888d159633b4392897912e228a449c8b9d15521c343ec826307ae0f942b1839b150605a41b28bdd201e049a25fc21d237512be4168ad502161e940268b85250a2b4c25f84af15060f945668acb0cba2ae44f98a2b136615c46758d0312ee25c4310861f173a1f643b488291a0f23bc42d856b05e20bbc71445718cba1cbc3988d07130a260c4778bd10f8644ac1ce881d1392032c2b8885b089a2872683c3e50fb22fb47168c5b0ed24b7c58f808712fa2cf443e880b03b20edc6e444af8f4a01342578d06970b36cc69948c195d62a1c57491b7169a2962416c88d02161fb46f991b30fd620b455f89af144e2af4563934915822b1430d8d010e4a33744c289830be617d46d88d2d17a224dc8d487c1002e4d541ce881d23762304101813d827a1a1a416cf11111a1fb46f9882d15c62bcc5768a8915e24a1c8da87251a0520b608587ed1be63c441b7888d0f4a01341bb85bd23663bec4168f8f0bde4d046b987bf11f2244c4c1897712f23e646d888ef12722f2c73b908f0ada113406580b5063a080c3418f77148e2be4548883105de1fe446c8b8516ce1d7c3b08828970b13548fb8b849f1f272c57f91b914162bdc5478c5f23d23c3c7518985130623bc62989371cee1634385847f09aa287446c482d9df620b47c789f50e4a17bc30d8869253d3e3e4e58aff2372290c5058af718be3a8c3948727130a260c4c48c531b161634833847f1f713c46085836f0fda1fac7888af315e24a1c6b988f913063c048908c1a9e2316f43d2804d06ee042c4468df30fda0dbc19187eb105a3bec8d982f91e2217bc6b987bf130625dc6d888ef0ada032c18e82030d063ddc8ed900f242d3dde595869d1a013c464e58aff2372282c57b91e91d4619144c2898318a624dc780858d0e1a02e423f81f505ed20b677d91b305f220b44fa87250e5e1cc42f7861b138628ec6b98d1d1a0a23e4489904723221632416c9cb15fe46e45218af723d23c3c3eb8ea30e521c9c4c289831312314c49b8d8b1e02163483380b908fe2074656882d07a207d46664efb95d62ba48de85ef10d2340273fc3ff19fd381617887f89be71e94026810b095e1fac6f944af850a38148d28773003605a41cc84af209d37ce2b187a5009a042c68387ed111a37ca702c775050646926f9c56124b6255c048808f1eed36fe3fb801b23a644226d9c3c3168134ce68383c31b66165c18c83711a6536ce68383c306de086418d8b4724ea34ce07b8be10ac2477490284109a0f158c2b0804726b920663918818997f1d346f94b4d8bde35f2498c06f043e2dca480d04f00ea058c95a48c3843a1a52446c849021521a66b98982909f153c26144bf897e042a424c6ed1ad9205682790c90636087c0768074897f1b949cd44698e824aec349846b0d1d042e3f5810b157229b456684bf15aa1fb49428ad3191e0ecc4bb88ef110e3c6c52a88150eb64d3437292a30e7238f43478b1908d2080c48e843d150520565698ab9250a323c4bb88ef1e3629544b88b9d13e628ac4d987d70fb2188430f83e507ce158c58f8a83123a3c4c55485610ad6009422381e50fe9042e8f5810b14e61fac57988150fda2bc49438c8f12e22e745f28c1b058e1a8240acaf30fda2bc4943918882171fac085481181122c746df893a8ad3430c3b6410ba3d61e9402684bf02161fb42b4881114f60ecc3728815215625dc4778887211e3bec21e4815948e283c2f7813512ee25ec4778c531b16423c78d8f131e2220c42228a632546381457c847b0ec2) (q (ReplayFast.packedGroup 6 0x1b243628aa7157a1ce49e1915d2166294c5358541192a076c8bd51f18aaa08dc3fb86350c1e4f6c3d3469b8df24b0434d8df79e0e37dc541469b85663bec9c390e30082120423f91f10f4e1eac34d835916024a849d751f192c2257c4b48ba517a22cc46c58bcb1d2647c2871d3db0b1a1e9c3d58cd511f21b241a98bd1050e438c90753879f824d3e6fb8a889df7279c50f8a9d154649b453e8b0912c225a49ed8ba51b16120423d908f1062194c40093b71df54b0655c8ac5152a2a041d2924f06a62c24176913112c2257c4b58bd1113e2cc4627880b1e8a0e141c38e6503de3c6443a51f19db2477654790e3a54e2f6a85cd15d14d92c1e7938dc68bab0d4c73242378fd618d430785552172057c11b85d5009a2c1c3f492851e0e344c4bb8a5517ea2c249e18a82960f42e431a85550baa013411b815f0c1e1fa458382f923ba438c3d591f119aa0d4c950920f0cca3ac454f52a18f5633541a9920f1cf2293c9e18a7ca41f29849e18a8ea3e333541a98a5b27862a22871c2f912c2257c4b493db17a2313c6c58fc10b1e3a4c8718a9f15ee3ac473c50e389022e945e5804117a20acc33288b723e217bc84787c3276e17bc833883121c547c605c80fd05662a8c83182f3080a28541a0810306c629828eec9af144e27bc56091c5157e2a545628d930f562c241ae8a812786294a6c9c96112be2fd45e88c4f1b5e412c396872b195a22dc2c682f505e6364a583c5550fd242e431a85d5009a183c6d08b071c4325844af8bd11f82388454f934f14e938863329387276937ce941920e93e3289c56091c5157e2b1455e8cfb12c21b144f84b078f560d245838b009b4326bc51389ef1582471455f8a6b158a0ecc1ac8b8f12e6257c5fa872d0e56313c6d78cad175a163417582e91b2711fc59d480981be076c6184237a172155431a87e90baa013411b8acd15523c1c3648d92846f15543078635217208dc3f485d5009a36840af88091be61eac1a48f7d23b937ce4b0895f17a2313c1438c931f81368655c8abf1d6a2a9a404c8090f4e35969d28aaf13b31b2c571480992c2257c5e88c4f254248e46768d648bab10042ea42378c6a42e42aa860f046e01349ce87e9273e17bc8f84237a17218d4307855527ba1fa411b8ad115de2acc57d92b31c4108de2b186350efe20243d582371601202640485550fd2183c31a90b927ba057c4b0895f189e18d43078085247120263f486352172183c4048ad11b422aca404c5550fd242e4307863527ba1dfc4048563046f08dc4ec48099be62c049609285250620243d553dd95864e7655c8abf154e4e745355383952a4e0c56253db92c2257c5e88c4f0b1a3c1a9ecc7ab06a62a3a724cac315822af47248ac4a7af1fa457450b98dba42e27acc89318a60cc47ac858ca7ab3b2c59e84f989f2194a1bcc37916b13d0e32f82a496bb1b8c7a145d58baa2d748ee53d3967a0f6c79752f7812a026497b919aa7a343e48258ae8a79f1e6c164871ca79b08cc1a353cb8f564b849e58cfb14e1443611d910ca79733ec64a8a58a7930a247ef53c780a2096a9e2c6db02bd08f6202823ca7870d9c02890c29b4f06143ff81d11b4d434602890d0a7832ba46138af09b3f47846cf4cf38dde33ca8c7c405231d4efe6718a5ea77b085c349403183b60d4401853bb926e47aa9dccd1314c14ede27e84f70ca54ed655182a514f14ece57b865f15d14ec69d8868ea22b445479553b18f3e0b840564e0d8e72383434752ab8cce4aaa9d7d39b274917e65398af10bf22e3a9d6c36306812026404895ea7570b8c10c8260a6332c2454451f1a3e249ec4bb8bf50f4e1eac97086c9263147c65788af714f247c4551520f95da36ec5714df396021eac9078b010f5637cc4b0520fa366483c4b053a995e22b4c55a8af71aa64e9636286c915592cd63d583d916694e863bf84010fc93ad6364847b1d6a1e9a9cfcaf115a62ad453c939d88f63ad45c74b5b99f62d6c87c4da195de4e2423d8afb14ee3684592539986da41fa522c40514894e4e3c089dd09ca12744e882cf0f2e1c729c8d13d0f551e2e3f2878b25ed4e3e3bb87e4a1731e3485c538b8c7218ec04e538995ea2b9c3928afaa70308e46de537b83b210829b8d209077e0a8c1cc478b8f164e22938c36911ed2c1e31c863b0fc62c1c938536d8c7218ec00e4a41a61e3bda204d1ed2105022e8f68409011629029b1c5ad17dd4d769c08ba8936b412c4da8a6697ef0ccc5fb917e9fdf1b647f747858f0a42e29aac23b06d24d4e51e8deea5771e1439052b182d2496e20183d4a28b1fac0e44fef8eee440a7bbc371130139568a281de9ad310047204c83846a14ea24bc78b092e1ada5b5c8930d5d2d1e5a38e5487ab025409f423f9ad21f5a0e4c3d50c1e042c36c87ed16d64aec0118c83003618dc0b481c9038e38ec1cd9297047e10341ce826303fa07fc3ad86bd08de12747f7904f197e3ddc92d8af916ca2bfa7f7cf77158e2b5457f8fef010a23e42c64f778fae260c5e887b51eee1f043918ed49ef70f945474ddb8b1a2a0a5b5c5390a7a1ada09fc13f073526c613e873f0e390f5608586d907aa4aec6418b6b012e26c429d4b6b82164aec011855b1ef62dac6ed849c8c1b32fc90282170c1a066c9044ddb803e0dbc1078dda9ef74aec1ea92210fda042c36c92f70ab6) (ReplayFast.packedGroup 6 0x2a1c80e8a33076a1cac1a9851700c21ffc40e912111ba20e483083bd0df61e84335866d1ff23f2237dc96b1016258449b8ca50e2a037415a8f8a877b0d4c37d82bb05e24c8c21243058f4e25845d28bcb12d6202c4af8c4f166230041eb8a4327662a3c57484c506a61e2c672851720a645744bf910513ca311c14f8ecb0ffe2c7c452917b1c36107c18283bca2f7208443382ef05ca082a8aec4c5151e0f5c3bb844508a62ad49e284930a9a223c261805114c143f611b87770fca100c1eb855503ce2b1454087a306a62c24898896112be30045e889371662313c87e8abd1f4e1b2c55391df046a461287ec7770aaa1b448a88dbd092e088c8408a6b20bf2dc410b93109f4f145c2aa8ac1158a27bc51389af0b7a2af472487251b76197c4f283b50be62cf403088dd20c21e2c5b38fa70e25232e4af8c4f0c3a232c82f50e38196479a85cc2a3051142ce10e836d063141ce33282ed06a644da831c6b5066211fc50e44c18902130237dc6fb226d18e600c80890c71417e4b48d8b12be313c30e858f034a19625b7cb0f047641448c38b6ea0a308ec6de4fef82364eb27a1c041007a16444f94f3384764612185c825167604241854efb808200f483989f29db3006400e801b1dee114479d8f4312a935563059310864f114c3658327188e080c065859698f70b9489b42d59566114c57341e78fd60b540f391ae92032afc5408abd0d8a481a3bfc9af144e2b1454a8ac115020e9458482ed06a625844af913112e6227c598872b0e5a0e1c998833285ab155411b81e718f61fa42ad877f266a37da0f3c2370aaa162416a81e72742013234dc217120113a657d8af50cca17bc51f8a07138e2b9c9c48ced268225dc17882ef18a6341c3c58829142a13020f3c2d50aaa1fa411b85bd18f64d5c274869b0efe4cd49c381e70bde355487e87ab069241fc5804d558efe4cd49c385890566269c4f38a1f14fa3bec58486190c3a25844148ba5211e11146aa8f6b153d35565848961174a423c2f786650f0a35547cb41e78b120acc52189cb14162a8c54782ed06a60f643d5896112be25ac5d2889f1662313c4058cf11baa0ccc3c590530452042450a90e30c32209440f81e710ae32b41c1cf33070537ce10e89b49ac34e64530469b8b1226bc51389ef157e2b1454a877f266a493c5408b09074a0d4c85b92c10cca364a274c2d5046e31ec9ab85890aaa1fa415987d30b7a37cc3bf93351d621be434d938709d215a62b486c515362a1c1d2835307b242da2b4c7a712c22f442f792110f4e25845d2908f089a115422985ef0ada257c6278f990c3a18645e589691b162cc44b3892917a22f6c6cc8a1f14fa3584400882906a6034446e840f943a103c92a44e99486272c5058aa315d22a3c30c861d0d8a15a42744eb18f621fdc720ccfb0f560d4c5434df385aa08dc63d93570b1215543f485bd157e2b1454a8abd19f625845e8877f266a27b4540924f074a1a6c6d3c353216d31ee11b93a08f0b2c244b48d8b12c22f445d283530f0a44dc30c861d05e20bbc58f87f50f8644ac22583b51ac11fde9a787f6937b33943a28f69167920163d38961174a2f2c8288cad05420a7468747f79be62bc23c6cb73043601d2196ca811612257c6278967125225841a98a27135e22dc17782f10f16285483a832d0d611e2e30e905e85ab15543f48589012a026411b8e411ad21e3420282d50ac226f43fb87b10f162b0c5508af515ce2bec54693890cbe17bc63d47f79c820b5404c92f718ea4e4a3c5c7a70d861e2a3d8c96112be2f444f693b320c518ee5628a9515020e941a98b0905da392469e8960881f187432e858b02121ac4591844d081d18e619f928f068d13a61a987b112ce257c4948b31100a3b621c1c3a1083e0a3c1c141e7903e20e43d5896118062e9402f85ed1a2a3c1406e81e7196d08de2aa86390c7608dc2748fef021518d6369924289d318ec31c823700364db400c88e7115200e431a91630aaa4b4430784e90fee02a43f484c52602369c4088ef7192b3ac464a8e789b4f15546d392d09d2b0bbc9db8e8c9b4f02a400d80190092010c584896112be25a45d28c4f1b16423c6498653088a252c2a0815f0985325617390a3171e0d641cf896112be25a44b59091144a2e946018c4f1b16202c184858f0b1a034c2408dc7021a0f6c41f8ccf27a92c1e5d98f3a8fef08dc3bb938a8f0b0d4c6898cab161234544b0895f12d22fd45d28bd1189e362c6d7908f0f863c9c32980dd09ee0ed474a451d807a371a11bc2370a3a155408586e10f0914762aa86350a3a1fa430782370fee01340af85bd0d361014583928515a632ac85c4b078aaa18d428e87e90c1e08dc3fb804d02be32542de869b080a0c8c1598da7160e42cc3d387ab0d920d648ae93af14d1457666a920f1d624a82859c5550c1e18d411b87f70a3a01343f486390c76057c2de869b080a257c627858f01fa48ca583cb0719f62e3c54d939b14cd2c1e9368d13143e279c4b0895f12d24f6c5d28c4f1b1612042b6858f10622c1a6d3caf1250e32ac8ae8a72992b16f42aa860f0c6a08dc3fb804d0d361014159863b135e289c4f78ab9157e2b1454a8c950f4e47c44b08969090211ec5e88c031b162f6c82585f30e4615849858965015e369c8ae8a6a9b4f0e94173835916b22dfc14f8da6992b))) (q (q (ReplayFast.packedGroup 6 0x33542288a59080e3fba34fc0a919aa101c7f78a5a8c630c14145819d065a1fa4042855512c238842f7858b8aaa2f444f68ba5067715b4065933c8517067411b832d26ae02143f481e715e2162c3be87e5067633ec5c78ae9051629e219dc0850b7a1fa42aa8305065a2b4c0ce8aa30b16145c57b8af10cca4d5c4b089691c422e9449b88b71b160bd4179869f0bda17c437d8630851724c48ef828b042e3df419d82008e1f1a4410b91de8df70d8483f46318cca258445b82f305ea257c1528bd11802282c4e58a4315d21b1431893d1220a1ca4928463192c224dc2268631002223a4465469f9416272c521856d0ad620c40658631267a2ba2318c44d00221fd446e8b1f20c209b43b08b5e8b171fa404281e7098a101c2c58cd5171e29847f78a788b17079c3f48555010a0c14196819d098a101c7108fef06c2485a196c7e9033a02142aa832d0b161ddc60f458b8d861e9c4b08bd10da227b2196c7e9010a1b740f382370eee1f9420386fb09890c163f4819d010a15544d78a2713de2ae45628ac1152a0a5c9ab8abf238a0c142f985f5065a162c1ae860d86b2294c9cc8a6a8b170e943d589731b261cb49e990b6865b2b144f6812915790c166558bdb14d625dc5fa87ab19f60d7455e939914a50a5e3bb8068833b021419185550fd2079c11b915307fe1df440892b102d203441cd844303fe0d8464b40858aaa1fa42de830502be02141968eb1270e067414b92a714fa43ec65589610b162992196ca95249e1dfa0cecaa315ee41cc5474085860a15543f4815f03ce1f4c2de8085136628ac4f98ab9250a2b4c5418acf159a2c241a9866512c2257c4b4896b17a232945988d8b10161f0c89587bf073a0ed4391872b103a01846568841121e03448b185170efa0674412863107c208ac689810f066d06760e98cc90276196a068c16908060e5a042c3050aaa1fa40af832d01a2067454792a71956299404289610b174e649c8419d8fd20c140af832d01a2067414bc3530f5602144b0419d86a61eac4af8b3106ee08dc2de8af715e2067430689e507ae477c0f282970456420419b8a79020a358214bc66f06a61eac4af8c4f1e86290c364858b0cca1e2c2608961174a2f2c4b5880b12d22ff45988937163e0a5c43988b91d962fcc2b79061220e1e149cc870f14f21a7c840458b8cca0d4c3d58961174a2f2c4b48d8b12be2cc44b389291a2a15ac14b822b0ec21ad419b833108fe162c0848e94852f0d4c3d58961174a25ac405905312be313c3c584c1163e20d414b460d8cca0d4c3d5895f189e1e2c2608a431e8625845d28bcb12d6202c4b38929126e0ddc11b85bd13ae2c7c43988b913ca0f5c306856d188e3b2c83091df220e0794389878596ea0a4c20f460d86a61eac4b08ba512d6202c829895f189e13043c589671252275c58f88350cca0a5e3d58961174a2f2c4af8c4f226e329417782e5142a331a0cec1e7046e1314958816908060e6c1cb920503fa06745b940d18fee03445478a8b150e33b4094cbd319f503463fb91b30aaa16f41a987ab12c2259c4af8ba517a224a45988c4f17963d0c09480d10d921b145728a3323861f0c3c2912b0f7e0ed43d840d186a61eac4b08ba5179625ac40589691b16257c6278b3112ce24a45e88b890bde1e2c8478d15052e28ec5728ca31cee366422982b101a2103e82983bc81a30d4c3d58961174a423c2268bd10bde366473b8a3b1a2a257c627878b1662259c494896907c23cbc8c488291172034420742978bde2f445d28f9713ae33b43e18ca522560bbc51983b51e0904a61a987ab12be313c7a18961174a2f2c4b5880b12ce24a460087f723660ddc11b8a4315ee2ba4260878b0d8a33944eb8b1f104a26f44028a7902521df43f283d720a6107c76f82970e52343a094c1e7046e131495881690806007c1cb839b078239640ff81290fca1d6c3ca93c727510cb60af8555046e2afc5408353161225a45fe888f065a1b24553860d13ca0f5c8ef821113e229ac9cc8cbf14a64824065803093e32b1417c83b3216e36824f2c77d0fc918360f382370aaa1e8c96892b102d23f9c1cb860d168e4812196c555157e471419648a58f861efc41883b51fd50cb62aa8ac115022c244b3892913ae0cb2447c555158a2c244af8c4f12c224dc5e88c0106a62b0455f85bd157a27c47248dbb0d8a1e8c0c38fa68f631cac40e822b07c21d8483143058aaa1fa411b85bd060a1ddc3f283d70efe223c45289610f621b4404248a58f4e1b0c6aa488f95462a3c1a982ed0f56257c3d88b3118ca36f2182c5550fd2079c11b87770fca100c1828ab9250a2b4c5418acf22c62c244b08cab17a229b46768acb092f1b448a88496860b0c140f38777046e1f9420186c322061b0c37dcc8323bd0c162aa87e921fa08dc3bb87e508060f5c0f387a71df625844af896b174a2cc44058bcb060a28ec90c8af715164ce4937856d1946414c53a83bd15ca1b448a89103092f125c37d43bd97a22e9473b8d99089a1ffc40e8839143a0ccc5a8810901b90c163d3895f1662258487e82370eee1f941eb83050da236f404283bc8df7155482f43bd84462a3c447908114c24e6453c43058f4e25845d28bcb12d6202c4b48d8b12be2cc45e882370eee1f9420183d706ee079c2de83050bde423c8958ced0f8615b441887bf1956) (ReplayFast.packedGroup 6 0x265c0b68bc9045d0a2e1458ae6845f0e7c601830706122e9451f8a07138e39dc1048207268632b493e8b3b204e08d4636843682db0bb4448822e82532e9460191d90ad502760af80850df215540f385bd0fd202743c384e30ac20e0c79883bd0ac6452c727816d0e461e6c3cc8e4b093e17e420487ab12c22f447838379209604a2204c349146a40ea094d26d153604a44da4379958a290c4e58a0b15e22a8c574837914f105b62718787012e1c846e080ad0ac648540b6437999f6257c6278967125225846018ba5180225a432e86c506b20b9c1cf8cb71ed20de21dec4e316d243d44ee80f50d710e0e04e808502be1022196c0cb1c29027611b81e7010a027418583230aaa1fa40af8d8507ae15848e5840722c6131477b92d1003202a447388a900720e9464a90b7069220b204ec085013a15543f4815f0df216f46fb832d077a4d5c9c38443081e15542de838306922c041a98f7d2179110e5518a8f06a60e0a207d26d14fa2c244b08ba517a2423c222868d0d221c8c6f943bd810a057c04e81e70f021b44706409d846e079c042809d061615543f4815f1b0a15848e58407098a4b4400c80a908a217bc0949304813b16f42aa81e7010a1be40af87e9013a37dc1de938687b30bb47a743bd865a0ef41c18353150e04a48ee43838f5625844af896b174a2f4444f8b31189e202c5e591dd1e8613043c582ed07b237549799053066608ac1148b1f0212214c1c18ef8877b269c4f38a1f154649b453e8ef715362c240d086c512c2257c4b4897f17a2313c6c584551b3213043db83bd07c22c7c59e856920cd0cb656292c1152a2a0492783a51b4d02762aa87e902be02140f3823723361e0404e83d70ac230340dd863b1bee1b746dc86b9093a088c19682f9077a103c3d59391069208d499d8e14881f25844af8bd1166217548ee43bd934e279c50f8aa324da29f454d8b0906a625844af896b1a2a2e94598880b081e423a196cc3516021eac4b0895f17a22cc485883310bde48a20b6c16d23810c2e8cd8781080e0272182c2a723990a2e3a08d9508d64afa117cdd504461d54360415f810a079c0af828b2229057e04281e7045e057c14584ae845f0c8c1ff9083221220420afc08505160c1420185550fd208dc0f38085045e131449d8019003a006c9808403098a15543d18b0912c22e94847844506a60f5c4b5880b20a6257c5988d150032006c00e88e7007222a40af87b7077a3dac84c4305846e3614042428b8f0e138c327422fa3361e04201809d264e477a0cec34f18f5062e40e8cad0ff20c2c0848fc881a3055c1c540858fd2079c11b8555010a0674577804d03162a348a9877d1e560a2c0b4844301a1062e2aa819d010a2b0c0f387e915a2062c47c8aef09822bd4332804d124a244c57d85ef147e281c4e385bd045e29dc182866f065a25dc477856b088a057c498868d0d221d3434d432d8cca17bc3e187bf225622941da872b13ae08ac3b08b3d0d6a24bc23d86ce860b2bd43328afb0bde281c4e38ae709d233b43b0897712f223bc68389390ad623648308b6685172bec57a8555158617bc0f382371e564ac40b4840301a20e6c1ce83c104c607f43e189790fca24e43c9875b23d62dcc9c4422f991e0b94801419d846e079c2aa87e9010a062c4488afb15ea2b0c2f7938f07ae067417c822f15420e945ed897712e223bc44e856d0ad6111414584071e560c14368870e860b3ccc16a428b95a2281c4e38a8d19e20bb41c383851dca05dc059826f1b1908be0ce82370fd24e3c1eb8555010a2b445618afb0bde079c0c58913106223e44568af50b7a0ffc2018a8d1e56145c1458ae7045e33b432f835112ee25c45d68a5f11de0c9436e856b0b22111416a846f0a9a35d2145c777092d08be57d8af50bde28fc50389c715ce4e24676865f12ee25e468388ef12722364414856b20a639dc830881d04d21c4a0cec2370fd24e3c1eb86970aaa02145688ac315f617bc0f3818b122620c4456889115ea28fc50389c714ee323c4bb897111de221c44e8f691e260674550822f080e4b0c795826d04de09ac28b8ef8845f0b9c54691e1054a37541ec865f0cda08ba0cec555010a2b0c3f48afb0bde29dc647897711de3c4c5688f69110e4acc11b81e70316244c41888ad112228fc50389c70eee454c3f28a8d23c20f5c17290811eb2333c7e38df10c323be20c5cafb0aaa2b0c2f78ba517a215b464787c30f7e2f6c0658a77073a4e24550831f01a2085c8ef8f2a810b15543f48085033a0cb49ab828b03164a145668f07195625dc5368bf519f61bec565418b8516067411b832d26ae0c1404285550fd2079c31887ab0f4e0d2431c869f0b1633ec66a93570df6025c11b93570aaa27b49d291c314b235cc4bb854d00a223e4477818a8b171a7c28b87a7064615544df89ff250e3f0454e858b19aa25dc4b888f9122623bc418856d0ad6032c99e91b315c62eb4365844d05ea0bcc00887fb119a210c242810d0b211a7e3d387ab26ae4b8436480970f560d2411b8cd506b2292c5338a6900a20e942f7854d0f8625dc4778c53031715b42b580cb088a062a31cc7ab06921a7c3bf8f7d0f6218e47f7895906811ec6203918b0f0b0064416477f8f560d646b3834919aa0d648f78a4a8d3f1eac1a489ed12e21a7c76c93cb080e47ba34fc69f19f6)) (q (ReplayFast.packedGroup 6 0x255c99f85c309a236ec37e89fb13764b543ee45998db216646dc481b91de25dc5d289131596232c40d80ed01ca2d3456742878db2212448c8dab0fda00940188681050e2b2c5f991450ad618c422980cb15520c6c7bb839d1ab2232a5f9ccc1152d0a1e36c8849123236ac3f6802500621a046da85a70ad60a1c8a28c1108a629645f98ad6982329445558bf383b601b432a80cb1226421418d42879182114c5289011050d230652c901124211a065698db50b4e298448784a783b64aa432a403190921fb401286d90fd624640188f7711822b1457f8ae9156a243c2b588eb11e22e945ce8c4f1146201c48989f90b1a194c551846f094e45146dc8adf27662bdc3eb85c30dfa1a02460c0311eee21243f680250fd624644608ac7077a27942b5914511d623bc57088a312ee170c3df84cb0e4648f44ac48c192320094018812d0b121a5c460897712e225ec4778c53173a362c7758d0118363a4c16383d716ce37bc9624b679e2e16242c6908f1e863b041f2864e91831b644248919004a00c47bb88c1244e36e42378cc115362a4c68d8a9491831b6448c8849004a1f0c1ce80310636032c07680e5169a23045104b4d9b721dbc502929b140123062b68c5111d611bc5ce8cd88063212448c87eb0fda009401885890daa23045264b07a2522c72447c0fd182900c62c4803116ce2982018c03114c62d345634031960e317c4348a52804b35ac4c780530db233d46d585a30fd600c473380250c3615a2018c6d51b56168c6b587ed0fd624646088bc9111e2a4453181db0caa2454489884b17a200c47ea87c297932f24530488f8db224643f58dab1ad6168c36a8c11131e014c67a888f0caa2fcc4c18bd10f860e740ed831b01d6424a5f9cc1b17e6155447f4bf3a2162fca447c91910921b64489891117a22e749528c1b1b761f0c94e839d1b72155c4474c1195aa2a0c6a088ca981b1f0c20a87da981330448854bf383b629325e4cb67151d2e6e5cb8afe97332b4c2ef8ac892331b5448c4b6b8ac24c44120867292331b645d187ed1232168c2ad875492331fb436c8ba312323ddc2d88755168f15842b18047046a19ca48cc7ed12322a3c95385df0aaa2a1248cc6d90fd61fb45a38919228a1d5248cc36f26c6014c67a8b9916d629842ef8a570ac2158c48c4b9995a6177c56480258ac2158c0124b6b96a215a25b3caff23722c1a5a3c6d90fd60dbc3f68b6726c62d1c0298cf496cf4a149c1926d0bde29848dc8d20968f1fb43f58b4715fe2b54531935d15492d1e84e8b47152e2d4630d8b07960e317a5a3cc6b18be34c46784b41973a442a583c98518a62eea580cac712ee25ec4778d8b0ad6196c1de85411a7528ee5308a8f15fe2b7c0ed86151b1e442a51cca53158e340c7a08a9494432af46dd8ac09183076c32a8911173a230456a89f598b62a0a460c1db025a19544888b9d12262f4448a88ef118235f44f189a314362a045488a8f17ca39dc6cc92d5183527c65698acb24a62ae455485bb1e0d27961de8aa5236230a45ed49c587320e540e0909a937b2a0455c8ac71c122aec8268b870fb126d677891f9247d265e72d8a8e92b327d457f495795ae2b7c3928ada92ab2714564492f80da15bc487cab508a62ba247fc3e51509232e69a8a54914b47e47324635a3321de431a47c5874a1f1244cc8ff0271077608d81dd01da0502447c36f16820c6c0758048905b316c1f28b6b130920165328a4d1ec229f23fbd24100e91ede57587b71c9a2bf23dbc8ef158e128c1de856b0bde41223d1c1fb0ce51dfe3a5878e88f311d423c8b2083af17840eb45138a262b0a3aace2315be176c562470fa04e19ac39946cf9fa60ba4399866d8cda22da12bc3b31efd09362378a3882970dac07885b11a8e1ee41268257067e1b3c0a546d58dc24d52367d0df1ca91a7e9ac856e8d37071c321464f900223342c7858d1b8e003424245118a9e193c3bc85110f3d18ee5628ad315be176c637445b88b60074245863a8c931b1467d8b991845190e321804d0c9118c6318856c84631e9c57d412b8046083c7be8231003604ac248846c8c9f124c31dc54b098518e62ed80358c2200d2318ce230bb62b7a095c045025617e6107823304b9175636a868c806b25844af8969174a313c6c5856b006e194c22280348b1702d40c18b388ad3155c2ac895689d34d7454842ad8636432407982ad00e912de2c48ae11cce12be2ef8d7c893f1e443e8449793d2226493d446b809a2a62221c35707ca288421bc8930301069e0d381a50665103e17787ae8813258c6ff43bd958e4d6c57542d585aa2b0a1c1c35318110de61a88a5e865b087c347430b963a022458343058f124cd2153d19b080a0c2a145c6d71fc908de395872d103908be25b820c83cf007400c801b12a901363f5804c8377221c21e416d887e12720afcea701b901362ad804c813b08d4854408597361e9a026c555010a057c04e804d0f020ef4042815f046e155404e804d233615841eb878115422b4456181e71e560c2c0e281bb151a0bb40b68afb1a7a17bc36e889117b61ae435b8cf112ee088c24e8a5f11de37542b68349065905b61858a8d23363cac0e081bb0ac20f5c3c08aa115a2155456183050996137c145822f02da29da117c013054e4cb4594819f019603b49df416d951a0bb456891e1073e) (ReplayFast.packedGroup 6 0x2cc447388a9007219fc656805b21023bb445b81f3085e2cea4a5c78522ea013451883cd1e56007400d801911ce22a401c8c6d12c22e945e888b500da15ac895930517b61efc3e18811054213fc656881d10a20f4469f842d0a46287426b8701116d1a9e3c29175009a28c41e68f2b003a006c00c88e7115200e41eb893b098a31b44b08ba517a222d435389650bca0cbc89593050f7e15ac1ce83b5102213fc1cb8cad07c20f8c0a688250b8a148c7a546a7879a3cac353821492771e143f491748d4f0f5c3c29175009a007400d80191276256c353894b061629024a5cf3b0032252c5f0873b02de064434446a78f0a45d400d801d003226e4482881107c20f8c3c29175003a006c00c805b079a3cac1ac86a70152191c89b46a78f0a45d4408801d0036006402d83cd1e560d640268a3111ce22a401c87ab12c2257c45b8b31189e199c3348623163e1fd408486a693730f5c58e8089068e4c3a49dc78522ea0f5c1e68f2b003a006c00c8039163a0224636896117a2300c49d890514820e94825834517660c2c1a483672666016c845829f116e3f0c32387f1015124ee1e68f2b18da25845e8878522ea01341eb801d0036006440883e107c624ec4dc894b8036006479d813f02de01bc1e08e1092770f34795878522ea20441a98c6d12be313c4b088b517a20134518801b003a006402488e7115200e404489d10152188c412893b073a0ed41db8397195a05342f485c909ea1efa49dc019003600741e68f2b0f0a45d40268a3118da25845e88c0312763cec47388a90f8625cc2f585e90e4632b43988c1708a124ee47388a9191e016c1d98b250bd617a4183829f195920be3128e6b0b1a10c426b4785879a3cac636895f173a1e1400e801b00322c740448c5b0fb6335c4ae4785803a006c00c861b0c2a307a323c01b003a0064024808913a21af40f386d70cbe242231ac85f12d233ea1e6c3cd0aa6191a1e6c01b003a006431a83cd003a006c00c8635105e252c3788043009216b43f59175098e15043c2893b221626246c59001202d18d63c2893b22c6006c00e8019105e252c4b286350b66422c5a89175009a28c42ed89028c6b006c00e801912ca0124021882f12961bc43c2893b08da131c31a854102161fac51891750bb640148854647905e252c00d801d0032012458e80891702169c08586470b4120be417855322c6321c84587eb22ea1e145a8893a88870b942214c87905e320e2d88c10920718446be482f8de6006c00e801912ca20bc48484530f0a24ec02480890fda1fac2629175260231ec481810b03921afc14389051e8e321a63dcd2b221520be25186e5105e35b479d482f8036007400c80490c6a042c5188965105e179480b482f8036007400c90170036007400c8965009218d43c2893b01521b941d9882f0cca2dc40f38203254610f4222900c905f1e1449d801d0036006447388a9007220bc63d478586d21e1263dc7eb22e91e1600e801b0f09095e1f2834b05ca095a323c7eb0c8d31b600e801b00321eac5848c6b86b23196185895c8d77007400d80190d75311e037827d1fb9307e8b1855b12052fce5f98a3b02160724860936094771d5451d4bf397e630461b98c4897e7154c08e4bc98aa624363f5811c825716c4486411d97922b4a08cc5a900a20db408e8119025601225a6cac70bde2bfa580d0b115460bb45474a3981ae15b2510cf030fad28361ce832e8a770dbc69c4047961e126411d86d70a7641447428047081a28347dc49f19b0e1e9a462c4d10ebe1c2a387ca2f009a291a367cbd1174a0cbc3df856b0542060c27f8cad0ffe018441c88c5128a27c451080dd06021b3c38788b69443003405a903708b127c65d2856b09fe22d422984470e661b3c06e80b5016622dc3808f4a8d9f2e942b584ff1e261b3c59d49e5801a02cc7a585c50a46135a48cc61b0c222a440268a8491f73acc4c4488192b201344ab4681a67e19522cccf3f14b10a1e1b780248063185466040259232212436c8dab0fd61fb40128031050e166473384a71b6a169c02988810c2a295c3408a989103298c55281db16022f6a2ccc55b0b31206e13683848fbb0e84440468190921fb401286d912322f6c4be880b12ee23bc1d283df0fd60a1c6d58db50b4e014c34081db1752108c16d8c85150e2d3c53f4681958e2b1454a8a3914a62f6c1ef83a503b625f44058423047635422ccc7eb050e1fb401891b91092246401285991eee279430d89f08b331fb43f580312372246414386810c362a945ed8bd111221662340c0250fda1fac01891b912320a1c56a8a9714aa3d041a89217150516663f5802500620a1c30d8a63154a33c490b8a90850f00c401287ed0fd636ac48c8849228a399c2c485a70b320a1c25387bf12ee36c447786810c2a31fc1de856a8d032aec5558ad715b623ec229865f01961a1c101831c894f2bfc30a8ade850f256430a8956806321243f680250db236ac48c8031050e2b1455c8db514a6076c32a891317a2166451042878db2212448c8dab0fd60094018828715aa36d42d38a63077a129a143c6d9109224646d587ed004a00c43408287174a23bc48989770caa194c3df84fb0fba3c1c6da8fb68fbb1b6442489191b561fb401280310d0223bc4bb87c305420e745d289131d2623ac4518b9d228a0c6c40d8db50b32)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1b741eb86bd0d7237ac552839f05ce216c5d688a111060e1465b843304c6080c56382010ad12e5e11d86dd26a52e0611d86dd16c30d8451e9168966b0d9c8bc4b23804619ca3cdc6f306ae04b42b38a47141e273c3f6913f06d22bfc55b80530f7231fc1d981db0f362bac59a8af308f62c8c03588af122a25dc72b842720fa20c46cc82b9104a21e4618406b8d8e01aa59ac1d5190a2be416d8ce71ffa109a3cdc6f306d204b489f80530f3608442b44b238fda2bfc2aa8b968f3709843cd868e963b0a143468a311d5e432a070c137027202c40704a418ee61dd400c40a9812e02a2518c71d0a6e1c7a512c7831ca128762ae855b0a131c74390850909cd28468ed8c5a9373157c2ae808e932b0fec85049658bb62b824aec5db169d24be48a891311de2f444978fd5065d256e1cc8395038210424a5c8310ca6055446bc51911ad05d678a8174928f29bc80a8a569277100c2008018891301b42b5844f01ae033c2444909850a0e62482c76907e21f62473c5df0e2f3e7c70544658ab2155c047846519e5087e347868d043e119c03a45638dae41fa049c5091d861c5a048c5630ac2023e04780930122006238bc7170d6d10fe0ea8a910dba1dbc57e87ef0e761c6c1a98fbd0d6e48b411a843f120a242403988c104a245bc473849c92131b743f7873b0ede1c6c7de86b7046a241411181d515222bf41a98075188e2a941768b34920b01c49888ec291cf2b5439d871b15fa01d48d385050a06399c69184c291831dbc038873d0f3e140c50048a98ef61de400c4493892632c2408cae91d2223023f8cbb513c11e1654b82ed15051aee1b18eb68d4f1ddc7854647976a27a231fc74b182d15ee7dd8b87209912363128c551f7504662468118898b081c0058033060e060c7944451880a101c88680188883228c4b843cd8dde4e62023d051008e08ec5878b61038a0d0a185c6cb0f4d096e38085c284ab18fc31e8018844b00f401f90ef13c5084e3eb82c70fb507b63128d4c83cf101c00c41a99bca15ec10940a981321042044c45314a1016e1b2831a8093296c5798acd16a22a22021c56d157500e65ce88a320dd007633984410d79006e2fb872b0f7d006600d801d0032012404481e708a2089405480430d4e07b43c29175003a006c00c805b079a3cac3d5896b101625846018ccf113e0be401c81a904aa20444829333073e349445b830901661fc20d4c01b003a00640d489650aa6458a12ac95f1662010c1e68f2b0d4e4204114822b237e313c3c29175003a006c00c804d1462239c45490950212285401b404383ce11441e68f2b18da1ba44b5880b03ce114479d821d03da006c00e80190d4e010c044825d04b60db416d8f8b2115089636b86bc83db0f34795801d003600641a98c6a83cf1e148ba83cd1e56007400d80191276131463681ed03ce0d4c63241e78f0a45d40268a31127613141e68f2b18da25845e88e0b0d4e0f34795893b098a31b43c29175009a28c48988019003600740f6896b1016257c59889671252258402488e7115200e4044872f220e1c9440e8cad167a079c43d89d10d7602a432e8225074a1ef4482881104aa0bbc98342558cba251c43288b50416441445b82f1167610ac21686b10d56170c115852b0ed9089620f82df1be20aec35641ed92c2300c5e8835900b60ecc59281b39fc622da0d4c78522ea013451885db0f0a45d40268a31079a3cac353801d0036006447388a900722c7404481a903662574408890506162ecc1ac805b073e34543d580db12c225ac5d28c03116a22dc094880b0ad64ccc66785c3085e07b427889948367007400c801b03662414176878522ea013451883cd1e560d4c0d486a711ce22a401c87ab12c2257c5d28bd1116a22dc598856b04aa17142e18647085e399426584f1015207cc32e86651d2e11440f3828d0e823c7a0d9c3cd1e560d4c0d4878522ea0134518801d00360064454803906ee06cc02d82f105de34543d580cb12c225a45d28bd1116a2ff42b582250b8a170c4848177085a114c50e87fb1676215441c880f02aa037402781cf035604da0d9c01d03663cec1e68f2b06a606a400d80191a2a1eac065896117a20894484903712b60f0c8f38d132115089679d821d0b2e4ca418f41b3879a3cac49d8cab098906a63c29175079a3cac353801d003600640218b1d03522574408890506160d6402d839f144a34543d5908b019625ac1b3880b142205020d4c01b003a00643c29175009a28c41e68f2b0d4e239c45483531a2a1eac4b0895f174a2cc42b581a9120a329c1768e65036602c445b8647085e02a43098b2283530f3479583530f5625ac405895f166225846018d150196006c00e80191296256c35383771372108420f817d03520894668843d1e760f0c52042258f0a45d40268a31079a3cac5d2856b116a0d4c353801d0036006447388a900722e041128cad103a21444128d3f1c3610b450e4b818f0a45d40268613146126e61bb83cd1e560d4c3d5896b101634540658b810f0a45d40268a31079a3cac1a98d1503061eac4b0895f1662252c353801d0036006447388a9007226e4309822497030e7435383af05323cec2128a41a3ce076c8454225974a15ac45a844b09e2172469f80b3035e215442987f9163e2874112833093730d4c68a81830f5625845d2856b12be) (q (ReplayFast.packedGroup 6 0x1fb45518a9d154a356454d865d134e287c4f38d870b6216b45278a9300a6186c363847b180a35243b4867d18a634b42c98c2301fa088c5c18a670de60da4035467d92ee005c30d89850cfa3e426c7c5a31b0d36362a98d589b0f1bcc6a14d59952a042c54c87eb154a356452785db0c2a076c80a865514ce24546bac8ef0561356685587eb154a2a740858a9515322a6c54b8d59152616cc6ba8d4514f935d654e8a9502162a643f58aa50c4a316c97f8aa51536269c50f8d049ab3189468e85e525fd35562d887b893cb155408548db8fd626d2256d2db095911ae2358aa4889f14ac15d88248107159c143810b01062a62158c5db0ad611142b689a7143e1fb45518287153a020c5498453089e2a6c37292a3153e0ac47718db5149e076c32a8911173a37fc66342b18bb623e46298bd1116a24546d787c30f7e171432a82a10166068c8ca40838fda2a8c25185df134e287c1438a9d010623ac5d288ef1146244c4bb8daf0b86194c3e187bf09ea14641508f9481071fb455185df0ad61bc42518083056225c44bd88a31b16170c32993b7085a146445fc459117e1522158ca9b1546177c88940838fda2a8c2ef856b00da159c25189a7143e39dc22688db1b7644ac6cc8cad10a20f4404188b51226260c15887eb1f7e2a92041c5c50b8627940aa808309ad236e54a85e512ee25c44bd88ef1146362c036856b08a611546a685c50b8602cc0bb84d90ca6055428c854911b6215a6a6c615198f1fac55246298c52085c2ac401ba256006c65692d520f61f62612d079248a2cfa40dc62120e219522b9c1830ae51b3e5d286cf00d90fae17687f90fea20a41f5881a97ef12942b54899913215b259cc02b16712fae76e8bea886f0d2c21b47b58fa61ed25e7c7bb1a9918c62b3863096d70b945fb49ed8f7627b2500c5891ab1162e015858a896f2d4425b49f18bde27c2452c3231149264e0119158918b199446243d58ab62daa053c781014d0b3616693ce82df05941ea416782de059a4b7c76f14011b7e3c0871a82df4d1c04840eb809a3a2a047c0eb011d05860b0808e82cb059404741238246023a071c0e3011d039e073808e81cb0394047416b82d6023a064c0c9011d030e061808e8183030404740c7818e023a057c0af011d0086010816e803f007c0b74127803e049a2afc9b90abe30922d0c4910b5216822cdc7391461157e4dc855f009a04942cd83ff192e07fc86a8e128b37166c4dc8553023e1b7c4b79317149e299c54a80d91a2a154c54a804d0bb62a624b7c125023e26e467f89b90aa60f5c202916512de296c5258359009a295c17389db14a61eac2ed896112d63bb460188b71016366c65b496f809a25bc75e8a6f06ba2f3c3f48a7892df013453583590fd235522cdc59b1372154c08f86df12de04942ae855f14be2b0c53b89931aea2a824c9c04d06460ffc4c98cc69aeb0d5c06c804d15ba0e7c173830911162ec44ce496f92de122226cc5db09b10c1604c80950c860c1258bc051162d35be69a8a529adb2b7c3088ad29acf3dec57f4d1b9a3629926b0c1db14c1357e6498aaa9ab3497492c858f192604145284d55958a2aec54a8bcf14a515662ac8557011d354631291409a9b412c93647499eae43620bfc17f030e19520b3c5570c0237943a4816704f628c42734d4181e2484a21bc43721012ce62e285c302ee10b459c4d3f868205240a390df01de077a0c0c1810766391269ec36b18e3047c63889b89a77076432c4d398b4607da691c8a90d7d346e1f28a7a9a07292c5a88a6c923324645414cf38f7e1f0c956895919ba475a678c55503912d1e1b98daa8393042c0e483731302042c2ad86e1168d07262ad87ed19da33c402681c926d64d844f6897712e22e7491a865f0e4a33cc6818eab1529340e681909f14d9340e5ce88ef1e36186c6404cf394a6293c7448a4a99e301340e4933699db0a1c0854cd986d236aa585c36f1615126624c86b699af19646b78bba891302244dc836b111903e6711910e81131fac2a980f91372156c2ae81e50fda12243aa808914a62b1c6438d5f158902260f287ed09121d5409a808914c233262539014826b298c09a8c29193502260f287ed0912022430a8947a13e295a044c7ed03ca12243aa894719920224372915899931fb4302875511d62e9447788a3122625dc2e185c50caa49ec59287c3099605340e68723073a432c0cf83991c5207f43728b7289131d5450b89df133e292c5378a6b14d229ec53c86151a6a245448988ef17a212241da87c28113326c2b5808914b1331e1cd90c707292cde2ad855f13722cdc8b99297218e37e20c6c18d2406299265fca61151e29e4562934515452cde4dc8b3714391e263c38789003125964b28ac6997308d465c4ca789a24532651c47b1fe2324a3d8d1cb0f61321e30a8aba98f7176c63d4c8587be2a62636cfbb14d9048655282e714f50116090804498d71b9c65f40898112294a632c62513f123ee47d89f898ab29b4737861b009a29ea623cc331371307e076875786c60c6a074c0e9011d0cb63ab832c8a1712e4285453d8a7a190a476c61b01fa23b25d9c7391d5122861b98d6a8ad314e40e3801888671b7411d8b9706920da4219834701fa2bf435e86b908de22a4092907515a910ce5c08b9706d22bf41b38aeb14f6075457c865f0476) (ReplayFast.packedGroup 6 0x3fd20d2c4a3034a365449780890f7622044cb849b12ae06946ca81f70b46364c711836f0fd635cc4ac898322152d0687487c2925f06948558d94910322043dd849b12ae06946ca84a30b4616ac6c98d7b1c46076c46d8d7d06ca24bc32a86151b4122060d28d95215607dc6be87bb0936255c0d28d951af6154c8888d92893705d408581a50aa636520d2c7bb1b8e1eec0d28997059611ec1bd803718a6261462d8da0834b0b2c23d87bb034a35f41b28cf112ae00dc2ef8b5711f2076c6b98d7b0296364a1bdc61b0c2222020d2c2cb08f61eec3f589590c3633c425d895681cf039c0a3417f8c22177c4b0895f12d22f446278d8b0f860a8445a858f02fe195498d88b70b8a069405c8cad06f6464a165cdd502eb1eec0ba93890596265c24d89591682255c2ef910b13062f4464782871af92d063dd817519e24e22504cb4112e1126e3dd817507ab1fac9c441758f760b2c4cb8b0912be2e740ba895918be0f545048d9482eb33cc1bb87bb0596265c58489691b16257c6278961116a2f44657804d12ae177c3e1931b05420edc24d8d950c22421c32a85c5000205d224dc7bb009a255c6f982cb132e2c244b08bd10bbe1f0c6798d3d11520e743078fcd093537ce67987bb009a255c2ef82cb132e2c244b08bd10f860edc1ce8d3d115225a46c588b50ca619540e98df30937006424d8df78dba1ada6f9ccaf05660b446cd814d0a32171a679c7bb0596265c584895f173a25845e88353244e33cc2ef88809a7b1eec16589971a7a36545848df312b20f545044df38eee2d4a69ecb0912be2e744b088b517a21eec62f8959009a255c2ef8611244e1f0c2e28403073a41aa1eac6150bbe257c4b48bf5173a362c6d78eeb07a933ce3dd82cb132e368c17683ef0d2e1eac4b0895f17a22cc481f8cf287ab32bc71683d499e72fb43ed8caf0c42366c02a8f931a7a33ca6d1ca9f1a7b1c9454d4cf394062532657c72f0e562b92165c2cb00d118b620384050c5a00625aecbd118b92d2e36e934887ab084c6cd42cb91520f546ca8125059630546be42cb8f760b2c9c483d51b2a32ac2ef8a098ab6255a165c3d51b2a0b2c2518d3d004a02221eaca09004a1b643dd877712b21d6c16584a30c3634044c18bd119e6177c1ea895694131eec3bb89590b1222a43ad82cb271237cc3658e028c5b1de403442cb85962ab225dc5df205a1632165c2cb23063652165c0690eee1eec4ac875b0e460b2c0d081c506d24e241b08d7d06ce35ec1a487ab1956257c4b48501173a2ff43ec87d707ae0f9c3168caf1b3603f45a542cb838a0da411d9129003222a450487ef0c86368a0e2c23b22521b6c6f78c67038a006445482cb21862d7425d879e9be737cc3d58df7023630541ac8d7c9bef0d746bd4df392be2e748db87d693b34e944ec4dd595c61c945764dc799e2255a6e0c5531b2500961b280249b5734c46314da78bca1b3a6d0c7eb12b119b6177866c98e30d9c6384b13962626e26cdcd9b15ca1cc48c44d9b8e5a1c94890462f8c5e44b26cacacf0e4a2b2a6c9cac10e4a2af2556cab10e4a2ab26c6c7551a3935f681e8a709af729743928a58935326a43d54c7d92ee25c45fa8b9d0f5631f43ed4d759aea06fc00f4d75818a06fc0104cd38ca6195427d8cd2987330e43b390889a9b1d9c5c9462b8c56451a6a1c56d0ad63c4c8054b6788de00da4c0c36b1301236e06c80f88aeb244c69a446b86d2011a158c5a71a8501ae0358575149e2d1c15885b311b50ac63f68aa300d61b642358a9505621a5c50f8a9311b604b42d58a971aea2a6c6a687eb12ee25c44bd9117154a23bc6298d8b18362f9430d83e716cd35d63f68aa308d62a54229908f11de25dc6a6c7ed15460ac4035828724f5236e52785758fda2a8c2358a95056201ac143937d14cd11ae3f6806b0aea293c6a68a6705622a8c93c81db191e25ec4be8d8b1016395c46d85a30caa2a5c30d861108d5236e66c88da9ab3080c7c34d4d86de00940354cc786ca0cfc5c181c51cf5204e0e2812685630ac454a87ed1546177c2aa8a988aeb228403542b18ace1fb493640838c4246aa035c06b056215d40858a99152a269c50f89e70fda353455185e5010604b448e87eb154a27a43678982810715d40858a99152a1fb455185e50562353452790150106299a158c57502162a6454a87ed1546179440987eb154a185415888eb174a23bc5ce891312ee1f6c6ac865490272a4c2ba8a9502162a643f68aa30bca01ac3728813153a299c93d80f912ee03646298a4f196a0dac1948a96902715d454a810b153201ac54e8a7d0bb6331c5338c3506961fb4551927926f2204c6bf4d59882a0cba663ccc70aea2a5453e810b153218548858d751309204e332820317662a7a2bac5750aa62a5a2bac57510260dcc5278a7d16a22a940268a990c2235f42ef9372902715d403586ed153a25d45498bcd152e1fac55289b518b115d603586ed24e20da489f87eb0b462a5c552861b153a2a4c23d806b10262a7c39c85750d19204e6ff898518a634b42c9881317f12d5e2ef812a80d71fac035412b8c2235ec65a406b80d636345528d5916ae2a4c53e8a9702562d445274b579b1a2a5c552861b00d629f454e8a9b0cba269c50f86c708f635246c98c531a5a164c7c28b569b272a946c68a970c364a2c035cd8d152e))) (q (ReplayFast.packedGroup 6 0x13a44f286e119e23ef411a809089d3269402681b310963cdc6308ad50f762d342d88a6309d201343cd4b918f762e6a4d2c1b317a20ea43dd87eb1735212e6018bd10dda1ee41a490231af22dfa2bfc68f040615fa402c08102ad17ae3aa8d768367227c5e882e7164a0f7c39192c304c632bc337808b0bd626940d98e73157d06ce2aa85530de60b9c5e88c8f164a1c8c44f83df2586098c657866f01162694620817b0a023d143e98e2d18021eec17c83771cce2e644fc89851316314c696880b036634f489f8f5f274611ec363912f0cba1aac2c98d49172227dc52b8103167d06ce6578bd1164a0b9c60183a9100a0d240d9480593f2262c405898518a6212c5e88b25113e0f7c9618caf0bd60ea46738c8f188205ec28082e71e8a38b460182f906ee35549b7880523f62eec78c84c51eea21d2657cbd1164a0b9c44f83df1e8a323c2808e2d188205ec6018caf171a20845bf92c310ce390a657cbd1191e2c9439185eb06ae0d2c1a4889f07be31040bd850125860b9c7a283a90f761bcc7228caf1aaa2a02657c329127e355455e8755195e042a722d0af12861ccc7d2870310b532be5879051195e10e47504e4383d20832716c5eb144e1a2c463c555145d1a2e5e88f748bd72f4481044f18cee3eb222cc5eb00cd10be21785c30b1a13c4345852108b2231c2424e2996e21e4434884390d6d3886180856c9c370e745cd44d98c2e1362708c6631c1b0bcc5d64b9b97361f0c57f4e09804614da701c5b301a935463eb8d510fb137ce1118fe0923f1cbc48f92d29aa3354447f4dd59c862ae26e3c0ad01323aba06ac56b088a194c06a858c9b832c343a08fed0d1a3abc231845f013202b429b4da394c62b5454884b7209136864d28af29b371fb457f8ac715aa291c4e78a0f15e6042c5708cb51b4e23e2556c7ed15fe2b1c5d28bd11e362f6c53d806b228a2b841978aad00d93656065805a9687155c2ac82850a6e28c46ca471f8ab20a145a189088a6f1c7438f853709cd365672983fb872a0ff41fd80189b271ebc2e14d7d820603fc5904d7b8ad611146574d6b813202543218d6888a311448b44d4d927e298269ec36b1aa933ce7b183148d3f30045d2869f0d0932be369868c955b032c5564c618b46156c7114aad873a016a4d2c76f0e3926662268684932f1e94362843f15e524be315882520f63ed246dc0df00164e9a313c555228915163088f39210d0ee62ef83b88a87184c2ee85430ca510063aa87c287ab177c68942d985b2486a1bdca5701b22aea0d2c263073105d649f837302ea29fc5438a8b0cbe35ac54486c70fd62a443ae8c0521562a0a0bac5b106d63122045c7bb01164e240ba8d7b034a24fc556417582ea364c2a987bb01164e240ba8d93034a2ab43f589591b2a2d4489f899682eb069455687bb01164e241ea85a706f625640ba85670216255c2f286f111b618540ed8d7d0caa30ec7c7891087ab1eec1bd895901164e240ba85670216255c2f28d950c4a236c0ed8b511afa19544cb891306ca35ca1bdc7bb01160f52165c6270206163a045c7bb0a8a256402689570bbe24bc0d28aad18c232bc6558d7d133235ec165808b06f626944cb86110c2e184c5848d951b36258403c807d0d9e3702045c2cb0f7615144ac804d12ae177c6558d7d133235ec1b681a5155a014437a808b27860ffc3d892270a9a25dc2638c5308de124401b8d9481171eec2a28959009a255c2ef8cab1afa26646bd836d05960694556805121be1bd40ba91b318c232bc4cb808b161210040bf80191b2a153424884c6934b0b2c3dd854512b201344ab85df195635f44cc8d7b034a2ab41bd8997161225845e888b50f86489c1ce8d4f072d0dee1b680510dea4f0c2fc8fef00320d042a681170916131a165c7bb0a8a256402689570bbe32ac6be89991af60db40d28aad00a21bd41658c610b5e16a41bd8d931b2a183c01a8b0919f61f8c4cb89fb14660d0436780fd11f2163a4ccc7bb0a8a256402689570bbe344c30b899886f71eec2a28959009a255c2ef8cab1afa069455686f502ea46cc028836d0b5e16a46c98d95006a0dec5848e79132e368c1ff91ee93331eec2a28959009a255c2ef892f034a3184657835d03b6344c3d5861312d225ac6cd8d8b101601e432d8e331f2924be3dd854512b201341db89570bd61f0c4bb8bf50f560b2c49786c5034a2ab43dd854512b201341db89570bd61f0c37a897b1b160d241a9835d132e35ec9e181d90caa183c74890bb023e16843d8492f8f7615144ac804d076e255c2f58bd48a8b0b2c2a2895f173a446c4b08bd1195e36448a4892e8a8b15146c98cd51af6069455687bb0f4e1eac58486c306920d644cb80511afa17e46a589b91b2915160d28aad0f560d241ae83591af635f42d789a500a203c4872901a834b15143dd8959094605d40d2938913b21e9c4af8b9d22920b2c3dd81a5271215144ac895f173a446c251817513b246cc4b389291a9a25845e88caf125f4b746cd45458f7601344ab84a302ea06949c489d9059646cc6308caf0bbe1e9c4b0896712d205fc5e889291b1636543e192d726360edc2a286cf23fa364a2a2c7bb034a4e24251817513b21e9c4b48d8b12ce24a44b08ba50bbe0b2c8d98caf0b0a26642a286171b361aac5fb8dc08d571ac416286aa91030d8c7fa449b86da) (q (ReplayFast.packedGroup 6 0x1560fb84f1148609cc515807700f2015c03d805500b206cc4ea809f147e028405285bd08d2335c2ef865714362454489812b11de2f44511913f144e1f0c4ce8631073a365450b41f784e628ac04f8a3f0366284c14f810b145e07dc5238625144e13c452185e500ee01e402b807b00aa01644ea80a1014a30b40958915144623bc62986f70b660144847824d0b190a7e2788a4304e628ac03b807900ae01ec02a80590366275404f8a3f0142231c49f8b57144509ce04f8a3f04e61fb45214273813e28fc139836f142e0da450d82e506e6284c1a483b3053e22bc4438c8d07e109ce04f8a3f04e60cb63798bcc84e706cc04f8a3f144e042c51785db2636245448987ed11de2f44521806d065e323c065839d1392285a0d9c09f147e06cc1438a168367027c51f81b314360e9c515832d07760f5c93a41b3865a0e9c51584f11486027c51f80a107ca0d2c8bf8505115a22ac08281b3173a284c50f8fbb114209ca282c34b16d50e9e19684f11486027c51f86e10a0a2e8c50b83b3074e156c51745059486027c51f85ab0b46284c5138287213e285a278c09f0fda28fa1ddc0a1014a11a44a88c1a865b291c0fbc09f0fd628fa04fc09f0e1e291c19687ab12d2362c3f4931b0bbe290a04fc09f14360cb41f28d5d25e5028e0b08074813f07dc50b832d0146027c05087ab077625a44b5846917fa202c515842507ae42ec509813901b20fc62a98a2687770cb47a641f783ee0cb41dd80a3014202944b4896b1b16202c32c90eb084a0e741eb88810d76289c5158c2d07e111a630883f18c361c3a1ddc32d0f5507de509832d013e02840fb8a33267a032c5ff41f794260cb404f80a103ee03f41c5c84d026d07de5098361065a027c03d807900ee0164050805500ae30544ea921f12d22ff409c80cb06360cb490f896b101607da196c35314360eec523832d052e28da196c3bb148e01341ac8a17065a28ac3f4855314861d541c5432d87761c3c1ac8a170692028405286110cb224546298bf5196a33ec511832d14650eee1ac8a1706a6286c03d807900ee01640508055014a015c1dd8a2b0c36196448a891117ea2e741f989d50f4e1b0c1f843f38fe645a21f8c0a1014a0eec515861b0cb224545fa8359142e0d2467d907f14650eee1a98a1b06ba284c1a483a9911a26e21d3c0a1014a18542ef8f890f850e2e1a4931b122a244c5fa8bd119f61f0c519835b873a2f12196c6ef20fd0ca66a3820f0ab10a7e1d990ea852b302c3d54273a28a28ba0fbc39d21d506165868185065a1d043468fed1b8214148ff8de525d506162348e2682f72bfc8f493c0826b1b243d340fb90d6195206fc91b12e21a0c3e08203073a46ea068ce6701a9033606687ed01be2b1c5a680d1026a07dc53d40df819a304406681f714f61554531879b15221fb457f84b70aa62b52068cc11019b03342b385b118fe298c06f8a7b0fda1e6c0688afe81bf0a1c3f680cd0ace31fc2d68ab70b62298c0ed8af315fe2d5c2aa8ae0819b2b1c06685a70b661fb45318b4d026a29ec143810b1b46399c69a8aad1225033606f80cd12ee1fb457f8b4d191d033655b87b7019a412206fca7b156e33b453d836f158e25943f686f3050e2bcc83f8aeb169e1b1c32e88ef175625dc70d40d19522155425b40cd8f761bb45638b4d019a2a4417283b3191e0d2c4bb8d7f11de482a066c7bb169a2b1c06686ed06d20344194813481a32adc2db812d0daa366a066c7bb0b5a16cc5638b4d0269011e0668047005a38b45e883a905ce408c3e1850109e222da066c22f019a13a457e8c0317a20ea417c87c324c60e9a066cbd120460ea43e18501008e0a7c0168e2d113e0b9c1ef92c3188205ec4108943116e0a7c33b87030e65011e60182e707520c340158dc31c5a227c5e890230f8614040c280cd0cde03443ff90a710ae20e4023835b116e1c0c1c2838b035a02cc06f8156808f38b45e883a90f86408c2808c0305ce0c3401580cd0cde061406890a7045e13a444f8afd008e2a3445b83ef01f5011e11784e915fa281c7168bd107521f0c811850118060b9c186802b019a19bc0c280d1214e32b43918dc30692227c1ef92c3188247d413780b315de02343748b3b038a011c214867281f71c0c96140d1980632dc173889f17a23d1411784e907be2bf2066cc0305ce0ea41868bd10f86061481185010056370c2748e2d116e03441ad80cd140e2b9c813930c81a30b9c45b8bd12046022c37c8c0307520c343e181850a0200ac6e1822f09d238b444f82f901f62b9c4fd8aeb214e489414a8f4503aa0e2c57180b30cd2199c3fd87fd10ae20e443b80d101bf0cbc06f40fb97a20ea43e18185204614040158e2d113e0b9c7eb8fd30ffe208442b883910ee236c13985e517a20eec811889f05ce034c45b8157035a2012068c3f107e603ec0684805a586310440280fa8d171974565467b940e271c590422f97a20ea45ca804d17a20ea43e184e91cc60d64026867b17a238c44db83a90f86408c2808e2d18062dfc14f8cad10a22084433889f045d19ee02684e91c5a227c6018bd107520b9c3458add136e38c481187c31fae339c28085ef167a208440e887b10ee20dc1ac8cb7061219ec46d87a917e244e2274c7eb09d113c614f916d09e113a627481b317a20ea45c845eb89d22f443dd85ea89d3) (ReplayFast.packedGroup 6 0x20921ddc00500aa20021d4c00500aa207a043c00500aa021a1d3c0550ffd0e3602a882080c30154030438b80aa20721b9c05516790ce602a8cac866b001474742f79a5e46a2149cb5114a1087e372874f043d09ce02a80051e1e18942f2902b0fb637fc109862b100223741398c510b1a346447c844d144109ce02a80050cba18942f2869d08fe247c26b87170b861cc443f897b25a9089623d8c5083ef2f3c3df407f800a0bda03ed0cb0a0e3822033c34310260cfa01fcae9158a243c490403da4962a8201dc7210a6a1422004c055000a227c1768b2713c20fbc752903f07ee14ac7408087016e21dc45b8ded071a0a4c3844005800a0024503803b06b20d744ef832913b500ee0028009140e08547d48f98800b0024503800513b60d74033400580fa00ec5078009140e00144ff803f007a257c5988c4f1e8631c44f183e5224901f60048a07000a27fc36e807d13d61eac3d383490d9627ec1ac907f13bd01f60048a070f5600144ff86dd0012281c1ac835313be278c11d8c15278644a493b403b80fa27cc00289ff007601044f5403b80fe00ec4ef807d13e600144ff89ef0012281c3bb86cb13f64e048cc9051013a459c4f187e916a6282c83289e680ff27bc02689f70bb60024503803b13be01f44f9800513fe34a44ed8c7113c60d3c3d68b33044900ee00289ff00fa27cc01d80418dc61254589403b93de01fc00289ff0012281c01d804113d607dc2b588f111a212cc36186cb13f608743bb8059233101fe02685db13ed01f60048a0700fa278c1a9807e83ef00144ff844508a62e9c4fd407f8b1200245038fa91e8501f62c48009140e3d0c42f89690f5627bc1a48009140e00144ff835d06b2276c4ef807d22d227ac8ab8f330f6101f62c48009140e3d0c47e88d1000a27fc01d804116de27ec3658f0c8013002462781f71e8500264238971001227ac0fb89f3000a27fc01f803d00fa278c03f89db1eee277c172834b066a224c4c2827318be283a139c04d0fce27dc62e8a0a80ff00ec01e8bc280fb00144ff827300fa27bc423800913d600144ff803d149226044ed407d801244fc4f5400980121fac507400980aa07dc4f9800513fe1fb4505807f00fa00f44c680410c36164c47c8c5317a224544c28eb91a0200244fd82871b5e277c7eb8b3d07662524673876a80132f443f68a0b1092277c274806b07661f0c313800884e70a1c4ef41f78fda07dc2d185ab13b6282c4f7800513fe0a1c84f89de83ef00144ff87eb050e283c4ef81f7000a27fc01e8615105a33644f14067807600f40ed838a800f1d3471f400584e6277c00389fb000a18fc5054007800e281c01f80410c9100160038a07007e010432487bb000e281c00289f313f6019c1a4835313c6157c3f7406793f60ce44f78007140e00144f9803f00820e9c4f183a9009a0dcc4fb87a90bca259c0338929074a4b5c35989e70cca1d6c8a98b53140618f459b43a9800e3db21d3c33913de001c3dd83a706e61fba1d3c007140e00fc01e87a912ce257c4948b3120d24b5a1b9c04d13ee17940038a0704e6277c361821d0f5625845d28bd10ad620643df4339800e281c0028214853f177c6554273800e281c1ac827317820892139c007140e0014139821513dd09ce0038a0706b200144f9803d0f5625a45fe8a4913b609361b383a8800f09343f5800713f61fb45058a0f000a27cc01f804104e6308c492892d17a2225c6478e3718c2361c4f14273800a27cc01e86c30d8e27ac69b893f06d2276c4f181db07ca1412126c7eb141e001c4fd800513e600fc02089df049a1d74501827318461b1c29d89ea84e71fb45058a0f000a27cc34b803f007a2494496892917a2225c4c3827313ce0c545ed833913ee31844f19357187509ce00289f31372156c91d861513ed093632e800513e600fc02086b51252261c3eb861503ef156c4fb41b39a5a308a004c5df13ed001e003884913bd001e00289f30aa627bc3f68a0b0dda407c84f89da800b001450787eb036609344fb8a070d8a27ec0038a0b007a010401b86110bbe12ec47c907513be2f441a4835b0f85001e00287e9141d00160d9824d13ee07dc01f803d008218942ca88fd10be24a44b48bf91406001450386c513f61ce41394005808200fc12689f7007a18942ca88fd12522fe447c88b517a201fc0048007000a26343f68a0b0bbe170c2e2829f1c161f0c398872f02f2274a14fc24d13ee00f402086250b2a23f449487ed141600fc5fc88f9116a2f444c68372836709344fb803f007a01040d98a0b0c22165447c88fd116a24a461186b10d6627ec332875b14061ce414f437380aa177c70587c30b86171415084f502f2429a14fc71b0bbe45da0d9c1b30fda281a126c24d140e01345078041007a186c2c9885f12d233ec4fd803f11fa24a45fc8a030e7207dc139cfe5171e277a126c69713c907de01f803d00821b0c12689fb184624ac42f81f713ee0134507861b0b2507de0fb8a070de227ac020803f0d8609344fd8c231256217c65a424d83ee1b9450341f78d8606ce5978f9882bb0bbc702412b84762d82052c8b50b890286142827d02ca057426e8074813f025404b83fb12b501ee3f68adc80f3237426b40779232376a02cc69108722dc202bc5f71ce900a602a802900762cfa02ac09f147e06cc02a89e5145d)))) (q (q (ReplayFast.packedGroup 6 0x251c48c86f313ca0a1c62a84e91122260c71b926b04461d6c7de8dbd19e1251e2aa86d5021524ae1f8892e8feb275c35847b38546379213cc7a105d20bac3428011259905c63008de50bf60f140b882788cfb18046f285fb04f638222bac6f50a9e13222a5c367022e0d0a122c24526261dd438e42a987be4372077c0ef032e391a073c38d10f902ae02883670a9601d4055845d04be08cc08b80e684bf0974154825e8a9711842a584c88293397c34d8643037a0522221c6151cd206ce2a98aba81ab0ed471989728113063c4ca407b91de314c06a405b8f4a01ec044875500b502260448c8314ad02260d98a6f050e06cc537808901a32c2c2ac408995b206cc537812d26c6014c1b78575088634e4564894715be11ec0448ad70d8e19744db86f30fd617e40668e67011e30146a48cc70ed20342221c4430aa62b220d9c553159206cc56c86d508872a143f687eb096e2b7a0d9c5531592022456b865d136e1fb43f58adf019a399c22183b3150a3ab41b483d707ce15d419f86c708f63524068c223036619f202dc05b14de034455d87ed0de61fac56f80cd0766323c4bd897d1b16202c77e8a5703b6395c47f8369179a399c32a45758f4a2aac6e68d8080b7034455d8d3901a22aec9b18aab06de022456b8ac90fda1bcc3f5828715be35540668e6715b2295c0ed84b70d8e11ec66086551ab62a140358915073a34b402d8df3184503464a38adf0aea295c37987eb0f662b641438a6f191e25dc4bd88ef18a6362c3fa8aab0b66010406847f5928e2b7c3d98ad9050e29bc647897711de02245a78ad68f671fac379894715be15d452b808915ae1ecc55587f514de36d45648e671a391fd62298db7191d1ece2ba893f14ad03460688ac88aeb15d44a38ade8aeb1fac3d98a6f0fea2aac5f785a71cce0dbc6b985748feb1ecc537808915ae26dc3f58287019a2b6432e8a190d8e2c6c3988975122a244c4888d2d17a22e7461c892b0fea45243ec876907e125d650c87310d8e197458d81db08a634d479189750ad5286e7d987d892eb23ac4778b9d12ee1fcc3fa9118928f1e9403d47b38f4a1ecc03d8ade8d4316ac8d242578eb641520c0c36912e9022604487eb0199022612b808915761bb43f68adf0fa6060480f8ac90eaa399c6478971173a2f9410986a08303022455d87ed128e2b7a044c6ed0fda2b7c6938a5701120da437d8bcd14de2b241d98ead07ae33fc2ac40898302349c3f68adf0112095e4248a6e8113295c54289b705f2110c0448ac883031fb456f89b7127e295c50d8a6f06ae287c54288ff05ca095c0c08d5906f5287e50d8a6f127e295c3f68adf227e427c55d4a1b927e295c37687ed15be1f4c1b793631a6e2f143aa8e67073a285e0ed8d5a8797026404a86428337066c1e5831a942b0fdc436822c923f2df4627891e8f471e8c3474a13916a23e2425c26d04d6212a507c3d718b1282e142855893e727cc26b4a0787a20ce2453c0f11bca1f3c45341a983521562453c36d114d19ce2ab867294071e0c39049ff96a229622cccad70b322a1a4fdcd0314c9051e078836d0b5e0144873814693ef18043a8846125d927ce45c846893df15642a98241003927ae078939493b7276c2ac498788ce261a4f3c75b20a1278e8858d312071277e3f58bf293b708d459149d58b7a2b4c6b69239006e1ddc2379198880b1ba437d41e7880a079a4e9c6e71e3927266408a7a934b34d452c49a1884a0a6433f498d8b5e161a4c0c9810031001e10e8361000e43224c3c74d0d2926061fe813e92cb022c3df495195fa2bac1f68af2929b047c5228e60929300f45d6492f8e5a1cac19c492d95a249a4308804d15b924ae00b912b067124864af8c4f12ce24a448fd1710b2103566c580d492374a8c57b407980c201e247ecd5f15b10a4e1498aa891b7141442b48d587624dea468ce1d157d1a2e3458acc918f125419c467b87e20ce20aeca6d14de44bc5344005800a057202ac0550cf5225e02a90a6911b001402a8da690d7001402a8d7c90cf001402a8cd290c7001402a892e909b01540028d4287d7001402a83ea909701540028ca6889f0154002844e8cfb0154002867c908f01540028c24905f001402a8b38886f001402a84368303015400281808d9f001402a86ce8037001402a801a898b01542624479800a015423c458b800a01542c54829800a0154510482580aa0014417464f800a01543274821800a01548044257800a015412b444380aa0014221481f80aa494240ec055000a32520c5c00500aa062a094c055000a04a211bc055046d147602a851c90330014746481380aa3b12402c0051a0d2006002805510c51ffe0028e9a86eb015400283748ffb015400293428ff7015400293248ff3015477f41d1800a07423fac00500aa4b523f9c055000a4b7a3dbc055000a25323d8c00500aa3a5a3cdc005204d1cce002805520f51c3e02a8d048e13001402a8ca08cff015433f470380aa00146fe46ef800a015473546b5800a015446a46b3800a01544d044b1800a12c20a1c05502851ac602a8a148d230154765467780aa001474e466780aa00145f54649800a01547774593800a0154740453b800a01547974011800a0042282c0050ff513c600287f4896700143fc4495800a2cea234c00500aa2c7a1fbc00500aa20a21f8c055000a) (q (ReplayFast.packedGroup 6 0x2ee2024c049130a23bc4c182250bde15ac37285ef17a231ca024c0cd0c2a08942f78179009215ac22292a31b650126024822502f2033430a85670bde1b4c3eb875b1d3e1ae4237805903f602bc3918d7a815f033430a82130fae1f6c2f78e0b11ce2cac4bb89710a4a228c2e281ad08d2214c05789e10ada0976059817702a902be3ad8697019a18544d18a7f150612642b58709015e111c143870709e23f645324179819a18542f788eb11de228c4bb87bf0f860a842e281790e46170c27a84cb0fb61f5c10981ad0eb61bf4292871b2311089602480cd0ace0974139805b228a26d460d82ff044a40a217fc55b155108962f7804904e6016c2dd822482af055c17dc85308d109ce12e80cd0bde1854952825f169e2e94477891312ee303432a425fa21629fa12ec5ef13062f44112822100b508962b387c3021645141439278844317bc066898317a2259437c87c30f7e0a8445a898511de18542e185c509ea05e41128b4f076629a41438220844b26ec44b42218bde033430a89891b1626144778b4f13562abc69a870f14a242ac55441e38bde26144c1898911de362c5e581b98caa076c446404983c6012449f81b883c7159c110914500b6012406690ab03c5088602480cd0ace01ac2f589830442089430a855b00b508964f480cc84430124066902112ee23bc2b385eb1306244c47c82f90dee17bc31389e1265e380c54140498ace033449f80490216156c14389fa8093016c49f80cd0bde012430a8a4b14ca302469a4049819a016c49f82210dee0a1c5d1836f0b4e17bc024822510d2442a112c9a3150e2a0c3878272844303342f793850442097402d8615044a293453281db06de0d6c6ad425d8ab621244fd4225a70a17bc30a910b130626245e88d8b065e34d41ce84bf1495088606681b90ab6016c0f1c2f90bde323c5048fa283730be406685ef191e427c7d18971037229520c9c7ed004904be0c981e280f7134c266826b118d00960128d4d0fd6088403d828714f22b142358755199101ee1108ac5025e2b4c08587eb094e1d5402d822515d200943788aff04b201ec0328c1b01fa30fc6b3412f8442042c3f584a70eaa2b14012812f202a3532097c0250b4e1bc453c8c3b1b6a18ea03dc9891b1626140128221158a01ec32a85b3025e298212cc8f918a62e944c2856b0ada1134414407b930a01ec4c4416582ca0e5a0f6c983116a261447785e70ada05dc2e2409b8c56084c23440538ad623ac5ce8c4f114618ac109904d0b8a02dc28e402583da097c0ea8af1004a0cec55a8221158a089457487eb0eaa129c68e90ab15a500961108ac50fd6097c112890f156a2ba457f89cb14c2014c0128a7901b215bc47588f111ea2df4403880b0daa2bc412e8f110cba1b1c17482eb0406082417f82fb0136088c61186ad08ea1da4278847910f6073c1f482df0839026e1b4833f04b20f5c04d403f84664672012c25f004a097c1b2822120660cec55a822115e2089457486c70cba00fa0f6c25f0daa1bac12f822527661fac19d805b156a2ba457f8af123d21b1c0f6848915a51bae12f8369044a4ecc57b8221158a1fac4878ab515d22bfc3758af123d21b1c34f89251306450c1118bd9067d1bae012825e807f080c3aa803e8b5b2b143aa8b4e8677097c11082250393042c0ea81c884bf08843f5833b1476088419d825f228a0a1c65f433b86762ad41108ac5044a2ba43f585ab15a646e42d68af1021636322d6c33b0b5608841128ac5121e1b843f58aff151e0a1c53c82e50b5a36e423787b48b5b0884562822519e24ecc3aa93688677277c5a3825f951e1fac110810b00b60894562890f18f62bfa12ec221158a08945748af10cba3e72110c25d1906168c3f5822117e509761108c83121908861108d8f15a5088619d8af1044a361c2d687eb15fe162495e8c8300a61bcc11082230dd508861b4858900ce097c12e822117063f441eb88ec8dd70cec578822515d2361c2d68ab50d8e1fac57f861b0cba328a35ec73306710cee36a833a8b6f233c1e7c3f125d10cee6418bc8856336ac7524225879e15543f582250676047437286fb0fd6089419d811d0dca4d543f5805b15fe0cec569822514c229e46798aa3079e047415891b915e248e462989850c8a2bdc39c8b42879f1fac19d8225023a298437291b905622b142db8c3b14f240542358754844b1b9435e8a8f1a7a4d543f5833b158a2b4c1588ab523722bfc578810b079e3164787805b0eaa23e462983df07d20f9c11288b5122a11a42e288531f0641da35ec7eb0dca0cec8dc8aff15a60ac455a832307ca212453c8c5b0f6a31644c2846f15e2224c89186bc88d71fac57f891b15890cee37287eb21562984235863b06d22f34562810b0eaa129c69a9015122a29e4477833a8c771fac4ef85a3021628ea235c7eb2156212423589df0b4632fc8a28a3a856318ec37582b10c76169c49f89de8c7718ec3f59385023918ee1b487eb0c7624745308aff131e2b148dc884914f240543aa891ba28a4d7c035463b944224745788ad30fd62bfc6b08a230b5a042c562863b143e245448888ef173a15ac32284451235288e6a28a21927e243250fc4650ea928662d99126887710ec34649958e9a3bd24bac18f1ae9251e1758bac8c4f189c3f58e669123034c06d88c68c4f0134066862700d6) (ReplayFast.packedGroup 6 0x34846a38a56875708d456c805b15ba2b7c16087ab12c21a4c7398ad683332a64176823515b2079402d8add136e1c8c0cc8adf05821eac4b992ab12c2257c1d683ab17a22cc462787bf0be6062a0ccc27b02ce1d1c59487cd0332067a11ac7110f02154c11a849d16da452c4ee86b8893b1c443c080230a663b0c284849d1d5e141c0ff86b90d8212f42c34235846a1c4240dc95f173a2e82388c71107ae016c56e8ae110361eac4af8b9d1053306c10a481b80b62b741a48829150a09041a18a3d042a3de407e86c31f891c4602d8add0e222a141a98ae10e222a1402d881b15322b743d5895f00b62b745ce8c630429206e3b78c328e23103412080fd067e0d2402d8add042a3de47d546f78c42257c5ce8b31207e1eda360c6c11532044454280cb00b62b740ab8a6f01e2295c67182148d831e046198b6d23a614cc11ac23513a10a9e56e82c10f5625845e88755191d0446153811107961bdc11d8347038e15a48aa86c08def1f8c153c23b0e222a643bb87e91b7a2b7c56b82c1074a1bdc4b08bd119ce412c56d8723054e274429986de8e231ddc8a94133937209041428a2507f504060e7810102651c3e0ab8a6e89fb15b44d6856f09fa113419c84b305d63b6a29bc2e520b10666304819901e6242429b469b87f619ae4ba839a8a6f29bc0ab8a98886f0ecc21b82e52401148e96c853684fb0b9481f40a3857e125a050c28304fa028400c84db1d32028a24bc70d0e2219ac2798523140e135219ec6f70583016c56e870f05820cf456b821d00b62b7434d87bb0eaa49841ce835d14ae125c9cc433d85820d2402d8add10361b0c3628ad910522a148b4833d182920a602d835315b9206e02d8add0d362aec3dd8755136e1e9c4b08969174a2f446c58d991b2e1cbc3e183b708361ed62b5806108a623a407d470f86a62a1234dc2c1096b016c56e835d0652295a160c05b15ba0d6453740ab8b5e1bd405542b59fd20bbc198417d92ea0e520abc39f05ce0ddc02d8add06b21a6c5708c8502fa36744fc8bed02ae108420f9071089e20cc0d189611806227c18486671a4a07640ed8f2c8347016c5c78adc82af0e7c17388af115a221c44f8309070a349416081af016605dc0ab417d873e0b9c1ac89851306262c443889f10160c241c28d250842333c20f817d056a068c05984b48d37016c56e83590f56258402385bb8fd22b7a16fc87905bd14f61ff877d0a7a1a6c0e185ba8def016c3d58adc8bef016c56e85f712ee2fd466a8b0914ae1bc61268a848bef016c56e85f70de217dc37b87bf15ae1c1e3918c168def1cbc22a85f70de736dc3df46f1995629ba375c56f15751b662b7924d01b90cf619e8a3c87f3021c1fc46d38d92354a12dc961116a2f442ef8e0b04b605fa31dc6dd1b7117ae32e8c230d5628522f1d15b12c108962f58a4d044a18ec48c87ed050e2a3c53280170766076c54086ad1ab508963f682250bc62a3c356c5df0aaa016a31dc5530bc508962f185eb0fda2a3c31d85a3044a18ec69c85e28c7717ac52681db0fda2a3c2f189191506195448a891318a62f4450093631a65089653287eb044917ae3798efd0bc72a0400b87ed151d16ee2cf911f068d16ce429825c8b4f2d3c559459986da391c70a85a901fa421c56842a18f7e1f0c89582a109fe225a274c96b1016257c59883e3034e1082253c2b9084d126653586bb1571125e3618bd489130d4c1f28bb5216a316a23cc24d14b511d6043887c88d7177c6b140ab81564f0c00c441d81da2dca20ac4cd0bc6170a1b5c9691b16257c5ce881a86b71b148838cd126050cee19d85df13ca016a19dc9f906b60cec02d435b9b66316c1ad810b02ea16c41b588f686b71f5c1d9835b0eba285c52d435b87664cfc6ad433b819a1f5c1d9833b05fe0d360ec8d5a867736443b18aec85ff323c4b888a30fb60fa41d9809b10a6171412e8d8304e70bac0aa4225819a0ecc00b8d87048615642aa8f7900b60894035827316ba260a139d23b1b65090e0858a531502321c1a64225819a0ddc2748d87130627a2110c2851bf2394c70441e387ca10da0e4c62b1f7e0fc20dcc4b311b105b6916816c816302c419941798b322b2a088c24304a903e62c68bcb1d0630b2024c3690abd005e3f58049019a044402d801706ca0be430a85ef03c61f6c109862b01f2244c32a8eeb082a0fdc1978837015d03e62f78d72815f25dc4b8897b11de228c6c5856d0b8a34d483380b301b9005e2f780cd0222016c30a8cc10092159c0bc8017015e17bc30a8cc100d6267c06389831312362c0dc40c78fb61f5c1eb875b1b5230cc39c92a31632031c5ef401782f20334088805b0c2a01242f780f9133e4cac5388a7304e644ac879801706e6072436186f114d208846a4809a8393033430a81c9044a1d9c04d427392ee25ec4778d8b169e34d4534916b149503e62f780cd0222016c30a8cc101f1089606686150bde260c4c4822117a2362c50c8c8f2501072606686150bde1f5c11f898904420ecc6c58a19250105e636c93550091044602480cd0bde159c085914500d62fec4f381c881f318542f78567015f323c1d98971047e2e7445182130c56170c2e2852508d2214c12e80f88093159c024805b228a01ac08580cd0bde0a1c24b927b24f20f7c313897712e225f408890ab110e2274405818d0cce))) (q (q (ReplayFast.packedGroup 6 0xee05181c315be0b0402d8add007629bc0758ad715761d543d5896117a21f0c1ce81e7019636220f3cadf00b62b741608d1482231aec0f3811f0c7a1682075c1c301462aec02d8add01d6295c66a896b101625a46c5896117a22e940ed835d15c226dc56f8755225603543df83ab0f6903ae19980a31576016c56e80eb022227c411b411181d60ccc02d8add15c21b1456c8111150a0d4c4b985ba81d7028c55d803b14de2b8402d8add0e4603ac36286790ce22b640888a8506a644dc2c182ed0bb21d543448a9881d72b8401d8a6f0e460ccc02d8add01462aec3d38961113e095c3d0865d0cbe03ac33a8ad915b617643aa81110d122a1438e8a9904c62dda1d5c72f0b75095e1d580a300b62b7455d87a712d6202c4b48d8b12be313c4b3892912c22e94199812d007629bc57089b71cee22dc12b8a85194a0bbc1d683e108ae0cfc0ec90670be2493432d844d09e212c222bc7310b750eb673b8421220e076419fc38b104220dc36c425780b62b7473b89b702220d8c56c825715921f1c35d822307ae079c1f68421083e441c28b81d303b20aec33d425782222b6402d8add1cee26dc5c483ad08ae0f5c1a0833f01fa088c2c7825707d9115e20f910720a60ce41f88df105760fb21d6c1d3036210821d5cae1058216ea199c0a3007608dc153c05b15ba2aec1608e230f5625845d2856b025a0b0402d8add0f5625845e887bf076a26dc1db872f071620dc5d287bb089a0a9c00580dd0c610a9e5e887bf0e5e40dc2c58d148147028c2ac429da76e115a140c1b909a900ee01d823795be070e3f48ae08077070c01d423591fa2b2201dc28100762b6a106c2eb0965070e19e805b15ba25845e88c8f0be626dc7188b250e5a0e3443e8237106e0a041d98ae1046a2b644b5880b1806159c1ac81c3060e0c3c1758808838726dc4b08bd11c622c9411b88650e5a257c1d981c30cca2eb4174820c8387016c56e86c519ce2f4c0e142358df20ecc3dd805b15ba0d640888a85046a255c4b942358da208d2140c7bb00b60a9a11ac3b300b62b741ac87ab12e625843918c030afd08be56d866515c2187c56d875d0fb23b5c38a8581238e0b0c21884d51172050a01dc03b0ab1082e2f9872b1ac5070e02d8add05821ea20b8cfdf22a60a0c12a4145a43e1b141a48889238d028e01d8adb03ca016c56e89b7042a051456f82c10f5625844af8bd1189e070c2fa85f30146163c2c681710f822c941da833907162194105822f15ad082e60089b70cbe22dc05c84950856082c343422f80b62b740a28adf05821eac4b08bd102e22c9453787c1073a447410b857d01e61d3c3494171936e016c56e81e500762b6c10a8553028a2b7c16081c301461eac4af8c4f00461c8c4ab878f11fa1b443d140a38f5625845e886190c3a05c405141c380b62b740a28adf05821eac4b08bd1007625943df87c3191e1c8c1ce8a6f223a085c2be869281471eac4b5880b12c224dc2fa85f30c9a035419c887107e2070c3de80a3084a113c5ba849681470b1c05141c3894e42da0b8cf93074a2f6c82590b70be61cb41ed83730a75051602d8add042a00ec56d87e915c23de40b8895f028905c65ce8c4f0c8a1f6c2c78ad907ae23fc07e840c82cf180c0b8403b80b62b7401d81458f562e3c25a8a6e8077257c0e1803b046a2b640a28a6f02ae2a6414291d307fe166c5428ad705ca40ba0a2c14502ce016c56e803b07ae0ca452b8de7073a083c3e88b290f9a33e20a2c05b15ba2b7c16087ab12d6202c4af8c4f15be0b0402d8add00760f5c11a8ad9042a08bc56b86c50cba0a047f98a9905ce0bb45378a85074a3cf421090b714ae07342c788fd0b5e0d8c07e8144845f25ac405896115be0b040e1803b07ae0ccc54c822f053a29bc10b8d411e7a295a199c2850b36474a14eca8512be2cc44b082c1038600ec1eb822f05da29bc19982170aa6351c4aa428180b62b7411a8ad90d8a25ac405896117a20b040e1803b07ae07944db828523a61e1c38e913106b61c8c3df9303164a17cc40f41c380760f5c11a8ad900b62b744db8ae103860a141408adf067a25844b3895f17a224a45ce87d924762fb43ad8621140a1c740b987230e721f0456b86c5108e0a7498143758582016c56e8be915910a06570803b07ae206c0e1823515b2016c56e8cfb0f4e2b5c36187411639070e11a8ad900b62b7454c81c315ae258c01d83d715c2016c4148adc807700ec6c2805b15ba0a0456b823515b21b141d58adf05821ea44af8b9d12c22f444db8ae120f2364410a8f79183648ec1ba8a9887571fa47bc83ad12be2e741d587e915c21cec493871c875b016c56e823515b20a0467d8ad687571fa402d8add046a2b641408ad70d8a0a140fe8a9915c2159c02d8add02ae29bc1d5834906ba0c740788a568757016c56e87a912be2e7422189f88503008c0e18a99186637e494b818f0e86148c23387931ed5070e0e18adf0e721c3c33e821725d6119c7a441c380b62b741608bb7008e2f5c5374199831e007a01dc03b0ee2070a01dc023007607f46198a99033214d438d828116521f3467c870e85031c8c54c805b15ba2b7c1608f50833306640e1c5530c8106666198a99004600ec0ff82810032071c1a38a8505da070c0de81a103fa183c12a8ac903321c6c75784e700e2141c1d592f11bbe) (ReplayFast.packedGroup 6 0x2ae20e1c025002e451464387d3004a005c11a86ed228a0da43aa823f1ab64d543ad81db2322294c7b58739201e070a11ac017073a0ecc25f8a6a845f074c1f48420845b111428a420780d62a820d9c0cd15f9068e26984cd118d055e3d5896b101625a46c5895f173a258444f802d0412081c0d18157136a2f1c552843f15220e7c6928af91dc2054c75f83eb0a861ec20d1c95f173a2eb432e8af3245e2f1a0abc95f173a19bc11d86dd086618543eb875b0d7104e61ac904080b7194c69d92db0671010e1ce83c5084e13b40ec833880770dcc876401b803600ec3e9805b0fdd006e02d8add003629bc1ac81570076068c4b0895f1802300c5ce914900862b646c8911b08d221cc09c865d03661be4116822f05d2081c0fc913304e908be01d805b15ba006c53781a312be08b44db8961173a45240218ad9223604e432e83591bba08bc56486c51b2211a45d28c01175a0bac278842b0d0a154c18186ea845f1ac417588b6845b04e400d8a6f034625847e9803b00b62b740218ad902721b1432e801b14de068c4af8b9d2292446c6c883f710da2cc44b38929045e1f64354822d22e21aba117c01b14de068c4af8b9d0076010c56c911b1b2245241f28a1483cf1b1432e835922660d6c10482eb0faa4414278842b184d06ce02d8add00862b6409c86c50076006c53781a312be2e748a4911b1b2211a443989671252258449b8c0102ae1f4c56d8dff0e8a27f415e822e8273016c56e803b003629bc0d1895f173a45240218ad9223636441fb886d08d222e41f8880f12d22ff44b3892912c224dc1ac815715321f4c56b81b31cce079c3ec83d711fe0f9411a8adb0cca42ec52b81db001e27f43648aab009e1dfc1bd8138801f08b40f7800f199908d63a089b918661e4c58e41e780762b5c0d987d31cce010c56c815715321d6c3ae8adb0e96071638e8285137106ce0218ad9003629bc0d1895f173a055c54c803b0fb61f5c6ff83d70eb62b6c91d873b0e3a40640508397078a04563748e3c8087006c53781a312be2e7401d87d3008623fc08a8e670fae1d6c0d9905115ad070e8ff871a836700ec3e981151cce2b2402183e507ce016c56e801b14de068c4af8b9d229225846018ba506b226dc0d98fab17ca3f4c1f883f709fa210406980d9021900ce1ac8f850d9613c43a28033040e3e0c33b41158076010c47f83d7022a42ec52b41158b1200ec02183e507ce016c56e801b14de068c4af8b9d229225a46c58bfd12c2300c1ac89b703b6301c23483f7108206cc52480d51dda04520d9c0a3157503565248691022a0ebc85640438076006c53781a312be2e748a4896b1016055c54c8c1b0fb22fb4564875b00862a140d98a570146016c56e89b701aa2aea0d9c11f137210348be8d0c81ab0d6446a81db1cae10941d782bb0c9207944dc404380b62b7401d801b14de068c4af8b9d17da25ac405835922922cc44b08c03174a26dc172827d199e11a40218a5701462aec3488c9a808700ec02d8add003629bc0d1895f166225ac405835912c2300c1728ccf173a09f460d8ac90fb22fb446a9149136e04b42c9800b0c9206ca00dc05b15ba006c52b835d177e006c52b81db00b62b741ae803b136e2e748a4804307ce071456f87ab12c225a44b58bf517a2362c4058c0701aa0fc40e18daf1eae0ce20e2cb9d00860f5c0ab8a9917c20f0c01d88ff00360d8418d834101ee06fc85240438076452400d8a570fb6010c3ec41c38fe6169470f404383b6016c56e835d0f5625ac405842508420aec227829905bd006e0ab8a9905f200ec0968043150a23fc00d87bb0786126c02d8add06a6055c01d89b715762c244af896b173a2cc4405914918b6317c3ec8bed038634542f8864d0bda268424441c3838620cc05880dd03064dea058c0b50161070e41e83f11f020b1419b401b80b62b740218a8506a600ec47f82f9136e2b7c1ba81c315761d545848b8b18fa17dc1b5895f226207143e18b9d076a2fb400d41c380b62b7401d804311fe2b7c8fe83748037006c44b404386c60be401d805b15ba070c10e8ad700862b7c16087ab12c2257c5e88b9d189e07142b3814708861f6c1eb86bb1bde08d20e2c1c515bd010e0e1821d15ae0d8c0ab8a9907860c6c44080cb212e17640f38961174a010a0f3c05b06662b720e1c36302ae2a640e1897717ea0cf456f83c324c1070e6a381c3063107163aa82a70f85070e0ab8a99073a0f0c2008ade82af00ec3e9805b15ba055c53781c315be079c1a4835306ba2a1452b83ab04ae07144af8b9d13f2093473341c59f9e016c56e87a70d864e6402d8add15ae33ec1858dcb15b20714555425780b62b740ab8a6f046e01c410e820f15ae095c67d830b15b22aac3a981c48757016c56e815714de42cc18c8ad7041e095c199c7a719f61b0c0958ad884af1f4c4af8b9d13f226e473342378026307c3fb41e780b62b7401d87ab12be2e744fc8d9d12d6202c0f3836b07be095c0ed8c9f084a0e8411b425780761f4c02d8add0f56257c5ce89f91cce0f7c60d8d9d1662079c1b5896114ae1bc4004cbed05da0024005859283cf016c56e803b07be2f9c02d8add03ce0e841ef86210c9a1eac4af896b173a202c6ce8425046f0aec22782de83cf0f7c5da90b513f1070e01d83df00b62b7416083a5216e2f9a075cd5d1751)) (q (ReplayFast.packedGroup 6 0xf7c75640258f62172a00bc7eb019a1fb40128017009201ac068803114d6011c1ef89831e6a27e400d855b0c4d00c601886d50062228406687ed018a0092018c7ed004a00c43f580cd1906042c062c55301a201240358627018a27ea085c0cd01a20124012806b1b0e44fc2d18627021629cc534939714d9042e02480c500d500c63f68025009201ac3d2810b0eaa006c01882348297013400d40d1809201ac143814b0216006c06887ed004a1d5400b8a53074a076c3f58d5b0c2a03320a5c7ed06de0cb4024806b004a0e943f580cd0c4e052c4c18bd1172a06320a5c04913f201aa068c0d1127e052c3f3804900d6013400d8287004a1d5400b8abf154e2f6c4bb8c53196a312c55c414b8092033414389e5003618540a589e9130a314c3f6815c81a303c4068415d819a0a1c4f2801b0c2a24fc1b880251892005c2d585b124ad052e066828713ca006c30a804900d6052c3f680250eaa330206fc70d10961c2a062c9f9008e260a031c1fd217101260ae87ed00c6061c0128049018a2b048a281790fd603348c88dd50eaa3372024c7a5043e08840bc8c830fda00943138063030e19bc0458193018a373c02482250d8e1fac06683e503022f8c06f422180c6061c0c98049044a320c11086c708f61fac06683e5170a2d4452e42218f4a087e11a8c8302f21fb4012862700c6061c337808b009208941f282931c0e4d8c1d989fa8327018c0628aed030e1fb40128725009208943f580cd11a606362aa801a830f1e9411a8193009208941f2818d130a262c443889318a6202c0c382210486087c172834b171a200421b421f80c6087c0454243830e018c424808a8443018c0458017009208941f287d302f203148a289af157e37544008a6b24ae018c0629191228a05e4024938d1379061e0c3818c843f01240bc8d2713f50636062804902f2018c3138db2830f260c5e88017009208941f287d3018a05e403187bf0f82061c1da818d228a464455d89af15822ae48e292c90bd2134c86e8005071506364c18bd10f820ed43df8187073a2c9449b89851a5a012411283e502f208847fb836f06360634079821e84431f4c062817900c60ddc9a58a7314ea29c4536899f0cca47ac23292c914d213cc23d833909062fe20c6c9ff159505e62a99145003605e40318049044a1fb43f58025019a022c46941798d42154c06280490f4a1fb44248025002e29ac1d982430469031614381790aa603120c0ca6d198a29520bcc0c50aaa063406288a10fda018c0248225004a006c0458e0b12f6362c4bb862702f2006c53684af149505e61728c530036177c0bc88cb18a606020c6c01b018a228402482250dc21fac0668221044606344fd82e513c50886232867283033cfc42d865f14b90316062815d802e064a062c193050e29ac3dd91450036012411287a50eaa323c4b88b9d221608d2051c72309961c5a03ec283004e024c95d40638fd61fb4012801700c626bc8a2801b0eaa1be4024822506ee033464388d318b626144c18c5317a222d43e18c8f073a0ed41db8a6b00fa159455c85c50b8612dc0a684f514a60e5c168833906e2104442883d10636068407281550852042426b85210b2901f63f68025002e018c8a28755009208940668c8718b626246c590ab1add018e024807d018a1d6c2a98555014615646fc9297031e053403187e7165203347bc90cb1aa2132c7ad898280c701f42ac8555030201f42ac8df90aa60094313855501464a5c0a6839d00c61c8c3e0897111461ab42e240638ab2018c2bb8b0a80c701f42ac92970aaa432c6fc818f003e025c7578063018a161c189815c83034a5c6fc818f030105763c987b8818b01f4619855880fb01f41c985550aae070402480c50a121fac054407d8aaa05742ac8285121201f470487ed1ca501f62ac8909168a1c8c1ce855307ae1fac01286271c0e0332031c28500c601f20aec55500361fb401283d7009215642a98909073a0f0438f875b018a100c06687d913062f4445a815d2196132c31385df0b8505766178024818b1e2484d40498092155406240c7827e35d4037818f2791031600d8221004a031c1ff8369068203f40248e7f0aae154c06281170c4e30741ce85df0f8625dc0ae897a84431f9c0634181855e08820bac1ff0cd6384a063c193018e033436a801b00920c8c0c081750c2a006c066808b22b6260c48985df0fae46f4340801b0bbe03346dd897112f62e746c58dff1a6a296a0c0c7bb009206045a1804900361c8c7058971173a154c02480cd0c4e48ec2ac418180920d940c0873d209e0ab20c0c0490ab2282c51892210d362f72063c7bb0092031c39c8b430ab2085c5d940c780920604066801b0c2a177c37286d5009210141b48bcd018e323c1d989711ab62e745f18417067505766298d8b210e232a063ca73018e2e1c0ae42358fd606ca0e1c46f097505860b0839880931fb41b48b97004a005c8a2875500922af44d7801b06d20ddc3f58abf019a321c0e1823521e61f0c6cc83b706e6095c4c2898918a6362c32a81db14a642ac807925684af3efc04d423592ee25c44bd8c53173a362c3ed865507ae076c1a08a5301fa413424c41c38766323c11f8d5b12e21d9c0ec8b9d05fe105c3ed4049804a005c8a2801b06d21e9411a87550f8625dc62981c303660ffc02483411246) (ReplayFast.packedGroup 6 0x5745788ae315122b341a782e50f5625844af8bf517a222dc7e9915b1662313c6d783b90cc21cbc3c5818a82bb2ef40ae8ae91596273491287ab12c2257c4b48bf517a222d48ad8c4f1b1636bc1dc85c309ea324c311803b0ca505765de865d0d8a33ec7f9896105ca2f445478a831c161cbc0bf412795e22a3c1ec8ae8824b1984331818a81931bd486840ad802e44f41bc8a8c8143049c050812d0fd204943b8873919c20324056871b0996013400d815d07fe0e3c58285590eaa1eac4b08ba5116a170c6b68e6d17961b3a0aec15d02df1ba47b5415d8ee21ce438d804d1d5e14d48af40a18ee21ce40938ce10ab21dc439c871b024e1fa40928ce101420a0c026860502ba1f94201838f0032078427084db0186067c291415d8fd201343aa80c90ee21ce438d84cb0036183c29a85c31d5e241c95c8f6a824f1dc439c871b024a013409386e70d1e371c7b541278ee21ce438d81250aa24ec436187710e721c6c05681270192132c3f4815d009a006c3d3896112be22d462785c3009a006c2ef923882bb013400d8d6d0f4e25845e885df17b639c2056c7390ee207143b8815d0fca473c39c871b024a02b434786930dce154c8ff415d8e721dc438d804d04aa18f41668eaf02ba1b9c7b5415d8aa2434a091c935149d032600b87710e721c6c02680c914be048c3f481db15f6398c0ae90d3002e1dc43f48afb024a0b2412a87e517ae0f5c53b92b306ae2d020aec04d0a0614b43ce81748247005c4e387710e721c6c265866f009a1be43f48afb027e0574731890710fe1e3c477897b02fa2b0a064c017138e1dc439c871b099619bc02686f9024603242898ac302de1fa457d813f120e21fc477897b02fb0a842b5416f8dce01340b785030a5a05d621d84e682df16a402884c70992124475741238ee21ce438d87e90246057600b8ab309962b44496812715de324c509813f802e013400d892d15f6398c2e14127a3321b440b64123802e1dc439c871b0aa2013409187e915f6398c0938255059a434a093c7710e72049c0e28206824f005c3b887e506ee47b43f48afb074a2a3417683d70f8625c444e838504c62872092c7392439048e00b8771009a1fa457d8e6302461f948a9855315422b0c1d287c312ee23bc2b584451b5a0b52091c0171299032639c878e818f022c705409987fe0134063809501320d1c11e82cf072a0e6c064818f00410266063809907fe013434d827f1372031c026809907fe1a6c1698198818f01341ff80c7024604940ae8c1c824b0ffc67f8367211a454c3ad8349009a05d4093826303fa01bc1ce813f024a05bc062808b12e505be00b8afb15ea2d94573415d87fe33fc1b3908d22a601340ba812703fa06fc09fc77d23a9048e09f815d02f9031e1ff806f06820d841a382330246093c12980c70b3e095429e816f0c85048e3ac8e3523ed031e00b83ff06820d9c1b0834704760d2403783770646013400d91530eb61df400c81a10246022c705897717ea1eac95980c682472ba40c08af0818f005c026801b0fa62bec57a8ae727122bbc7318a5f0f822d940ed8979168224e415f88c507f101be09183ff068e031c7098fdf059e0a24039806f07fe094c3c6416f8a621e7a063c3ff02460d1c06381ff059e0e4409f40c787fe0e6c091816f018d06661e5915282df063c3a7814d073a0ffc1a0834704a608cc1248695088a26e42ac804d0036388c3e1897712e223bc451856b1cda1712091c3ff009a048c33583948247048c1ff804d02ba0b4c8a9859d0795057609f828900de35d2091c3ff009a049c13f8122824f468c0cc4123818e048c8a98127024a087a093c0c70246454c02683ff02ea325c1a481e501fa049c3d5896112be2f44627816f173205720b7c0fd009a421c00d415d8f860e7460e877d037e0062093c017009a006c4e38af515a2398c496858f11f2314c45a915b0b8a170c3968701116e36bc05d81a28247005c02683ff02ea325c1a480fd0c1e071c12a812706c6048c5688e6314ee323c7d08976824701343d5895f189e163c5368b991955031e1ff804d02de08848a980c7033209fc0ff8255068e325c1b38126818f0ffc06383470246264409f4123818e463c1ff80c70442454c0b780190a62048c1ca818f0e9e0572091c22122a605bc00c853107fe031c71a815c818f0ffc02680c7002e088402683ff01321a6c1678c97069203f48a9860f15f6048c08f82248247005c3078afb009a29841e58d130246155c3aa42259f562b4a110c16f07fe08841128231027e0b4c1cd4231809a35d4037818f1bd23f7a112c3ff068e1df416b422182de0ffc026822103330e540cc839a844305bc169821f8efa00620c9c2eb034505be1ff804d012e02540b781c70d36454c03187910f261a3a0b7c3ff068e064c119816e83270ffc1a083670aba03120c3c0170461060600b875b15f60d041a383490c9505e638e80a10e3505761a0834704a6093c3cf410b8eda03461dd894e819b35843a440c5802e2bec530835d15a6272c026801b1ac235b43d58d1312be25a44b585e10bba176c6278bfd1b16202c165858f1bc200dc32c80ff08de03145788c9308fe00ec2a4882711be238447483f1092a20d440b8669044e09940fc804f05d20382062c777169501ae00b89c715422bd40a9814f034501263d581b28063))))) (q (q (q (ReplayFast.packedGroup 6 0x2a520b2c9cb15462ba45788ac50d8a19740ba897f0f4e3fcc226845512d20bd4179824d1b1612546b088df01f5035e06b8aa315d22bc453c82e70d8a19741ac905a81af013400d809312c2177c66a80d681eb093452c40d79956093452540a7802e4acc3e1897714ee2bbc32e8a8d05ca216a03ec017009a1fa457d8e6301422b9c013801b00fa2a845ed897711de029c5598b4f0aa62b0a053c01715f6398c2a9801709462a845ed897b1b1625dc477897115de19744e38ac31292093452f84d900ae15ac03681db1a6a113406b80cf01f6196c30988df00760fc424a826705e6081411381f880fb02243b881c4804f1dc402680f5004e2d4c36e807c804f02243b886df004e1b740b64027802e022407a80270ee2338436f87e9009a124c63a86db1962029c247893b1d5e3b0c0b287e51182394c2b481bd04a2093c2ac85750b72039470a418f8bbe2f520b6c16d0d6d03d604486df0ee21c7402690a901ea01cc761863a81272f4402680930035060600b804d15f62a84731813f08822f6a049d27917290226026873f011206043cb80931f7a03d45b4418181121c8c3f480a1009a006c0c781c3032a03140f08e0b0bbe25dc4088bf519aa06020f0c01715f62a847318a5f125a2c520cac017009a006c05087e90e4602240c781c3064638e40968195138e2bec5738aa115de398c568892d1c160e9432e915b1ab625dc4b8885b1c2223e40e982f50b1a163c0e3c10d08fe1414421419583860c8c0ca8e0b12ee25ec6298bf51b161e9c3d581c71cba2b2a0e3c35903c21b140e38a9a83c30d2457192e10bbe0c2c84380ed18de2abc07e9006838f1b149d289bb1d2229c440e8147157906565518ae915a635b45788cfb0d8a19744af93031fe6313c10182e7210e48e453c80fd06c603b470a81950641070e0e1801715f62b9c5778e63007a197460c418f802e022439187e90142013400d818f038e2bec5738aef1c1619744b8824d1291071e026801b049a070e0cf81271545063e00b8e3902e61fa4050804d0036063c0e189cb15f62ba45788d6114c20d7466a896112d225ac5d28d8b10160d6c2a987550b5a344c32d92e30c2600ea0e1c017009a006c05087230112063c71c81731c16177c4bb897b12fa23bc5fa8d8b1016070c4e38ae715422bbc52f83a503b6108c2a98ac30caa196c51484d900ae184c07d803b11be0b741f841c399aa296c67d8a58831f1dc41eb87e50c1e02243f4804d0036063c551820707aa293a0c7c0170ee20f5c3f282550566183c05087e90e4638e40b9804d00360f740c789cb15f62ba45788d6114c21b1432e835d1a2633ec98185dd12ce25a44b589291b16202c32c882706723b1c1f8418f8ee21f9430780a1009a006c2ef915b122625840b88d13134a060667d8a5a82e3005c97e40a392ee2fd40cc40899c721c8c0508771009a006c051818116a602243cb817100fa067a0b8c1810f2e1dc471c808916a6028c0b9873d0e461fa4050804d15d22a3c0b8807d15e105c61a989cb0cba1b143d4896112be25ac6008b3110161a0c87c818f14f2413c0b887e507ae0ad466888b705e220842a98ac4831f0d4c36287a912c219748c64181814638e40b987230fd20284026801b0302063c0cf89cb15d22b4c6b68a8f15e22d6c1a9865d0d8a33ec49093031fe6257c4b4896b08fe07ac1788c4f1b16202c24a9087276e0cac1ad8338833f178c0cccb09150e33ec544418f8302028c39187e901421dc4026801b22a60ffc182860f0f2e063c0cf81c31c1625dc6298bf50f560d241a080fd0b1e06620e1c7e90e46028c3b89153060a063c3cc879701422ba45788b5b257a111426180510189067e0cf8ae915a62bc431a8036833f178c705897718a616340cccacb19f63d4a0c7c3ff0ad214e41a0801906920d9c71d90570189060605187230fd21dc4026801b0f2e1adc049846f16da060449d87e50c1e07540c781990b1a2b4c541915b21c1066647c885f17a225a43df93d8831f15643aa41818ee201343cb86b708de028c39187e90142006c29c849322a6062c2ef818083172b4c55a803710be25a41858ae883031efc4bb8c5317ea2c2403b40a3802e0ddc71c81730e461fa4050804d00361be457d8ae71c16398c4bb897112f6314c4518d8b014619743308aef03022b44496813f0b8a062c36d8ab31e323ae44a5418b802e1dc44968e0f15a1060600b80a115ce1dc402680a30cba2bbc5a9879700fb01f40becc210031028e00b87e915f6013400d80a10e46382c4b888a312ee23bc7318ae70e7a38e43b88c1901461e640448a8d05ca29dc82781710fca24ec0be82850e32156429f8ac30922169a0bec399029a1724265872082e309543f18e188113454c0b8808904a9028e00b87e915f61c8c0268e631832006c705897b1b1625c4451897718a60ddc71c81730e7a1dc437c8ad1125a04fc2e2814d0176028c60e8797209e05f457786530b1a13bc23f894a82fb005c53b892d15a22bec026801b03861ada051c0170fd22bec0508723009a398c60c801b1c1625c4451892d0b8a05343b880a315a225ec6c5897718a623bc5738e390e7a2a3479f82e514be29dc076904f072e100c0be8aef220215645598b4f158505f600b8ad1151a3cfc52f892d19262acc7ff859882eb1b2c78440a396da028c670415d977a) (q (ReplayFast.packedGroup 6 0x324970835905260ff44e4898517ea04d41ac80e386ba01fc52540c985260d641ae8a4b02360d24633407f86920a4c11f92e102c21fa493180510dea093462a8a6d032e01fc538820512be25a45ce8c4f1b16191453a873b01c629ac15680c90992025c3b9845d1ee6338408b42ad8a82153c4e083c519d1038e2b387030b1a006c237856108d901fe4cf80e314ea37fc2b88ea3130a02e4629807f0b19065e1268a6d18aa014437a8a6713920f7c4c2898918a6362c62b858f08de03f42638b170a8237d20b0c1610fd229ea0b0c5a914da16bc5358c55133e04b425182930646065c53a8dff0ae23a8c7878985131202e44778c5317ea362c2c6820519f6419c23f807f14ce0bcc2788495107e20cc08680dd1062020c2b785ed117d01fe3a5847f0dea4f0c191837700fe07943468c6b0d1e117c1e2878d00c605820cbc5a914da16bc5358c5505261bd49e18349055a038c53882050e06257c00d8c4f0b1e03f439d92b700320ff41a040e38e76014437a8b0d1ed631ac108845f078a1e3408b87d101c6065c0a042ad8fa616a462a86f5139226145fa8205161a37041088090847f08fc026802724c60a9c14992e1130a2fd4126820514da1ce43c78d4b14d508fe026802724c60a9c149824d14da31546a58c1b14d6104c20b8d5b043e0632026c04d00360a9c1ae8a4b25c20a4c11f824d055a29b211fc04d0036087c53a82a706ba292c9708293055e498c7008615131208fc6c5841b0ca90abe00d821f14ea026404988f9049a0aba09ac13514d10abe93d89711146299c00d8665133e29b462a803726f21ad42e2847f05e61cac39687b0855b087c9a58099012649e447c8bd50d3a00da026ca75054e0d7452592e105260134931934b049a29b43228d4b130a29ac6968bf50da608142328a68854f29e41ac81ea8543047c5cf413b83b60d7432c813b084d055e1cf8ece802f005c0ab4299802e3c92149c0171b3d0a2600b8950850f005c4964283802e252201ec0170079015600b805484ff005c7b2427d802e10fa13ac01705a9099e00b938884cb005c97c4255802e4a42129c0172565094600b91e0811b005c046424f802e3c82124c0171911090e00b89c6847b005c2dc4235802e2bd2118c0171519089600b87ee83d7005c57d41e1802e2aca0d7c01715a105b600b8ac282bb005c53b40e1802e297a062c01715dd02be00b8ae6814f0d4c3f840a1802e009c3f74089a292084c1f8407d8bde1f0c6ad897712e2076c0e988ef18a62e745f2856d0b1e3c9c62d807984261472013c0170df2013400d80a10fd2009c03e80890eaa00d44e38afb15ce2bbc568892d158601e468e81ff03d61114053856a806b01343aa801b01c202bc5748ad315e22b140c580c519f61bd4028803481c300bc4dd89bf135e1b144bf40af815e2afc7368ab911a2078455e40af815e3a44308861302ea2b343628cfb17aa25fc4b08969076e0ed422a86cf1b1600ec2c240af9956344c446891312c2195432987ab08361f0c4bb8971015e23bc45188330ad6170c1e893b7085a3b2203cc017009a1d5400d89c715f62b9c5778ad1125a2b0c0f581ff1a3a2acc37a80a70ad6113407089151226314c5e888b50c46366403c813e81c3005c4e386531a6a150452f888d00a223e45b384c2814f23ac5d288ef189e244c4bb86230ca6366401d408f8b8617240d78cfc8113155c047804d003602843f4802700fa05b42b38089014e4f2c4b08bd10292088464780e08293031456940a7802e2bec49692b314be398c50b4089802e023c026801b01421fa4013807d02da1dc40448afb15ce2b449598a771cc619743e1897718a6216c65a82e7014e2acc10383670dea01442d7814922a50226047804d003602843f4802700fa05b4102895f189e02245cc821f044235b40c5908702ba01442d780fd06ce34fa110c04d0bbe006a10fc5df14f108163d58cfb06b229c2044c08f009a006c05087e9004e01f40b680890ee2081437a80510b5e128438d846109ce14b49a84205831632ac5368cb514d1023e194808e83174af40c5408f809a006c3b887e90142022403e802702da023c17c856701c22e642ef80c5809a2ba46b680c514c233ec82e8a8e81c303846b693b881c308144d98acb0d1629543628cfb06ba076c6898bd512ce25a497186170c260edc1da892917fa362c1c583390cb620dc1f8803b01c212a435542058c22344c4cd8a590cba078667d81eb12c205fc8ad408f802e2bec568892d1cc6081452f81e11206076c6708a8d1ab6023c1b08fca840b005c0a3849b15660e744068cb483ff0edc1a641eb8e5e456c473891309de194a0e2c58f01723c6442e887f0b8905b600b8aef15e22b342ef86111956344c5398a5b002e2bbc0a3849b155e0e744ec8bd480fb02243b881c500f9035e0498bb680fb07ac05087e9004e01f406b804d003605b40de896117a2070c32e8aa324922a3a0f5c0a10fd2009c03e80d7009a006c0b681bd12c230045e881c30d8a310c4b48d8b1c16177c5ca87310e5e2f6c1db837311c207ac54a81750d9e07e60ed80fa83d747f403e41c395e2177c98441bd99f64c620cac30b14fd05b65748a9b139a028c5ed40d7809a035c2a9875502ca05b4908897717ea03d666a80f482db0d840b689610f5633ec1ae847882db1d545e88bdb1ae6) (ReplayFast.packedGroup 6 0x450c11182a08007221c32f800311aa0e9c42b819301010aae1e1888084df03840b681b30152092c34483c31aae1ecc867424b84621854508815c83d306cc30a83e70fbe260c45a8985040e08d412185d90bc21a241d3815d10ae178432f80811fb6064e0c9885a810302042e5827310b5002e035866f04ce05b4012820703e206cc30a82350e521c9c32f82430e46092c26887d7130a260c44389370e2a09bc2ec85e10fa21a241d3838d073a057441c887704e2002c17481e9060e3ec4186426f846a18543eb8983116a13442e1424b80d605b40f881b30c2a19bc13382350e521c9c1218723049603146ff89891316362c405826f10cd0a560ec81d30cf509be12185d90bc21f441c68373073a21f423483e903a63722125c66f04ce009410381f10366185411a87290e4e090c391824b1826219a128cc31069237ba125c615048617642f087d10d120dcc1ce846903420fa40e988a90fbe053c459406b8cde099c0b68025040e07c40d98615046a1ca439382430e461d6c3b182990eca1bf4035824b04a2171c2ec85e10fb61f44344837313160e740a78469101608ba128c615116a4792125c6fd03661d943b1861504860fa439983390bc2171c45a891310cd01ae11a86fd03e206cc3b282990ec61d6c337826702da009410386150e521c9c121814d00d60f5c1f48be10e6605740a78879067217840ec83b10b86242c4058c3080d706cc30a82430e461f6c4c18989131622d46c5880b00d61a242ec886680d7090c0ae806b029f0574034825080d7185446a837308d208bc7c685c2804b07c40d9824b03e206cc1ef83770c2a19bc13382350e521c9c32f82430e46227c45a814f004a1c1403585d90b821f441ce8388804b07c40d983df0c2a090c11a87270e52053c3ef8985126e22d444f83770cde099c32f87230e2a170c136826f0bb2178401285cb0fa20dcc214815107020df423482950556145c00981e102d627da0a7c8b50c2a1d8c3b286fd029e17841b9846902a2172a035c5c500d633ba0a7c7630eca1bf42e38151029e19ea1c3c8b51eb90aae393872906e6197c1c283870e0a09b413781510f6211a4224847110b10a560d9820707be197c0ae82e7052a227c1c286ff19dd0a560d982070497260c18a41f18cde1fa4133406b840e0bcc03541d7916a07c426985c283a3022c70b808b27ae022c8d9814b03a2075c8b087e915ee02641258ac50bb6052c045861101322a8c57b87290e4e272c3d3897f12c211340f8424b829622046a080f10556080c809818b235a16bc51641f1916a22dc2e282f30f610506125814083a3022c0e881d78d8a45820e8c08b0f4e25846008c4303a21fa453041d18f4e25a46c5895f189e259c49489610296421c01b80ff052a1c9c39491610c22075c19c8cb5090211fc7cb81d10ec212540f89142852b1fa457b40cf819e00ba0bec5d90f9e2d520b2c17d004e1fa404582670aa6052c3f48ac5004e02642ed816484b7248c1a0421f8c22197c18586cb12c2257c7f988b5189e384417a8f5d1f0a068c012417d8c5a45a402640938116412a037c51b090a2334422810d1e321712026c14b004e0574071804d0eee01bc3078c550fd229e43d5896117a2024c0638b531ad21b440be406f82ba038c14a806f0296009c53a815d01c6267c32a81db0fd229e43d5825b12c222342a98a6a80df01bc0a5407f888a32ca037c7e9043d0136013815d14e6013453886c5029601bc3f48a7901160eb2037c07f02b90136026806e876b19946f891a081af19943af8b9280df1fa40ae80e301ae29e2026ca73004e29d40ae899f02960ddc3f48a7900de0134532872d043e2c244b08bd10f860edc4978851116a19b47cb82f10346023a026c14b004e057453c804d043e410a1d6c21f1ac5096e4cf8a6d18aa258412d872b22b50cbe801832e87571b6c9a9439384824d4a07cc61101f1096631282588723184425d400385d2000a0ffc5f503fd0dee3d0891e82f333840bc41dd86c607721bcc5bd0c0d007e2de801e804316f4010416b8b7a13aa00dc16b00350dd62e6801a86e317fc00d436f8ba6006a0b1c163003505a60b4801a86d3174400d43658b9e006a1a8c5fb00350d3e2fe801a869718dc00d433d89c6006a19dc63300350cde272801a8667137c00d40918122006a196c55b003504963d0812480a7189402940f98bb603e2001c003098904a609488f28317062c0f54127824e07aa195c0230f450c4e2de85ac860b24040b642ff89ee22fa080c35102010b7e3629302805700ac44840078dce001a098c13110d50b7636d8510805f00bc410402d805a207a16bc07326e10b560178818846f0d8c11b42d38aa6276a167c6e308a10b361b085f885971de424942c98dea4f0a162c7771b790b065de8242857f128c4ec42bd932e06ca13ec02704f90ad697080c4855f4ce411a42ada4c606ca11fd13b0469065e4b6824282c310e42854135915201a2071c35900fd03262eb801a80ff0a4c1a4835d149605845368c5501c6032409a8a6900a201fc3718c6721862c1a09ac16114da038c09a416186ba292c1268292826b0a4c2c48c5501923ad4539813512be0c2c53888a920a104d61498349189e31a42c740e38b123154149823b25c2038c75a8a6881c70a4c11d80e281930a4c1ac835d1496046c1a49181068a))) (q (q (ReplayFast.packedGroup 6 0x245c2b680cb018a0c5c4c5880b220e0d2417e8d1102b907c61eb90bb04a907a627d84ff0ad62e9448980ab0ca506ee13183c50729030e0d9812d0376030c121873700c224f44a189451282076409a88e5113626144c4898b11de362c405856d0ad603ec0c18447084200141af40c38366090c17382eb018601844c288ef1ed106ee0d9824307ae0f7c12a83e707d21aec0ae82eb05d21e8439b8061127a3da443884950e660fc44758271099e2d8c38a408f80f201f63dd822480f300ac00180af00f2056c0ae807d000601e40ad815d0296090c11a87bb0bb602bc1bb809904620bbc178808f00da032c9ca408f8e5a23ac47788a312ee44ac49781a310a2023a0adc7bb0f4247cc086c2e5040e026411840798056000c05781eb00f2057417382e5040e08c41ff90ba80f301e403ec03d06c6157a03cc3c3216500ae096802b00f2057400181eb0c7e02ba03cc00303d60a1c0d780af0e460b94118807d11be24f43f481b302b61cdc03c810d130a262c4778c531016163428d8549094a2fdc2b7865105fa38ca086c7d70eb6414414c407985ca0bac17382070fd206cc03c8287035e30b432980830bb21f441e2810d18a626143eb82990da20244635832a821b0bac17482e5048616342c7810d107e13c47c2847f03c2031423185d480f306bc48a891118a62e745f2862f00f1056e27d850109fe4aa44e0407d85ca0a1c0d790a305d60ba40f58003046a090c24a807d075e0a6c0ad81898fd206ca0adc1551156056c1f481d30845056e41e810d0e663a1a0aacb9d17ca022203ec2eb05d20a1c0d7824300fa052c0d9806109f614042258c3d1381018603089450e6d01f62ed81a30b86241c4778c53206215aa015c287035e08d412187bb0e5a1cac0ff892f00c20e9c1c588e910720554103802b05ca0ecc118807d013206ca015c5ef03fe04b4121815d005608c4178800501ba15b46288ba508e611f448992fa8057055410385ef0f7608d404c8363036600ac6808763011105563d082e71cf101e60d7828700f2163a015c985130623bc5e88d730ada1f0c180815c8053284c7c2402588521252010c615217e1f5a001c155004a000c11a81f1036619bc13387290e4e197c1218723004200a417282e905d6030c4c28983131623bc62989371016056c18082fd01b60364015822f083e0e9c1c683390e66210c43b810d16ea3c0438a81af09a60cb20adc56d0be200bc2b740c385f2090c18b87d922922fb43ed813503d203143b282950c2a0ce4429869102ae036c1d8815b031222b2014c723046a1c9c394866f04ce07c4001802502aa00842b382070366057434480290376165c90a8219219a0a4406142198b2e032c39186890bb20d8c11885bf130a306c885832d035d07a63ec8765012906ee103815d078603041b08191029a17640d98231043201d41a78615217e442a0d6c34f00e900a601282070cde099c3918689046a1c9c39481f1000605540108029036503061cc82d100c502568a48bed08d100a61e185d900522d544758b9d00d61f6a014c5d90c2a4ddc3ed4021840e06cc11a83d704aa00a40d6815d0d120f0c1b190cf17c2064418c831b00c607f411b8095018200841a741ad84860ba417583e907ce06b414a83f1075211a419c88570d223da406d83b1174a23bc411891302b6185483341ad8ec6187c3eb8985130623bc49b8f69071a0ce443b849504e2133c5af402987d20f9c1eb8567040e090c070819302ba036417482eb00521a442f88469005e1d8c30f928880530fa41f390150052185430f82fb02b500a606c835703b60fa41f390151936226430f88f500520ec4415419387862f8407b8cbc82ef18547514155804a000c11a81f10326197c7cd85db0366185439487270cbe090c2b6885b120e17140bb83a710ae216c48389850b86171437e80b302aa06b43f04193800608d40f881b30e521c9c32f8243065a06bc143885b122a261476690670d7a1f5a0abc15d04861f645f681350eb61d9414a8339029e4b3a09ad1490e661f62012c1f10366009414380ab8c2a0cb2012c723046a1c9c394866f04ce07c400180250cbe02aa077c34b06760062055d2af0365025e11883ef06ee055c4f4408183762612012c235010206cc14c82f305ea08d432f82431b3a00944c48d8b00d6025a04fc5f11471025e0d983df018a0cb412181af18ae419c23f88c681030b9c0ae8377007a06cc32f8243004a02044c289831312262c6298d8b101601ac04b8363065a02440d7824123c5025e0d983df05ce05741798377007a0bd412180e120ce34d40ed838d005e176432c887d0fa215041ce8c9f08460d2416d869f04a21b0c60a91c905b21e7a040c9f900d70cb414340258c2a27e42ed81d71305000e0b680030319002e11a80c505320bdc32240038cde099c0b6823503e206cc39487270e461854012806b00160f9c3ef89891b1607a40408d35056600640d9861507ce1f7c4c188b502da07a44c5880b130a081c11a865f01c2000c12586890786355c6f282a3013d000e07082b30032081c0b6823504860994155811b02ba000c1a483450466353c4c04081836618541f387df130622d44c5880b1312362c4c28d2d040e05b432f8243012e34d4070826f055605740018349026a031404081e10b5e02ac1e380ef0fa102068d486c7035e) (ReplayFast.packedGroup 6 0x2c0c6888f049506263f481b301c2019c0c4839d0786081c64f88ab173a0c540c64189803a1f443a9803181e632f200ec01d0df2019c3f4873b036609540c488a701e208c434492eb0fa2154c01e820704720e740d782871ff60ac44c289831312262c084889318a6227c6c5880b066237b41c28421083e07bc0ec828f006221d20c4c7e9036603841188b5102b500760c4823107ca18a413f801d0bb20d446f2910b0c2a260c45a8553035e2d4486e80e10b8a00f4078814d05ad00761188553035e2d44070862904ca1d4c3cb87cd028e06bc05781e10016156400e81fb19f1099611a82310aa606bc62f8983113e2614629889316a20384078828707ca090c033868925d61f4401e820709da08e41ce903903c237b41c28f8503de09ac3d8818c84a30d7452c424f86ba2942125c3df0af508e6230898c80cf0d2411c85530ab20ca4119806684730ca4056422f850e0d4c48c419586a6065454341a385f20ab4575865f03661ea44b088b71802257c627893717a21be411782f902420b9454882eb15d6197c0d98215031a159c4e781a304061a0c342872708663de45799031196a09e20d1c55904662bac3a2818d03660854100826303460e3c4918346845f25645928afe8347197c0c6855903ca273c0b387d10e461c4c0d181730ea500fe17c81b316b20c3c09082e5040600fc548422b8482019a10dc61512a5086630b846880f71be400182430e1601ec38640ab87be1f84055898304d64eea108c6e9118506b60d681ea83ff092438e41fd82c607a4502801a83e3070406441e9866e1c6a0f1c3f50ed208ac50d41818f0606020dfc1bf0e35075e38d89b1037f0ccc03a41bb8cba03120d6c7a70bb632420c8c5a91c8d060619e871a82ef1d6c38d4161878a0e5a060c1bf068d02ae1ef87e1130622d420a81d680c738343ff40298426218a00fc445122d000e11a8063018a199401481b30296007c00180af0e4601f43f481eb0bbe02ac0d78287175a21744b8885f10fe2f6c3e18cb50b8a081c1ce81e1029a03044e940ab8aa601f2047c5c31ede195203ec029036601f40c0408182da176c06281af050e216c9b492ab122a347c616847b09020bfa03ec003003e00a40d9806300fa02bc374815d046a00a40d9814b00c6007c00180af02da176c06286650e46087434a844526d101f60a5816d046a031433283b3065d018e00180af005206cc39186d11daa0b143bb868d233201f4297806280fb091c3cf40798e460a2a031c4b90a1901161e18689018226540c88378805301e400180af0e460a2c0ae86d7048600a43ca806904621ae4111824703c63d9c0f540298e46000c057802900f201f4145815d0dae05b43e9801f01021d6c45482251ece374c346820300c6023c11d8b0f087201142a5834701c20f5c6f58ef3040d023e0578723051605743e9825505261f644c28887060e0e741cf895b040d020636b879f0d1a05848cc407d8dae1dec11c82e10d7e1e7c0b0868c80f3007c11a80c500f20cb40304079846a05dc0624061850e3a8a014c003046a00a406280af0e46093c3c781e10aa601e40d740298052038403e81eb000602bc39180610f921b441e2868d0af21f42030c20713d605741cf83df08ca3d9c36882030aa606bc4f78c1b010208c2018c1e1048606bc7c28ebb0f6100a603e81eb000602bc05581db00fa07ac11a87d3003e000c057824306ae00c410381ad1c6600a472b83d704aa07a404789851306031414c8887126e199406c8cc300c1036627681bb1dad00a603e8031040e08d400181db048600a406c41ad800602bc03e81db048622ac4588b9d1b1607a40d685a501b107a63e9823504aa023c0628e01031906b6756815a80630e7c018815b8aa606ba03ec7d300f903661d783b100c1023e232808e80531c8c27684fb0a0213d439581eb078a1f441a886150cae3dbc2e1401f803e00a403e401f800602bc391801f01871ba434782110ab1007e00181eb005206cc00f80e103b602bc121872302da030c0ae82e706ae03641038c0f0406086c0ad87d1073a0f1418784ed1116300c5d888ad1ed238cc030415b8bb2405430a83710359030e00f816d000607ac01481b301c2076c057823504861c8c145821d018a0a640618207007a0f7c6ce933d24c226144c580cb073a004c477880b084613b42b6829b0be20182061c1b30d120f0c2cb85d924c2032c12a856d16920c5a014c02904620b940ae80030e0e02ba014c0290006154c0b680c302b606063f481ea818702bc0ae802b86c2157a014c01f01c206bc14387e90296076c0f585df1206356c11883a50132081a00fc003015e08d41218723005605b401481e90296154c143801f03d6026439685df040e060417a82f3074a0d340d1401f8186052c1ff8559229e059c0fd81fd0fa20d1c1cd83c70236007a0f4c02b02da07c42a981e883e300ac0b68003015e1c8c3c741e9835e00a4015816d0366093c00180af046a078403c808f0189030e10382e7015718a40ae408f8da227ba03cd27f0c8900a6015816d000602bc11a872304620b9417782f102ba18a40f5872d0e561e3c11281e103d6090c0a58553035e0a1c0ff838b034612cc014813e805700ac03c85db065901e6001808f00f206cc01580af046a07a406181f1043223ac5ce80ab0fb50866391856b088a)) (q (ReplayFast.packedGroup 6 0x405412c864f08a6014a0efc5c50b66026a0dfc2c1133d055614a86910cb502ae30d872902aa0ce203dc2350cca0f7c0018243015633bc3f085e705e60bd44c1893700f506c66008ba5116e4c5434341a983620fe4163824a83270b9c1cf8faf196d00361fb8469116a300c6008fd30d8a04e40f385eb001a005a0b5c7ab040a0ad20b3d20d154904f6560865f157904ce1e190c482632ca402d807325d504263338d9c818700041eb801d253902a61e180c3015226e414289c481a30d4c6eb40c3878604ca054cc47137202a41428a1c80b72ca40df403f81a21daa019d1971371007635d8192800300043a580c2802f0ba4106400b9b7e2bca000c7e90016000400e8a7b03660ab40908aa515d601244b08c03196e005c0c6401d800200cc005818d0aa6156400e815d015e081c09881af07be0b9c86e865d018a1b8c9a6401d9ef2156407182150f56257c5ce8c4f0fb627a42c783d704663422000c0330946002c2b3818d0aa615647bc81e502ce000453d81b3139e0ab45758ad5171e25844af896912d6300c6278d8b101600dc00e8af9057a1cec3e88ce1073a1d6c3b78a41007e0a2457981a11e4e37c435840019ef215640c683770066128c005800102ba02bc02d923b050a260c39d8109116a432c5188231099648842e5814d252d016e005803309460ddc7bc8001015e0574121818d0ab207942b38003046a09fc508823100b6031414c8dff1d4626144c182eb1b6224dc386870b04c6134c1198201092a080c45e813c80b7002c01984a306ee3de4000815d031a09fc50882310ab2059c011824105961b6c0b586b913ee0f1424f4001831a15640f280e3042a1eac4b0895f116a2e746278be504261f6c3eb862f1c4a163c23483f7001a000427888c90172121435188b6803b06cc01b8c0115d6273c32f8fd3116e0b941758a9108662bcc362862308fe1d14278849511c222f402d829d0a921c9c00e41098e7628441248ce10ab103fe71280f188de2d2a006c00d08621bba019c00b031a00cc0ef855301e207840d7820707be316406286dd05a503c60c6855901c608543d5825b12be2e7462790d7178e38943ad927308de11ec686922e8067154c7bc8559001600cc53d81b315d62adc56a8b8f0d96257c07f8c4f050a1cec6498da0806715642a9800b006607840d780f106920a4c67f8b97035103c60198553035e002c0ae81e10ab207947bc818d01e204244c28c531c4a324c23780c513de1e4c6864109831a156486b923b0eb601a414c40f1848609541188c1b0af612341728109130a26244c58473110e362c40584b3199e3aec46a838a8067154c2ac8f79031a002c07187ab12be2e7491d8bc707ae0854627904d01fa00049e680e30f56257c5f28b9d189e18bc1098469178e435c4b48d8b12c2300c60080f1253a097c95280330cbe251a135cb9d062900a610987d700521d143b18339052a178432a425b81c61854323424b85860a220fec9cf084a23540fe8338843f177497141fd889e0fc415b828883bf29ec0d982ad02422a945758b8f073e258400b85b48353283c06241a389ba1c6a09dc1fd02d22902098c1b302ba06bc103827f05ce0aa207fc1a315f103c668d8c6c80171fa4005406786820d0c20381df0281002e0d480130c02002c07f91fd01e20f0c033813106c61eac4af8b9d189e04ec0c6821f178e2adc56a8cb503aa2bca09dc067001606a400986010c5203fc07891fd02621eac4af8c4f173a3504101836309da0f0c0c6813b043f0f5c0f7825b15aa27e454b413b92c2257c4b58c01173a202c5e389cf15d62a9455b8ad515f2087c365865f25c904c60d48013001647f431484ed07860e7403389b5026206343d5812592c2257c4b5889f173a2cc4627880b178e107c4e78aeb15222a9456a82bd05da13a41c281ef070e3fcc1478124826306a41e189b50026180407f80f1001618a4033818d13522bac5488aa5156e2be417686cb204903fe3f4818d0352004c0988553094618a427683c3073a002c03387ab12c2257c4b4896b04e222d45ce8c4f1b16202c137813b0df203fc5528ad507b642440f781db1bc20f3c32c413b973a154c09d8aeb154a2be432f89f703de2eb4265837f0b9504ee86b824b0eb61f5436d8751027504c62a9826b0352004c27683c3073a002c033855903ca06343d582790df2257c6278b9d12c222d4138826f026203fe86b83df01fe14a47128a9684f3257c6278b9d03ca09c4137827902632a9455b8ad507b6184401b90871f0a11dc098427987ae435c12583df0faa10347b88a9684e3257c4b58b9d10162214137ca55149e319453140ff87d20f9c1ef8469152e22e482680ff104909ae3f481a9078626d41ce800b00ce154c3d5895f12d62e74405826b1bce298a135cc1b110a2952133ca4f1e7e2a5a11cd321140506a60d482390ab2083c67c4265978e1894836424ba456499c5e342398ea61f420fdc7530d1107be308861515a9062630a922a806326d45e3401d95d62d6c579400b80ce0074005839d078600c2078c0f1047100c63f4820703660f7c2a981af050e306c4c2898b18a6202c64f80e11a820d8c2ac858f03f64b1a005c01d0016062401892f083134a4c6f2400b803a002c1e48de4801700740c480f1055622043148553002606bc11c81e1015e081c00e87e90366) (ReplayFast.packedGroup 6 0x2b5445b8fab0172013c55280691c22074c0818077067d013e7d5837701fe257c6278bbb0206013a014c04b000200745758af90cbe10cc1968a9112be313c4b08ba5158e2b54911802902cd044e45b82eb005e15bc18191ac8097007457c8025065a012a07fca6301db0f0c1b691e7212e0c64076834f24bd01de4b5880b12c23004394882716f1012e4b08c0100022b1c5758af30d8a33944b5880b12be313c5d2865f139e2b5430e84c1009601a402780e318aa3f4c0d48745109a19340fe404f954a0004563895f189e2bcc2608961174a1eec17c804f06ba00a453140698cbe1b14025895f189e13044b088b712ce24a449b82f505e617ac23f86b1096609b43b088d91999013e4b08c0115d62bcc3628ce512d6202c4af8c4f12ce24a45d289cf03520d6c829867f06720ed41f8404b92c222dc4b3892912be0dec652866d0fe9009600e8433065a000400e8ac715d62be432f8961152232941a9866d033a059c53d8327156e1b6c55b8ad512d22ff44af8c4f12c22e9456389cf0052298c11e81db020a04dc2c8804b009e11bc2368025101d00a61b6817d212d0076014801d00ee00040348abd15ca176c3d587a7018626144c1898911de22d46c5856b01eb170c329842d09a212ac17f40698052007403b800100d203d438187ab06162bb41a482af02562ac207ac029000201dc00e806919aa197c2ed87ab06160d640618985130626240f688ef10b622d46c5856d1da2170c078c653016a0356268854901ba20ec47440c38bb61f5c3ed862b13f21d8c20b809b0caa214c48a891311de021e45a856d04ba1712034c08719aa0c2c1c18a53154e2a041b3812a8053007403b895f173a1f5c4b088b5174a000431589f900522af457285db0ec6077c2b6402992be2e7400e862b00ee00040148ac10bb61c0c384402992be2e7410987d712c222d4431876311be00a420a89691b1625845d285db12ba4bea014c95f173a1f5c6ff8c5b0fb60f5c3ad8c4f000226bc55f8a8122d229ac034802903b60552014c95f173a084c43188df0fae1d8c4b48d8b12c2300432c8f570a921b2c0144069950203fc55c401d80d246cc03b8001010e03c400e8cd50f561e9c0b583590d860afc6b280c30d8a26ec57280f514b237fc5658237130a26242b884ed0ea20d3c4778c5310b6362c344858d0172419c54d847f05e60b5424a8d710add030e52d80bd80a20b34048401d80d201dc4af8b9d003a2b946ff8ae2803b06642c4895f173a01dc03480012366021c078922b003a2bb482386c5138625a46c5906713f2259c494896b12c20c8c3ed91491872030c1d483f708d2038c53a8857108603547e981590226192405e82090966079e22691048333257c5ce807700d200048d9808701e248ac00e8aed208e25a46c58c4f12c22e941918acf26ce13046498e770157452445b85b7017219640ed851c803b25a46c5895f173a25841918dff0fb61f5c1099149137e0f5c3b183a908d2210c0558589003a29cc06a90bb14b502ae5ce87d70ec637fc4df91490426419c6278ba518022b34055928c81e306647c7895e810f2b0455e8409157d01a603b8069010e07ec03b8069010e257c5ce87d70eb60cb44af8c4f01e2491a043d2a5188a2a1a034c08700ee079c03481fb8f561e9c1a486c307260242034c077010e079c03b895f173a1f5c3ad806883cf0cb40f340d592d2362c5fe89611806035469a41e78d2e079c66a830b0f561e9c584939114fe0d240718359055e1b0c54189a300a2197c9d58cf503f626d453e89e918ae26144c488ef18a6216c6c58e7705ea0bcc83387af04024b243948679071643dc2b742019e021d8c3b2864f010606ac3ee803a83f7425c1e192b5069e182418d41e792be2e7494f89691b16419c4b08ba51796257c6278b9d1802197c3eb821318b645244fa87631e0202ae45b8e77017202ac28e8c9903b616dc32c408780ee0cb40434155849a294a043c001157a0e0c540808706161eac0fd8aa6810f000455c838312be2e7462787d70eb62a04078858c80ef185403b4085810e0a5443e8ee880ef0cb4310861f0c362b3c5658ee700ee46d43ae86c519f61f2c042896112ce257c49b8929173a471c18b911b01b3050c04388b910de003a03bc61b1366000455c8acb0c42187c03b80e318aa1eac4b0895f174a300c49b8b9d1ed205546ce87d924ca0f5c1f383f707e2036419c81390e52005c22681b082ab038c3d5896b101625a46c58bfd12be2cc44b08c03174a300462a861b1366188430f875b0eca1f5439983a908d221e442181550d961fe4774864d1e26043c3578069123101de000861b15722b2c03b926503ce36744c28bf506162c243d5931f123207ee1a4812a83cf1d6c0f38069045d079e310873310f2187c3b2846907be186c4d987ab12c2257c4b4896b18022e945ce8b311b16202c0aa86cb263e3ba40ed8a5500120db448c812b84760eaa03bc61b159604ac3d5807712be2e743ec83d717c2058c1b481fa82572e0411740778c3e18843b283bb119a1ccc43c883308d21f5417c86970c3626cc0008ab90f5625844af896912d630045d28c4f1b16202c0aa86c30d96121c77481d903b619340f3812b00ed079e65280dd1a29055646f8ce503ce1a4419c8155052a152421084530ae5079e3948cd10d0507960b685db035e)))) (q (q (ReplayFast.packedGroup 6 0x18840424053803a001c01089b50df200c4720896112be2e744f48001003a001c0108009136a1be4018803d175e016c30d8053116d016e32e86a50d322a1c0688b330f4d014e1968784807b29f454d89a706a62c24362865d12c2257c4b581e318f22e945ce880b0c3e188404a835b07ee1a447f980058a8e0012018cae315122a740de835305da1bdc3f8400995022afc18283e506a625844af896b173a2cc44058a952596278463189051c5614ac00440218e7604ec1e1868907320dc41a792d8803b001c39d876f030240640f4871d0666004c975837106ea0dbc02d81d704f60a8c13b840b063e006407280bf025e072a003c007046a000403e816d0366090c00e803d0c2a176c010815d0062031414c8e0100f63a8c4c18989018601166c584d88063001c000816d007a176c0d98615003a01f43a580310042057480a80e1064608d448b84450ad623ac45185c309a2014c12681ae804305b42ed81b30c2a08d402280c505321994700807b0042260c103814d126e0f0c0d2870c808b05b42ed874b1ece1b4448b8045088a081c2b5826b11d500c62ed81b30c2a08d4121825504621f6c63d89851306262422288ef116a24dc3368d8b122e15b42e284150b8613640628299016620bc26884d30cca1c34278826908d1007e2f684f8800f00c401e801d0e960004003801f158e2be405285db12c22e942b6856b0196111448b8af31f2e4cf4090401f800e00c401e801d0e96000403485db003e02963d387ab01c61b0c37d401f92c2257c5d28b9d0ad6007c0c44069952a18541ef831518f226143618bf50f56335430640078062007400387ab0266038a003c00700d22bcc01e8001158e176c57c89cf00620ddc00e874b12c225a44b58ba51f2e362c405856d0ad613640658445026629ec71080c301c607bc4ce8a63014a0f5c85d40a58842073405240c3916a170c04384d3002e2152052c1ef023e1ba4150836702821a52034c03d0002001c56385db003a1d2c7b386d1122e011422280e30b05001e1bb803d003a1d2c337800700d2176c0528aed017626144778bf50ad61eac222821101c502ee2ed8615178e095c3158853010e244c4b08655082e1eaa043cba5010d02962ed8615014a26144c1898911de2fd445a8d8b0ad603d43d340a58bb618543eb82130ec618ac06184690f562184429896104ba0292003c03d00620074000861500d2464455f8dfb0fae1b244c28aa717ea001c07187aa80d300f430a8031003a1d2c0008f670da2011407187ab12be2e744f387d6806300f400e874b000201a40188ac715f22a4455285db16120bb44b08f97174a2bcc00f856a806326d4337807f006226144c1898917ea22d46c587ab055e18542ed80a701ea31e2053cbc70bb634aa03fca81152a18540534069807a0074034895f173a01fc57c910b151501fe00e806912c22e9401e874b000202ec5638a9100fe176c579856b1f2e1114172821114f502ee01e801d00d2257c5ce8961174a000405c807f0c2a36ca03fc01d0e9601fc48b40b9a2162a02034c74b0f564e441a480e3212e20542878210801300241f881db00c321e4774403d803a1d2c01dc6e91ba60242012c61b065a2ae200ec01d000205b401e81b3046a02bc13f807d004a176c30a82350486031414c8e011d46322c0108985130626240f680bb11de24dc6c58e770ad623148f584d90ca6113401d81f504d20152012c00102da02bc03083230bb606cc30a82430d2e00940ae901501c209340d782590b1a07140348985130623bc7ed88b512ba364a034c61522921f5c109876303c90096000816d0bb606cc30a80af05f200944c28983131207b4477885b116a362c73b895d0ada170c69a80f080c3176c0d986150486095411887db020e26144c1898911de201445a8d8b0ada21542e284d904b900f600e81b3007a0a6406280af04fe08d4000807d02da0cb412181af050e01842b886451e1e02e44c2898311de314c49b8e770b1a47ac385847f03ea0a02025c0e5063900f6034801d04fe08d4000807d065a1a5c0d980af000205b40d7803d02ba012c06a88f9130616343eb846f0eb62d2a06ad0a30486300445b8fd303620bac22684530d66004434189330d9900f60d781b3004a2614629885b1e0203f460a8231007a2eec07680e080d30074035404b82ba06cc12a823105260b9445b8bad115a260c4758883199e39dc0ab402598b60fcc118401d803a2bac0128b0919f60352012c001003a2b1c5758af90cbe25844b4896b18022e9445a8d8b101600942ed895d1da222dc2b6804b14f63da403482e50d8a0356548843315e5012e05a84d90bb60be402590671a6a170c06a865280972bac0f7861302262bcc362804b06ba0d4c531824d1521012e0658ab7139e03fc02581cd03b6298c1b681908227010455b410391c603ea07fc1d9030603ec213842111be0ae41f8404b8cbe196c01d80298e52209c341402592d2362c4b08001003a2b1c5758af90096419c0148a7b004a2bcc362806998021d145d2865f1fa6044a014c04b003a2bac57c865f0052013e4af8c4f12c200045638aeb06920d741a98a63152210cc11b8af30d8a0cb456a869f0b1a11141de846f0dea01444274029803a012c57c8029065a25846008001158e2bac57986c519ca0be44b48d8b20ce2e944af865f139e) (q (ReplayFast.packedGroup 6 0x2c0d9816d04aa08c410386150bb6442c1e189851306262447788b51b16171469a814d17c20b4420881a10ada00440658349063500464c2889311de260c0f6856d010e02c40af400b8012002c4da8aa514fa31145e3400b800e1cec00083c30d121764008800b158e2a4468983531a2a438c531400b8022001c39d8689078600240008013069202b4581831b0336083c1bc80e50a0e068c4b782450f2a002c51a89851aca31da009c011000e1cec34485d907860024000801301522ed4005c0b9254a1c0c00540138f562ed44b089f5116a0992008c0070e761a242ec83c300121be400087bb0022273c5638aeb152207bc3098617057a0d4c584897f1a2a05d4054896912d611540658af31b16202c2cb831b01fe080c16f88131c66076c1b68a6280231854004c0070e7600ec0038009036602bc00e805b040e0f7c008815d05ce005c0ea80c50fb6197473e40118012001c00e805b040e0c8c05781b300fa031432e806b002613b419683df0fb626246c58985018a090c0d7885b18ae316478782f505e611fc00888e90a92020c32c81db0fb6261462980c5048606bc42d8c570b1e0bd417981c68027001c00e873b00264bac1b8929300e9007600480af000205b40d980070e761be412a8231003a057414982e5002e0084103839f0fb6025c4c289831316098c443889f101607fc21e8edb199e37b465293648043001c39d803d000e1cec09d8030803b00240d980070042081c057801d018a19741188107002f01ac004c0070012016c37c80010f76005c4e78ac715d62a9415e81d50f4e2bcc4b08c01174a300c01280e3024229ec09c8edb073e0c2406987fb1cee204a012c01700022b1c0038aeb057a1e9c4b48d8b12ce24a4004805b154a0754579802d004a0f5c1ee83db00ba419c02785d9017e01cc329851f184d013e02780710eb61dd414480ef044648da038c73b00e1017602d8aa507b60f7457582bd0f4e25a46c58967125225846008af30cba1be43dd860f009e17641b8834f00ea0a340428c270a4e050c1f880731176237c02e81d90e6a326407d40858a56042a027c73b00e202543ad8223051100b600b8aeb000e00240ea8af30cba0af43d3835d009e298c30780a5046d00965638aeb057a1e9c4b5880b12d2362c4b08ba518022bcc02d8aa500a60d6c012802d0bb21f3c69a8a6306c62d52016caeb139e1cec37c87bb25d613b4199881321f2111497683bc804b2bac15e87a712d6202c579835b00b62a9402982f912ce24a44b08ba5139e1cec37c87bb0c1e02141448c270446149c04a802500e6089c01640958e764bac05e8071066607c45204085857a1e9c4b5880b15e61d6c0388371069e1f3c03a8085057610940ed8a6306c64902042c52b0186009630e832d15a9005e003800900b6000401283df24620f9c1f489a7152a02140718a670f5607544b08a9d174a3da432e86c50f56257c5ce8967125225846008c391fa63d3c1fb8649002e08244cc408580b60f7c54a873b00fa2a74362865d19f625844af8c4f010a0d241ae8a4f046e0cb41a7833324ca3b8c34f854f045902161ef805b00fa2a7467d89691b16257c5ce896712520fa41f3808520ce025205fccfb12d2362c83385d925de01ca05ec73b25d601c41998a410182032204ac65d0d8a1cec61c89530eb601c4039c371069e4bd40614025800e016c37c802500e602f4071820512c2257c4b58c03113e2e7440580bf1c5624140298bed012a21cc0c98a7106b6030a05fc20512d6202c4af8b9d12c22a6c53389a706b623547e98bed2292446c32440bd80e61a5c0128007001202fc1ae80d101aa296411b80a50c1e31e436180bd1ac903561a480070e7633ec4af8b9d1b3a1d6c0388371069e1f3c3fb40d180b61cec54d8a4f19f608dc4af8333014a2e7430781770fbd02fe02d873b0f56257c4b58b9d101602fc6ce8e2b00a624145f68c1b0eb601c41b8834f00ea0a34061832d1595030e1f887ab12c230040cb86c50cba12b419c40bf92be2e743ed8085865a4992039c025000e002402d807301c61eac4b0895f1806227c5ce81d514e62a741cf810913f101ce003800900b61cec03e8a9d010a0d7452d823700e60ccc052860f18f21b0c6b28051059a3c7a052c333069e1cec03880c9148207047f740858df21eac4af896b173a202c6ce8bed1c561d6c01f807105760d3c21281db046e296a03ec73b0ede1c6c1b28071a5d601c40984025800e00240008abd03aa2afc362802518f1016e39d813b006200f619990cb012100c61e289090121002600386f900021eec00489cf158e2bac5488353161225844af896b174a2cc4405803115e6197401e89b5154a0d6c452822900a614dc016ce770059014e0ec83a3084100b6016881305bd00f632e82bd0042029453d403184fa001a004c0070df20004029808500fa26d400480e3186a1eac4af8b9d12c22ebc018803d00b622da03ec007010a000402980e30f56257c5ce8961174a06fc8a480bf00fa4a641f383e51a3636441fb8a871ed21b1432e8fd30c9222dc10481e7002d01f639d87d90eb601f205fcabd15022afc4688a6b0d8a02961728ff2810b014c07187ab12d6202c4af8b31173a001c37c8697010a26d461a80e3175e45243db8e2f057629f498e8a64810b001c39d876f00fb3384048407b8c3e) (ReplayFast.packedGroup 6 0x324c3eb801f0d4602aa00ece0b0bbe00744954045808a01f401e814b0bbe0574013800304fe00e460c4001800206b2068c001054d028600080a0806b000401a40cf80020522066c0010315032600081c2818700046e840c18002049a05fc001027d02660008098817b000406640bb80020c4a05cc00113a902de000817a816700045a640b180023582054c0010239029e0008d66814b00049d9409b800246e204bc00123d102560008186811f0004936408980024a0a032c00100c9021e0008b00810b00044e5408380022bda03fc001151d01f600081ea80e70004530407180022b12037c00115e101ae0008afe80d3000455a406380022b4a02fc00107a501760008ae880b70004551400f80022bc461c83f710da0eec46e8af723d2380400789fc809f039c7744049876e1162021c00100850116022803d1952052c01380c6808b000401e804d004e4ecc3d5804392c2257c1528aa301324b9a01fc625177500f60008224807732a4705403980020b9c086403382c638e409d40318f4e22344b0402f95362a5464c8a9280031fa4000402d8d922a9a00ec617034e1952009c2e509b2176c5d2899d17963afc33688b709e212cc07c883f10aa043c6158fc90023021c3098218801b176c2b5856d0c2200dc8438c2d0a8a40c45fb806e80170d842b14009937232e40194007813e033a000c001000e00240058013001a05b42ed81b3003a02bc0168615062a0044103402d8e76261447780218ad6111401240118e761f5c3ed875b07ae0454008401d8366057412186f9003a0084103831505ce07544c181bb116d00862ed861506ee00b44c18989008a0082016c3770bb6185431582130fb6008445689131dd619543298089083216dc02f8ed111d600e420b804280432e947898020803b176c30a895d11d623c45d28b9d100e244c31582131dd6195475d8709052a1974363820916f5003600980e300160024003873b00021eac4b08ba5001a2b1c2ed856b088a0074012c6e90d19007607187ab12c22e945638a7b133a298c2ed856b10c2034c4b48d8b09b2273c6018aeb0ffa32dc00e8021974a15ac2268fd311b6021a00ec24d03dd0036000801301c61eac4af8b9d00160024003873b0df2003430a8bc70fae0f5c3ad8115002201a400bc5db002d00460bc8160801b038c3d5895f173a18543eb821312d2362c4b088b50df218ac18a801114d62af40068eeb0caa026c01f81d910a61b1432e85c504e63fca006c5dd0bc21eac4af8b9d062a1be40088abd14d626bc315861504262f1c4b5880b12ce24a44b0832303aa2afc7df8257001a0dca009c00700420024000801302da06cc2ed8615003a081c0c2831513ba260c26590da8043004c05780090002004c0b681b30bb6185417c80070df20074103831511f626144c1898903da23bc45a8d8b0ada15ac73b85c50b8634d422680b30a32135c06e883b11b900760048001002605b42ed81b30c2a002c1e1803911d624442b68d3501961d5c070401380160024003800100262b1c2ed801d06ba2f5c0ea8a6315d62bcc0ba8cfb156e014437a824d0c722b5200ec0090002004c56385db000e1cec3d5896112be2e94627856b088a00743468917277a1b9c5798ab7196a26e456a401d801200040098ac70bb61eac4b08ba50ad625a46c588b512be21844e782f9000e1be457583bd1cee113400e8aa51c2200842e185c50ca6146426b80b3037100862ed87ab12c22e942b5844d1cee05d415e89691b1613644b5880b12be21844e781ef0c2640d407f8af30cba3fcc03180b51066237c0fc80dc803b00040098009158e2184065800b078632f200bc61512c2257c4b4836b174a22d45ce87091b16007c2b585c304263efc21689f28027005c0058009000e1be400080130c2a176c00e83df062a23ec63c80a7130613dc25588b50b8610b428c84d7165a152200ec5db0c2a00744c28983131223bc45a8d8b003e15b42b585c30b8a1364329842d11ae097200ec5db0c2a18ac5e382130fae02ec20b803f0a4a023a008c5db0c2a257c1b58b9d0021004e39d801317ae075455e8cfb157d005e0058009000e1cec37c80010f56257c5ce862b002e004e4af8b9d12c222d417c8615178e0c541eb8a950d122f842ec814d1a2630dc24c8a5280170024000800b0cde004c149801d048606cc0b6823102ba18542ed910b05ca40544168a1113060cd44f181f3116a170c2e28435016e06ac2828843021d00760098293000e002c0048001003a2b1c3d585db12c22e942b5844502dd0076009800700121be400082930f56257c5ce80b90c56005e30a85db0e120c5405d4013800e2f5c005401181761c22005c009000e1cec00087bb0026002c00881b302da02bc11886150bb60c54083801d130500468fc837700222b1c5758a910bb62c2415e835305da05d468a895f12d625fc7f98ab71662384440584550cba02c40298af3005e40d41d08124802300441bb807f06a62a1c38186150bb60c5454489830ede22d400b4013802606cc0b680af0462057488586150bb6260c508801d916a092400bcf550b85004e14986f90026273c5638aeb152229ec02488610bb60af4172896101b6034c094897f0d660ebc22a881306721e6c68740138526004637c86150f56257c5ce80b9254a1c0c2ed836b0e11002e004800105f2))) (q (q (ReplayFast.packedGroup 6 0x7610e80128033083c009401186da004a002c00d007a009c04c814b0032021402e8083017201fc052800500c61eac4b0896712be22dc3368929189e0bc401b878b08de004403787771bed004636287f4800b006401e8027014a003404c807f0172020c02e814b000a01bc0208069061625845d2855301750016042800d06ee1b143d4896112ce25a45d289291b16275c8fe80710bb632944bf8ff30cda1364226800509e2215400840198026003401e80270132052c045801d006a35ac2ef8e0b036e00c401d89710d860d2411788a3013a01442e293ab029a4ad492d904f0032116c8c282dd048e012a01ac01d007a009c045800d0132052c0208031806200ea00ec03d004e022c006809902960074009814709363594063401d8116382c4bb8bf5060a00740db402f80b2004a00ec01d0146259200ed1c30d8a0222006c01d001a02b401786e9008d00be017800d003a0d74039402f807a009c045801d001a094411f865f069200bc12786cb019100be009801d001a00f4013823f0cbe02b41a482cf00ee1b14064400d801a00741a4808c801b00f4013802f001a007405c808b003a02e401e814b0063382c0438976801b004c251801d005e02e401e814b004e022c0a38e0b0bbe25dc4b8897b11de314c4518d8b00621a5c020822f008617140068bad027a3b9c2b58f19085d003601e814b003a02e42ef822f0b8a1e142c78325035600345404031807a052c00e80b90116067a017c031007a052c0138035052e35943d38961174a00bc02640358652004a018c013007a0b3c0a5803500b60174018806f0d8a025201ac01300a200741a486f527560b3401e8045059e009c0e882c9028e052c4f681b712ee23bc068806d019600d4009805f00ea0c84033811b08b6045a01ac013007200f4022814b028e177c01389ed12ee23bc16781d1036e03442b584452366306403680b512f6362c5fa8d2d18a6014437a82cd059204b40b981dd01ba006441a85170a9a130c237848b006a136401b811708d22b2c56687610289034655f86c5157903260099045226a343a063c39d2089030603f835500e50136026805c81730d4c03f408797ea065203bc35d14b5007603b80c7019200f40a5801d01820b14111800b010e225442f80b88017002c00940c9807a01dc0638063003a1eac4af8c4f02961ddc5b38cb0818f0074061c03d013a26e2060c07700b6007401e829700fe0bb401380a5226d01e603c8012805f022c6008bd10f8237641d28a9b0cbe00ba04dc14b0079023e49880128103004c11d8361075501de009801d007a052c013803b0e460a2c045405399d6294a027c1470025013605d8068808b0444009401d803a01bc01e804d008a1ba403980270106016c023807f05da371466a40458072004c00e804d016201cc01e80270106016c037814b00ba033c3d586c512c2259c4b5821f00ee300449b89291016013c0b2836116f223141018319073a01141da84751861013e02d808500fe030c4eb8053009d0136009804d00b30874374841d1005013600e806f007a016c0a5805d0d8a1ea44b08ba5006201a406691fd017500c600986f5028e0144038863901820934031401d807a00c400e80590102013202cc03d02961eac4b0895f17a2313c2ef8bdb00b102060a585530f5625845d28bd1024607dc3918080803b0074361804d008f1bec0094031803a013401e814b0f5625845e885df00622f6c04d4031879a004a00ec03d004e0074018803d02961ea44b0896917a22ff406491fb008e1ea44b08bd1153e2a5c705820b0cca05fa018c01d009a00c401e402b8056004a018c7a912d22ff44b08bd1174a052c2a981f723f61c8c01880818026052c0158211088a020466f80eb15010206047856b152900760098081025a013401e814b0f5225845e880c9018e27ac00e40c780260d8c046d19f0025020600983cd009900c60188a5280b3099c53e401d807a009c0a580590f5a25a46c5895f1662259c494896117a22e9400e8bcb006100764d78ac115022a9c1768f93003901664d380311529013601e8027011600f40a5804d00b21b147a88a9c80b33d4454d404d811611aa023c5df1b4901161ee90fe80872f2c4d7403985f2004a00ec9d701ae0072009c013052600e434b80d1008605740a783570eb61dbc3bb88a9011a038400181b3166a0ff467b82068087038c009403980260a4c01e8027013201340a5804501c6034415a8253007208d410383570cca011c07088f900b2078465a8043035d0166337824d08ca0202022c03d009a009c0a580132366038c06880c70072400a009c03d009a052c022801301a61ddc8cc846f00b206bc1c8807c80b30114069803d0d4e1ddc8cc86d1002601f41298027009a00e40a585df1afe080c2a9805881a7004c03e8253007a009c0018235009a00e4062866519b5010e197855302d9004e01e804d029601140218777233211bc00987ab12be313c06a803700c5004e0228043007a1a9c3bb91990da20134013814b0cde036c04187ab12c2257c4b48c031662313c6c580e500fe154c038886101a6004a072c09900b6154c65b820300b1010e01e804d004e036c041806f0cca010c3d540db807a013406ac29f029502ae3a78e3f00e9026e54e86c91525019649790f10671007e6c88ba500c6026c0328c5f0b1a) (ReplayFast.packedGroup 6 0x30b4260897709a623bc17f856a80230004143817080170004002803d0296009c11a80030aa600440058e0b12ee23bc0b680090bbe00742b5806d088a032c012874d00b5004601e802b00110036002937f0f8900260028001000e00f40a585df018a009c11a8665000602bc3df897712f225ec47789391b162314004816d145200341188011035e3b44616880526e900460088001000a001c0068231007a009c00180c5015e00240b68a290296177c3df897b1b1625dc47782350cca03840ed8057100a040a008c005000200f40138003018a02bc004816d1452078437a814b046a003400585a9002201444dc8023003211b413080750f2a2d4c7b9400d8002001401e802700060314057800902da28a40f082350cca0264103800d008a06bc1438038801b00040028007007a009c00180c5015e00240b68a29029608d42ef87bf12f224e4462897b1b1625dc477866501c2076c04f805709b203ec06f88df0ec20fc2004c005000200f40138003029603142ef87bf12ee314c00482310aa606bc4818cb501c2013c0f0400b8002001406285df0f7e25c43328282801300140038001007a009c001814b018a08d42ef87bf12f224e44628971114602bc3328099040e154c0d78287017e30dc35a84d31c2205440a9876100a9001e0008242800b01f4000c007001a002c013809900fe00240028777029601cc1ae80010d861eac305895f189e3cfc4dc806280170014003807300d6002c009801f1bc601c2009c0050012002c003806b00e60d7400086c3065a018c00a807f014e041400987aa802b0024006818d0035004e4af8b9d1662313c3ec80292249002e004800700020174365806901020164035800500e60d7405880a9206a1eac041895f12d62e74405813500660182003c00900021b0c002800d000e023c00e8077001e02345b9874d006e016c07b800b013a4ad2005c00700120004361801d001a01dc0078e29001a001c00480770e460014005939112c22f443df801d0e9a016c00086c316e6012c007845f010e32e4002939112c22f4405992a700a62d44929400980020034004803d0296005403786c900d2003c03885db0025005601e814b002a1794004800d000a009c04c80ad004234544bb80cb002d004e01e8009001a00140138099015a00740098d1700850056006803d004e0264004800f000a007400086c3002a2a040098b090086258407b8bd1072e24ec3be854d04421efc3918dd30f3e0b8c95a4021800a23bc5fa806d2722032c02f4017941a025200ac001005a2afa009c0010d86003401d803701550026003800100ba1b140374007801a00f40a580270132022c2f1800527210006002800d007a052c000807306ba1eb44af8c4f0142026403f80071e7e018a003c02f0011000601e80010296001c03c81b6801300040048006800300540178071007a052c003800d002e1d3c00080370025005e0028015005e01c4006803d004e026406087ad12c22e940a580070bb6008200ac005001a00f40508099015a00bc0a580070f5a25844b3896912d62e945e8892917fa202c8fd8031012a032c07b806d072e2afc5298a81158224ec4eb8049002e145c1f8801480630e7401e818f029500be006800f000d0056032892f002900a63ad8cca80371b4404880310482264c6858b7300361ae401b8deb072d007e007800c802f073c1f1810108420e74009c0cb0129003e00e86e90026261c3a7804700b5001e002802f00e600d4038800d001e009c04c80c10f5a25ac405814b00fe020c4b0866d174a3004052805d016200042ed8029000e15aa007c02f006a01c4002807319aa257c5ce8017010601744b08c0119ca02944b5880b06ba02c40078029003d00ce1f38ed2803f0014039835d00d6021402c87d90fb61d9403d400f805e017400b8083014a00140398cd512c201ac4af8b9d2292259c494893700de2c4465d800e802f003437c802f006a01c4002807319aa25ac405895f173a0d7403580b1002e4524019801f00de00fc1eb8397009a00dc199896e807f1f6462687b6803f00bc035803500e200140398cd512d2362c4af8b9d0df2005c62789671252258402e8b11065a007a01ac02f000a01cc0068035031a00fc04c807f23a2257c6278f3f042900fe017818d000a01cc1ae87a9007e257c5ce806b178e01661eb8059014d00fe0178035007e025c03780050aa6033a04bc005005e01cc1ae806b012e086a01fc02f00de00d4052808300ba0014039814b00d6025c1ae87cb0f52254c1f6896112ce257c49b8929173a2c4405b8c39062e06d406c4035800a00bc039802700d6063405180350aa601fc0608063193a00fa051c18d005e009c035805d000a01cc037865d06ba1ea44b3895f12d224a45ce8d8b162230e40e488df004e01bc0c6806b000a185405e84a30aa60332017c03d029600140068027011602640174035801a154c0028559050a09041158239233a00d41fd401b82d21b6c8948d23252a123c00d402f815a11aa002c02f0009004e60b8012812b3624009408d97ae004a044c9eb0025021e074801280ef0a2c00940758232004a033cd470025017e99e8012807300e473c405ba412004a02cd16900250136827801280972e9c009404781e6004a021c31f002500ee1df8012806f0f0400940358622004a018c2170025)) (q (ReplayFast.packedGroup 3 0x7840208008801b0014000800b01360034007827502da17943794011800200140b68e0b18522572007c0810011003600080a10005002e00280010012002c368803d029601e400882310bbe022400780e1001a081a008c46513dd002e000800b01c200f40088231000a00040a585df1206056a008c001000a00f40a585530016009c04c8207012625ec6c580050bbe0042005c001007a052c013800304fe00140008e0b12f6362c4bb8c531b62177c057804f00ce154c0f08203035e0a1c3438ec10b1900260008005007a009c0018235029603142ef80090cde002c0d7828722b623e44898cb503c211940b68e0b11ce) (ReplayFast.packedGroup 2 0x28001000e002c0b68009014217bc00187bf12ee314c01e8777233211bc00681af050e1632006c0c30011001e0028001000e0034118800b02da026c2f280af00121a5c050800304fe1efc00888d312ee25c40d98c531146003c0d78287183202fc0e2840f0b19003e000809b0016028400180af0022)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2458313 : (runProg 6 (evenMask 217) (s2458313,get4 s2458313 0) p2458313).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1.H4 := by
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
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
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z498 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z499 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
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
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z606 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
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
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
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
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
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
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1005 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1008 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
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
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1165 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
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
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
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
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1325 := (m.upC 26 0 [27, 24, 10] (by decide))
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
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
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
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1587 := (m.sepC 31 (by decide))
  have Z1588 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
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
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1747 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1771 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1864 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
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
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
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
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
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
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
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
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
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
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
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
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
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
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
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
  intro h32 h44 h48 h58 h59 h61 h84 h105 h120 h122 h123 h125 h128
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u20 := (R u84 Z951 84)
  have u96 := (R u32 Z1587 32)
  have u41 := (R u105 Z2064 105)
  have u112 := (R u48 Z2435 48)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u121 (R u105 Z2942 105) 121)
  have u89 := (R u121 (R u105 Z2944 105) 121)
  have u64 := (R u128 Z3264 128)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2458313 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3328,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z840 u89 89) u113 113),Z3968,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1575,Z2372⟩,⟨⟨(R u7 Z295 7),Z3559,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1043,Z4066,Z1043,Z1043⟩,Z1763,(R Z2562 u58 58)⟩,⟨⟨Z480,Z3724,Z480,Z480⟩,Z1275,(R u6 Z1925 6),Z2706⟩,⟨⟨(R u6 Z648 6),Z3881,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1445,Z2156,Z2843⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3378,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z896,Z3988,Z896,Z896⟩,(R (R u32 Z1610 32) u64 64),(R u48 Z2392 48)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3593,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u6 Z1077 6),Z4087,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1798,Z2604⟩,⟨⟨Z512,Z3780,Z512,Z512⟩,(R Z1321 u122 122),(R u7 Z1971 7),(R (R Z2752 u113 113) u125 125)⟩,⟨⟨Z686,Z3908,Z686,Z686⟩,(R u32 Z1483 32),(R Z2221 u123 123),(R u57 Z2927 57)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3425,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z939,Z4010,Z939,Z939⟩,(R u105 (R u65 Z1681 65) 105),(R Z2429 u112 112)⟩,⟨⟨(R u65 Z399 65),Z3635,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u7 Z1126 7),Z4118,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1847,(R (R Z2646 u113 113) u123 123)⟩,⟨⟨Z574,Z3813,Z574,Z574⟩,(R (R Z1371 u89 89) u123 123),Z2011,Z2784⟩,⟨⟨(R u71 Z726 71),Z3928,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1513,Z2285,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3488,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R u84 Z1003 84),Z4030,(R u84 Z1003 84),(R u84 Z1003 84)⟩,Z1730,(R u57 Z2496 57)⟩,⟨⟨Z446,Z3690,Z446,Z446⟩,⟨(R u120 (R u84 Z1196 84) 120),Z4139,(R u120 (R u84 Z1196 84) 120),(R u120 (R u84 Z1196 84) 120)⟩,Z1890,(R u84 Z2682 84)⟩,⟨⟨Z612,Z3859,Z612,Z612⟩,(R u84 Z1403 84),(R u121 (R u105 Z2107 105) 121),Z2819⟩,⟨⟨(R (R Z790 u96 96) u112 112),Z3948,(R (R Z790 u96 96) u112 112),(R (R Z790 u96 96) u112 112)⟩,(R u32 Z1539 32),(R u48 Z2333 48),(R (R Z3237 u59 59) u61 61)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3337,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z863,Z3974,Z863,Z863⟩,(R Z1581 u96 96),(R Z2378 u112 112)⟩,⟨⟨(R u71 Z301 71),Z3568,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R Z1053 u69 69),Z4071,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1772,(R Z2567 u58 58)⟩,⟨⟨Z490,Z3739,Z490,Z490⟩,(R Z1292 u58 58),(R u70 Z1941 70),Z2713⟩,⟨⟨Z656,Z3885,Z656,Z656⟩,(R Z1452 u61 61),Z2170,Z2847⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3385,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z913,Z3994,Z913,Z913⟩,Z1640,Z2396⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3613,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u70 Z1095 70),Z4103,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1806,Z2613⟩,⟨⟨Z524,Z3789,Z524,Z524⟩,Z1330,(R u7 Z1977 7),Z2760⟩,⟨⟨(R u7 Z695 7),Z3912,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1488,Z2258,(R (R (R Z3074 u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3433,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z979 84),Z4014,(R u84 Z979 84),(R u84 Z979 84)⟩,Z1696,(R Z2433 u112 112)⟩,⟨⟨(R u105 (R u65 Z412 65) 105),Z3645,(R u105 (R u65 Z412 65) 105),(R u105 (R u65 Z412 65) 105)⟩,⟨(R u71 Z1139 71),Z4123,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1851,Z2655⟩,⟨⟨Z578,Z3820,Z578,Z578⟩,Z1375,(R Z2034 u56 56),Z2788⟩,⟨⟨(R u71 Z732 71),Z3934,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1525,(R (R Z2301 u41 41) u61 61),(R (R Z3184 u58 58) u64 64)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3498,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z1008,Z4051,Z1008,Z1008⟩,Z1741,(R u57 Z2503 57)⟩,⟨⟨Z453,Z3696,Z453,Z453⟩,⟨(R u57 Z1225 57),Z4151,(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R Z1901 u69 69),(R u120 (R u84 Z2686 84) 120)⟩,⟨⟨Z622,Z3863,Z622,Z622⟩,(R u84 Z1410 84),Z2135,Z2824⟩,⟨⟨(R u1 Z798 1),Z3952,(R u1 Z798 1),(R u1 Z798 1)⟩,(R u32 Z1544 32),Z2337,(R u128 (R u120 Z3292 120) 128)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3352,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u84 Z875 84),Z3978,(R u84 Z875 84),(R u84 Z875 84)⟩,(R Z1585 u96 96),(R u48 Z2383 48)⟩,⟨⟨(R u71 Z309 71),Z3574,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u6 Z1063 6),Z4076,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1777,(R (R Z2591 u113 113) u122 122)⟩,⟨⟨Z498,Z3758,Z498,Z498⟩,Z1306,(R u70 Z1950 70),(R Z2724 u61 61)⟩,⟨⟨(R u70 Z668 70),Z3897,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1462,(R (R (R Z2194 u41 41) u44 44) u59 59),(R u128 (R u120 Z2887 120) 128)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3410,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R u84 Z925 84),Z3998,(R u84 Z925 84),(R u84 Z925 84)⟩,(R u1 Z1653 1),Z2408⟩,⟨⟨(R u1 Z370 1),Z3618,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1105,Z4108,Z1105,Z1105⟩,(R Z1821 u44 44),(R Z2618 u59 59)⟩,⟨⟨Z533,Z3799,Z533,Z533⟩,(R Z1344 u59 59),(R u71 Z1993 71),Z2771⟩,⟨⟨(R u7 Z703 7),Z3918,(R u7 Z703 7),(R u7 Z703 7)⟩,(R u32 Z1493 32),Z2265,(R (R (R Z3078 u44 44) u58 58) u64 64)⟩⟩,⟨⟨⟨(R u84 Z187 84),Z3441,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u84 Z983 84),Z4020,(R u84 Z983 84),(R u84 Z983 84)⟩,Z1705,(R u48 Z2450 48)⟩,⟨⟨Z428,Z3656,Z428,Z428⟩,⟨(R u71 Z1150 71),Z4129,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1866,(R u120 Z2674 120)⟩,⟨⟨Z596,Z3830,Z596,Z596⟩,(R u32 Z1381 32),(R Z2059 u112 112),(R u120 Z2793 120)⟩,⟨⟨(R u48 Z746 48),Z3938,(R u48 Z746 48),(R u48 Z746 48)⟩,(R Z1530 u96 96),(R u105 Z2309 105),(R (R Z3209 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3517,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R Z1025 u5 5),Z4056,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1747,Z2542⟩,⟨⟨Z463,Z3712,Z463,Z463⟩,⟨(R u57 Z1232 57),Z4156,(R u57 Z1232 57),(R u57 Z1232 57)⟩,(R u6 Z1912 6),(R u120 Z2690 120)⟩,⟨⟨(R Z631 u69 69),Z3873,(R Z631 u69 69),(R Z631 u69 69)⟩,Z1417,(R (R Z2142 u41 41) u58 58),(R u120 Z2834 120)⟩,⟨⟨(R u1 Z806 1),Z3958,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1549,(R u48 Z2342 48),Z3317⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3372,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z882 84),Z3984,(R u84 Z882 84),(R u84 Z882 84)⟩,(R u32 Z1595 32),(R u48 Z2387 48)⟩,⟨⟨(R u71 Z313 71),Z3581,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u6 Z1071 6),Z4081,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1786,Z2595⟩,⟨⟨Z504,Z3763,Z504,Z504⟩,(R (R Z1317 u89 89) u122 122),(R u7 Z1962 7),Z2736⟩,⟨⟨(R u70 Z676 70),Z3902,(R u70 Z676 70),(R u70 Z676 70)⟩,(R (R Z1479 u89 89) u125 125),(R u105 Z2198 105),(R u128 (R u120 Z2899 120) 128)⟩⟩,⟨⟨⟨Z88,Z3417,Z88,Z88⟩,⟨(R u84 Z931 84),Z4004,(R u84 Z931 84),(R u84 Z931 84)⟩,(R u65 Z1670 65),Z2422⟩,⟨⟨(R u1 Z382 1),Z3625,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u7 Z1118 7),Z4113,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1826,(R (R Z2642 u113 113) u123 123)⟩,⟨⟨(R Z553 u44 44),Z3806,(R Z553 u44 44),(R Z553 u44 44)⟩,(R Z1348 u59 59),(R u71 Z2002 71),(R u120 Z2780 120)⟩,⟨⟨(R u71 Z717 71),Z3922,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1499,(R Z2272 u112 112),(R (R Z3102 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3452,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R u84 Z998 84),Z4025,(R u84 Z998 84),(R u84 Z998 84)⟩,Z1716,(R (R u48 (R Z2460 u44 44) 48) u64 64)⟩,⟨⟨Z437,Z3665,Z437,Z437⟩,⟨(R u71 Z1156 71),Z4134,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R Z1876 u5 5),(R u120 Z2678 120)⟩,⟨⟨(R Z604 u5 5),Z3840,(R Z604 u5 5),(R Z604 u5 5)⟩,(R u32 Z1388 32),(R u121 (R u105 Z2100 105) 121),Z2804⟩,⟨⟨(R u48 (R u32 Z755 32) 48),Z3942,(R u48 (R u32 Z755 32) 48),(R u48 (R u32 Z755 32) 48)⟩,(R u32 Z1535 32),Z2329,(R (R (R Z3233 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3545,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1035,Z4061,Z1035,Z1035⟩,Z1752,Z2553⟩,⟨⟨Z471,Z3718,Z471,Z471⟩,⟨Z1269,Z4161,Z1269,Z1269⟩,(R u6 Z1920 6),Z2700⟩,⟨⟨(R u6 Z641 6),Z3877,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1433,(R u105 Z2148 105),(R u120 Z2838 120)⟩,⟨⟨Z814,Z3962,Z814,Z814⟩,Z1560,Z2348,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3331,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z845,Z3969,Z845,Z845⟩,Z1576,Z2374⟩,⟨⟨(R u7 Z296 7),Z3563,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1045,Z4067,Z1045,Z1045⟩,Z1768,(R Z2563 u58 58)⟩,⟨⟨Z481,Z3733,Z481,Z481⟩,Z1277,(R u70 Z1935 70),Z2707⟩,⟨⟨(R u6 Z650 6),Z3882,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1449,Z2158,Z2844⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3380,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z898,Z3991,Z898,Z898⟩,(R (R u32 Z1611 32) u64 64),Z2393⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3596,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u70 Z1089 70),Z4088,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1799,Z2606⟩,⟨⟨Z516,Z3784,Z516,Z516⟩,Z1322,(R u7 Z1973 7),Z2753⟩,⟨⟨(R u7 Z688 7),Z3909,(R u7 Z688 7),(R u7 Z688 7)⟩,(R u32 Z1484 32),Z2252,(R (R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59) u61 61)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3427,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z942,Z4011,Z942,Z942⟩,(R u105 (R u65 Z1684 65) 105),(R Z2430 u112 112)⟩,⟨⟨(R u105 (R u65 Z403 65) 105),Z3639,(R u105 (R u65 Z403 65) 105),(R u105 (R u65 Z403 65) 105)⟩,⟨(R u7 Z1127 7),Z4120,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1848,Z2647⟩,⟨⟨Z575,Z3816,Z575,Z575⟩,(R (R Z1372 u89 89) u123 123),(R u48 Z2013 48),Z2785⟩,⟨⟨(R u71 Z727 71),Z3929,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1514,(R (R Z2297 u41 41) u61 61),(R (R (R Z3181 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3489,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z1004,Z4031,Z1004,Z1004⟩,Z1731,(R u57 Z2497 57)⟩,⟨⟨Z448,Z3691,Z448,Z448⟩,⟨(R u120 (R u84 Z1202 84) 120),Z4147,(R u120 (R u84 Z1202 84) 120),(R u120 (R u84 Z1202 84) 120)⟩,Z1892,(R u84 Z2683 84)⟩,⟨⟨Z616,Z3860,Z616,Z616⟩,Z1404,(R u121 (R u105 Z2109 105) 121),Z2820⟩,⟨⟨(R (R Z791 u96 96) u112 112),Z3949,(R (R Z791 u96 96) u112 112),(R (R Z791 u96 96) u112 112)⟩,(R u32 Z1540 32),Z2334,(R u128 Z3247 128)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3339,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z866 u20 20),Z3975,(R Z866 u20 20),(R Z866 u20 20)⟩,(R Z1582 u96 96),(R Z2379 u112 112)⟩,⟨⟨(R u71 Z302 71),Z3569,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R Z1054 u69 69),Z4072,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1773,Z2586⟩,⟨⟨Z493,Z3741,Z493,Z493⟩,(R Z1293 u58 58),(R u70 Z1944 70),(R Z2721 u61 61)⟩,⟨⟨(R u70 Z661 70),Z3886,(R u70 Z661 70),(R u70 Z661 70)⟩,(R Z1453 u61 61),Z2188,Z2849⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3386,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z916,Z3995,Z916,Z916⟩,(R u1 Z1644 1),Z2398⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3614,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u70 Z1100 70),Z4104,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1811,(R Z2615 u59 59)⟩,⟨⟨Z526,Z3791,Z526,Z526⟩,Z1334,(R u7 Z1978 7),Z2761⟩,⟨⟨(R u7 Z697 7),Z3915,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1490,Z2259,(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨Z141,Z3434,Z141,Z141⟩,⟨(R u84 Z980 84),Z4016,(R u84 Z980 84),(R u84 Z980 84)⟩,Z1698,(R u48 Z2437 48)⟩,⟨⟨Z421,Z3647,Z421,Z421⟩,⟨(R u71 Z1144 71),Z4125,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1852,Z2661⟩,⟨⟨Z579,Z3823,Z579,Z579⟩,(R u32 Z1376 32),Z2038,(R u120 Z2790 120)⟩,⟨⟨Z735,Z3935,Z735,Z735⟩,Z1526,(R (R Z2302 u41 41) u61 61),(R u128 Z3198 128)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3500,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z1013,Z4052,Z1013,Z1013⟩,Z1743,(R u57 Z2505 57)⟩,⟨⟨Z457,Z3707,Z457,Z457⟩,⟨(R u57 Z1226 57),Z4152,(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R Z1904 u69 69),Z2687⟩,⟨⟨Z625,Z3864,Z625,Z625⟩,Z1411,(R (R (R Z2138 u41 41) u44 44) u58 58),(R Z2829 u56 56)⟩,⟨⟨(R u1 Z800 1),Z3955,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1545,Z2339,(R u128 (R u120 Z3295 120) 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3355,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z876,Z3979,Z876,Z876⟩,(R u32 Z1588 32),(R u48 Z2384 48)⟩,⟨⟨(R u71 Z310 71),Z3575,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u6 Z1065 6),Z4078,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1778,(R (R Z2592 u113 113) u122 122)⟩,⟨⟨Z499,Z3759,Z499,Z499⟩,Z1307,(R u70 Z1951 70),(R Z2725 u61 61)⟩,⟨⟨(R u70 Z670 70),Z3898,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1468,(R (R Z2195 u44 44) u59 59),(R u128 (R u120 Z2890 120) 128)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3412,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R u84 Z926 84),Z4001,(R u84 Z926 84),(R u84 Z926 84)⟩,(R u1 Z1656 1),Z2419⟩,⟨⟨(R u1 Z373 1),Z3619,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1110,Z4110,Z1110,Z1110⟩,(R Z1823 u44 44),(R Z2619 u59 59)⟩,⟨⟨(R Z550 u44 44),Z3800,(R Z550 u44 44),(R Z550 u44 44)⟩,(R Z1345 u59 59),(R u71 Z1997 71),(R Z2776 u56 56)⟩,⟨⟨(R u7 Z704 7),Z3919,(R u7 Z704 7),(R u7 Z704 7)⟩,(R u32 Z1494 32),Z2269,(R u128 Z3095 128)⟩⟩,⟨⟨⟨Z189,Z3443,Z189,Z189⟩,⟨(R u84 Z986 84),Z4021,(R u84 Z986 84),(R u84 Z986 84)⟩,Z1707,(R (R u48 (R Z2456 u44 44) 48) u64 64)⟩,⟨⟨Z431,Z3658,Z431,Z431⟩,⟨(R u71 Z1152 71),Z4130,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1869,Z2675⟩,⟨⟨Z599,Z3833,Z599,Z599⟩,(R u32 Z1382 32),(R u121 (R u105 Z2093 105) 121),(R u120 Z2794 120)⟩,⟨⟨(R u48 (R u32 Z749 32) 48),Z3939,(R u48 (R u32 Z749 32) 48),(R u48 (R u32 Z749 32) 48)⟩,(R Z1531 u96 96),Z2311,Z3211⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3519,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R Z1027 u5 5),Z4057,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1748,Z2545⟩,⟨⟨Z466,Z3713,Z466,Z466⟩,⟨(R u57 Z1234 57),Z4157,(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R u6 Z1914 6),(R u120 (R u84 Z2691 84) 120)⟩,⟨⟨Z633,Z3874,Z633,Z633⟩,(R u84 Z1421 84),(R (R Z2143 u44 44) u58 58),(R u120 Z2835 120)⟩,⟨⟨(R u1 Z808 1),Z3959,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1550,(R u48 Z2343 48),Z3318⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3373,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u84 Z884 84),Z3985,(R u84 Z884 84),(R u84 Z884 84)⟩,(R u32 Z1599 32),(R u48 Z2388 48)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3587,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u6 Z1073 6),Z4083,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1789,Z2597⟩,⟨⟨Z506,Z3775,Z506,Z506⟩,(R (R Z1318 u89 89) u122 122),(R u7 Z1965 7),(R (R Z2747 u113 113) u125 125)⟩,⟨⟨(R u70 Z677 70),Z3903,(R u70 Z677 70),(R u70 Z677 70)⟩,(R (R Z1480 u89 89) u125 125),(R u105 Z2200 105),(R u128 (R u120 Z2900 120) 128)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3420,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z933 84),Z4005,(R u84 Z933 84),(R u84 Z933 84)⟩,(R u65 Z1673 65),Z2424⟩,⟨⟨(R u1 Z385 1),Z3629,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u7 Z1120 7),Z4114,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1832,(R Z2643 u113 113)⟩,⟨⟨Z560,Z3809,Z560,Z560⟩,Z1353,(R u71 Z2003 71),(R u120 Z2781 120)⟩,⟨⟨(R u71 Z720 71),Z3925,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1500,(R Z2274 u112 112),Z3158⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3454,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R u84 Z1000 84),Z4026,(R u84 Z1000 84),(R u84 Z1000 84)⟩,Z1720,(R (R u48 (R Z2461 u44 44) 48) u64 64)⟩,⟨⟨Z440,Z3666,Z440,Z440⟩,⟨Z1163,Z4135,Z1163,Z1163⟩,Z1881,(R u120 Z2679 120)⟩,⟨⟨(R Z606 u5 5),Z3841,(R Z606 u5 5),(R Z606 u5 5)⟩,Z1391,(R u121 (R u105 Z2102 105) 121),Z2806⟩,⟨⟨(R u48 (R u32 Z758 32) 48),Z3943,(R u48 (R u32 Z758 32) 48),(R u48 (R u32 Z758 32) 48)⟩,(R u32 Z1536 32),(R u48 Z2330 48),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3546,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1037,Z4062,Z1037,Z1037⟩,Z1754,Z2554⟩,⟨⟨Z472,Z3719,Z472,Z472⟩,⟨Z1271,Z4165,Z1271,Z1271⟩,(R u6 Z1921 6),Z2701⟩,⟨⟨(R u6 Z642 6),Z3878,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1434,(R u105 Z2150 105),(R u120 Z2839 120)⟩,⟨⟨(R u65 Z821 65),Z3965,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1571,Z2361,Z3323⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3333,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z852,Z3970,Z852,Z852⟩,Z1578,(R Z2376 u112 112)⟩,⟨⟨(R u7 Z297 7),Z3564,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1048,Z4068,Z1048,Z1048⟩,Z1769,(R Z2565 u58 58)⟩,⟨⟨Z484,Z3735,Z484,Z484⟩,Z1286,(R u70 Z1938 70),Z2710⟩,⟨⟨(R u6 Z651 6),Z3883,(R u6 Z651 6),(R u6 Z651 6)⟩,(R Z1450 u61 61),Z2161,Z2845⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3382,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z909,Z3992,Z909,Z909⟩,(R (R u32 Z1612 32) u64 64),Z2394⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3602,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u70 Z1091 70),Z4089,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1800,Z2607⟩,⟨⟨Z519,Z3786,Z519,Z519⟩,Z1325,(R u7 Z1974 7),Z2758⟩,⟨⟨(R u7 Z691 7),Z3910,(R u7 Z691 7),(R u7 Z691 7)⟩,(R u32 Z1485 32),Z2253,Z3052⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3430,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z950,Z4012,Z950,Z950⟩,Z1693,(R Z2431 u112 112)⟩,⟨⟨(R u65 Z405 65),Z3641,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u7 Z1129 7),Z4121,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1849,Z2649⟩,⟨⟨Z576,Z3817,Z576,Z576⟩,(R Z1373 u123 123),(R u48 Z2016 48),Z2786⟩,⟨⟨(R u71 Z729 71),Z3930,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1516,(R (R Z2299 u41 41) u61 61),(R (R Z3182 u61 61) u64 64)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3491,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z1005,Z4048,Z1005,Z1005⟩,Z1733,(R u57 Z2499 57)⟩,⟨⟨Z450,Z3692,Z450,Z450⟩,⟨(R u57 Z1220 57),Z4148,(R u57 Z1220 57),(R u57 Z1220 57)⟩,Z1895,(R u120 Z2684 120)⟩,⟨⟨Z618,Z3861,Z618,Z618⟩,Z1405,(R u105 Z2112 105),Z2821⟩,⟨⟨Z792,Z3950,Z792,Z792⟩,(R u32 Z1541 32),Z2335,(R (R Z3263 u123 123) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3341,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z868 u20 20),Z3976,(R Z868 u20 20),(R Z868 u20 20)⟩,(R Z1583 u96 96),(R Z2381 u112 112)⟩,⟨⟨(R u71 Z303 71),Z3570,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1057,Z4074,Z1057,Z1057⟩,Z1774,(R (R Z2588 u113 113) u122 122)⟩,⟨⟨Z495,Z3756,Z495,Z495⟩,(R Z1294 u58 58),(R u70 Z1947 70),(R Z2722 u61 61)⟩,⟨⟨(R u70 Z664 70),Z3895,(R u70 Z664 70),(R u70 Z664 70)⟩,(R Z1454 u61 61),(R (R (R Z2191 u41 41) u44 44) u59 59),Z2850⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3388,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R Z919 u20 20),Z3996,(R Z919 u20 20),(R Z919 u20 20)⟩,(R u1 Z1647 1),Z2399⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3615,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u70 Z1102 70),Z4106,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1812,(R Z2616 u59 59)⟩,⟨⟨Z527,Z3792,Z527,Z527⟩,Z1336,(R u71 Z1988 71),Z2762⟩,⟨⟨(R u7 Z700 7),Z3916,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1491,Z2263,(R (R (R Z3076 u44 44) u58 58) u59 59)⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3437,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u84 Z981 84),Z4017,(R u84 Z981 84),(R u84 Z981 84)⟩,Z1701,(R u48 Z2439 48)⟩,⟨⟨Z424,Z3651,Z424,Z424⟩,⟨(R u71 Z1146 71),Z4126,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1860,(R (R Z2672 u20 20) u56 56)⟩,⟨⟨Z580,Z3824,Z580,Z580⟩,Z1378,(R u120 Z2043 120),(R u120 Z2791 120)⟩,⟨⟨Z739,Z3936,Z739,Z739⟩,(R Z1528 u96 96),Z2304,(R u128 Z3199 128)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3501,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z1019,Z4053,Z1019,Z1019⟩,Z1744,(R u57 Z2506 57)⟩,⟨⟨Z459,Z3708,Z459,Z459⟩,⟨(R u57 Z1229 57),Z4153,(R u57 Z1229 57),(R u57 Z1229 57)⟩,Z1905,(R u84 Z2688 84)⟩,⟨⟨(R Z627 u69 69),Z3866,(R Z627 u69 69),(R Z627 u69 69)⟩,(R u84 Z1415 84),(R (R (R Z2140 u41 41) u44 44) u58 58),(R Z2830 u56 56)⟩,⟨⟨(R u1 Z802 1),Z3956,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1546,(R u48 Z2340 48),(R u128 (R u120 Z3301 120) 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3357,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z878,Z3980,Z878,Z878⟩,(R u32 Z1590 32),(R u48 Z2385 48)⟩,⟨⟨(R u71 Z311 71),Z3578,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u6 Z1067 6),Z4079,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1780,(R Z2593 u122 122)⟩,⟨⟨Z500,Z3760,Z500,Z500⟩,Z1312,Z1952,(R Z2726 u61 61)⟩,⟨⟨(R u70 Z673 70),Z3900,(R u70 Z673 70),(R u70 Z673 70)⟩,(R (R Z1476 u89 89) u125 125),(R (R Z2196 u41 41) u59 59),(R u128 (R u120 Z2894 120) 128)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3413,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R u84 Z928 84),Z4002,(R u84 Z928 84),(R u84 Z928 84)⟩,(R u1 Z1659 1),Z2420⟩,⟨⟨(R u1 Z376 1),Z3620,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u7 Z1113 7),Z4111,(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R Z1824 u44 44),(R Z2620 u59 59)⟩,⟨⟨(R Z551 u44 44),Z3801,(R Z551 u44 44),(R Z551 u44 44)⟩,(R Z1346 u59 59),(R u71 Z1999 71),(R Z2777 u56 56)⟩,⟨⟨(R u7 Z706 7),Z3920,(R u7 Z706 7),(R u7 Z706 7)⟩,(R u32 Z1496 32),(R Z2270 u112 112),(R u128 Z3097 128)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3445,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R u84 Z992 84),Z4022,(R u84 Z992 84),(R u84 Z992 84)⟩,Z1710,(R (R u48 (R Z2458 u44 44) 48) u64 64)⟩,⟨⟨Z433,Z3661,Z433,Z433⟩,⟨(R u71 Z1153 71),Z4131,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R Z1874 u5 5),Z2676⟩,⟨⟨(R Z601 u5 5),Z3835,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1385,(R u121 (R u105 Z2096 105) 121),Z2796⟩,⟨⟨(R u32 Z751 32),Z3940,(R u32 Z751 32),(R u32 Z751 32)⟩,(R Z1533 u96 96),(R u105 Z2315 105),Z3231⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3522,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R Z1028 u5 5),Z4058,(R Z1028 u5 5),(R Z1028 u5 5)⟩,Z1749,Z2547⟩,⟨⟨Z468,Z3715,Z468,Z468⟩,⟨(R u57 Z1235 57),Z4159,(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R u6 Z1915 6),(R u120 (R u84 Z2692 84) 120)⟩,⟨⟨(R u6 Z635 6),Z3875,(R u6 Z635 6),(R u6 Z635 6)⟩,(R Z1424 u96 96),(R u105 Z2145 105),(R u120 Z2836 120)⟩,⟨⟨(R u1 Z809 1),Z3960,(R u1 Z809 1),(R u1 Z809 1)⟩,Z1552,(R u48 Z2345 48),Z3319⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3375,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u84 Z886 84),Z3986,(R u84 Z886 84),(R u84 Z886 84)⟩,(R u32 Z1608 32),(R u48 Z2389 48)⟩,⟨⟨Z315,Z3589,Z315,Z315⟩,⟨(R u6 Z1074 6),Z4084,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1794,Z2600⟩,⟨⟨Z507,Z3776,Z507,Z507⟩,(R (R Z1319 u89 89) u122 122),(R u7 Z1967 7),(R (R Z2748 u113 113) u125 125)⟩,⟨⟨(R u70 Z679 70),Z3904,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1481,(R u105 Z2209 105),(R u128 (R u120 Z2902 120) 128)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3422,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z935,Z4006,Z935,Z935⟩,(R u105 (R u65 Z1675 65) 105),Z2425⟩,⟨⟨(R Z391 u41 41),Z3632,(R Z391 u41 41),(R Z391 u41 41)⟩,⟨(R u7 Z1122 7),Z4116,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1833,(R (R Z2644 u113 113) u123 123)⟩,⟨⟨Z563,Z3810,Z563,Z563⟩,Z1365,(R u71 Z2004 71),(R u120 Z2782 120)⟩,⟨⟨(R u71 Z721 71),Z3926,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1506,Z2276,Z3178⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3458,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R u84 Z1001 84),Z4027,(R u84 Z1001 84),(R u84 Z1001 84)⟩,Z1721,(R u57 Z2490 57)⟩,⟨⟨Z442,Z3670,Z442,Z442⟩,⟨(R u32 Z1165 32),Z4137,(R u32 Z1165 32),(R u32 Z1165 32)⟩,Z1884,(R u120 (R u84 Z2680 84) 120)⟩,⟨⟨Z609,Z3854,Z609,Z609⟩,(R u32 Z1394 32),(R u121 (R u105 Z2104 105) 121),Z2817⟩,⟨⟨Z766,Z3944,Z766,Z766⟩,(R u32 Z1537 32),(R u48 Z2331 48),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨⟨(R u7 Z293 7),Z3550,(R u7 Z293 7),(R u7 Z293 7)⟩,⟨Z1039,Z4063,Z1039,Z1039⟩,Z1757,Z2557⟩,⟨⟨Z474,Z3721,Z474,Z474⟩,⟨Z1272,Z4166,Z1272,Z1272⟩,(R u6 Z1923 6),Z2703⟩,⟨⟨(R u6 Z644 6),Z3879,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1436,(R u105 Z2152 105),(R u120 Z2840 120)⟩,⟨⟨(R u65 Z824 65),Z3966,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1572,Z2363,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3335,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z854,Z3973,Z854,Z854⟩,Z1579,(R Z2377 u112 112)⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3566,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R Z1051 u69 69),Z4070,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1771,(R Z2566 u58 58)⟩,⟨⟨Z487,Z3737,Z487,Z487⟩,(R Z1291 u58 58),(R u70 Z1940 70),Z2712⟩,⟨⟨(R u6 Z653 6),Z3884,(R u6 Z653 6),(R u6 Z653 6)⟩,(R Z1451 u61 61),(R Z2169 u122 122),Z2846⟩⟩,⟨⟨⟨Z35,Z3384,Z35,Z35⟩,⟨Z911,Z3993,Z911,Z911⟩,(R (R u32 Z1613 32) u64 64),Z2395⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3611,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u70 Z1093 70),Z4102,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1805,Z2610⟩,⟨⟨Z522,Z3787,Z522,Z522⟩,Z1328,(R u7 Z1976 7),Z2759⟩,⟨⟨(R u7 Z694 7),Z3911,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1487,Z2257,(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3432,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z978 84),Z4013,(R u84 Z978 84),(R u84 Z978 84)⟩,Z1695,(R Z2432 u112 112)⟩,⟨⟨(R u105 (R u65 Z409 65) 105),Z3642,(R u105 (R u65 Z409 65) 105),(R u105 (R u65 Z409 65) 105)⟩,⟨(R u7 Z1130 7),Z4122,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1850,Z2650⟩,⟨⟨Z577,Z3818,Z577,Z577⟩,(R (R Z1374 u89 89) u123 123),(R u48 Z2022 48),Z2787⟩,⟨⟨(R u71 Z730 71),Z3933,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1517,(R Z2300 u61 61),(R (R Z3183 u58 58) u61 61)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3495,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z1006,Z4049,Z1006,Z1006⟩,Z1736,(R u57 Z2502 57)⟩,⟨⟨Z451,Z3694,Z451,Z451⟩,⟨(R u57 Z1223 57),Z4150,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R Z1900 u69 69),(R u120 Z2685 120)⟩,⟨⟨Z619,Z3862,Z619,Z619⟩,(R u84 Z1409 84),Z2117,Z2823⟩,⟨⟨(R u1 Z795 1),Z3951,(R u1 Z795 1),(R u1 Z795 1)⟩,(R u32 Z1543 32),Z2336,(R u128 Z3291 128)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3351,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u84 Z873 84),Z3977,(R u84 Z873 84),(R u84 Z873 84)⟩,(R Z1584 u96 96),Z2382⟩,⟨⟨(R u71 Z308 71),Z3572,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u6 Z1060 6),Z4075,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1775,(R (R Z2589 u113 113) u122 122)⟩,⟨⟨Z496,Z3757,Z496,Z496⟩,(R Z1295 u58 58),(R u70 Z1949 70),Z2723⟩,⟨⟨(R u70 Z667 70),Z3896,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1456,(R (R (R Z2193 u41 41) u44 44) u59 59),Z2858⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3390,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R Z921 u20 20),Z3997,(R Z921 u20 20),(R Z921 u20 20)⟩,(R u1 Z1650 1),Z2401⟩,⟨⟨Z368,Z3616,Z368,Z368⟩,⟨(R u70 Z1103 70),Z4107,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R Z1820 u44 44),Z2617⟩,⟨⟨Z528,Z3794,Z528,Z528⟩,Z1339,(R u71 Z1991 71),Z2770⟩,⟨⟨(R u7 Z701 7),Z3917,(R u7 Z701 7),(R u7 Z701 7)⟩,(R u32 Z1492 32),Z2264,(R (R (R Z3077 u44 44) u59 59) u64 64)⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3439,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u84 Z982 84),Z4018,(R u84 Z982 84),(R u84 Z982 84)⟩,Z1704,(R u48 Z2444 48)⟩,⟨⟨Z425,Z3652,Z425,Z425⟩,⟨(R u71 Z1148 71),Z4127,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1864,(R (R Z2673 u20 20) u56 56)⟩,⟨⟨Z590,Z3825,Z590,Z590⟩,Z1379,(R u120 Z2049 120),(R u120 Z2792 120)⟩,⟨⟨(R u32 Z745 32),Z3937,(R u32 Z745 32),(R u32 Z745 32)⟩,(R Z1529 u96 96),(R u105 Z2307 105),(R u128 Z3200 128)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3505,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1022,Z4054,Z1022,Z1022⟩,Z1746,Z2541⟩,⟨⟨Z460,Z3710,Z460,Z460⟩,⟨(R u57 Z1231 57),Z4155,(R u57 Z1231 57),(R u57 Z1231 57)⟩,(R u6 Z1909 6),(R u84 Z2689 84)⟩,⟨⟨(R Z628 u69 69),Z3868,(R Z628 u69 69),(R Z628 u69 69)⟩,(R u84 Z1416 84),(R (R (R Z2141 u41 41) u44 44) u58 58),(R u120 Z2833 120)⟩,⟨⟨(R u1 Z804 1),Z3957,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1547,(R u48 Z2341 48),(R u128 (R (R Z3313 u96 96) u112 112) 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3359,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z880,Z3983,Z880,Z880⟩,(R u32 Z1593 32),(R u48 Z2386 48)⟩,⟨⟨(R u71 Z312 71),Z3579,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u6 Z1069 6),Z4080,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1784,Z2594⟩,⟨⟨Z503,Z3762,Z503,Z503⟩,(R Z1316 u89 89),Z1958,Z2729⟩,⟨⟨(R u70 Z674 70),Z3901,(R u70 Z674 70),(R u70 Z674 70)⟩,(R (R Z1477 u89 89) u125 125),(R u105 Z2197 105),(R u128 (R u120 Z2896 120) 128)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3415,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R u84 Z929 84),Z4003,(R u84 Z929 84),(R u84 Z929 84)⟩,(R Z1661 u41 41),Z2421⟩,⟨⟨(R u1 Z379 1),Z3623,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u7 Z1116 7),Z4112,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R Z1825 u44 44),(R (R Z2641 u113 113) u123 123)⟩,⟨⟨(R Z552 u44 44),Z3803,(R Z552 u44 44),(R Z552 u44 44)⟩,(R Z1347 u59 59),(R u71 Z2000 71),(R Z2779 u56 56)⟩,⟨⟨(R u71 Z714 71),Z3921,(R u71 Z714 71),(R u71 Z714 71)⟩,(R u32 Z1497 32),(R Z2271 u112 112),Z3098⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3446,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R u84 Z993 84),Z4023,(R u84 Z993 84),(R u84 Z993 84)⟩,Z1715,(R (R u48 Z2459 48) u64 64)⟩,⟨⟨Z434,Z3663,Z434,Z434⟩,⟨(R u71 Z1155 71),Z4133,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R Z1875 u5 5),(R u84 Z2677 84)⟩,⟨⟨(R Z602 u5 5),Z3837,(R Z602 u5 5),(R Z602 u5 5)⟩,(R u32 Z1387 32),(R u121 (R u105 Z2098 105) 121),Z2797⟩,⟨⟨(R u48 Z752 48),Z3941,(R u48 Z752 48),(R u48 Z752 48)⟩,Z1534,(R Z2326 u125 125),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3524,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1034,Z4060,Z1034,Z1034⟩,Z1751,Z2548⟩,⟨⟨Z469,Z3716,Z469,Z469⟩,⟨Z1237,Z4160,Z1237,Z1237⟩,(R u6 Z1918 6),(R u84 Z2693 84)⟩,⟨⟨(R u6 Z638 6),Z3876,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1428,(R u105 Z2147 105),(R u120 Z2837 120)⟩,⟨⟨(R u1 Z811 1),Z3961,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1553,Z2346,Z3320⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3376,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z889,Z3987,Z889,Z889⟩,(R (R u32 Z1609 32) u64 64),(R u48 Z2390 48)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3591,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u6 Z1076 6),Z4085,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1796,Z2601⟩,⟨⟨Z510,Z3778,Z510,Z510⟩,(R (R Z1320 u89 89) u122 122),(R u7 Z1968 7),(R (R Z2751 u113 113) u125 125)⟩,⟨⟨Z682,Z3907,Z682,Z682⟩,(R u32 Z1482 32),Z2214,(R u120 Z2908 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3424,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z937,Z4009,Z937,Z937⟩,(R u65 Z1679 65),Z2427⟩,⟨⟨(R u65 Z396 65),Z3633,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u7 Z1124 7),Z4117,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1846,(R Z2645 u123 123)⟩,⟨⟨Z569,Z3811,Z569,Z569⟩,(R (R Z1370 u89 89) u123 123),Z2005,(R u120 Z2783 120)⟩,⟨⟨(R u71 Z723 71),Z3927,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1512,Z2278,(R (R (R Z3179 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3477,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R u84 Z1002 84),Z4029,(R u84 Z1002 84),(R u84 Z1002 84)⟩,Z1722,(R u57 Z2493 57)⟩,⟨⟨Z443,Z3689,Z443,Z443⟩,⟨(R (R Z1186 u20 20) u56 56),Z4138,(R (R Z1186 u20 20) u56 56),(R (R Z1186 u20 20) u56 56)⟩,Z1886,Z2681⟩,⟨⟨Z610,Z3858,Z610,Z610⟩,(R Z1399 u20 20),(R u121 (R u105 Z2106 105) 121),Z2818⟩,⟨⟨(R (R Z789 u96 96) u112 112),Z3947,(R (R Z789 u96 96) u112 112),(R (R Z789 u96 96) u112 112)⟩,(R u32 Z1538 32),(R u48 Z2332 48),(R (R Z3236 u59 59) u64 64)⟩⟩,⟨⟨⟨(R u7 Z294 7),Z3557,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨Z1041,Z4065,Z1041,Z1041⟩,Z1760,Z2560⟩,⟨⟨Z478,Z3722,Z478,Z478⟩,⟨Z1274,Z4167,Z1274,Z1274⟩,(R u6 Z1924 6),Z2704⟩,⟨⟨(R u6 Z647 6),Z3880,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1440,Z2154,(R u120 Z2841 120)⟩,⟨⟨(R u65 Z830 65),Z3967,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1573,Z2365,Z3327⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2458313 ok2458313)
