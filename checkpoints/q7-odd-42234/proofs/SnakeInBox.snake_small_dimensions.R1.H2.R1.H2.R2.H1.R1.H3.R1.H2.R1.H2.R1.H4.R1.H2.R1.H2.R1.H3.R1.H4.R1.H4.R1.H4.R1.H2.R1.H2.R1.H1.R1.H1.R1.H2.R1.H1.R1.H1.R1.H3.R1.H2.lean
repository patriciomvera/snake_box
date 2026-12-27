import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1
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
private def s2176902 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 8855504637150434525356) (lf 286725) (lf 286725)) (node (lf 55528894275619) (lf 14630821978) (lf 55528894275619) (lf 55528894275619)) (lf 12953559197) (lf 8191327264458147414166)) (node (node (lf 1695879) (lf 9445818464106941382832) (lf 1695879) (lf 1695879)) (node (lf 128104984289417) (lf 15704342545) (lf 128104984289417) (lf 128104984289417)) (lf 4765294659) (lf 6241820701)) (node (node (lf 47832447049751) (lf 3318163) (lf 47832447049751) (lf 47832447049751)) (node (lf 91882494582086001678942224) (lf 125357748158536) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 119311039013061) (lf 128108474179749)) (node (node (lf 2214830107) (lf 3178821) (lf 2214830107) (lf 2214830107)) (lf 9076626847213796245654) (lf 16040714439) (lf 132506789159081))) (node (node (node (lf 1351813) (lf 132507192090855) (lf 1351813) (lf 1351813)) (node (lf 8412526040113757855876) (lf 11274616839) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 35738356211759) (lf 5973385289)) (node (node (lf 1812111379) (lf 1024091) (lf 1812111379) (lf 1812111379)) (node (lf 15772016811) (lf 128653061865496) (lf 15772016811) (lf 15772016811)) (lf 117111747322053) (lf 1826911)) (node (node (lf 7896026202252887867526) (lf 3244303) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 12282405043) (lf 131955757547606) (lf 12282405043) (lf 12282405043)) (lf 12175328519692063703115) (lf 131407277777123)) (node (node (lf 12684861589) (lf 3211601) (lf 12684861589) (lf 12684861589)) (lf 3825639465) (lf 1080978823360118928) (lf 130307900334251))) (node (node (node (lf 110512261243017) (lf 8855513644349823500462) (lf 110512261243017) (lf 110512261243017)) (node (lf 127005875314855) (lf 15301640199) (lf 127005875314855) (lf 127005875314855)) (lf 12819292335) (lf 119311240331416)) (node (node (lf 46731190509587) (lf 1153060608667254972) (lf 46731190509587) (lf 46731190509587)) (node (lf 12684992677) (lf 105565196386356) (lf 12684992677) (lf 12684992677)) (lf 56630151012419) (lf 1004422578034032798)) (node (node (lf 101715094462613) (lf 3277083) (lf 101715094462613) (lf 101715094462613)) (node (lf 101716973740181) (lf 138554572243056) (lf 101716973740181) (lf 101716973740181)) (lf 7315497029) (lf 9076870068535266164902)) (node (node (lf 12819112095) (lf 3162491) (lf 12819112095) (lf 12819112095)) (lf 864792845495992488) (lf 121510599237843) (lf 68726792478821))) (node (node (node (lf 1417373) (lf 132507192074449) (lf 1417373) (lf 1417373)) (node (lf 3837174991453258285064) (lf 12214255633) (lf 3837174991453258285064) (lf 3837174991453258285064)) (lf 106115691421857) (lf 120410684874907)) (node (node (lf 117108525703317) (lf 140753462083774) (lf 117108525703317) (lf 117108525703317)) (node (lf 11745452199) (lf 126456051843126) (lf 11745452199) (lf 11745452199)) (lf 44535120453701) (lf 128658297356515)) (node (node (lf 7969822186296669536392) (lf 3195179) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 34088619008038) (lf 6376005711) (lf 7047258185)) (node (node (lf 4362346521) (lf 10201636888) (lf 4362346521) (lf 4362346521)) (lf 104466222497946) (lf 52232641372183) (lf 132507057873101)))) (node (node (node (node (lf 548899) (lf 1957999) (lf 548899) (lf 548899)) (node (lf 55528894341157) (lf 15436128358) (lf 55528894341157) (lf 55528894341157)) (lf 16980091061) (lf 9076798001593970114710)) (node (node (lf 927837191354318982) (lf 2023603) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 8560081976655523119240) (lf 16912449553) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 1613893) (lf 68725718556701)) (node (node (lf 87421443301523) (lf 3211529) (lf 87421443301523) (lf 87421443301523)) (node (lf 132503030849709) (lf 138551887888456) (lf 132503030849709) (lf 132503030849709)) (lf 128107668971721) (lf 1044961022799544484)) (node (node (lf 6241394717) (lf 3293509) (lf 6241394717) (lf 6241394717)) (lf 35737953558581) (lf 5436465229) (lf 1080992019110232232))) (node (node (node (lf 188423) (lf 16175194343) (lf 188423) (lf 188423)) (node (lf 30239724216359) (lf 12214255623) (lf 30239724216359) (lf 30239724216359)) (lf 12953575607) (lf 5973385241)) (node (node (lf 10403094675) (lf 8389501021) (lf 10403094675) (lf 10403094675)) (node (lf 4094042157) (lf 100066832859176) (lf 4094042157) (lf 4094042157)) (lf 954875284611965060) (lf 6376054863)) (node (node (lf 18143619768341) (lf 3178773) (lf 18143619768341) (lf 18143619768341)) (node (lf 12282388627) (lf 128657491050586) (lf 12282388627) (lf 12282388627)) (lf 129207314800843) (lf 131407277777095)) (node (node (lf 1302559) (lf 3211615) (lf 1302559) (lf 1302559)) (lf 4362543129) (lf 14698586323) (lf 131407411765419))) (node (node (node (lf 237585) (lf 62129856716849) (lf 237585) (lf 237585)) (node (lf 1035927981128999046) (lf 15704342535) (lf 1035927981128999046) (lf 1035927981128999046)) (lf 35738356260897) (lf 6241869851)) (node (node (lf 46732801155093) (lf 17249001695) (lf 46732801155093) (lf 46732801155093)) (node (lf 1433647) (lf 119858847760436) (lf 1433647) (lf 1433647)) (lf 98531217785703672605851654) (lf 6241853521)) (node (node (lf 101715094462601) (lf 3277089) (lf 101715094462601) (lf 101715094462601)) (lf 103916265447589) (lf 13758980293) (lf 7047274597)) (node (node (lf 14966579355) (lf 3277179) (lf 14966579355) (lf 14966579355)) (lf 864792845361676440) (lf 117112149942421) (lf 68727060930661))) (node (node (node (lf 253969) (lf 132507191877809) (lf 253969) (lf 253969)) (node (lf 101716168335525) (lf 13422362641) (lf 101716168335525) (lf 101716168335525)) (lf 106115691323553) (lf 990912328639266970)) (node (node (lf 7822122132367603810436) (lf 17249050817) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 16040452263) (lf 109964048269376) (lf 16040452263) (lf 16040452263)) (lf 44535120453641) (lf 59380608049220)) (node (node (lf 17044376608787) (lf 3309873) (lf 17044376608787) (lf 17044376608787)) (lf 34088551759894) (lf 6375989319) (lf 7584161833)) (node (node (lf 725166411895472272) (lf 12080685108) (lf 725166411895472272) (lf 725166411895472272)) (lf 35738221977645) (lf 423386749323493398) (lf 130307900350637)))) (node (node (node (node (lf 9798992004) (lf 62129856897103) (lf 9798992004) (lf 9798992004)) (node (lf 99517413531813) (lf 16107217008) (lf 99517413531813) (lf 99517413531813)) (lf 106115557138589) (lf 5973401685)) (node (node (lf 401425) (lf 135255098540210) (lf 401425) (lf 401425)) (node (lf 1400875) (lf 100065759117336) (lf 1400875) (lf 1400875)) (lf 55530505150531) (lf 121510733455517)) (node (node (lf 118208171548823) (lf 3178765) (lf 118208171548823) (lf 118208171548823)) (node (lf 106114751766697) (lf 126458065109076) (lf 106114751766697) (lf 106114751766697)) (lf 8560226109437932765320) (lf 57731273252903)) (node (node (lf 3394471143134332141588) (lf 3227975) (lf 3394471143134332141588) (lf 3394471143134332141588)) (lf 35737953558569) (lf 62127843418185) (lf 61030211084363))) (node (node (node (lf 1237127) (lf 16175194287) (lf 1237127) (lf 1237127)) (node (lf 56628003266595) (lf 13422362631) (lf 56628003266595) (lf 56628003266595)) (lf 12953575607) (lf 5973286937)) (node (node (lf 12013723795) (lf 68726725247036) (lf 12013723795) (lf 12013723795)) (node (lf 7315365933) (lf 117659019165736) (lf 7315365933) (lf 7315365933)) (lf 8412670172896167501956) (lf 12913148743045081579550)) (node (node (lf 18143619751945) (lf 3326229) (lf 18143619751945) (lf 18143619751945)) (node (lf 31339638464533) (lf 128658162139236) (lf 31339638464533) (lf 31339638464533)) (lf 1679437) (lf 131407143526567)) (node (node (lf 6375612447) (lf 3309933) (lf 6375612447) (lf 6375612447)) (lf 101717107974297) (lf 14698569875) (lf 1071986469458493610))) (node (node (node (lf 630829) (lf 508967238280806448) (lf 630829) (lf 630829)) (node (lf 26940786663461) (lf 16912449543) (lf 26940786663461) (lf 26940786663461)) (lf 2398355985748246003744) (lf 122610379350219)) (node (node (lf 83418980840616371454885892) (lf 17248805055) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 3154468903) (lf 131953475846196) (lf 3154468903) (lf 3154468903)) (lf 127008023060679) (lf 423388948413939744)) (node (node (lf 119307817394325) (lf 3309861) (lf 119307817394325) (lf 119307817394325)) (lf 6936804533563976614036) (lf 14832771277) (lf 62129454243913)) (node (node (lf 8191210140627843104918) (lf 1105925) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 12685041835) (lf 121510330671253) (lf 68727060930605))) (node (node (node (lf 647199) (lf 141303419347121) (lf 647199) (lf 647199)) (node (lf 128105521160359) (lf 14362001425) (lf 128105521160359) (lf 128105521160359)) (lf 141300197695665) (lf 6241869901)) (node (node (lf 30238247673875) (lf 3162371) (lf 30238247673875) (lf 30238247673875)) (node (lf 35737416622121) (lf 125357211287616) (lf 35737416622121) (lf 35737416622121)) (lf 3837319124235667931144) (lf 130307766132963)) (node (node (lf 10537361555) (lf 3309885) (lf 10537361555) (lf 10537361555)) (lf 105015642841255) (lf 14027448523) (lf 128108608659657)) (node (node (lf 2617548835) (lf 12885991488) (lf 2617548835) (lf 2617548835)) (lf 68723839311901) (lf 122610110881943) (lf 132507057823949)))) (node (node (node (node (lf 303109) (lf 13503521126143666995246) (lf 303109) (lf 303109)) (node (lf 810742502202318980) (lf 1105937) (lf 810742502202318980) (lf 810742502202318980)) (lf 139100905971885) (lf 5973401625)) (node (node (lf 1450129) (lf 16577781975) (lf 1450129) (lf 1450129)) (node (lf 1342130966160048171) (lf 117657945423896) (lf 1342130966160048171) (lf 1342130966160048171)) (lf 55531042054213) (lf 139103053717661)) (node (node (lf 118209782145171) (lf 3293453) (lf 118209782145171) (lf 118209782145171)) (node (lf 7084346957107568115856) (lf 119861129461846) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 1663051) (lf 495453140528185382)) (node (node (lf 14832345243) (lf 3162443) (lf 14832345243) (lf 14832345243)) (lf 3825655833) (lf 114912858317001) (lf 131407546245347))) (node (node (node (lf 40134926082057) (lf 16040943823) (lf 40134926082057) (lf 40134926082057)) (node (lf 88859811084653856798556166) (lf 14362001415) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 12819292319) (lf 119311307448473)) (node (node (lf 7748434236364146507923) (lf 139104127525053) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 15906218155) (lf 128654135607336) (lf 15906218155) (lf 15906218155)) (lf 47834058006599) (lf 14967070927)) (node (node (lf 3246879176145877778440) (lf 3277079) (lf 3246879176145877778440) (lf 3246879176145877778440)) (node (lf 30789882642452) (lf 131956831289446) (lf 30789882642452) (lf 30789882642452)) (lf 5436448837) (lf 9076870068535266394310)) (node (node (lf 6375858207) (lf 3285391) (lf 6375858207) (lf 6375858207)) (lf 106115288703145) (lf 50583441154116) (lf 62129722712165))) (node (node (node (lf 1679505) (lf 141303419363565) (lf 1679505) (lf 1679505)) (node (lf 26940786647049) (lf 11274616849) (lf 26940786647049) (lf 26940786647049)) (lf 292768064398032928) (lf 121510733373595)) (node (node (lf 99516339626131) (lf 16040845503) (lf 99516339626131) (lf 99516339626131)) (node (lf 11879702699) (lf 116560447045686) (lf 11879702699) (lf 11879702699)) (lf 1035945575462789254) (lf 50583441113120)) (node (node (lf 119309428072601) (lf 3227943) (lf 119309428072601) (lf 119309428072601)) (lf 846776247694688404) (lf 15906611405) (lf 57731273269289)) (node (node (lf 4362346527) (lf 1187845) (lf 4362346527) (lf 4362346527)) (lf 12819259547) (lf 972894631594852500) (lf 110016824881924623630434348))) (node (node (node (lf 1433745) (lf 9445818464107210014928) (lf 1433745) (lf 1433745)) (node (lf 128104984289445) (lf 15301640209) (lf 128104984289445) (lf 128104984289445)) (lf 9445602264933595545760) (lf 68725718605909)) (node (node (lf 47832447000599) (lf 3227907) (lf 47832447000599) (lf 47832447000599)) (node (lf 62125695672361) (lf 138551351017536) (lf 62125695672361) (lf 62125695672361)) (lf 128106595147973) (lf 130307497681061)) (node (node (lf 14698143899) (lf 3277119) (lf 14698143899) (lf 14698143899)) (lf 135801968320663) (lf 13893198023) (lf 128108608430249)) (node (node (lf 29139809902627) (lf 14228168788) (lf 29139809902627) (lf 29139809902627)) (lf 11658900736126696652828) (lf 122609976631447) (lf 139104127590605))))) (node (node (node (node (node (lf 548869) (lf 9298240007368015970476) (lf 548869) (lf 548869)) (node (lf 29140078370853) (lf 15301640197) (lf 29140078370853) (lf 29140078370853)) (lf 16980123837) (lf 9076798002144061571222)) (node (node (lf 1433759) (lf 9445818463007429755056) (lf 1433759) (lf 1433759)) (node (lf 128105521160329) (lf 15704662122) (lf 128105521160329) (lf 128105521160329)) (lf 5033730115) (lf 8389369933)) (node (node (lf 84022336846697872777953286) (lf 3326211) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 91882494649641645491191824) (lf 126457259802696) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 128107132035269) (lf 130307497435301)) (node (node (lf 1946378261) (lf 3195205) (lf 1946378261) (lf 1946378261)) (lf 9076653869361651826838) (lf 16040845519) (lf 1080992019110461640))) (node (node (node (lf 1613957) (lf 16175194347) (lf 1613957) (lf 1613957)) (node (lf 1368103) (lf 11275395112) (lf 1368103) (lf 1368103)) (lf 35738356211743) (lf 729173)) (node (node (lf 1812127763) (lf 876635) (lf 1812127763) (lf 1812127763)) (node (lf 128654538801323) (lf 131951596797976) (lf 128654538801323) (lf 128654538801323)) (lf 125907840344261) (lf 6376087639)) (node (node (lf 7896026205551489900678) (lf 3260687) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 1482931) (lf 138552827412566) (lf 1482931) (lf 1482931)) (lf 120410416455883) (lf 128108608643271)) (node (node (lf 14832345237) (lf 3260753) (lf 14832345237) (lf 14832345237)) (lf 3825639449) (lf 1080978823360086160) (lf 130307900137643))) (node (node (node (lf 6198790635083801870468) (lf 1974385) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 127005875364007) (lf 15301927012) (lf 127005875364007) (lf 127005875364007)) (lf 12819292319) (lf 1794139)) (node (node (lf 46732801122323) (lf 139104060407996) (lf 46732801122323) (lf 46732801122323)) (node (lf 15906218149) (lf 109963242962996) (lf 15906218149) (lf 15906218149)) (lf 56630687883331) (lf 6376104017)) (node (node (lf 119307280507029) (lf 3178785) (lf 119307280507029) (lf 119307280507029)) (lf 103915996995749) (lf 7315628109) (lf 9076870067985174806694)) (node (node (lf 14966595743) (lf 3187075) (lf 14966595743) (lf 14966595743)) (lf 864792845495992472) (lf 119311307530389) (lf 59930565189709))) (node (node (node (lf 1679517) (lf 132507192074417) (lf 1679517) (lf 1679517)) (node (lf 3837174995301750325256) (lf 12215001142) (lf 3837174995301750325256) (lf 3837174995301750325256)) (lf 141300197744829) (lf 999920078253867210)) (node (node (lf 117110136316053) (lf 1153056760510791870) (lf 117110136316053) (lf 117110136316053)) (node (lf 12819226795) (lf 128655075131446) (lf 12819226795) (lf 12819226795)) (lf 48933166964805) (lf 1876069)) (node (node (lf 7969822190145161576584) (lf 3309867) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 34088619008022) (lf 7449747535) (lf 7047258153)) (node (node (lf 87045020344130017658339344) (lf 11274616837) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 103366039781530) (lf 51682952798278) (lf 132507057873069)))) (node (node (node (node (lf 9518817198302440767492) (lf 62129856929895) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 88253503491431971867082756) (lf 15704342533) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 16980091053) (lf 1777753)) (node (node (lf 1187857) (lf 1859795) (lf 1187857) (lf 1187857)) (node (lf 8560118005452542083208) (lf 16912621692) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 46734143692867) (lf 105181121517887267174711324)) (node (node (lf 100615582834835) (lf 3227913) (lf 100615582834835) (lf 100615582834835)) (node (lf 106114751783081) (lf 117661971955796) (lf 106114751783081) (lf 106114751783081)) (lf 119311039013001) (lf 1062975421309026468)) (node (node (lf 4093878293) (lf 3342661) (lf 4093878293) (lf 4093878293)) (lf 31339772813353) (lf 5436465225) (lf 1080992018976014504))) (node (node (node (lf 319495) (lf 132507192058063) (lf 319495) (lf 319495)) (node (lf 56628003282983) (lf 12214919222) (lf 56628003282983) (lf 56628003282983)) (lf 1581247) (lf 729161)) (node (node (lf 12013707411) (lf 8389500989) (lf 12013707411) (lf 12013707411)) (node (lf 7315267629) (lf 105564391079976) (lf 7315267629) (lf 7315267629)) (lf 1026932878649892996) (lf 6376054815)) (node (node (lf 31337759301653) (lf 3195157) (lf 31337759301653) (lf 31337759301653)) (node (lf 1466515) (lf 131956025983066) (lf 1466515) (lf 1466515)) (lf 119860593524939) (lf 131407277777063)) (node (node (lf 2214846491) (lf 3277151) (lf 2214846491) (lf 2214846491)) (lf 3825541145) (lf 14295916691) (lf 129207851638955))) (node (node (node (lf 368657) (lf 62129722499121) (lf 368657) (lf 368657)) (node (lf 8486322024707362447494) (lf 15704580202) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 35738356162593) (lf 6376087579)) (node (node (lf 46732801187861) (lf 17249001663) (lf 46732801187861) (lf 46732801187861)) (node (lf 3288719399) (lf 125356405981236) (lf 3288719399) (lf 3288719399)) (lf 98531217821735768159698950) (lf 6241853473)) (node (node (lf 119307280507017) (lf 3178789) (lf 119307280507017) (lf 119307280507017)) (lf 103916265447573) (lf 14832738507) (lf 57731273498697)) (node (node (lf 12819095703) (lf 3309947) (lf 12819095703) (lf 12819095703)) (lf 12819341491) (lf 121510599237829) (lf 62129722662989))) (node (node (node (lf 385041) (lf 141303419347177) (lf 385041) (lf 385041)) (node (lf 128104447402149) (lf 13422960712) (lf 128104447402149) (lf 128104447402149)) (lf 141300197728441) (lf 999919527894007962)) (node (node (lf 7822230220957683957892) (lf 17248952513) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 16040583343) (lf 116561118134336) (lf 16040583343) (lf 16040583343)) (lf 44535120437257) (lf 59380608049188)) (node (node (lf 1270031589472165906) (lf 3326257) (lf 1270031589472165906) (lf 1270031589472165906)) (lf 105015777091763) (lf 7449731143) (lf 62129453998121)) (node (node (lf 864779649745649808) (lf 12214255621) (lf 864779649745649808) (lf 864779649745649808)) (lf 35738221977629) (lf 119311441748167) (lf 139104127639757)))) (node (node (node (node (lf 1089541) (lf 62129856897071) (lf 1089541) (lf 1089541)) (node (lf 125905692598437) (lf 16912449541) (lf 125905692598437) (lf 125905692598437)) (lf 139101174472885) (lf 48934106603545)) (node (node (lf 663569) (lf 2023655) (lf 663569) (lf 663569)) (node (lf 25841543503907) (lf 105563317338136) (lf 25841543503907) (lf 25841543503907)) (lf 55531042021443) (lf 139103053766861)) (node (node (lf 118209782161559) (lf 3195149) (lf 118209782161559) (lf 118209782161559)) (node (lf 132503030833321) (lf 128657088397396) (lf 132503030833321) (lf 132503030833321)) (lf 8560262138234951729288) (lf 61029808136231)) (node (node (lf 10805813403) (lf 3260743) (lf 10805813403) (lf 10805813403)) (lf 35737953558553) (lf 7583965261) (lf 7449960523))) (node (node (node (lf 1368199) (lf 16040943847) (lf 1368199) (lf 1368199)) (node (lf 56628540137507) (lf 13422878792) (lf 56628540137507) (lf 56628540137507)) (lf 12953575599) (lf 119311441764553)) (node (node (lf 14161207443) (lf 141304224653533) (lf 14161207443) (lf 14161207443)) (node (lf 11879686315) (lf 119858042454056) (lf 11879686315) (lf 11879686315)) (lf 1630279) (lf 122610245099727)) (node (node (lf 3246771085906328846344) (lf 3162391) (lf 3246771085906328846344) (lf 3246771085906328846344)) (node (lf 33538661720085) (lf 131956697071716) (lf 33538661720085) (lf 33538661720085)) (lf 5436448843) (lf 135805726941351)) (node (node (lf 4228112411) (lf 3342701) (lf 4228112411) (lf 4228112411)) (lf 106115288719529) (lf 981902380739747986) (lf 1062978719843958954))) (node (node (node (lf 9887797121271134814212) (lf 508967238012370992) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 22542605918217) (lf 16912539772) (lf 22542605918217) (lf 22542605918217)) (lf 292768064666533936) (lf 122610379350171)) (node (node (lf 86321931657363) (lf 16577847519) (lf 86321931657363) (lf 86321931657363)) (node (lf 4228243495) (lf 138550545711156) (lf 4228243495) (lf 4228243495)) (lf 127008023109831) (lf 51683221241888)) (node (node (lf 101715094446217) (lf 3326245) (lf 101715094446217) (lf 101715094446217)) (lf 846777897163571364) (lf 15906513101) (lf 62129454243881)) (node (node (lf 1318945) (lf 1089543) (lf 1318945) (lf 1318945)) (lf 12685041819) (lf 990910679573217476) (lf 68726792429645))) (node (node (node (lf 647215) (lf 141303419314385) (lf 647215) (lf 647215)) (node (lf 128104447402121) (lf 14362484822) (lf 128104447402121) (lf 128104447402121)) (lf 141300197630113) (lf 8389369947)) (node (node (lf 47830433718291) (lf 3187075) (lf 47830433718291) (lf 47830433718291)) (node (lf 62125695688745) (lf 126456722931776) (lf 62125695688745) (lf 62125695688745)) (lf 3837319128084159971336) (lf 128108474425541)) (node (node (lf 120407060603027) (lf 3162431) (lf 120407060603027) (lf 120407060603027)) (lf 105015642841239) (lf 14027448519) (lf 128108608659625)) (node (node (lf 2886000675) (lf 13422362629) (lf 2886000675) (lf 2886000675)) (lf 68723570810925) (lf 135804250415303) (lf 132507057823917)))) (node (node (node (node (lf 565253) (lf 110620845065368920025317422) (lf 565253) (lf 565253)) (node (lf 1026915284316102788) (lf 1187975) (lf 1026915284316102788) (lf 1026915284316102788)) (lf 139100905971869) (lf 5973401673)) (node (node (lf 1712273) (lf 16577781943) (lf 1712273) (lf 1712273)) (node (lf 11745468587) (lf 119856968712216) (lf 11745468587) (lf 11745468587)) (lf 55531042086981) (lf 995415378645057692)) (node (node (lf 118209782210711) (lf 3326221) (lf 118209782210711) (lf 118209782210711)) (node (lf 8855234388183685070992) (lf 125358687682646) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 58829040083011) (lf 57181517430822)) (node (node (lf 10805813397) (lf 3195211) (lf 10805813397) (lf 10805813397)) (lf 35737953542185) (lf 132505178595529) (lf 131407546245323))) (node (node (node (lf 79790579942186610048679940) (lf 16040943791) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 88859811120685952419553286) (lf 14362402902) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (lf 1564855) (lf 119311374647496)) (node (node (lf 1220629) (lf 140754468831452) (lf 1220629) (lf 1220629)) (node (lf 11879686309) (lf 131952670539816) (lf 11879686309) (lf 11879686309)) (lf 56630151028807) (lf 14967070879)) (node (node (lf 3246879176145877762056) (lf 3326231) (lf 3246879176145877762056) (lf 3246879176145877762056)) (node (lf 32988905898004) (lf 138553901154406) (lf 32988905898004) (lf 32988905898004)) (lf 6241787981) (lf 9076870068535266394278)) (node (node (lf 3468267126628559306774) (lf 3309935) (lf 3468267126628559306774) (lf 3468267126628559306774)) (lf 106115288703129) (lf 50583441154068) (lf 68727060930667))) (node (node (node (lf 1286277) (lf 132507192107217) (lf 1286277) (lf 1286277)) (node (lf 57727649128485) (lf 11275477032) (lf 57727649128485) (lf 57727649128485)) (lf 292766964886405152) (lf 122610245066955)) (node (node (lf 117108525670547) (lf 140753999085790) (lf 117108525670547) (lf 117108525670547)) (node (lf 11879702695) (lf 117659958689846) (lf 11879702695) (lf 11879702695)) (lf 8486466157489772093574) (lf 15504023779)) (node (node (lf 6789122479188201341064) (lf 3309863) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 846777897163456660) (lf 8707854109071898132676) (lf 7584161893)) (node (node (lf 35736342732825) (lf 1089553) (lf 35736342732825) (lf 35736342732825)) (lf 12819194011) (lf 990909030104334484) (lf 110016824868412175078228012))) (node (node (node (lf 1695889) (lf 9445818464107210014896) (lf 1695889) (lf 1695889)) (node (lf 128105521160357) (lf 15302008932) (lf 128105521160357) (lf 128105521160357)) (lf 9445602264933595480224) (lf 51133398294557)) (node (node (lf 30238650327059) (lf 3252619) (lf 30238650327059) (lf 30238650327059)) (node (lf 62126769446957) (lf 116561655005256) (lf 62126769446957) (lf 62126769446957)) (lf 119311039013063) (lf 125909316706469)) (node (node (lf 14698111123) (lf 3309887) (lf 14698111123) (lf 14698111123)) (lf 7010591510958326464662) (lf 14966972619) (lf 132506789388489)) (node (node (lf 55528088969251) (lf 14362001413) (lf 55528088969251) (lf 55528088969251)) (lf 11658900734476825231388) (lf 118211661586583) (lf 139104127590573))))) (node (node (node (node (node (lf 286739) (lf 9298226494919463764140) (lf 286739) (lf 286739)) (node (lf 55528357437477) (lf 15301910628) (lf 55528357437477) (lf 55528357437477)) (lf 12685058221) (lf 9076770979996205891734)) (node (node (lf 1695903) (lf 2023651) (lf 1695903) (lf 1695903)) (node (lf 6789194545579406164104) (lf 16107044881) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 5033746499) (lf 8389369885)) (node (node (lf 84023517438318590189256710) (lf 3350935) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 97318524526761) (lf 128656283091016) (lf 97318524526761) (lf 97318524526761)) (lf 128107668906181) (lf 1062977070778040516)) (node (node (lf 2214830101) (lf 3227973) (lf 2214830101) (lf 2214830101)) (lf 9076653868811560468630) (lf 8781650092566125297862) (lf 1080992019110461608))) (node (node (node (lf 1105927) (lf 132507192090831) (lf 1105927) (lf 1105927)) (node (lf 30239321546787) (lf 12080021511) (lf 30239321546787) (lf 30239321546787)) (lf 1432179870104141854) (lf 5973385241)) (node (node (lf 14295127719955) (lf 207816020017242) (lf 14295127719955) (lf 14295127719955)) (node (lf 1417261) (lf 138548666662936) (lf 1417261) (lf 1417261)) (lf 125908377215173) (lf 6376087631)) (node (node (lf 7896026205551422750854) (lf 3293455) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12148170899) (lf 125358956118106) (lf 12148170899) (lf 12148170899)) (lf 129206509478091) (lf 128108608643239)) (node (node (lf 14832607389) (lf 3342673) (lf 14832607389) (lf 14832607389)) (lf 35737953443865) (lf 1080978823225868432) (lf 131407411962059))) (node (node (node (lf 7379382255801213173892) (lf 62129856946257) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 819750800968704134) (lf 15435874311) (lf 819750800968704134) (lf 819750800968704134)) (lf 1581121) (lf 6376104027)) (node (node (lf 29139004497941) (lf 1153060608667254972) (lf 29139004497941) (lf 29139004497941)) (node (lf 15906349229) (lf 116560312827956) (lf 15906349229) (lf 15906349229)) (lf 56630687948871) (lf 6376103969)) (node (node (lf 88520954929289) (lf 3211553) (lf 88520954929289) (lf 88520954929289)) (lf 103915996995733) (lf 3984911095072614334532) (lf 1908841)) (node (node (lf 10671579287) (lf 3195259) (lf 10671579287) (lf 10671579287)) (lf 833265998702641304) (lf 121510330785989) (lf 59930565189677))) (node (node (node (lf 1679533) (lf 141303419363537) (lf 1679533) (lf 1679533)) (node (lf 3837174995301750308872) (lf 12885426193) (lf 3837174995301750308872) (lf 3837174995301750308872)) (lf 106115691389089) (lf 999920078253867162)) (node (node (lf 117110136348821) (lf 135255903944894) (lf 117110136348821) (lf 117110136348821)) (node (lf 16040452267) (lf 131953610063926) (lf 16040452267) (lf 16040452267)) (lf 40136939708425) (lf 57731139018789)) (node (node (lf 7969822190145161560200) (lf 3178801) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 30790016876566) (lf 5302214727) (lf 57731139051561)) (node (node (lf 106113677910169) (lf 11275378728) (lf 106113677910169) (lf 106113677910169)) (lf 104465551409306) (lf 51682952798230) (lf 139104127639781)))) (node (node (node (node (lf 1204357) (lf 62129856929871) (lf 1204357) (lf 1204357)) (node (lf 88255274378863047984037892) (lf 15704563818) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 16980091037) (lf 5973401685)) (node (node (lf 139273) (lf 1859763) (lf 139273) (lf 139273)) (node (lf 8560118009301034123400) (lf 92369177608216) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 55530236715075) (lf 121510733455565)) (node (node (lf 118207768879251) (lf 3260681) (lf 118207768879251) (lf 118207768879251)) (node (lf 132503030849705) (lf 119860995244116) (lf 132503030849705) (lf 132503030849705)) (lf 8560262142083443769540) (lf 1062977070777794724)) (node (node (lf 6241361941) (lf 3162439) (lf 6241361941) (lf 6241361941)) (lf 31339772813337) (lf 7583965263) (lf 1925227))) (node (node (node (lf 581639) (lf 132507192058031) (lf 581639) (lf 581639)) (node (lf 56628540153895) (lf 12885426183) (lf 56628540153895) (lf 56628540153895)) (lf 106115691372719) (lf 5973286937)) (node (node (lf 14161191059) (lf 8389369917) (lf 14161191059) (lf 14161191059)) (node (lf 4094009381) (lf 109962437656616) (lf 4094009381) (lf 4094009381)) (lf 1026937276696404100) (lf 52232909938767)) (node (node (lf 18143619768329) (lf 3227925) (lf 18143619768329) (lf 18143619768329)) (node (lf 1482805) (lf 138553095848026) (lf 1482805) (lf 1482805)) (lf 128656686547147) (lf 135805324288199)) (node (node (lf 2214846487) (lf 3318163) (lf 2214846487) (lf 2214846487)) (lf 106115288719541) (lf 14698602707) (lf 1071986469458690250))) (node (node (node (lf 630801) (lf 508967238281003088) (lf 630801) (lf 630801)) (node (lf 1035927981531652230) (lf 16107044871) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 35738222010417) (lf 423388948615217178)) (node (node (lf 83417800140907063963435012) (lf 17248936159) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 4228259887) (lf 126455917625396) (lf 4228259887) (lf 4228259887)) (lf 118211393167559) (lf 6241787937)) (node (node (lf 119309428007063) (lf 3195173) (lf 119309428007063) (lf 119309428007063)) (lf 101716973625493) (lf 15906480331) (lf 57731273498665)) (node (node (lf 14966579351) (lf 3342715) (lf 14966579351) (lf 14966579351)) (lf 12819341483) (lf 121510599237781) (lf 62129722662957))) (node (node (node (lf 647185) (lf 132507057856689) (lf 647185) (lf 647185)) (node (lf 101716705222823) (lf 14227767313) (lf 101716705222823) (lf 101716705222823)) (lf 141300197728433) (lf 1810525)) (node (node (lf 7822230220957885309060) (lf 141304224686273) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 8781505959783715651750) (lf 117660629778496) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 3837319128084159971396) (lf 57181383196708)) (node (node (lf 1270064574955225115) (lf 3195197) (lf 1270064574955225115) (lf 1270064574955225115)) (lf 101717107957927) (lf 7449862223) (lf 7047028777)) (node (node (lf 864779649745617040) (lf 12214902838) (lf 864779649745617040) (lf 864779649745617040)) (lf 68723839311925) (lf 119311441748119) (lf 139104127639725)))) (node (node (node (node (lf 73733) (lf 61030076833871) (lf 73733) (lf 73733)) (node (lf 125906229469349) (lf 16912523388) (lf 125906229469349) (lf 125906229469349)) (lf 139101174472877) (lf 5973401673)) (node (node (lf 1187977) (lf 2023639) (lf 1187977) (lf 1187977)) (node (lf 58826892337187) (lf 109961363914776) (lf 58826892337187) (lf 58826892337187)) (lf 46734412161093) (lf 139103053766813)) (node (node (lf 100615985488019) (lf 3244301) (lf 100615985488019) (lf 100615985488019)) (node (lf 132504104607917) (lf 131955623329876) (lf 132504104607917) (lf 132504104607917)) (lf 8560262142083443769480) (lf 60480119693382)) (node (node (lf 10537361557) (lf 3293511) (lf 10537361557) (lf 10537361557)) (lf 4362543159) (lf 7583965257) (lf 7449960491))) (node (node (node (lf 1630343) (lf 131407411994831) (lf 1630343) (lf 1630343)) (node (lf 56628540203047) (lf 14227767303) (lf 56628540203047) (lf 56628540203047)) (lf 12953575583) (lf 119311441764505)) (node (node (lf 12013756563) (lf 141304224653501) (lf 12013756563) (lf 12013756563)) (node (lf 11611234469) (lf 125355600674856) (lf 11611234469) (lf 11611234469)) (lf 47833655337027) (lf 14967070935)) (node (node (lf 3246879176145877778452) (lf 3211543) (lf 3246879176145877778452) (lf 3246879176145877778452)) (node (lf 32989107363876) (lf 138553766936676) (lf 32989107363876) (lf 32989107363876)) (lf 5167996997) (lf 131407143297191)) (node (node (lf 4228112407) (lf 3162479) (lf 4228112407) (lf 4228112407)) (lf 106115288719513) (lf 1744981) (lf 1071985919098699946))) (node (node (node (lf 1286289) (lf 508966138500743216) (lf 1286289) (lf 1286289)) (node (lf 26940786663433) (lf 10200743953) (lf 26940786663433) (lf 26940786663433)) (lf 292768064666533920) (lf 121510733439179)) (node (node (lf 99516071190675) (lf 16577847487) (lf 99516071190675) (lf 99516071190675)) (node (lf 7449468967) (lf 105565330604086) (lf 7449468967) (lf 7449468967)) (lf 963883583378350214) (lf 51683221176352)) (node (node (lf 119307280490633) (lf 3162407) (lf 119307280490633) (lf 119307280490633)) (lf 846777897163571348) (lf 14832738501) (lf 7047274569)) (node (node (lf 35736342749209) (lf 1106053) (lf 35736342749209) (lf 35736342749209)) (lf 12684976283) (lf 8117540287063797563540) (lf 68726792429613))) (node (node (node (lf 9961593105864873607174) (lf 141303419314353) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 101716705222821) (lf 14630469649) (lf 101716705222821) (lf 101716705222821)) (lf 7121298999747529801888) (lf 6241869853)) (node (node (lf 30238650343447) (lf 3195139) (lf 30238650343447) (lf 30238650343447)) (node (lf 62126769446959) (lf 128655746220096) (lf 62126769446959) (lf 62126769446959)) (lf 3837319128084159954952) (lf 128108474425509)) (node (node (lf 14698127515) (lf 3211583) (lf 14698127515) (lf 14698127515)) (lf 100617327796375) (lf 14966989007) (lf 132506789404873)) (node (node (lf 23092294615075) (lf 13422862408) (lf 23092294615075) (lf 23092294615075)) (lf 68723570810909) (lf 119311441649815) (lf 139104396091597)))) (node (node (node (node (lf 1122437) (lf 13503521126143666798638) (lf 1122437) (lf 1122437)) (node (lf 1026919682362613892) (lf 10200743943) (lf 1026919682362613892) (lf 1026919682362613892)) (lf 9298023808193998979228) (lf 48934106505241)) (node (node (lf 1204243) (lf 16577650871) (lf 1204243) (lf 1204243)) (node (lf 129204361732267) (lf 125354526933016) (lf 129204361732267) (lf 129204361732267)) (lf 97926090784102505085681668) (lf 1135028616763637916)) (node (node (lf 6715326495144419672198) (lf 3162383) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 8855301943827497320592) (lf 126458199326806) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 12175256455500821782594) (lf 495453140528185382)) (node (node (lf 12684894365) (lf 3293515) (lf 12684894365) (lf 12684894365)) (lf 35737953542169) (lf 132505178579145) (lf 131407546245291))) (node (node (node (lf 79791760533807327459983364) (lf 16040911055) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 100617059377319) (lf 14630469639) (lf 100617059377319) (lf 100617059377319)) (lf 1564847) (lf 119311374647448)) (node (node (lf 29138736029715) (lf 140754468831420) (lf 29138736029715) (lf 29138736029715)) (node (lf 12685025453) (lf 138549740404776) (lf 12685025453) (lf 12685025453)) (lf 56630687899719) (lf 14967038159)) (node (node (lf 88520954929301) (lf 3162395) (lf 88520954929301) (lf 88520954929301)) (node (lf 270246767524872212) (lf 131957099724906) (lf 270246767524872212) (lf 270246767524872212)) (lf 7315529805) (lf 8781695141208057757862)) (node (node (lf 10805829787) (lf 3342703) (lf 10805829787) (lf 10805829787)) (lf 101716973658265) (lf 48384216432660) (lf 62129722712141))) (node (node (node (lf 1417349) (lf 132507192107185) (lf 1417349) (lf 1417349)) (node (lf 3837174995301750325284) (lf 12080021521) (lf 3837174995301750325284) (lf 3837174995301750325284)) (lf 106115691421881) (lf 122610245066907)) (node (node (lf 117110136283283) (lf 140753999085758) (lf 117110136283283) (lf 117110136283283)) (node (lf 12819243183) (lf 119858981978166) (lf 12819243183) (lf 12819243183)) (lf 1035945575865442438) (lf 15772459235)) (node (node (lf 7969714099905612644488) (lf 3326247) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 1499191) (lf 1695823) (lf 62129454227529)) (node (node (lf 2214830105) (lf 1187973) (lf 2214830105) (lf 2214830105)) (lf 104466222563498) (lf 990910679573102740) (lf 132507057873125))) (node (node (node (lf 1302663) (lf 8892402629997261095088) (lf 1302663) (lf 1302663)) (node (lf 128104447385737) (lf 15435874321) (lf 128104447385737) (lf 128104447385737)) (lf 9445602264933327044768) (lf 6241820749)) (node (node (lf 47830836371475) (lf 3260675) (lf 47830836371475) (lf 47830836371475)) (node (lf 62126769446953) (lf 117661166649416) (lf 62126769446953) (lf 62126769446953)) (lf 128107668906183) (lf 130307766132933)) (node (node (lf 981871590655615122) (lf 3326271) (lf 981871590655615122) (lf 981871590655615122)) (lf 9076653869361651925158) (lf 16040714443) (lf 132506789388457)) (node (node (lf 29140078338083) (lf 14362386518) (lf 29140078338083) (lf 29140078338083)) (lf 12953559221) (lf 122609976533143) (lf 9298240007368016167116))))) (node (node (node (node (node (lf 548883) (lf 9298240007367613317292) (lf 548883) (lf 548883)) (node (lf 55528894308389) (lf 15435874309) (lf 55528894308389) (lf 55528894308389)) (lf 12685058205) (lf 9076798002144061472918)) (node (node (lf 1695919) (lf 2023635) (lf 1695919) (lf 1695919)) (node (lf 8560118009301034123428) (lf 16107315312) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 40686628405315) (lf 68725718556749)) (node (node (lf 84023517546408279781031942) (lf 3178761) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 106114751783085) (lf 131954818023496) (lf 106114751783085) (lf 106114751783085)) (lf 128106595131529) (lf 1062977070778040484)) (node (node (lf 4093911069) (lf 3260741) (lf 4093911069) (lf 4093911069)) (lf 1515577) (lf 1712209) (lf 1049465172316979368))) (node (node (node (lf 73735) (lf 132507192090799) (lf 73735) (lf 73735)) (node (lf 56627600613411) (lf 12080701492) (lf 56627600613411) (lf 56627600613411)) (lf 1432179319744348190) (lf 5973385289)) (node (node (lf 10134659219) (lf 2072701) (lf 10134659219) (lf 10134659219)) (node (lf 3288703013) (lf 98967321215016) (lf 3288703013) (lf 3288703013)) (lf 125908377247941) (lf 6376087583)) (node (node (lf 1253401) (lf 3326223) (lf 1253401) (lf 1253401)) (node (lf 1499315) (lf 126458467762266) (lf 1499315) (lf 1499315)) (lf 129207314784459) (lf 135805726957799)) (node (node (lf 8117414157133615939732) (lf 3342685) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 4362543145) (lf 14430150867) (lf 131407411962027))) (node (node (node (lf 7379454313395251101828) (lf 62129856946225) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 1035923583082487942) (lf 15436144742) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 35738356260913) (lf 6241869899)) (node (node (lf 46731190542357) (lf 17249001711) (lf 46731190542357) (lf 46731190542357)) (node (lf 8707709976289488486564) (lf 117659824472116) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 98530627489893313900199942) (lf 6376005665)) (node (node (lf 119307817394327) (lf 3244321) (lf 119307817394327) (lf 119307817394327)) (lf 99517816152213) (lf 14027432139) (lf 62129454243941)) (node (node (lf 12819095707) (lf 3219847) (lf 12819095707) (lf 12819095707)) (lf 864792845495894168) (lf 121510330785941) (lf 68726792478797))) (node (node (node (lf 918828892453732484) (lf 141303419363505) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 97318121824421) (lf 12886089792) (lf 97318121824421) (lf 97318121824421)) (lf 141300197744825) (lf 999920078253801626)) (node (node (lf 6641530511650192507012) (lf 17249050865) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 12819226791) (lf 138550679928886) (lf 12819226791) (lf 12819226791)) (lf 48933703852103) (lf 59930162274341)) (node (node (lf 1269787) (lf 3211569) (lf 1269787) (lf 1269787)) (lf 279253966913847318) (lf 6375989323) (lf 7584161865)) (node (node (lf 106113677893785) (lf 12080021509) (lf 106113677893785) (lf 106113677893785)) (lf 1548349) (lf 48384350666774) (lf 130307900350669)))) (node (node (node (node (lf 1204359) (lf 62129856929839) (lf 1204359) (lf 1204359)) (node (lf 88255274414894044026257412) (lf 16107044869) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 106115557138605) (lf 48934106603593)) (node (node (lf 270353) (lf 1728691) (lf 270353) (lf 270353)) (node (lf 8560118009301034107016) (lf 98966247473176) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 46734412128323) (lf 139103053766869)) (node (node (lf 100615985504407) (lf 3326217) (lf 100615985504407) (lf 100615985504407)) (node (lf 132504104607919) (lf 125358553464916) (lf 132504104607919) (lf 132504104607919)) (lf 7969930299079227113608) (lf 1892455)) (node (node (lf 6241624093) (lf 3211591) (lf 6241624093) (lf 6241624093)) (lf 3825655861) (lf 5436448841) (lf 7449976939))) (node (node (node (lf 1122439) (lf 16175194319) (lf 1122439) (lf 1122439)) (node (lf 30239724199971) (lf 12886007872) (lf 30239724199971) (lf 30239724199971)) (lf 106115691372703) (lf 729113)) (node (node (lf 10403111059) (lf 68726792364093) (lf 10403111059) (lf 10403111059)) (node (lf 7315234853) (lf 116559507521576) (lf 7315234853) (lf 7315234853)) (lf 1026937276964839556) (lf 52232909938719)) (node (node (lf 48930482233367) (lf 3277077) (lf 48930482233367) (lf 48930482233367)) (node (lf 33538930286629) (lf 126459138850916) (lf 33538930286629) (lf 33538930286629)) (lf 128657491853515) (lf 128108608413863)) (node (node (lf 4228128799) (lf 3195245) (lf 4228128799) (lf 4228128799)) (lf 101717107974313) (lf 14430134419) (lf 1071986469458690218))) (node (node (node (lf 368669) (lf 508967238281003056) (lf 368669) (lf 368669)) (node (lf 1384489) (lf 16107233392) (lf 1384489) (lf 1384489)) (lf 35738221944865) (lf 122610379350227)) (node (node (lf 83418980732527781374738436) (lf 17248936127) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 7449485359) (lf 128654940913716) (lf 7449485359) (lf 7449485359)) (lf 127007486189767) (lf 51683221241936)) (node (node (lf 101715631349909) (lf 3227941) (lf 101715631349909) (lf 101715631349909)) (lf 103915996881045) (lf 14027432133) (lf 7584161895)) (node (node (lf 14966841503) (lf 57349) (lf 14966841503) (lf 14966841503)) (lf 12819341467) (lf 119311307415701) (lf 68727060930637))) (node (node (node (lf 385055) (lf 141303419347153) (lf 385055) (lf 385055)) (node (lf 128104984289447) (lf 14228267092) (lf 128104984289447) (lf 128104984289447)) (lf 141300197728417) (lf 6241869909)) (node (node (lf 1237015) (lf 141304157569216) (lf 1237015) (lf 1237015)) (node (lf 1450033) (lf 119859653066816) (lf 1450033) (lf 1450033)) (lf 3246987285079943315464) (lf 486445941139210276)) (node (node (lf 10671595675) (lf 3277117) (lf 10671595675) (lf 10671595675)) (lf 105015777091735) (lf 4058707078566841499718) (lf 132506789404901)) (node (node (lf 864779649611399312) (lf 12885426181) (lf 864779649611399312) (lf 864779649611399312)) (lf 68723839311917) (lf 122610110881991) (lf 139104396091621)))) (node (node (node (node (lf 172037) (lf 61030076833839) (lf 172037) (lf 172037)) (node (lf 125906229502117) (lf 1187847) (lf 125906229502117) (lf 125906229502117)) (lf 139101174472861) (lf 729175)) (node (node (lf 1319057) (lf 2023607) (lf 1319057) (lf 1319057)) (node (lf 1342097980676988962) (lf 116558433779736) (lf 1342097980676988962) (lf 1342097980676988962)) (lf 55530505183301) (lf 139103053717709)) (node (node (lf 118208171532435) (lf 3260685) (lf 118208171532435) (lf 118208171532435)) (node (lf 132504104607913) (lf 138552693194836) (lf 132504104607913) (lf 132504104607913)) (lf 8560262142083443753096) (lf 60480119693350)) (node (node (lf 12684861595) (lf 3342663) (lf 12684861595) (lf 12684861595)) (lf 3825655849) (lf 101553901283135817486237712) (lf 495455339819909162))) (node (node (node (lf 1122313) (lf 131407411994799) (lf 1122313) (lf 1122313)) (node (lf 88858040197222780681601030) (lf 14228185172) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 12819292335) (lf 119311441666201)) (node (node (lf 14161240211) (lf 141304224522429) (lf 14161240211) (lf 14161240211)) (node (lf 12684992683) (lf 126455112319016) (lf 12684992683) (lf 12684992683)) (lf 56629748359235) (lf 122610245099679)) (node (node (lf 3246879172297385738248) (lf 3227927) (lf 3246879172297385738248) (lf 3246879172297385738248)) (node (lf 32989107363860) (lf 128658296356966) (lf 32989107363860) (lf 32989107363860)) (lf 7315497035) (lf 135805189808295)) (node (node (lf 6375596055) (lf 3211631) (lf 6375596055) (lf 6375596055)) (lf 101717107875993) (lf 51132995510293) (lf 1941613))) (node (node (node (lf 1417361) (lf 132507192107241) (lf 1417361) (lf 1417361)) (node (lf 57727649128487) (lf 10201735192) (lf 57727649128487) (lf 57727649128487)) (lf 292768064666468384) (lf 121510733439131)) (node (node (lf 117108257235091) (lf 16577716415) (lf 117108257235091) (lf 117108257235091)) (node (lf 7449600047) (lf 109963377180726) (lf 7449600047) (lf 7449600047)) (lf 1035941177416278150) (lf 51682952740896)) (node (node (lf 119309428007061) (lf 3211559) (lf 119309428007061) (lf 119309428007061)) (lf 828761849185206420) (lf 15906480325) (lf 7047274537)) (node (node (lf 2214846489) (lf 139269) (lf 2214846489) (lf 2214846489)) (lf 12819259563) (lf 990910679573217428) (lf 110016382146554406048989228))) (node (node (node (lf 1302673) (lf 132506789224625) (lf 1302673) (lf 1302673)) (node (lf 97318121808009) (lf 14630920282) (lf 97318121808009) (lf 97318121808009)) (lf 9445602264933595545776) (lf 51133398294605)) (node (node (lf 47830836387863) (lf 3219847) (lf 47830836387863) (lf 47830836387863)) (node (lf 35737416605737) (lf 131954281152576) (lf 35737416605737) (lf 35737416605737)) (lf 119310502125765) (lf 130307497681093)) (node (node (lf 10671579283) (lf 3244351) (lf 10671579283) (lf 10671579283)) (lf 105015642742935) (lf 16040730831) (lf 132506789404841)) (node (node (lf 1351717) (lf 14227767301) (lf 1351717) (lf 1351717)) (lf 11658630518499183001628) (lf 135804250415255) (lf 139104396091565)))) (node (node (node (node (lf 1220741) (lf 13503516619794991923246) (lf 1220741) (lf 1220741)) (node (lf 1026919682631049348) (lf 10201653272) (lf 1026919682631049348) (lf 1026919682631049348)) (lf 1564735) (lf 5973401625)) (node (node (lf 1543675923) (lf 1024107) (lf 1543675923) (lf 1543675923)) (node (lf 15772000427) (lf 126454038577176) (lf 15772000427) (lf 15772000427)) (lf 97926681079912863791333380) (lf 1135028616360984732)) (node (node (lf 7895918115861830975622) (lf 3211535) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 8855301943827497287824) (lf 128657222615126) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 12175328513094859710530) (lf 60480052314150)) (node (node (lf 14832378013) (lf 3178833) (lf 14832378013) (lf 14832378013)) (lf 4362543157) (lf 941365585509941392) (lf 130307900334283))) (node (node (node (lf 79791760605864921497911300) (lf 16040911023) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 127005338443943) (lf 14630838362) (lf 127005338443943) (lf 127005338443943)) (lf 1564831) (lf 119311374549144)) (node (node (lf 46730922074131) (lf 140754468700348) (lf 46730922074131) (lf 46730922074131)) (node (lf 15906250925) (lf 100067638165556) (lf 15906250925) (lf 15906250925)) (lf 47834057990211) (lf 14967038111)) (node (node (lf 84122774184073) (lf 3195163) (lf 84122774184073) (lf 84122774184073)) (node (lf 101716973740197) (lf 138554169589866) (lf 101716973740197) (lf 101716973740197)) (lf 6241755205) (lf 9076843046387410583718)) (node (node (lf 10805829783) (lf 3252619) (lf 10805829783) (lf 10805829783)) (lf 106115288604825) (lf 414379549934518292) (lf 62129722712109))) (node (node (node (lf 1679493) (lf 141303419363561) (lf 1679493) (lf 1679493)) (node (lf 3837138962656239321096) (lf 12080783412) (lf 3837138962656239321096) (lf 3837138962656239321096)) (lf 106115691421873) (lf 122610245001371)) (node (node (lf 99516339658901) (lf 140753998954686) (lf 99516339658901) (lf 99516339658901)) (node (lf 16040468655) (lf 125356540198966) (lf 16040468655) (lf 16040468655)) (lf 1646665) (lf 15772475619)) (node (node (lf 7969822190145161576596) (lf 3162411) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 34638307581975) (lf 5436465223) (lf 62129454227497)) (node (node (lf 4362346525) (lf 10200743941) (lf 4362346525) (lf 4362346525)) (lf 104466222563482) (lf 1761367) (lf 139104396091627))) (node (node (node (lf 1433735) (lf 9445818464107209818288) (lf 1433735) (lf 1433735)) (node (lf 128105521225897) (lf 15436226662) (lf 128105521225897) (lf 128105521225897)) (lf 9445602263833815416992) (lf 8389369941)) (node (node (lf 47832446984211) (lf 3285391) (lf 47832446984211) (lf 47832446984211)) (node (lf 91880723694654925561987088) (lf 119860189937736) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 119310502125705) (lf 130307766132901)) (node (node (lf 1286173) (lf 3350935) (lf 1286173) (lf 1286173)) (lf 9076653869361651925142) (lf 14966972615) (lf 128108474212521)) (node (node (lf 55528357404707) (lf 14630469637) (lf 55528357404707) (lf 55528357404707)) (lf 12953559213) (lf 9076798002144061571270) (lf 9298240007368016167084))))))
set_option maxRecDepth 524288 in
private def p2176902 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0xf9c23f4ced81620472675c2410519309e20b8c2699d3154c2a7870499cf0ecc1be4ce597d214aa65dc4d31975338e2aa84a899c3155425747658eca3384556875f160133863b5875d1569337e4148a7e99af015c02c809b100a220a3b2c7651665105620a87f90ff6335a66eca09140a336e36d870899b310543fb87f519af2e940338417117d105645d88bd082a2e923b2cb070eca2aea66accd516061d9455b4cd58e961d345564cd38c0613ec3044cd1837e072c23d4ba58d2a2e92667c82f0b362202666c43111bd332e20983549993133c39c4c398c6a30e2663c7750e75331618b847699870ba41464cc193d630961c78c24997f32e44fb49d193a2004c0084cbd81ae004265dc82b0e7132e63088c3a996f1a8c3694cb584460d82659c66d0d421b4a658c2c100cd32be3b186ec995b088c1c04cab85c20932654c7b710a1328e17e8264800703bc00180f913d6328c1d183a913ce31d44f74ca3800603e44f5862f01de225c00b8015194632744f74ca7924626e44bc4ca5842a1df43834ca3886230cc618496d938e25b2650c8bf07ce0cf264fc41b0832327a61fc74f170527ce2d48890924f1b74448400381de27ec001838707320ea44f589ef113a31c2001c9fb01de18bc4f989ef0856225400c8017002a0ce409d89e7035a30cc4f589fb13e627bc093801b0032005c00a83390b7a04ec4f389f7187e281c001892711d6283a61fcc3f1856278c5018c4f877230be10a8c98985b05ec05c4bfd8d1e230a4f9c017002a3272471c3b9189d000e4fd85a703a627644e88013140e249c50789cf13e6000c02289e307720c5c3bb847d051a10cc47140038eda2ff461782290005249e64d8927185930a61dc8c28993f1fd40334c9d83c204ea64dc01b002a1d9c64349278036005425984d1124e27ca644c01b002e322264cc32307fa0d4a61fc22d187d325e1dc831708e9325636d873a924f1d9c278490580ea24144934c9388b2324642486d6991f165436b4c8d911a1eba645c17b0cd5322633f85be990f165427a4c858b2a320e35086d6990310244614c7f82f60f9263ec403117d31ee3f8806698f31f7443e4c77894a1c12630c7f518c131d644b8431186531ce25e871a98e310a46254c6f84821cea636c32708760f7a635c6bd18d320f446d4c6789a21ce2632c2e70111318e259871498c31fdc0334c5f894a1c2262ec4a10ba524f64e1893c98b70f9c22a4c5986460f7a62bc6bd011124fe4e3893e98a70c9c6294c55864e225c1bf846b07bd314e20183de98a3104c45f4c4f862e11f2626c40907bd312e193837e98931d3c38b4c47894e019a359c6b3188b14a43354c438ff6019a620c82911b930fe3ab8c2e987b1a5c45d4c3b8036005c2de4c398b4e181261bc42b16f530d6190889098670c841d6837e986330944f34c2f803200541304c2d980a27ca615c749183930a618b847e91c727644e888e30d7a1afc04448e393b2274430484d30e6a022421a88e2984f10540334c258032005c19c4c2386420ebc1c04c218ab21a7260fca03183b006c00c86ec98371ad43044c1989761c5260bc329002130564df895893af23a445d49cf89a230124c8c4a50a2d000e4eb801b002a000c4e78075124223ec4c884cb09e1304e3f288bc982313142f1856d0e29303e25985e2981b134439f4c0b924230264df89908d5b1ab426285e2980f0eb46004c058b4e18cc3024c03905222025fec01b002a2ff2600c41308fd2ffe474841311792ff6278855f09e92fee2aa806697f312643764bf78f9e1f440294be98a962fa25fac12906c52fce24185350a3a127c4cc89c313012fc638487070aae1fcc0334bef8e121c1c2ab84a897d716045f54bed907e16040444beb85d602225f4c54d11752f9e44783d30cc92f965d3866497c70a6c1f04be1887e10f40444b8197020f7a5efc82f17bb239c46d4bdb820203fc5ba4bd9923a01d25ebc80b10992f5605d85ba97a707dc19a4bd1866a2f3e0fb870a979b02c44484bcb912a10fc35f88e4979302ec19c4bc782f619925e2c0f906c52f0e1168360978315643d64bbf917a231c4484bbd817200425ddc7a111212ee65d083de976f1e7446688bc976b0f7c44488dc97671aec35c80889763224c5d7c6df11212eb646e88850f592eae47a800a9753030c2dd4b8d801608245c64ba78b6200425d2c69300cd2e8e2068b7e97430cac0084b9f8f5e1ed4162854d00cd2e760bb8010973720ec41c80889733247c5cbc053172b23dc4894b9390161c5a5c8c8f100152e3e0058b8d80a623c45c5c9c312212e263ad86ea970f24744e1899e970b15342964b83897a1c525c0c17b00212dfe3f687eb00cd2df629486b90cc52dee19183fd07bd2de6446888916c92dde26885fe96eb08cc11a8b73801601d447a89c7123d2dc648f807496df02ec05c4b6d8a2a144c2a785a096d70edc0b14b6989661c6a5b3c5af00212d96120873e96c70c940084b6181c617625afc0e306ad2d7610a870896b72b343a78ad096a72d4c5a54b59873e2b525a9cb4d16a6085456a8b57874e2aa25aacb110e9e2c525a9cb4d072e0e5410a8aaa96a3182c5a185d3094a2d3e30b862b15f92d361c3835316972d2456a839f157d2d261c7839515812d1e5a38b2f0e9e2cca5a3c7490eb62ce25a2c61716352d0e31186171615) (ReplayFast.packedGroup 6 0xeb45314d5f9506357c6894d638c6e18d45358d0d14dd358605d85bc9abf05a452d820714be07dc2048d5d86460d4a6adc7c309361ba26acca6b1aaf12642de4d438756078422d82590275340604d80990f6e1ee46804371942e276404580bf018e2e3a1b4c1e114cd05a61b88a7f02d22a0c3718369196635045434cb38f721d6c37443698e8a1ddc37487b9150d05a61b88a7f03ee2a0c371860b142e276404c80950116016402b84890dca1b9c6a18a87100205a4531824105120a143bc838707660ebc1db8a6b14ce297c52b8d0d092e1234100820914de0da45398cb31aa2014c48888f311e2002c05e85e709ca04da6a8c1db018a04d2659ca1713b2022c079800b11e223cc4888053018a2eae1f5833692b3107c1c2436994ae182c50b89d9011601544ee85a70b2a078442a884d0db21b5c17a880d0cda176c05d80e7026a02740db8b7282d31b9c372848914fe093c3058a1713b205a444c836912b20e1c6598a6b1a1a12342ca8a6f10aa213431a8bab101e295c0f8823901e2352e005895711eb271c47a4cb3813602543bc84d10a212eae153860b0dca1b9c50b89d90116343424b859514de213431a880d101e295c1b080f5083e01d448e88f31222014c0ee8d5492b303bc44c86e70dca07dc50b89d9013202540458a1b13ba0a14147872f0ef22d9c3048a6b0d42125c2ca86d70d9e215442681ad03120a9c167880d1a990da63738a7f03ee026404a83691a920a3c3bc8a6b1a1a29bc31a8d4714ad23de0f0845a86d31b9c3728a7f049e07dc3058a1713b2026404a808b044607c414482850ef20e1c5358d0d092e16545378855109a18d415382cf14ae08e44aa88f31222252c029820b018a077409a41698dca1b9c53f824f03ee285c4ec8099012a022c5398369044607c414482850ef229ac31f8497091a16541df8855109a299c15382cf101a08e44aa895712b223cc47b88fb122223d44908053001601d40ef80ff02d21aac21181ba86d329cc0fb8099012e02541b480ef01f2295c5d58387071e0a3c0ad8a5f0ef2038c31d4bab94e607dc373860b0dca0da407c8a5701fe04040778a1713b2022c1b0841f1a960ef41df8a5f14ce08041048421112632cc6a8844b1aaa21342ca858d14d601d431c891f14de23dc2498baa9aab20244248d53990623926a8c84f10aa116c40685391a9f077c6a6cb9900e932ce20f83e7088e0fb4224884f151620244618cb311c9352e20f8099012e0254147815b0ef202ec535863b0b2a038c42a8a5f066e0f9c223847514cd0da6539860b0bca1a841b48d49870e0d921b4c89301320254142828f0e56239420f83689a8f0e641b24b8b80a62e2c4aa4d4386e229fc3bb8d429a8b03e42f34d438dc6350604d809900b2015c4148c03100a21f269fc2ad054e116a480c0f906c90dc65418371150e1ee44058747049e07dc3058a1713b2026404a808b0dd21c5c38a884d109e088c0f884810a7213842af82a7050a34fc1c38a5f04160ef41d7894b129a254452b8a6311e623dc4808d3111e224244c4800b007e127405f81369a7f093c50b89d90132025404587170e2a21344278223090214e4270855f050a0e1c69f88f711ea244c4c1800b00a612740608337031e16ea69fc2cb142e022c48f895712ce263c03a823705fe131c694c42302020d8a1b8ca831a520dc269ec1d908461162694c8e71a250dc6541874906e21edc3e086e7151634a445d4d3b9a5a0a1269cc099012e0e7c1c78d0514cd34a6694868f1a6f228c53b4d298cda182c5afc5b914dd1c6606485bc86e307dc3718099012a1ba4244871914d612645378d29070e0a141118717070e026c04c809700b2015c404887f100a0dc45318395071e299c6008a5e86e30e1c44b88dd08620dc4533839f0752297c5af8a569a5307dc244871914d61264537860b01320254694828504461c5c38d8809097a13845398635112a295c46e88db083e1a841b08a630862299c697c1e10dad34a654181f709121c64535849914de1234371809b0132016402b8d2f101221fc4028d290e3612f4539889511ba107c1b0843b14c534a640a880903ee182c69a8a631a52107c69b83bf14ae34c41b14d298e2620544048a1713b2022c69488e1112a1a845398bdb0bd134de20f8d3714be102419188bf0b9a0d6269bca63142e2764045832d07860d8c31a8bdb14e534d644b8d3388762372697c60b0e2a1c5c25984bd09c2139425d8a730b4e18d452b8d2f14c60ecc53381e10dae04e435080ef113a1822697cd31027234bc0f08a5f0772299a698ca1713b2022c07880f516e934be50b89d901160d8c09c8137035e02f45ba47198136026404a878111020a242888809044612cc38c4d2d84461c5a695c5e514e534a6404880b11ba349e4738a869807026c04c88e7180534963dc8d0c9a4719bc2dc4d218ef21ce268fcd0b0dd1347648880529a37081c5fc4d198d6a29ca68bc71514fd34565418d13913e2a2a688c28914b5343e215847a9a1b1d8467b4d0b891214425c8c8f31721342653f8d07897a178a682ccfb14c5340e06485ba9a03220c5434cff8eb62a1a67ec89f150533ee218847c99f3032419b4cf789321ba2359c5ad0d6526664e1899899eb15242574cf38b52199261ec8ed19e2309c3fa8c3c99e322fc45e869918c133be19c833b070e)) (q (ReplayFast.packedGroup 6 0x19b45de86a10136025c04a86330a2e145424484a50ba212cc2fe84d114f6057453f8b4714ae18bc38a86e9108a1b3a1a0ce05150e19b45de86a11c4629ac319866d0d4238145438bbd00aa016435a869d0e8a388c5358a63112a169c65e8a571c1e18bc53386cf0da623a42c6859303ba075c47984b309f213442ec80bb17321dfc1e284131c2a0d0470d4b9994fe1d1450b89d90132025c0458a7b0f0a0ee438d8a5f046a33bc03a8209173123ce53188950b4e285c4ec809b012a022c03b8a1b180a143c6768489094a29ec65986e915061f344228bb100a629fc488871711e608d45ec4cbd8cda1a847028a87177a388c53588951436277465e8c05021a004265ec097012a286c4ee85fd197a0572712c41f06c1388e2ca862b0d9d387e70f84589c1302ec7044e219c3a213a70fc41f1c3b202446e4e1b9436277444886f9002203741ac4e19878e0d5a70ac05500b21ad434e8bbd112a169c70a86dd1c2f35a44484e158812385446888bc9c2b01e402b83231c270a8c1ee4e11812e02541c383950752298c52b81130c6a058a707c62f1b8d38361e080e3078d382e0f08a569c1312242ec4e07840e1baa69bcd371505381635a8a7700aa016434e88e71c0736a44518a829c0312242874bbd80b201545de86b50d3537fe10386ec9bfb22443d383e49bf71b746fcc327112137de3db86e89beb134453f4c0b981601d26f9cba1112137c63128dc69bdf032419c4ded845a1c5a6f5c6211bd316543674de7840e0cd26f2c113076a058a6f1c6291a05378604b8095070e0e8c6ee4ddf8dbe1eb2600c099012e0e1c1ca8c0114cd377652b8ddb8226058a603c099012e301a6ecc05900aa1a7a5decbbd1baf286c4ee8ba09bab08cc38b4dbd80ae277410c4bbd9b7a01dc03d86c10ca61a843368bbc9ba7055c0a680b89ba336cc05c4bbd94de29cc3068a1b13ba17942dd80ef01762ef26e7ca1b1b9b27740084dcb86421b6c4484dc99102220c41487ef14fe1d2453d4d058132025c1c383991a09371e0f086d29b8b0bf41314dc38966143a6e0c6a11b6936fe28b8a6a9b7b016402a864f0d35184e3098d029b7701dc02a8db9816e05f26dbc0ef1b6b18442f24db381de17926d8c097012a01dc50d815d02ca0dbc05981249b5f01544ee80ad01d536b607c85e49b5719442954da98136026441187df10fd369e17e884e9b4b12642dc4da3896614426d0c7b90dd536761b4813a9b3729ac6c4c76117f103b6541816901da295c6ce80bb113e2a2c0ab86e30c16286c02b89dd1b36362410f80d50021367e24485bc9b3729bc2dd86eb0cda366a6cec89f151618e42e68a6b0ec21bac6cdc7b70f7236666c68a869b2f0f9c46140ed81da34526c7c1d70dad36165c18a7e81db363c0b480ed11ce2e2454340ed824e361403c805700aa277445f85cd01da03a419280a905460f8a6cac66f0b75364e0f08c8e9b1f3614093860b150601ec02c805513ba1edc3e087b915162a1c6c788ed14ce0784461866d0b9a1a6c36980e90c7a16b435080a91b2314b43354d8f9b0a1edc54187c1117a2a2a6c5c8e7117936160938a831b161f046c28a8a9837225460d4d8d91ce22ea6c5c3e7017605a46c58a5f07460cf26c5c34f06961bac6c4c099012a1d143b1828f14b5361e37088909b0b2a0c03d805900aa27744518a77081203b407385cd0b8602a46c1c52d0cd136061f380bb070e0d2c19e8a5e9aff19fc2dd4c878932321a6bec595109935ee2ca88549af3026404a824105093596201847a9abf202438b48c58cda176a0b4ca8302d2296c6b288c491f71c5c53f48c582d2296c47d820714be07dc4628a571a27038c6bb48c582d2296c1038a5f03ee35dc30588c502d2296c6af8387040e297c05d8d7901f2298c1d68a671a2632726a1c4970dd1344e0b48a5b040e297c6af88c5150623ec3058387017635e407c8a63075a299c2e682050dc609640968d4308b2344c20f89d90116229c6bd86d30dae063c29d88ff80a6245c47f896f07f535ee02c80570d42225c46f88c311ce20026bcc3870c1604dc09a825303c2299c1d6836514c535be04b809500ee286c071835702b60c94190812491f723140b48a5b040e297c47d8a829acb081c52f889f1ac7102454548fb94de0c8c2ef81f70c1618f46b185bb01760d5c47d8d129ac70c8c33f8a8b11f610241a948fb82ae35aa462c16914b6081c52f8a830c1629cc46286351ac629bc3db87c10dce2a2c2dc88f18cda3202462ca831a2607dc0b48a5b040e08140fd8d5f118a29bc3b18a5f1506182c02a89dd11f602ec1a580e9013a356c50b89d901163594249800b11e223cc48880531adb1a042dd4d658dd216e43db866d118523ee0b48a5b040e297c0fb8d6c918b295c5398a5b14be182c2da863314d623ec1e3860b0ec618cc53580390b4e2a0c6b78d770b9e173444f8a8b1aca32cc3748a870f6e23b44624d65892e12346b24d7786460d626bac66d1ae712242ed4d718f6e230a6b7c4131a2523ee01c838714be285c4ec808b06ba0eb41908a6703c204ec09c80bb013e0d641f3845508b606d41788107126624dc47988fb125224840688075031a162c36c4d6d9ad235ae20483589ad3286c4ee8b629acf08b438d4d65870e285c4ec808b0bb602ec09d8d6503ba2e3a6b2c387027604dc0f080f114ce) (ReplayFast.packedGroup 6 0x1c14385850f0efe08644ee8a1b00f6137400888950b4e0c944484b6393ba286c30b862b14e629ac44a85a7094a2244382870b16c61dfc6de4d37904634da739c5a70bfd39c636d82150ee61c22737c89511b539b63058da49ba337445414e6b8ee61c12734c36317b60d82600c3871a72300452f4921924201d26c2c80910523612733c0f91ccb12f42f34e638eaa2e0a730c76f0e09301e1d483990746299c5318c0714bd397e05d8e5b81de056a72bc2fd14b539067208a768bef182c53b834100aa0164336869b0d3a17dc31a863914e629ac729c6a31a13388c2f18a87097a239c6848a7f1a2f224c46d45f78bee345a684c8291a11393e3f78d8a9b93026c04c87451b91345e52b85c1068219b468b8a870c1634045398633112a29ac3048e551ca216542598e5d0db213cc46f81e1025a107c5338e4d1cad345e52b85c10c160d0433688e71a0229cc319889514d6182446d8e51096620244148d169a031a8c6d686d314c6078444b8e528bef170430583410cda393c31986350bee29ac52b8e511caa397446f88db1cbe224472d8a7f0e4220cc36d8a8314f634040b486ea9cbf01dc50d837319d9397647388e9150e299c2ca81e10db1396e7288a5701de237c46d841f101239647268a6703c21c5436c84e9027139660778e5786c6298a72accfb1c22298c729ce4d14cd39463a287550ece29fc6018a869c9f29cc3518a7301de182c2f24e4d91d23332725c6a30bc939262ca86d89c8f298c1ca841f0682391c7248a731c6e180a724c66d0136025c04a86170d46383c2f285e31c46295c07784b3197a29aa723c66d0b8e169c6d88a7314ae390e3518e0e9c5f2a2c7218e2e96ef169c5bb4e439b9a232c50d805900aa277434f85a91be6373421d8a630856107c5458a67072a015402c869f19fa22342d483411436015c02a89dd002205ec33587ab07c6107406e8e37017136460bd8d909c4f143c5354dd182d236826e6cdd11436389c44483df110a231c1ee8e4302f63732722c35506b208541e34e4380f601e402c805714ee0a8c29587ad116639064508a8a9ba3389c1a0807900ae23946eb83dd07be38fc6dd8dd1112138fe0bd8dce9c7b1edc4584e3b891216e271bc0ef06c5389e50d89dd174222dc1a0807b00b2015c02a8e2714be1074475846b150e1a7c34e85a91c6e16a445b8a8b07ce19b404b809500ee286c4ee8885112e231c44a8a63071e0cdc19a88b1017607dc44f87b70f922a0c53d87af0e160f5400885cb017205940914ba7943627745d34e398f921ba271bc8e51b9e05ec33583e51c631ea42964e279c4e298c02a8059116e1a7c34e85a907fa299c54583e7068201dc50d88ef072a38c405d85cd01c6037452b811d0c5e078409a80f914e638d644a86029c630e542d483410cda285c4ec809b0132022c50d89dd1c2a23944428895112629cc53f86171162227c3db8a830f5a21f432c87450022304404e80b901de0d8c2f385e506ca06e42618b749c4f22dc1fe8a8b0682225c4728e1511dd37463d382a2977b07dc3754bbb8f9229ea5ccc7b70e0d0d061a08077143637445338e2717322ef45318c75023e02bc5dd4bbd977a0d045398dd114ce389c7188b9914ae38ce3508dac977710c45bd4b999c4e37445338bbb150e2ef4350866d012e025407183bb02ca18e45cc4e31812e0254305861f14ae038c1dd81649c4f0d0453986171c4d38be4508a769c4f3744533866d1c5e0d045398bbb150e1a8403d80770d82388c369865314d6389c531834114e62ef4350809b012e02542f285e31b5a03bc2598a570c7232f665e815c9c4f297c71383b514ae31b41f385e502520cda713c4310132025c713847c9c5f297c6e88a67068229cc350807b00ee0e1c1c78d3914c6234436086170ca6389e6d98c549c0b234c3d64dd18cda38145458bbb150e2ef43508097012a015c4ee889f11422a0c53b85a91c46383c5358a570c72374445883e707da297c071832302ca17641ac83bd094a086a6e8c6390136025402b89dd0f6e1f2453d86dd094a1764385851701c61dfc10c4bbb9c0a0d045398bbd0d4219b403d8077143627745dd88d1119a23ac3608a670c2e16a432886531c1e295c71380e3064637440084e2b81de02e2713ca8b14ce015c02a8a5f083a0fb4458889f0f6e2a0c3d6888d07bd2eee3368bbd1c0a38ac5338a8b01360264717887f1c4e0f9c1f6889f1142297c5418a77064616a432983df07c6235c5dd4e2f9c2a2a2a716c41f06c538ae2158a8b0132025c23d83e71c4d38a611683649c4f026c04c88b1113e1edc70dca83104621fa70ac82319f938161a08bbd00f601dc34786c09bbb026c04a87450ec6145c2528a7a9b7f107c1f3847499f7025c04a8387071e0e6452f8a570c6a038c0b24bf5813602543a287611b7d2e667118a6a86833814543805500b21ad434e8bbd0d4219b404c80971c4629ac31983411732298c67d8a571c1e18bc1cc8a6711d211fc23e83e70826107c52f86d317ea0cda67dcbbd0c66026c04b809502c605942fe8cbd8ba2143a5ccc097012a23cc5338e0f1bb923ce04c809711d233ea1a0cbbd0cda1a847028a871c4629ac44a85a711e60d045cc8cbd180a33be08c8dce997b1d1454384b309a229fc3c28dfb15062f66405871497330ecc1db8a671c1e295a479ce05150e))) (q (q (ReplayFast.packedGroup 6 0x297c0618b749d5b088c3a48a170132025404589d9050a07dc37587cd1096014c48889c3123a01d4169823508b2115c531839f07ce3ab452f4ebf8176285c04b80950116277450d89d90196030452f8b75077a298c0ad810b00210dd605d8749142e026404b809501162764404881300ea247c4e389131d7e1b6442288490dd607dc76080530316032c22d8a5f070e0e540ad828514c60dd41ab4ec183ee026404b80951a7e0ab41c3839508ae056c1428a63083e0de44724ebf8116276436381df00a61f3417d88549d7b02ec2fb8d090986131434785df16860d0450b8097012a022c4ec866d01de178404f815b0da60e1c1db81d914c62dd438b83611012107c6e688e085270a4c0fa4e598bee1a3c68485df0cda2d0c75c863b0c7a29bc53d87490e1e026c04c8097012a23a460085bb1d7a16e405d84890a221e141df847d02b623cc20f8e589d7b23a46d481690dd61edc6c583e708260cd452f4c0191d20e1c60088f314c53ae653d8eb914dd3aee07785e69d731c3c2ef809b012a286c03d85b90912126453584dd0a1d3ade21d83849d6b088c38d4eb38f6e3ac617e88549c4f026c04a84b3097a389a757c7470dd13ab619083549d570c9c1c24c79813602644108c789d5320cc46d4ea78f5619aa752c2fd08b13a8e3a68dfe96ef18cc5bb4ea1883e38da684cd0914e52e064ee8a1b17013a661c783629c071d1438a4d0b9a1616e2684cb63150e17dc2d68341112a34244738dc91a2e237c7378a7f083e20247018a670e2a12cc304843b01de298c1ca83629c0739bc404889511be10c453187151c0638b62598dd981de1822684ca8b16c62a1c70a83411c5e39ba616c7490eaa29ec53586331a112d8e6168b630c6629ac2ca863514ae182c33686d903c2299c44a842b1c8130b644a85f70b5a0d0403d8059185a36446e74c2d96c637647168e9910861b7c36e8b4718593a7e3d583e2985b286c03c86df049a29fc4ee8011111a298c2fb85ad0682026404a807b1d3e182425984d70e361c5431b84fd045a202452d88db051a0a2447483c3069a30b274fc9dd1436004444685f7068202bc33587a50f56236c45b83e29d3b1eac1f24e418682390274dc21505093a662fb85ad1d23277450d8df29c5b17dc6ec8b630b5a0d04336889d1d2238b474a4e97819216fa74acc17112138b653f874f113a277450d8e2d111a29fc44e860b143601ec25985f50e361c5426b82230c6e0e041c28a57070e107c7268a6703c21b6442484589d2322742fb85ad068201ec02c8c171c7e224433586df0a593a2e24c84ec982f277450d8c169c5b3a2c3044cef8f9233da5b1c5f706822d8c2d6889d19de180a6fac59519f720244264b639bea2a2c2fb83411d222d8c53f85ad1132298c44f8a830dbe33ec1c78e1714bd33ee44f8a83113203bc53188331c592d8e5318e9101de37d45b185f70b5a0d0444a85ff19f6318c4048e2d9c5a239267dc05500b233ec34f4e93877e11d2748c5f70b5a0d0471a4e8f97aa0592746c11d19da394e05783de9c8f04346e74df58cda0d042fb85ad0d1e29bc5b188951cee180c0778df50226298c7018a67072a0d8c20f8e419b9a237a701c8e911be30047164df581de225431185ad00ee286c03d805914ae33bc531811d19da0e64057866b0a5a37d453388e91c5a237a6fac4b3112a078436c859514d6134453f88910f4a1c5447288491a03107c22c4cbd90162a0a5b1c7671bea29aa2fbc05500b21a6c2fb8a770682026c04b80950cda39047018a8716c629cc35186171c4634045358a570bc6179425980ef19792d8e1a085f716c6277450d80590b4e22543018e4714fe2ddc2558e529c8f0d042fb8a7716c629ec7208e03150e169c73b84b3112a180c3ad89dd14361c5440488e511b623a45338e471d1704640084b7791322dda744c2070671345e47388291a2d3a1e04d8095143601ec26e85149c07390453b8e0311ce39026f4c6151bd13a160ae8a569d07026c04c87b70f8221f44108a8296c72d8c7204e8180720982684c7450eaa34226f0ccfb1bc2298a72ec03909e1349e3a287671a1326445354b639a12349c5b18e5d14d537d604d80950e8a1d3c6fa85149cbb17dc53b83410136025402a89dd1436016434d84a50a1e12cc72e8a731cff1a8c30b85e29cbb129444a85a70c06394e2ec80a700212d8e6848b630bee29dc1a0805500b219b4474869b14ce18ac72988950b4e23943018e5d14ae044c7234d0996c617dc53b834100aa01643368d090d35264604d80951321342604d80951cde29cc35186171a1229ac2528c0f0a1d39f625e8d378b2a13b25b1cd371cea2a1c40485f70136025403c805500f601645b187b70fca210434d8e7f1cfa29ac3b885169cff12945358e7d9ca235f273dc38702ca295a73ac07900f61b7436d88409b7b189c2dc4b638bee016402a83410d362d8c6de8a7f112629dc3368e750e0a1dc43948a6b1ce6394a73ac5f700b201541a0869b16c636f453f889314ee277450d866d094a171453588911ca6180c05880109ca7394c5394dbd80aa016434d807b1a6e1c3c54385f714ee0d0450d866d1b7a29ac73a84d70b8a39dc5398e798d46388a73bc8950bfd39d65358a870e0a1c2c3c481f7042a297c71186a314e622542d38e5517932f242ec4dbd8136025402b89dd094a) (ReplayFast.packedGroup 6 0x3a34797888d111e1ce446686089d1b23ac58a88e9162e1f247868a371d1a3cc423a88cd07ce2f9277ec77909a218dc020828d047e2d9c7a188cd1ced05165858a3714de051477e877f1e8a330e44a88dd11be3d1c35e804117c20c2c6614f459e960c5c58a8473061628dc53789f911d23d1458b87bb16263d0c4668b9b173a07427a1c8951e853d2e3bf8c2f158a3c3456c838f1e962a5c3bf8f0d15b230bc562838f088a28dc5368a3514de27e44758b151e9a3ce4111836506c203d47a8c7171e9f20444098ca780ea329c2124f4d97423cfa7a5c637008205840b180bb08e60ce40fb828e9e933c7c1ef4f47912a237446f85830d7e2f84185847708fa10040f44b87970e01d27a2c89505de0c2c42788091e872f2c62b88e49e830ad410f4601910e1802797c8e9162e29bc79f846f1e5e3c4435f817703a13cfe1ef8f1f08e93cf605483de828b2c2c0a28efc9773244c4a68bf7041a031419c4b6d87ce2f4a0a2c77f146e29bc44a8b6d11ba237c35f86bd17c20c2c174847708fa0a34200814496db3c3456c8c2f158a1dfc0778a3713f223ac4748b17071e0d941118b6d1e72394c08e81c517713ce61f3846d1e712db658a8895146e29bc088863700822db414688e505de20245cd884f1e771eec5894b6d8d7a17f45b64efd9dfa2c3a79cc33503ee0a1a746c1bf08de3a32729c32b1ca53cde24486ec9dfb2c2c44a8a3714de3bf479ac8dd11be1afc35a8b9b161a3cce4518b129dfb3c3456c8b0b09be111447588e9162a2c5c3e486eb03ee3cc4404884f0e2e0bbc16582231dfa0a1a798c8e9162e2f2c7974f298dd6213c38b81f71e513cbe44a8a3714de227c4508b13161a2e6c796c6b511c93cae38b8f2985de3c9e11182849e2328dc7884f258b5a2242791c8a116193c862598f129e1b225c7864f1f837a064c0f44145828a07a278ecb131e37227c58b4f19913e2c4a78bc6e9109a3c562448f138b0e143a786c3b318e23c345a181130c5e2a5a786cf0d161628dc1d98c7102323c464fc80109e1f237446f8583039a0222786c3b3064e0df41208b11044631c40778f0d15f61d5425e8ef10d422394404871c9e1b0ecc193837d048208f46388a3714de3c343a28b5511d60c5c23e8ccf037e0222786c3b3064e0df41208b11044631c40778f0d1abe2392786c6a10bc93c2e3ff88829e1305c41ef4f0789461c125cfc3e507ba065c5cf4f03870e0e3c5628eb387fa11d2488caaf047e2c44111871710162c4c4888c731615247603a8ec1120d244617482e7112a239431587670b2a22544048a3714de1afc35e808905ce237417082c90d6a2c343508a6d13ee28d471186d70cea19cc3388b1711d22bac0ec81e11e06014c48889131386271c48e890900ea20442b58b1109e61b7c01d8eb30f5d3c163db88549e070bec42a87b70f9a1ebc36e8b0e98f71edc3d747ff8fe631ea3fec7fd00ca1ffa5f2ca3714de27e445888a1113e19b45868b1317ca05e45cd4f018f92213442786eb0b1a0a9c17f8eff80ea3b044b24efd95d623a458b88eb162a202457d8a6d146a1d1477e8aaf0ef21dfc5888b0f0f921bac3748715109a213c240855f054e0bfc2638965131b270c4c64efd8e8a20241168b110ee22c3c3e48efb909e3be612886ea9def09041be4ef58ebe369a779c06300c220021c1c663058a065c5f4806686f70e0c444837a98df226c6374ef1897a17a2777c0f90bd13bb607c861d0bcd36e6193889107ba0f8c21c8db89dd713542b9858110f93ba617282a29dcf1a6434b80669dcb1aa436b8ee38abe178a770c46b08c60df276fc59510161d4476ec7bb10993b6e30685b89db31d2438d4ed7885e043c1bf4bef97de3b5601187089da7154c2cf4c6580663192768c43b1d553b3e4188ecd887a2372765c01f00461762763c6211b492f860448be11d8d3b262218ec78d7e237a762c1cb0c113b0e29686669d83270c48e4ebf803e06846304c9f940a327c5654ea5803e008c2ed4a1b90522a1a396ca7f02560d0439688931516227c5418833136b239446d842b11dd1cb653f889302560d044148e2f11b50dd64e189b4825729ec1a0837514fe04ac3ad8eba82570d042fb8a7f1a121a3c53785df1686026c04a866d0b72286c244849914ae18f4535850f0a2e12cc394872d0ef21dd42dd85e714b62a1c09480f90256298c72688e514ce107c7524ebb9a2e2a1a50dca7f1a1217dc3478a6f0bbe2d0c04d8097012a19b42dc8489093229ac2dd80bb1436143c0ae84b31d753ae61018df387d20cd250dc5f70682277450d88931a2e2a1c6e886df1066236c45987ad0caa37ca1bacd090bee1a3c53785df168629ec50b808b13b219b43a48eb90c7a049c1ba85b9092616ec38a8c110e36179c2f182d517b6027c3558ebd80ea040c49189b912710dd668484b30bee1a3c2ef866d06822d0c75c863b14f61d24537809b013202542dc84890a220dd44738da90f0205a452d86eb0f6e21fc4048717045a298c756c8971cb310ec46f43758cda34242fb868f0bbe2d0c53783411d7218f431d84b31cb2299c53d87490b72126c04a809b091214442dd80bb098613143878a170132022c4ec8a870f0a3af42f286ab06ea1c5c1118ebf1d820a140fb86eb0f9a014c48889c3123a01d417a88530d8e3ab2760ca17011627641db83bd14c6)) (q (ReplayFast.packedGroup 6 0x11e22ccc9f9050201047868ad90e6e30bc562877f146e29bc1c78d4506160c446558f6503ce0794033808909461664288858111b93d9623c8f3d1ec70f9c7aec0bb066d351623b8b9996da0a3a39bc281161e35140a28f0d15b21cdc54b80f90c3e0e645cc8317162a3d8c1778445109e224c7b28b109a3f26844c1c9c713052e667868ad908ee11f41f383fd03a63d7456247379a8a2c3c1408f0d00822e64177831706162c547b18f671ed221542c386eb03ee0a2c39b8d1e9ed712243744f69946e1bac0fb824d05153d9e0a285df05022d0c5878b99062e2c547b182ef1e1a2b64222877904f22c4464c8ac5071e213c7b2ca6d146a202447086a10bca178c08087131e9e0d827b1c7b70f923d4658b8f39880622f26a2cb0f050205147a88f6305de0c5c58a8f39152e187c7868d4515b13d8e7868ad9028a3d4454b80f9050211dc23e83e707fa074c562838d0c3e3d7619a83651e9607dc7934f51961e0a047868ad9028a177c5cc82ef062e2c545a18d451e732c4446e88091066213c787c7b91625351653689f7146a237446f88090d42214c38b87150b1a130c5ed85e499570a0451b8a6f1e1d2e6602082811e1a2b640a2844514da28d423b83e707fa2b141c7833503ee0a3c14287790f02088c5888b1506ca0d840808f5085033c3456c81450bbe27e41408d4511122d0c655847308da0f7c79c8c2f158a0e3c7ab8f3d152e03e41b183650efe0c5c58a82ef110a177c2228a6d146a224c31e8b111ec63d8413b8b99109d3d5e054819501d53ce66a28889195611b418b8b1508e60bbc7868ad9028a177c1408b43161e3ce41aa8ac5071e3cf454b80f906c60d942228a6d146a23a44498b1716221f247b0884e9e7b01040ad4f39995611b451b89f91e7932ae7868ad9028a177c1408b431a8a22244428a6f13f232ac587877f185e2b141c78f57152e03e41b28223051a3ce47a581d308e93d5e3bf8041051e0a340fb821306720cd405d83e702b60f740f382e11e530a8c03387e71e0d32ae7868ad9028a3ca454b80f90bbe2d0c6a2888914de23ac4748cab162a2c5c79f8f4b0f920f9c45886c50bc93ca66a28041195722244428f0d146e29bc4fc88eb11d2224c4638b15162e2c443e486eb1e5207dc4058285162632ac5cf4d459e1a2b640a282811a8a3d5c587830b062211b42ef8b43185e2b141c78317162a11cc177844514da27dc51a88e9162e3d7454b863d01f20d941b182d31ebe3d2c0ee81d7084a25d44bd89c7135a244c4928bf700ea213c2b188549ebf088c7af877f146e29b451a89f91ec62c4439d88331742384a7b1cf6110a61c542c384b30a293d867a78713037217a27afc88d0dba384a7abcd45062e2c5418582ef1ead3d7651b89f90082056c79ecba11e7a00427adc4b30e713d5e51b8a6f11d22c5c3e4884f10122394781cbb31e4535167868ad9028a35143bf8c2f158a3d5c1f3846f1e053d665e9828e9eaf3c3456c8d45185e2b143bf81450bbe29b44fb8a6f13f211d40e98b43071e3d2c147828d03ee084c111833506720d940c580f901fe2a5c06781e7125a019c4df8531122a014c1f988e9162d3d4e33686d29a8b3c3456c8145161e35147a983e707fa11bc5628f039e060cd479c81f704460a3c1b280411eab03e454b4f53961e35147868ad9028a177c23a81d316863d2c14781f711d623a458a8b171aab1f243754d459e1a2b640a285df09be29b44fb8a6f13f21de43c08b1116862c546aa83e707fa100c200846f07fe2b1458b8f0300ce1f2419b83350a621ba44588209031a014c48b8915137226fc4978985093a001c2618d45019d35567868ad9028a177c5a18781162a1de458884df08ea074c7a5847503a623a46aa8b169e9700dc0208a9701f20e6409c4d558f921bac0fb86e9146e29b44fb8a6f050a3ca411188091aaa1c6c472885509861a842c986d3093a1a143398985161a26fc5d9891505c2014c1ee820906462b12140ca3713f20a042368e5300210a067868ad9050230bc562877f01de05142ef8a37071e0d94111828d1e72010423a81bf02450a060a285df1e1a28dc140846d1ca604940e28f4b11120f7a7a5c28106160c442368a37028a177c7868e530242010418b8b15161e28dc7868e53024a07340e28f4b11ca0f84588883305453d3623a8e53037e04926a3c2b507b90a06587828101de3c3456c88eb11d22c5458b87c90dd607dc143828f044601046a38a969d1b20cc47242819e1a05142ef8a370ef21e045888b151d1a11b41408f4b1ca6222409281c507bd3d2e7868a3711d2394c58b81250f9207347948f4590122392746c77916221e0458a80ef1e1a2b640a285df088a093c51b8a6d146a23a458b87c90dd607dc64c8ac5071e0d941b18223046a0a14020812303523d3c7804cc385c20f920a2cf0d15b228dc53789f91616051458884d10ef222645b38e8d0db630bc39f8ac5044608fc1c78cc31e5f28dc537836501de3d12746ca3716160514588877914de330c4fc8a371616051458884d116ce22645378e8d06163cbc7a2c609119a3d0a797ce8d08da2c2c0a28b1111321de42688f0d15b228dc0778f2f152e0e64729811d038a0f7c446873f04460d92797c9f90c6e010428a85130a9e12ba77ec2a307c13a365878b0b028a2c4444c877909a228dc53789f91dfa) (q (ReplayFast.packedGroup 6 0xf9c19a81f705121ddc5cd4bb397ca11ec44481d311be04e435084e90bd12eb644a88df1d9e1af45f04913952e111453689f70b2a213442987b70556166417f8967138e244c7a8891117ed2d9e38e814515f628dc537862b1e5e100c58b8bad0f6e2d9c58a831708fa074c5d98b0b190620244148b9a9907238443f86a118af161c36b4bb3862e11f47a3889503ca237c7678c5696cf051457d8f0d15b21c747978403162e2eb43db8f3b158a0e3c1f3833503ee0ffc53789f90802019c5b387c90f762c2c5878b1317661b743d685490e152eb60a28afb0c561c7453789f919062c5418b847708020ffc033889f11422c4c58688230fc2149c5d64c838b2a35ec42682ef101211f447081d319053cee38e814515f60ff4797c47708f20bbc18b81d3162a18ac2ca88530dae3ca640486a111c11c7638e8f289a8b074c36c4cab85ae0b541b04911818a0fd419b471d828a2bec48883bf152e18c47868ad9070e11145368a350b2a1c7458580f906c60d941698c2f985e1aac3548ca6985f1b5c2f481d70972329a38ec14515f6165448883bf0c8223a458b8a971e1a2b641dc8ac5070e11141278a6d13ee22546a28cab1e76214c42688e505561eec589883316221c746ea82351e5d2f4e5e9870c922330bc786814515f628dc53789f911d22c5c5b3862b0b2a2c2c5d98911110a22244498b11097a3b7c27984ed162600dc2448b9f0542093414682ef1af61edc3e48705161d38866b88854973b02245d08b9c9233014c4d68918973b2e741ef4c2f90863c3456c814515f628dc53789f911d22c5c315859516ce2c2c31d8bb312222214444889316221e0c25e8edf185e13b42798b13158a122401b8b9f071e0a841268e2105de09e46bd87b70e15388614281f7066a0ce41f380bb1e9a058479f4bb38b2a202442687bb162620cc5cdcb83162124460a28afb049e28dc53788e50d42388c3398b0d17660c2c4888e2096cf3c3456c814515f618ac2ca824f146e29b44fb8a6f112a3cec4728809109a214c3dd87c90fa21f3c1778b13161e20cc5cd8c2f16222b146ea838f16ce0f9c19a8337041a25444d6891900a61a140c286d896cf28dc4fc8b6708ea07940df86410c053cee35086b51c463cd63398b0c9e6321ec2a988809e03070c23e4e3386be04d24bac223050303bc1b24145828a0efc54b83b9158a3c3456c8281049e111426f838712e93256185831104da1cfc44686df1c252ee66ec836492eb29b44fb8a35123e25d430f80f906ca0d8c1698bb911262c446ea8715098a130c64a81af194d325609c8135007e02f448488f591ea002a5f2cf4908f526264d68988977338cc46f4975946e29bc58588951e69247e40488dd11c2225444986a116162c4430f80f906ca1c4c2f44281828a0e1c7868ad907722b141df8a97123e03e41b183650c3e0a04587846b088a29b44fb8a3511d623a458a8b17192a25d4444889307be2c440b387150986131407c85e50d562dd405e80a492eb03e41b1836505a6088c587877f049e25d458886db0e7623344198f3b17c925d607c836306ca0b4c30f824f1baa36b453689f70d421aac472842517ca25d44e38bb8992b23ac58a82230efe11145368a3510123d7c7b08c951621247e5858895028a0efc54b8f0d15b20ee45628471070e0a045878b0b1956093c780891f16213cbe5dc82ff138e259a38ec3650e3a03bc2598606923f111447588e9162a247c58b4f018efe28dc4fc84d10db62d9c39f8223047e3cba48fca3714da27dc51a8a6f1baa1c5c11182351e0223345f287d10f762c4c5cd81a91772271c48f896700ea0bfc2c6885297731f445dc4be594da27dc5f24f01946e29bc7a18e2185da0a8478c4cab90123cc2140c145070e3c3456c83bf152e3d2c710861f01f20d941b18f5f05a62a5c07c8445049e29b451a88eb11d2224c58a8b1716223c0414081af19553d7e2228a6d146a23ac4498b151ec22c427a5c145070e3c3456c83b9158a0efc54b824f1c42187c07c836506c60b4c7af844514da27dc47588e91e962c5458b88cd0f922f96427884d17ca164c1fa83f31ecb0bfc5cac053172a259a7afc8091e9738cc4724e219c423ca64758b14991b32341ee4f1780a6127448a8985937e2612710cb0b028a35161c38f0d15b20ee45628445049e29b44fb88e9162e1f247988809119a2f94427884d07ea0fcc2c9873780a6244c4e3896705fe166616682cb06c10a0654b861f0bbe11145368a3511d23d8458b863d0e2a1f242598f1684ef0a841ee41459e1a2b6453789f90e6e1dfc6178ac50b322a5c1c68d4506220514442827707ce100419a806703ee128c38442778e6e0a043bf8d45062205144448885061629bc4fc847907be0f740c98f28828b351418b8b1506220bbc7868ad90e6e166454b877f0502051453789f91e9609dc65581d308f2100403384a30e1a1edc7104f599012213a7a5c599152e051439b8f0d15b230bc562838d01f21dfc1b28223051607dc19a83e706c6351418b8b1506220c2c1778445152e187c2ef863d1ebd35167868ad90e6e30bc5628599152e0e340a2877f050211dc23e83e703a63d64655c61f1e9516667868ad90e6e30bc562877f050229bc4fc80410b322214444838f1a8a0c2c1888cab00ce128c38287090fce07dc151833507ce0f72655c40103ce) (ReplayFast.packedGroup 6 0xe445e14a338dba129c29587ac945f08143754a238eb6374250fc60f1a0d00465088010943327f45114a1593e2287a500c9ed1431273650a89cc939728344e549c993ea27224e3c9e9138d27164f089c4938728244e149bf940a26fa4dcc9e5137126b650089ac945710a4629408993ba02224bfc9db12fd00be00e802e804b274c0124a2780423d024eac2d91e91011e00e8046808700740214045803a011201ec08d007900ee046803a807f023401f403d804e00f201dc027007500fe013803e81132754044400f801e0222008ca4f0021288e51d8010943f28bc0084a19945600424e6ca530021272e5258010939328cc00849c7944e00424e2ca1f0021270e5238010937f290c00849b9944600424d6ca3f002125fe50c801080ff01fc008407d80fa004201ac035002100ce0198010805f00bc0084025804a0042040c081002100c6018801080a725fc029400b92fe002a4bec97f12f925ae4bf896a92a725fc4a9493b92fe24ea4aec97f12b9243e4bf890e926325fc4984075935a01d24cec9ad133926564d68994922f26e448b49039372240a47ec9b911f9268e4dc89a2932726e44c949879372261a486c9b9121923e64df88f8929f26fc4a74937937e24da496c9bf1259242e4df890a9383271c4e049af938e26ba4cdc9c7133525864e38960929b271c4a6492b938e24aa492c9c3124925ce4e1897292bf270c4af495593862552499c9c3126522964e488a493832714452492593822292491c9cd1149246e4e588a480eb249403a4917924601d2029c91b00a5245648a80529207245c029400b9206002a47ec8fd001523e647c800a9ec30e645e24ef18c363bc267bc74b19ed2f6e0148bda96eb00ac5ba4eeb806a3baa677c75119dd395644a8e549b2316c46c84cd991da3362617c6dd185d327e3f78c9e9aa30e746a84cd78132335a61fc80b187d315621d8c549883224c6204f4791363d1a77bc89b1ded3b5e1da8ed6989b0c8c6264dcb9136372a7afc74d1c0d37264738dc89a730e1c69c4c9b8c56326a5f6c03517d90416014810486070244181430181220c020f1c08f03c5033e00b80ce81a3005c06842ff81220bfa107c019041d082e00c820a841b006410641078052041a081c029020508e60158238846f00ac11b423b805608ea263c02d098d132e01684ca899300b4264449f8036127a5f9c01b17e5127600d849c807b005401e403b802a00ea2cbc0930b2d00fe00a803e819b005c0664f4981323d22769c09b1da531e63b78c789b53239c6d44ce38046338a726c8971c9933860118ce099db00c467649cf9132273a2d1c09b0b45137601a84dc89ab00d426a44d9806a136226dc03509b5135e01a84d6895b008c2564047805e011a2d2c09b0b49167e04d859e8b43026c2d040e7803e039a074c01f01d103ae00f80ea8637026418d431981320c6218fc099063d07b604b81ec808700bc02141ef812e07ba022c02f008907a604b81e897d700d45f5411d8062047208fc031023d048e0188122824300c4090424b8066092a122c0330489049601881248953008c254431d81320c72110c021044107ae04b81ea849300cc124424d80660932123c033048d12be01184ae8957008c25544b1804612c210fc021043d086e010821a843b008410e42198042086278fc0971e3d3d5e00f8f569ea315242964cf5804633d27a6c21105453d2e30f8dac9e930acc18e4f47864e3bda7a1c1e1073a115279fc1a50d3e3cee032841c828b10ac0a24f198082058a65ac5290cc53256269874298cf1f7c45e4bf78a521eb25f2c87b0aee220a5ceccb50e7528de29486df106a1eb2133c5290b09051651b8afb18ce2c4413381450ece20a458a4a37946e100c58b8bf71e32099a51bc9f914de28dc0a2874517ee3cfc5f2830b11262e7464a4be597ee099c4148b151e7629bc0a2874504ce28dc4fc875b17c93cfe5378a3704ce2fdc79d847908ee0c2c41e88930112070c46f4f1990663c6279dcbf704ce23a44198f1c9e1701040b24f0989661cfa5fbc1450e8a29bc4fc8b111e122fdc20083ff00ce2d543a483170b3a3c2c5874bf79e122c4413381450e8a28dc53789f916aa1d2418b8be5961e11dc1df8be5111a11dc1df847b1e3e0f841728bf70f3a1c72784c14511d62d525fbc7050e0e3c24251821300cd099e5fb826715f6319c6418b109977226465d4c678eaa0512133cbf704ce0c5c633426784ce0ffc53789f90802019c5fb81450e8a3cc4633cc831e752e8644c8c6684cf2fdc0a28745146e29bc4fc8f3f062e0c2c1888b151e762e841ee875b161e099c1514f3f97ee28dc53789f908ee0efc5d08be49e772d540a24f2f8f4619a2784cba11e120042786c89911213c0e10987069d830cac1ef4bf791d623a458a8bf7162d099e36d8ba106220c2c5ce83df04ce1cf43f3826d00ce064c23c4c8391262372133c6df0e0e099c39e8b9d899e2e72617c7e70f5a15243824bf7908605143a28a3714de2d543ad8893161e239436d873b047e3c0a5f0c1c907bd2ece05e8134975b1f843f1806697370a9c19a4b6796fe22f248fc29f07b9244e76080748e3b0ae41514145828a2bec5b383bf152e18c41dc8ac51e1a2b641c3871d123e28dc53789f9008a11141278a6d146a244c58a8317175a2c2c07c836306ca0b4c1118c2f1766))))) (q (q (q (ReplayFast.packedGroup 6 0x44d63e4884ca2671da41315017876a405a898c4f9095544be0648d56a25b15e426a512b840e3682894c4891ac1449e013802b148244961038260a247024c048885298871fe46215121a0a2081c53c511f892a13b288ec6dd0fca0084011870aa237169c2eb5119805a00a42f3511780a62692815c49b0f9640aa855c6db2155445624a91138cee16e2888c0c91d11443e17c8854a21b18342f1510b859e0b5413151098cda365a883c3a5220b078422c5103844e1c5a862c6df0fca1dc486287aea203152425550ff945e2e5a84bc771212d43f625e84eca1f71f2c3e690f99216245287bc6cf03621b6287ac5930a822132879c77b095143c60ef818d0da543be25a85e2a1db129487350eb866e129c874c0bb0bb5439e2d386330ba5439604f8104a1c71b6c3c450e18c6a175a86fc5a90d1e175a86ec5951559436e25285d8a1b3403453850d781263eea86ac16102c6066c0f550d386522852868c7ad1166198a867c5730b4143361f38336a16f42dc33150cb8fba1c12864c92d019d431e3858a3f0f65431651f8706a187164c36750c18b620ca44484fcb8da61b3c0d681e30b263f2a85fc615217b16546f481890dad42ee2c887bd109942e61f38d70a16f072433450b583c6245c4a450b38dae14ec36950b184861d0a857c1950152039a856c6330c053f6601680271fb228c2855c771174142a629a851ea14f1f9446150a5896613ca851c093011e188c36c50a18fca1c2a84fc093011e1b6284ec8ed1421426e2c584b909e542663ea8a2ea06f14f46a6481b83c211523e3ca5f001e271a181c6230cfe2dc4489807520c62e5c4b289bb000a00243e787c70a7a1504181881b0db216fc3ab9009206d3cd633f8f34a12f1b6c63b5095833e0592849c113113a0dfa848c0ef1c51423e0dc86a916e142363a686eca1173f740674fff8d063ffa844c9330205421e04f85e4a10b1b7438550838b161b5a840c89d02260dfc1bd83290065000e00b8015000604da83fc5270b3d41f6252870ca01b2274806507b8226058283cc4a50ba541de0fc8b8e8147028c2f25075835e1b4a839c56b0bc541c63e98b8ea0c3244c8308b70a0df126c6a6506d917e22f43fd8ba4a0d7078454750698c46244c5b8901f0b7616e424d84931a3a030447a50678eea2e82832c20520c7188c4898b71203e16ec06380bf20c3347482488f4a0bf407c6f1505d8dba1c1a82dc91316e2248447c8d1d203e412282cc0cb0186347448a8b911216089c82bc03d04c1415644d811320a718dc2688604a0a302340488264a09f0b3c16a825ca097188c825504d92262dc468e901f093616fa825c91312422dc468e901f20922ea447c5049891e16e27e7c36319563f3c082500b913a402a823c0c30b7941166d9815aa0871264377425b909a096c4285041909e21341798fbaa07f076422a503d81960cda81dc1c308f540e60078032a06f04c413150318db61f748185035807213d2819c6db20631dbc383502f8f9640b62c9884ca057081c377502980a6269c3455027819e24b44904383917e22ec1c18664a04b15ec7a8502396da1c2a810c8210e71407e340867d172d40763378de2a03719f47ff50198b2a18b436750178226057a80ac7d900a626ca809ca7d148a3532808c2071c11403e0f0813889c7138c27086ce9c131bb47048338a01b169c31a900b8226180a804c22b044e2dca803c9131301401631a85d2a0071fec45e50018ce23ffe2c786ce9ffb1c2438282c3043133a6674859e9ff70bf42294ff982260dfa7fbc98d13013fd617e8a429fe31f947f88ee711753fce59e859516093fc63fd86dd117a0adc3d787b30afa33927f7c5870d9d3fb624f80cd1262262a7f5c929019d3fa63b48fe785fa35ea7f2c7bf172d3f8e446837e9fc30f9c19a4fdf8e8a1baa7eec92d12293f6e2a18d1c9fb316542794fd78126023c36b4fd59fa21a6434b8b7f184e22f253bca77001e26b27e9c49f0016262a0c0c1ad014606040b54fd1917622fc20b8b7e9f9f24dc4904fcd83c63f2e48189489f9319f47e3c49b0b713f1656486a3158d3f0e3518b0a9f833f041d3839f154d3f0655583a115813efe7df839707422afa7dfcaa7071e2aa214ec29d0f613ef62ba857f0a293eee2c9858d1a993ee644f8b1e9f6f1404282887c9f6b227c4e54fb381ca10441aa4fb19f622aa41d58a909f630e641cb8a8c9f5f2b8c3e08ade9f5b07240be4fab875600e41324fa9838607a27d3c7ff00ce3e96253870a9f472eb43d64fa18eea1ce27cfc07d01021b027cec035006218127cdc1cd0245168e2ba85a29f33078436a4f978afe13727cac8a11f27227c5944f9181da29ea7c7c7c10dd13e3637489be9efb3df459e87c116653b560108ed49f17008400f83569f13217c43587ac9f0f073408f4f858c5618bc54a4f838942143a7c0c1cd02493dfe10d835a808f02540234f7d8f761f245984f7b953603e456e4f798bb2068c2e94f77864a16ac4484c5386821a346294f7582320dfa7b9c2b30f5d3dc630b862f15313dbe30b8a189edb19cc4d64a53864a294a7b4c73b0e8613f43c54f678c2e2b1a7a4c03500661d0a7a0c7ad148e201a6e8ca3f0e15314e3288691148e019a529c0dd149f0d5c1aa82c10435292e68e81ad1225291e3d682b90f69290e0f083a508b528fe15a82189477) (ReplayFast.packedGroup 6 0x22ec20191eaa3e300341b5801123be16548f889f9093236f42de866d0cfe030c4e689e9117631448f5c7b723d627c28f8c41f23be22244478023003e176c33686cf23db1a8446f4e1d801a0dac008888d00460084502870923da27d42ca888d00460084502870b0f6e107c006904506d600444448e1d109947b600687710efe469c4e151eb801a107c822836b0022222446e83231012271c42780c3088e0cda822c00d06d6004444687450eb641120d9c1b313f2003444791df23d647c42f28a1923da19bc4d686b50cca059c05280c3232947c61b181b323d6477c4fc8bb323df222420f86a111ca2024006836b002219bc33f86c3135a273442687b717ce230a8f6d1df03662ecc4fc51eba3be27e43368bb3975246520d9c00d22ae0d8c4478023003e3b2c2ed860b0cda47ac50281b3139a23a434789f1135a0c8c4e391ed0d46286431a89c503c22eca8f6c60b001a371c2f291e993c218d450c41b3801a0dac008875b13b6274c00991e311621bac1568323138e0fd419991e9014a1b3c0d98fbaa3d7223c7658023003e176c336860b001a0dac008888d13b6274c00980210e121c2c3a287b7116627344588323138e0fcc1fa91e90d9e1b4c0d78fbaa3d3107c006836b002222244e980130d4206e447291e7a1ae33ea8f2cb97036e2dc28f1c00d06d60044446919f804600848cf4df3841237ca8efc00d111e008c00f860b0c4647821b5c36b111e003447389cd23be2344450889f087e0f6421e89ad139619ac2948088a3c3176478851df86d6003447389cd23b623ac4f88889111a228444f8323135a272c4e3882307da239445886bb0d721edc04491dd85421eba8edc88f23b30034336867f23af3a947885193801a3b564e68373914226b21b5ced51112237446d81cf06d61af48c9436b86e63b5444488dd06d627b41c3841f06c2088c1b188db0d42003444689db13a6004c4fe80ff02023dbc2f184b30e86270c11a8233230104be0e980ef003e0074305812f02ba278276ac80906e60e1c0068889111e22344ed89d30046004c0108829106220bc41189c3011228340d48ed50e1628143a487170e2a12cc83888df083e0dac0e589ed0c12375411a836313fa03fc8c05071801a41c276ac00d1052270c404888d003a00843db885710ba3b5450287490dd61c5c11182891372081c8ca51d58a2227228e9c42b11b9419e4109066a39f077436c50459daa28121b9c889239e10fc8c991cf085627c4011801f111e00341b98f110bb619b4765860b1112016c00e882f11b61a8435e919113fa383c82289e0a39f003444488dd11be20c4417882301122834838c6bb1e03228c4d6437391120dcc838842b11ba237c418882f10ba3c04044507186e641c42018d8aa3871aec0445071a3a6223401180210e1628141b9800d0646271c4e691cf238600344ed89d3003a004c0108335066e081c10082090186032c4f2831723821e043bb828513ea270c11184990e361ba425b9070a3a70dcc44483e708563b3c46e88df08f220bc0e18088a39f0e3c8e551c1803a00848e051c3911a007401087451daa28143b191c286e716d40068323138e27c41b983e707da473c4e651d1839e47428e7c8bd0fbe22fc444805d1d9e0a8c8e78089087e237c8e8c1c907c1473e02d805f17be1ae434d51939d9e02221b9c00d0646271c4f8839f06e633e44e24373801a0c8c4e389f1073e222402d801f003a47341b98a19239e056c8c8919303d5473e44485f1022246ec46d437393e2222402d801f003a473c0ad80ef1b6a1a8446f841f06e60d8c4f651cf9112074c22a841f2322237a8e6c05b003e00748d551cb864e28028e4c0ef238f074c0ad51c583a611528e1c9e523830c5c14751bf8fba1c2a8decdb513f946ee418882f011146e66d689c4a36f017400e802105160a3c16d831ca36b1a8472651b385fa09728d8c22d04b946be46e86bf0d7a10cc044507b803e007483d51ad897a2f628d5c16502c206fc0f551a98046007402f90cf8a26433c28b51a7845a26e28d2c7c90021468e5d482090402032c8d0c49b09262e3a8cfc7b70f921c2c502519d8c1a36b28cdc88f03d606f48c88664a33315ec3345197803e00740f2810f02b5465619189e8a327070446f5191838607aa8c7c7d507de22c28c6c2090dd51fa63f487e700cd114617882d7209e11440fb918b87ce0d628c4c4bd230f1d6438d5185897a3bb28c1c57309b9460626184c516e545fe20c841b00cd2fee45e88bb0832106c5fd4cb1917a22ec38381a5196145f605d85d6a2f71a842f151798c321aa4777517791120f7c1f282b7083945d61ef82b707c907ce16881f3052d45ce62c83e305c61c728b8c2150e0d45be17e876910a545b64459147a28e1ba28b5c3f103b6116a8b4c36322ae108c489516787623dc28b2c43b07b9458e10a87e90fce0d4c1ab81a100cd2e361008b8ca0431b7c8105161805a2e5c8ac515f877632628aec8950d7a20f4472515b838a04728acc56903722dc28abc36305a60d928aac4b50bcd454e05e8336988f175c2ec81a5188d45463bf914f8082144a8a6c8210e75452e1d08de6a293007c01185dca28f12242e94e61894e39828a2c093011a13d45345143840e1d8c37551418a821bb289fc31510fd44f63ad8ab4a277032409a51398f92215289bc2bd0635)) (q (ReplayFast.packedGroup 6 0x18448f05219804600843a287490e12281290bc00d06e548564ed89d322ae329c1b15213897a27d2908c75f2255117e22f82e510762834902c1b3001a227c90889cca40718a44e2445f93da0174044882f0b0620f441c824d0546481400689c3141a20240d9805d00be480c22f921110054756011801d001a1d143a891d4a42310ac907c40307b948362098358a41706cc1c3838f24133e2c4f4445f8046007400680210e1a1d1444f89cd0e1622f444288df08be117414292079bda26e2901d203141948160448839141a20bc02f805d1002480c006889f1e722732901c00d11d2480644f89cca3f30ff41ee51f78c6a04728f9c9db13a6004c0ef81d91f75476e35088e4a37b03bc08991bc836700340d991ca9b570e8c67c41b3801a06cc50a8dab23b622248f7c8e923d310ac46f51df8c2216ea8ebc459030e114a8cdc2f51956214a85cc5390a7616e270ec36b08aa06240c285ba86d7063c0c585ba836747bc222800d1c3a475c1b180ef06c236ac1b580111112223c4e98013036616544e490452172435c08080f5143227848cac6370c0542e68eb8e1d03be11541f59194a08b088c02e801d00420b241148235063a27945048779051106ce8eb800d1c3a476c822836b002247dc33681b310aa42e422941b380b647dc3368445001a47cc4d6919b1c3a47a44fc89db002647bc80f893523be475c1b0822306c603bc0d9836b0022274c00f801d00420bbc2cc82fd13ca0a248fc86d703b207845b889e1020a05742ef85e30c7613143bc8a08a3f347dc336800d1c3a47a44fc89db002647bc80f91d706c6476c822836b0022274c0db86c516e211542b683e71ae221328fbc00d1c3a47a44fc91df23de475c1b180ef06c206cc822836b002222344ed89d30046007c00e801300421b6436781d3036207840ef89e102b647e42cc82fd089e27941de89c7066a07c4830856d0d52213408287b723ee24d28fcc00d1c3a41141b58011111a276c4e98023002600844298855195615b43db8b7123ef1c2c5cb87cb140947be8eb800d1c3a0dac00882fb23f2114a8f4d1df23b6223c011801f001a3b2c2ed868f0cda26b436c86cf03c21a8c8f451d79b5600348ed904506d60044444888f083e237c47288e9101227c48ef91f71ea647bc33691d6a3ef476c6d58889083e237c8ef88e913e200341b58011111e008c00f8595139247dc7888ecb0bb61a3c31986390cda26b44fe89c50d46371a8fbd1db1b56222420f88df11d227c421089db13a6108c006836b002216345b88323138e477c47288091c3a41144468023002600848fb884f0f6e1c2c50287cd1f7647fe80f91fd819616ea8fbc00d06d600444ed89d300260bec223903d1f7547be8ed8dab1112107c46f91df11d227c44728809001a41141b5801110a63d4c225866d23de1b5a7a9c85308961b626d5ce1d23b600341b58011111a008c0108f530f6e1c2c50287b9139647dc8fe88bb1b560f443d94dab80be36aa8fed1f7111a23341e887aea3f7056c4f051f7a3b6223402f88bd118623343d68dab8af636aa8f1c40311d222f27a9c00d208a0dac00889d30026478c7a9841f06c610ac4f891f723ea215422c8453035a061c8fc90d6a3ef10ac4f891db23ee19b41e588bea3ef00341b5801105f616640e786a1087a022435e8f6f0da61b3c0ef91f69ea7478c00686a123b641141b5801111122374404884f109a0bbc8ef91fb23fe285420191fd117e074c7a951ff801a16641b5801105f647da8fecd6523b547ee8ed800d23f6074c0ef8d65142947ee447800d23be47ea8f1c00d0d42476c44788e913e2477c8f181df23f71b4c336868123ad478e006836b002241148ed88e913e247d48ef805b23221a840d989db13a6004c8f182fb1af621542c691f908a6116c366832323f6108c0f089c7135a2dc44908337066a24fc49580cf03fa05ac47c864d090616e28fdc00d13920144350835d0366276c4e9801f003a004c35d86b513fa04946d685e50bc62784080815d16e2248431c892b130627e42dd85b9019a120419a88f903fe127a8fcc3e92329478e006836b002241148ed88e913e247d48ef86a123ee1b3c8f991e3135947de8ef800d0d420dac00889db13a6004c2c6859321ae34740ec91690da604048f98a190d6a26b28fac2f51956213a8f9c88f001a19b433791d6a3c7477c00686a1208a0dac008888f13b6274c00986bb0d721ad404489fd059217942f181011f762134367856b0cda2dc4752901f13f1476e006836b002222244ed8013139a478c1918327138e27b48ef91db116222841fa83f307da26b450a842b23e6239435086b513fa36b47e585e4a3e700344e6836b00220c8c4e3832713da0e3c8ed889f1396478c45883f307ea41144e98013101220ec41c884f109a02242cc81a921ad47c6177858710a906ce00681b3239547b641f8088a3d708f4216837a836706cc70ec38f232906ce447800d036603fc0788a1913c2387478886351d95387600681b301e2278407f8a19013e03bc444888f111a008c02f802123be16ec2de866d0cde19fc4d689cd0d6a180c30486630c6e15e429689f5093242845024bb3914227320d9c00d208a222444791df03660d8c1b2841f1c3a47c44e48bb31e223b2c31989fd23da17925d9d0450366477c1b18bb3001a19b433f89cd117e) (q (ReplayFast.packedGroup 6 0x11540ec84530bbe38c44f0832d003e0074077812f02ba056c31b8635078227d44fc824f1752041449a833506c2253415381f11b4a083291fc89504b6016c0f585df1c6227844f689f107120cb44ed805d002600344e6841d07da48c491f860b0c6e18d44fa89f90cfe2ea44588335207a0d8c22a82af03b216e40828495172e24d291fc25b13e238c44f089ed0712007c00e8e3702b947b641e91eca46306cc02e841f07ba48c4472523d85c21eba91dcc15047148e61c48e36a46f0a8421e83e49a530e246945077840641da81ec3eb207945564e9801306be07c48aa425785de088c00e80210e8a095c14489e4a46b12e42f1523383a60572918c2e5011220e4151522f8bbe06cc0068125038a072c1ef5155a2aa23d281bc66d1d4938c600689ed065a096c09383c313e20e2400e80210c5e078481b89cd1c620d8422c822305de0a144dc82fd04aa08b4508813b14120324788922f0cda383c916c6a11a2d38c60069037139a18bc12d89f103c2107c7188e0f0db21a849168f1123f626b43518a190b4e225476588df0c66239c4fa8595002148b66f18e31801a40dc4e689ed04b627c42118421083e0e240d989db13a6004c02f866d245e27e49168cf90cde19f43408a1907ce0fa44d68b97112a1ad41ee85ad16e2198c472855d1c6148be00691fb1d4a26b42d389fd24171a8c7a55037801a27b412d89f103c20e2419681b313b6274c02e805b0026229c1f68911083a0cd47a18d3f083e108421183dd07be40dc3418f6d172e05e45b8920b1f6940de0f0862f13b6274c0098e0f11621b642b0903688c300342308f6ca1071aa4841522d93da03e430c825b13e207841c4913aa4570fa48b052298f9222c2912c05b0046007c02f85d9229216a434e521d848a1d0a90dc7c11f19485e01180210e8a1d5c90d5215831611144ed8013056245061fc897122822462905c55d0b6514ee24b853b09d9480e01180210efa1c328fdc023003e478634791d98b52176a8dcc3f9120625ba8d7cbdb0bc933164768cc4a3271dcc66d4ca78b4e3b2a2e0d20313f11186006867f23b216a4788425b8856096a22fc4830a39096e0068461139a0dcc22f800d08c227344f6825b119223ac00885c10d4206cc00f801d0d6a19744fe8f8107be3d2c237846b23f517060d9800d23b2227c4e58927140a1f2445088b1135a0f9c35d86b907ba16ce150808884b711844f6825b08be23748c986bb0d720224164800d110e22544fe91e11126270c90586a1194e4852230c9ed24161182232cc09099111864f6825b08be46bc4fe800d1f0223a43509217110e2374219843501121ae42d98f6f2372007c00e8461117e17040b0846502b9118600f801d08c211740ad5217801a096c22f91af13fa1a844f69217138a47846d651af91d222548d75217801a27b4474845f0d42096c90b841f11ba224c44a89c31f2e27f47c091e1244a487404482c9194f11144ed89d30bca178c08084c5194d487600688e90d42016c00f801d00be079435d815d1a0e48744e4522591d21a8402d8023003a017c00685750d72341c4e4850f243b18e434d8c7ca42f23a48e992158d42276c4e98013001a224c44a89c313fa47841b08363046a08cc08080ff2302178a22fc25b13da007c00e800d0042117c470841f086610d446d8e6f112627f4092920b138609341b08363045a03e44f289e1077e0a14234815aa34f221c46d445f801a117c4e384450366276c4e9801f003a23a447589cd0022482c66e842b11ca22144438893112a270c4fe8f6f23b2227c4e58e3d0542485c765921501de040407c89e10c7227d42ca86d9243a074c7a7815b06c20efc8d3521593b6274c1b19075242a3d3c2628714a0eb1aac83a5217801a273402d805f0d3e48940448b7d242d481608085e49c7b0f743d783e71c79117e0d9801f00420d5c1ac920508ba238212dc9ed08be096c4f48435245227f4915922d11be07245bd522d8366007c00680211126482c1ab89c307720eec4dc89c5045a2402915d20513d148a64f48435112a1afc90288dea44f240c4b783f6a40b06cc00f802106ae11ac1ac425b801a117c21a825b1432225435f88df11d2273490f8373036616b40bc92050cd54886304863309ad487e44f8a0c84b700344f6845f01060074010825b0e8a33745088829138609343ab89e5062e0a2266ec745004600843ad874f19b9486e66d8a08a433003444288932432270a12dc00d0bbe3dbc1c78435035220244ed89d300b6004c02f825b13f2487c91092270cda1a6c6f18ba90d76278446f81e51126270c6ea817924360742913c00d244a31f44e65225a42e1aec911c1790cc948860d9805b00be003447488c7119a273434f8891113e272c3d288a10cc626b290fc4350366016c02f800d110e16cc35d88df11d2273434f889f139605e433392058f520f9212dc00d071e177c7b781a90106202400f801d240a16a44d686a31e96179490b89e101de27340f2815d02b623a490e85c10c720efc50488bb117e27d44dc88290f6e0f9c00883350b2a096a902c80900ba3b2c90e8a09106628341519204a43b375490e89e10c722e0c4fa521d801a177c7b7838f13b6274c009812701f236b431f915706ca179c35484df045a460448980bd120e00fc09b521b81de455c8c085e6a3c3008c00f800d0c16) (ReplayFast.packedGroup 6 0xd841b2871f0d9d352e30b801f003a1aa477291c91b69216e097890d0c7627e44f689fd001a185c12d89f10712279442d84210b320d842298223046a41141f68a09139a48b4854485b93ca096c4f889ed071204bc4fe800d0c2e24344fc903d0c7634a40d9805d003a008442d836306c203fc11189af1a9607c4119833514120f9c1f68779139a0a2485486a11a2e275418e843d07b942a63bc88930bc612cc9208741087e47b26a5c61713b6274c009904b0d52178c8c084bf1a9608e24d7c3e9066a248e153845290b704bc486863b09be096c4f889ed071227f4006861713f240f469489db13a6008c0098021083e48ec07f835f0e3e178c2599241138646042628b7100ea241449f8961133626bc4dd816b1246216c46e888524321c5c8548011101649441008a050efe1c22928c33503ea0fa414c50a9804600844218781103a1c243ca8a05040207d242dc023003a00844048dd50e8a1d3c3a485111422281442d870c9247003430b89f10bc6130c2628923139a23bc1f6867f113e210c19a88b10b7208040fe85410fad248e30b800d114e239c008874f0e2e202c491866f0c9a42a42dc52418046007402f800d11261de428885870d9e19fc33789cd135a490435d86b923da022411f8740a483224c4728d17107a168238fc41f0366017400686a10d4617844d6871f1412224c47291ed107e20cc0bc82a307c91c7e38f871b10124864472523b84b627c44f68389025e27f430b903d1a52276c4e9801306ca17942f386a3211e1aa449f892102da302477f92350b7212045ba84c8a46b276c00986c5203e0fa4841cd3f0669132e30b89db00260cdc26585ba9dff030c052490d93da096c4f8812f13fa185c1c48d291c6227844ed89d30c7227d4486842124823bfc00280ff06ca17942f386a9097a48ec4904eff8c2e276c4e98eff211e48d45b84eff8b6a276c4e9892b24a6420c77f9250a4a7077c22480cf066d494649585b513b6004c0068e49019e0cdc1f683e9139a2e5c8fd858f135a493635186d69c93013c1f5833708b606347248300a483096c4f889ed121a108409789fd0c2e34a471889e1065a276c4e9801f003a093c1e09241211e2dc425c9083239217a2920c32d04b6093c1e0800d121a107c2da89ed025e27f430b89f1071238c44f081b300ba016c00f801d12564934077924102b60fac0f581bd066e0f7c878924f883a1a8c8fd89aca49b0034486841f13da04bc4fe861704b627c41c48365045a282444985e50d421a8c46f88e5135a20a48fd88eea48327b409789fd04b627c41c48e3113c206cc02d801f003a03bc07f815b019e07ac0de9241066d24364f6825b13e20e2471889e1065a016c00f801d06c603bc925890d049e0f040ad8c5b83a607ac0e081bd18b5492e1f591d583be1152486c12f13fa27b412d89f10712185c1b180ff06c216d469489db13a6004c006890d07da0fa44e691fb135a1a8c80085e3172e245425c84b516e208bc47c490d825e27f44f6825b13e20e2430b836301fe0d846948e3113b6274c19b845304ae16640678929125e244c486803b213504be0068e3113c2492c305825b025e491c4fc863713ea020c042832d00ba016c011805f004247540e381c902f226b434d866f0b721264502889511be2394926841d116a239c385870d0dba1c84420524d836601741ee82a3214e491641188eea3ab04bc21f812f01060cb412d81b300ba016c1f283df05460f9c20e88950d7e237c12d8e3113c204bc088924713f227c44f68389001a492c81e808500be18dc2cf89f50352225435f88e511ce074440488330022074c4e184d723aa165462d845b1baa466c922524b84b638c44f0812f0222020c0d9805d00b6008c00f801d001a00840ae9191038206f444a86030c0e222c25988e510120f94151879d104620cc38589c3168e1c5262dc25b13e227b41c481b318b549061f383de98b7316c1ef523f8c6a169c2ec52318eee1cea265c3e9203d04be006812f0d6a26b435e808900b63eb40d992370995324615083e48997228c506412fa47e225412d805b03d604bc1f3923104b627c41f583e91c62278492389f90bbe27b41c4832d003e0074006802124820bbc227836306c203bc111815d02b618dc1e089f5049e0a2426589ad0b5a3242924d0f90075132e311866f17521b4c35384ca9923095c07786230b3222540d989db13a6004c00688910c121c8c25984d7138615745ef82330e2a412c00881b71921491e31a8ca6a483177c71889e113da096c4f88389065a276c00f801d0026188c1b1836108b203bc0ec815d02b618dc1e089f5049e132c00280c3175216f419c867d093224544a7820c8997276c4e98013020a24d449c901f172e24344c9858f20361254824803b11ea13bc1198569099504be4f6923f112a096c02d81eb1c6227844f8838913a6004c006812f083e1084211923111be239445b88e7101247b400889c319ba0cd419b8dd5248245244fc903d248a213c42982af21ad491631189db13a6004c22582fb1f76412c36b92438ad21c52920c9db13a6004c30586370c6a27d44fc8595207a3d4c42985b705f613b425d904a825f177c71889e113da096c4f8838913b6007c00e801306c603bc0ae863513f20cd419b845508a604bc153809f03b2407c49a8104825f096c4f889ed0712)))) (q (q (ReplayFast.packedGroup 6 0x213a70cc023003a00843bf870d051e145c3db91f08b8304bc1d9800d0c16386483d8ca70b8138660068f6e921b003467c89c7073e243267cc12f0366007c01083af06ad24360068c5b138606cc00f8021121a0f9c1ac89c707da0fa44e6911d141a38640088cdd101633e438b4e198fde480a67cc223141a1b8c7188e1903e20ce409781b3001a228c67c4e19849e04bc1ae8e1912ae08da718c12f0366017416482a322c93866111800d049e04bc0d9894d041a228c19c8cf9935a225c21d91fb06fa27e41db80c9138927b616989ec993f07c419a4b8b971608da4f6c2cb08a52436222800d121a00447c089cd223a27b45064c5b804600848c949ed801a004409781b3114626b421d90a9112e47ec4e389f919f227841db837f236e3d1c089877f138627f461f89f493bb1b74850490d801a480c3ee82578fde27b2097c1b313ba007c0068021025e27a48cf8a1104ae28141ac890d13ca480c64f87dd13db487c4e6490d801a24344e1908513da38c45e1490d84ae28148cf8a110046008412dc76f19b5095e006919f142242144f68e31025e27a412d89f1003a0084917845308aa0bbc73689c9121a27f412b878120860a3c11183bd2105095e12d89f11c6242140068c5b0c1648bc22a8e6d139224344fe845304ae0aac4ed89d3002626e470c82f113f23be40ec8fdb12422454354853d0a861b3a7edc00d13da316c3058e3104b627c4842922f08aa095c22982ab1cda272484d890d13fa26e41788e1913f23be47ed8763025e274c009890b125a00f406685bd0dce124c130822511f13f6e84289ed18b6182c718825b13e2276c4e9801301f207547a583670bce15a411289131fb64182486cc5b04b627c400686371219426e84289ed001a316c718836301e203fc4f0863714313be662d860b1c62421412d8e1d13e1095e0068e6d139238c412d89f1210a48bc22982ef233e2844919822304ae410c77c89b89c33316c09789e904b606cc00f80210c723862821c01d00421e041444e6d8ec248d48218d431cd9410e91792350ec238c412d89f1210a114c15386ea9cdb38c412d89f1210a48bc229923524660b2c3b08455233e276c0098e6d03122e5c4b3909b060227e41289042a46b38c484289ed06c2276c91a8543002638c412d89f1210a316c305922f08a60aac22a8189172e259c3b0919f0596426c18089f904aa126436684f4a46b38c412d89f1210a27b40068c5b0c1648bc22982ab0ec2115409789e90366007c01092331cda125c29e84f504aa27941ab83bd138a04b41b14e6d801a48bc919876104b627c4718908508aa114c736909b1e2148ce4f68e31210a0d8284dd23304b627c416581d9213548ce12d81df13e1426e0d9801f004204bc4f48357233e316c305825b13b6274c0098d1d172e244c4b38301049e09541e39247213627f2736ce6d18b548be09789e90366007c010918aa45b0784707922b8db215842cb52198f9234328cfc25b13e242144f68e31025e27a400f801d0042467c1f3845308aa0bbc17e81d303c227944f083bd02b60a14077822306cd467e09789e90366007c0108358a10b04bc4f481b3003e00848c5800d04b627c44f690851126270c8cf8a11110a04bc4f490a9139a487c8df8a050f1a22544fe921918b6182c211842113b6274c00984611162463c3e98c11122601d44cf8d1d1376077c40e86d90e2a472625e8596a37f008c01091bea10b003409789e9215227347da919f1422107c0118021104623948e48a050fba42128e4c00d025e27a485491c9139a107c0d9801f00420d642309070a39306cc02d805f0d3a194c35d86b9246e02228cfc00d025e27a485489cd1f0311847c04fdd801a3f727c0c00d116248a444f8f80a2ab212c22d50a98366007c0108d6aa107271407c836698b704bc4f481b300b6008c00f805f001a008462d841f06b20f9c20489cd244a1a7c23088b120e2227c3db8a05210a272a838c3e7036600344589229113e22843db8a11139626b441190710d761ae404492370542197c3d8507191ca22144438e3d07aa1992822c8dd11be208c8dd907114193f763dd87c91f03467c4e586dd1409316e62d8e3184b627c41ca89ec9a97126c7ee80cc98b727b41b180ef025e27a412d89f10366007c00e800d00420d641f3845503a60574486c1e11389216e33c85ba8e3f0bf4265c59510a504be006812f13fa38c44f0825b065a06cc02e805b003e007430b885b18b6107c2658f11229219b438f815d03a607ac0de86d3249e0f7a38fc85b001a132c788914904b604bc4fe8c5b083e0cb402e805b1f0248bc20e88b711be221c76544cb84b627c44f6812f13fa185c1c4885b18b624344ed89d3002640f438f83650bca179c91d908f099648d406185b922aa125491583348e3f04bc4fe825b13e227b430b838910b6316c20f890d1a5238c44f081b313b6274c02d801f003a004c077835f02ba1c7c0e981eb037a3b9436983df16e20f9c841901e98b727b471889e104b627c41c4805b003e00741b180ef18b60572486c9ed1c62278412d89f10712007c00e84210b32455c22c80ef2465216e4f6812f13fa096c4f883891c622784196890d13f2216c12783c11a964114210822906c1411612d89f113da0e2409789fd0c2e3ae481e8d2913b6274c0098b712096407c5cb82252172) (ReplayFast.packedGroup 6 0x1c6c78986390c6a27d425e89fc9e27095c502800d208a3c4490989c30e920e1c7c589c70742279400e80210746278472d8eb5050a088c38d84b3025e008c00f816520f645240e989fd0cda12f436c8f1313913ad600f801d062e11cc75a8164a4270e1c0068f8b138e0e844f2812f036610a477b4e5b801a411478883871f16271c1d189e10742279412b8a05003a00843a492130c7218d475a89f513fa0c5c25e8e5aa42700348228f11070e3e2c4e383a313c204bc00f801d02ca45240e9866d0da61a84666c89719993ad612b8a050e921c3c00e80210c7218d44fa878313fa12f475a828a9f1706cc7c551ed825e06cc1bf80ef022639944fe426fa3da09ba8f8c67f0b71209641287aca33f04bc21891b6a08b0e1c0d9801f0042467c8f889e1070e04bc8228429025e465c0d9800d2426273444f88a1139626b41ee8897242f426c2d95213825e480c904d1b52379480e09781b323e7225c1bf5045801a411420189cca08b0f9c12b8a05025e19fc45884290f92284444b88eb208947c61c381b3003e003401083a90746447450a51c3825e007c00e841f06ee471c22b4fdb825e226c0d983810e8603bc25984d31fb546fe1208ef705ba0a128cfc9f1073e464e1ab89e8a23b27a41fe8350a143198c2c187aca13720e435c88e485bb0b7418e508591ca217c46f5083885204ba821c43b11c93f9e2208fdd8886022232ec385076a047a2f6c2e7048d17060f0913a84df0ba412342578cba107c2f68257141200840118cdb001a1dbc008826f1372170409784311ff627c232ec0230042095c50486db0e161edc66d877113ea00343b7801104de26e490b8df50cb917ee097889b03661d0c1c284b30bf603bc7edc5e713f9197632e80230042095c50486db0e16336c3b8876f025e226c13781b300ba017c1f283df1fb6200c15184030812021c170874319ba13527edc0230042095c5048cdb0ee227d4006876f002204bc44d911d139a239435084611c45197612b8a090db604bc44d81b31122095c504812f113619722f6c257141200840118cdb0ee227d4006876f0db61c2c097889b04de26e490b81b3003e0f9c1ac89c70bda272c88e89cd07da2854214892707ba0f7c3ce865d91ca016c006865d1f5917b600687b7002204bc44d805d00be1e344018fe7142a17b46be4e3184460e122f6c12f101210c447488dc84af003413789b90b82485c09781b30046007c00e80210e1e17b44f8825700220bf471887b70e161c3444286dd0f12283440587bf10a61c5438b85870966088c115850f1fb60f9c1ac890d06fa0e140a683c89fb747cc22d4e31801a09bc4dc92170b8217b44f8825700220bf4097835d13b6274c718884f08b6114c4088813035e3be648b8979084d38c62f689f1001a09bc4dc825700220bf490b81b3003e00841f38359138e0fb44e6911d1c61095e006802300423be412b4f81883e206a77cc26f0dba2834387812f08763be4442812f0366237446f91bb10620734795c24707093be600688e7240138f6196812f044610ec66ec12f03660df41c281130791243621d812e8bdb003413789b90b82485c0978023004217b45088cdd1c7a3be444286dd0e2a1c5c5068f2b0e1a1dec4fa84b7097610c4111800d121a271c09781b313b6274c009837d070a0ed407789c5007204dc09c80bd03ae4022795c00d0fde480277cc00d0bda2844011802104af1c2c8df82569c7b17b4508812f004600844048e3d0e161c244358e6d912e3be271ec809025e221469dc8eb1df133760068f6f0c1604bc65389f90c5227841da907a8bdb17b4305800d04de26e490b8023003a38f466e87150b0e12cc273850f139117b6006826f137224344e38c5b242e04bc0d984311c7a337438a87170b0e088c1be8385076a17b436e8a0d113e228c4e689ad1c9a1ad47c345ed801a2714077826f137208ac25992170b82440c421870f0366276c4e98023003a004c010870b0e1222443db8789109e143c12a85ed026e27f408f80bd1a7538f60978431001a316c0d988091016239446e89cb11d21b744e68461114238f44d682a10d72470a69dc1a923013376006826f1372170448689c7242e213442987b71fba27344748717117a09447f04c5b912e04ba486c12f0366007c01083ad06ad17060d9838707424822137c12f001a316c4e1890d142a0ecc7c0801119ba39b43bf89f50b8234ec4fe84bd112e04bc1d9801d004209bc72dceb5050934ee736877f13ea003462d89c3025e06cc44e85a70b2a3cac44845c1825e00344868a1507663e040088cdd1cda1dfc4fc85c10c76227469d8e19822631c269dc12f001a243450a83b31f02004466e8e6d0efe27e432085c099f3396c2f345c1801a316c4e1890d142a17047c0801119ba04bc1d9801f003a33e44f0907b02c227f40778e192426179a67cc00d121a28547c0801119ba170409783b319f2271c62d89c31c3227d469d89fd1a0630fc4e5911d08c2273269dc12f001a243450a83b318b6270c7c0801119ba38644fa8e6d036622742ca8f2b1a762024218889111ca17e41bf4f2b803a008436e8a0d10163cac4294f81825e0ecc3be91c09a7704bc1d9801d004209bc69d4ef988622372137c12f036609bc673c43119cd39b60068c5b1386008c00e80210e1a1c2414787b70dba0bbc718ca0d1016)) (q (ReplayFast.packedGroup 6 0x46a40978023003a017c12185f111ca1cd441e8cad8b4214422f8c0ef001a07342f88cad0111316e0a3812f086200341bc81b306fe03bc1be825718b623ac3c282430e5623940e6808922ba32b635c89fd1c9626b262dc147025e10c42e0837903660df462d8a110eea091c17488dc98b704bc0d9843106fa095c42187850e5623721bcc257140a00340d98147025e10c477b89c30b82316c008874706fa088c1bf8ed909660de438b4c5b8f0247021bcc80904ae28143a4812f047a008c00e800d06f23c4447281cd01123f9c35e850f0c723e1a4f2ccad048d17060a38257140a04bc00f801d001a27d42e089f9093227942dc863b18b619fc4f089cd24120582775cdff137127964fa85c113f2003409781b313ca0dfc08989c518b706cc00f802118b6464a656c2e92479316e12b912f1409279684181468b8317040a3812f13ca10a4653812f03660dfc2f8812f0366316c1be49e5828e04bc4f280ef18e127960a389e5025e465c00689fd0b8206cc218837d1c9626b44fa8cad025e1a8435c8ef10112090c5044cad825e10c462dc2571959279600685c104ae051c09789e518b63e1c1bb8cad91be2394475872b0f05316e0a38c71025d279609781b3001a0df41c0842f023d17064fa814704ae281409781b3003a003401087610b822794145823d0482470411189c31db2467c25e871706fe2864404811b01121af447245c1828e06cc00f8021223a27d42e08e5b04ae28143b08147040e316c3758257140a081c4fa8761025e06cc00687b7195a28343e089cd11da3bac504908306fe0df4111824304ba0bbc5f2847d037e0222775c257140a04bc0d98eeb04463e2e218837c9dd71d847754cad801a095c50289f509323c443b0812f036632b44e1908306fa088c775ced909ca0982656c9f5025e208436f90210e76088c12e826105de00e477589e10c6a41ea62dc2571bfe28122e0ce5b04ae28140a3800d00223e2c4e382070b821f2c3e487cd001a271c62d833903160cd262dc00d138e276c009890312de0cd422283f88b83003412b8a050ec23e2c70389c6828f06cc00f802118b6051c4fa8cad2325051e4f8800d1fb6051c8db89b918b604bc0d985c113fa3f7400680110046007402f85110b0e45bc40485a11fcf04bc2ba90428b83003400882fd0046007402f85c10a22144c2c3863722de16844e28809220e15d467cc41f11c9170612b8a05025e06cc00684b3099a13447f389c306fa088c76c43518b0e14420a3cfdb0366008c00f801d001a00848388351138e316c0a38a19195a27242e08fe70b36133428845c199f227e44f88e5b025e06cc2e0837e9fcf3f9c0974cad9fb6003467c89f913e2095c502812f003a00843b084991a3627941458241051e270c1778bf90b7a032419989e1238647b20a3d07118b6003401081b3003e0d444e38fdb04ae281467c89f9025e00740a389f50ec2346c4f2828b0482270c25e8cac828f33e462d8fdb025e06cc0a38fdd8966179c65680ef14120dfc1c08243099e3f720a3c5df13f204bc011801f003a1444289859b0c7a051c0ad810f237a02243508831246b10dc4724cad84ae281409781b30bce3b640778caca0e304bc44b812f036641c421d88e706fe237446f81cd237548ce2598ed88b8304bc00680ef022617044e252038f822832838c00d139a095c5028cf913f204bc02d805f08761a7c33f90709fb700840d9801f1fb6464a8dfc8a90b713f6e72d800d0e8a095c5028cf913f227c44e980131fb628448df89e50f021ddc4fa89c309321ba45fc82af040216f406180c90196480c29e8543209213d45c889070075480e4ed89d300262e5c68e8909172200ec25b84f0a37f1d1412b8a05001a081c68d89c90eea270c846849b20b3124c12b8a05040e276c4e9801306723ae406490589a37095c68d8a049fb7396c006874504ae28144f8812f0366210c8df89b90f0a081c17e912b113609744e582230dbe0df421c8437011220d47ed51bf908600343a28cf913f204bc0d991bf138624349018379112e0df21bcc12f001a088c11e83790e2e202447286a1039a46f404486bd1f0d46fe09781b300ba007401091bea43f07646a6521383c2274c0098f4308b20fa48f9c2f521ad33e60068cf9138a3e2c4e389f1025e06cc011801f03c2484c90f89fd23e627348fd89ad0d46383c33685db110e48be21d837ea3e7396c09781b307da115420f91f2a43f04bc0d9889d121a0dfa909c90d025e00347c58cf91d6a286408d85a7113a27144f881e1208a27347658ea50c6617c433689f50db2165450891cd91ce237a822c00d00ba016c453841d06e604bc44e81b3001a227c4e5921707b93c4e35a8cf29d6b03bc00681b300ba016c2ef811f0396071472589ad23f610741ef4cf984ae28140068f8b138e27c472d812f0366007c00e8cf91412226c8e6863513fa051c0ad80ef1c9626b48fd89cd07da3c4c77b8eb49e27095c5028e5b025e00740068021083e0ddc22982ef050a3ad66f389b8828f04bc0d9805b028e07ac0e0837e99f3016c00f801d2356095c502801f003a18e431a89f513fa12f476c822319f204bc02d814703d607041bd4e5b801a0e1c7c589c71cb60e7c4f84e5b801a411478883871f16271c1d189e10742279412b8a05003a008490989c30e92396c75a82850446) (q (ReplayFast.packedGroup 6 0x5f40e281bd070a088c12e82ef05f2427423d40138026231400e45378a6e16ca462c12f0046282444d81b3118a24344ac8385083e3d0a4acc127088a0cb40118a0900be04bc12083c8921b00340448f11036604bc0118a091136049c36f88910b4e27f4222832d1d69231600680891e2206cc09780231412226c09386df1122169c222832d00be0f9c1e48241121a0e141ef8861838a047a00ec013003a14de1f3800d024e02247888537139a47ec222832d025e008c504889b00be06cc02d83c9048210ec6368385038a05f200ec257140a2834006812700261114196805f10c200441e48cb3025e008c5048241001a02247888127088a0cb444d8e5b0366007401081e11e86116c20f82ef070a0a240778eb50ef204e450c89f509d6169c81b86d890c3004c2d9c127088a0cb409780231412017c72d801d00420f24120877705120bbc47b4537825e008c504889b001a227c4e5805d00b60cb422288a7083a04bc0d9800d114226b421d8c6d22ca426c0bc85b2828f1ddc6374013801a095c502812f00be396c50a83b31372081c19a8e5b001a017c0978a1504ae28141d989b9040e0ce4062800d00be04bc50a8257140a0ecc4dc8763040e276c0098147228214da35bc541237114de12b8e071409051e006805f025e095c50283b313721d8c10388ab0dd5022612b8a0500be396c097800d0192022450a83b31d1226e2044c0c904ae281472d826f088a0cb4093805f0112093c1e440899cb6032429b4023801a04bc02f8089075e271c0a389f1076e271401189f904ae281472d824f019209bc29bd03d0b7a095c50289db0026126c24c8b97121200fc64e426f87d2082419e4023801a09bc4d6802313ea14dc4fe84bd0b831a8c2f14537804627d4006826f135a017c0978089076e27140a389f103c222742d3890d206e383c36c86a10b2a28448e68bb2804700340118a190b4e18cc7654023801a09bc4d6805f025e02241db89c5028e27c40f083af138e396c0d98023003a3ad472586a301ee383c2f186d70cda19d425985870a2209c43c08ea50022221c4ac921284df0034097805f01120ebc4e383b7138a051c4f891fb139a0fb47a1841f04de14dc4fe8eb5112e003402f812f01120edc4e2814713e2078412b8a050e9206cc011801d070a088c1388ed90e2e12cc40485110b0e354a29bc9f1001a271c8fd89cd07da3d0c20f85a9025e2274822863302361adc301426f828e27c4006812f00be02241d789c7076e27148fd89cd07da3d0c20f85a90e1e09bc44e9045010a046c35b845189ae1822137c12f00be02241db863f2449096607783848113170412b8a05001a26e43a6808913fa30440a389f100be396c0d9801f0042114435186ab135a16a44fc826f138a0f240f0853706b217841f381350272290c063825888a3170412b8a05001a26e43a6808913fa30440a3805f1cb6008c00f801d0bc6341c2f284b30986272407788611e2216a44d6845113c218e48a4850f02ba19b42c38d4488a3095c502800d13721d344f881b313b6274c00f8013024e078470780f701e60f2433a867120121c5c3c884511a992186006808913fa341c4e485e30966051c4f88023003a16d413789c50c7a078462b850e8b8302244fe800d1372051c4f88257140a008c00e88c50b6a09bc4e2863d03c217044e488610bc63c8436b4861801a095c50289b9011227f4462826f138a17044e485b50c7a1c3c0978023003a1a843518537112e12cc28785130f0a21cc43088da918b0034788808913fa26e40a389f100be396c12b8a05025e23144d691fb139a316c1d889c71987081c656c3ed0669316e00689b913e2017c72d812f06ba06cc4ed89d3003e00844e283c903c2118436c83591c1e15841f386ab148611541788ef8918b00344f88023003e1a8c68389c91d9618e44e288c51c1d1abe07b86af0bc909be12b8a05001a26e43a6814713e2017c72d812f0762271c8a1820704dd1e4617b820504b9096612b8a0513b6274c00982f705e2096483786ec8a6f02244fe8257140a00344dc874d1822276c4e980130bce3b6438a80f701e608ac8048b710926121c4cd86e90a6e1e4429045c18e9a12f424c8e5c84df423468d854120b102262e0812f113a00340a389f10e1e396c0d9805d08761ad462d88e504de0e1408989c5195a0f9c8b282e50112426c1514cad825e227400689b903c2290c22a82fd083e284462d91bb11c91706097843b001a016c3878c5b02fa32b42e089c6995b00344d690a917651706196812f113a051c38781b319ba330c123414784ae281402f8e5b025e00341d683b3138e26e48a185c1028e286262dc12f113a06cc041811b1e5517c608d8384828f04bc218889d04ae28140068147139a1f243e08a11139623ac41188dc828f23a40a345c184ae2814006805f025e0eb44e38e5b076626e48a182070e920ed42ef85c1135a0cd44509215067117060978431112e095c502800d0b821aec72688df139a23ac8d245c1825e10c444b800d137206cc08f8385044609bc38b825d11ba211c4758a1086f30b24123405f825e225c02f414784ae28141038f5f0f6e3f8445e405f828e04bc0d985c108620dfc1be837918b6017c46e88df039a09ba02fc223025e10c412b8a050046007402f800d11d617c44e182471db2021c2598cac8be3) (ReplayFast.packedGroup 6 0x25fc4e885df1f3e190c46688e91e9228543c186eb0c72141437489c50bb6078470783a9017634fc09a853f205203e40bf8a010642039a752c00d176626fc50889db111e373c2e984891d4a31845bf80111966272a752c00d13b6223c50885d30aae2ecc25584890bae26fc3db8035005e068445f8d450a2a1d143744d45801a276c040886f0b412ece006808113b61f943fc852d1b9e310c5088889111e00c401a8d451d6a2ecc60284a51d4a176a75ac00d0102276c3f287f90a5a373c6218a111112223c7ce85d71d4b06543348f9e976700344e48a1113b61fbc0088a0d0fca272c3db8889111e223401980351766176c37e873f13863a6e4058d7c9767003450889db0fde00443058dcf188603840d088bf0c7e2ecc4748a149a8b003450889db0ff202043f2852d1396223c3318f00935b0034371888f1422276c6e78d45135a2dfc3f584ab0bb6174c00680311112223c01a8609170b038431f49ad801a223c04089cb114626b45c286629a8b1b8c4478a0d108628444ed87b71a8a3bcc7c684890ba6176c1918e5b8c72039a6a2c88f141a28444ed87b7228e00346e789db16fe05fc23389c70fd600c4444888f006a182450c8a0d108628443db802f010200944bf89d10c1618e44e285a107463dac2ed851101760654097805b067219941038209135a26e43518e4b0ef2178c07989c3098646045c88813205e347266ec00d0dc6210c50889db111e00cc03f802f1b9e22fc1f382c518b6119c7ea8b7f138e087c50a8d53034235142ed914b0a0a0a244dc4c5b858a223c4008ef30942174c2ed8639068a039a508c00d13b6373c45988b90d1e1a645b38e5a93b70034444888f006200d462d801119ba19b44ed8a190c1230143508e231391276e0068c5b002233744ed80810d2e168434789ad0cda00c401a802f0d46388c36989c903a6284468d89c51b5a472a68dc63902b9337600688c3080628544478cdd0bb60f4444680811a3638f43d98e5b9e02272a71ec5490a55354e15e831c941b0034444888d006600d43a2874f141935164478cdd0bad346e4618403142a223c6e78cdd0bb60034447840b07a61034334854900cd33761f380bb068a271c1cf833698b7316c6c64ca78752206a62dcd8b001a373c2058ee698af20243a14bb3801a22244478031006a182461c8c050d4227146c989c8971b236430449db801a276a508c1a30d3617442e6850e941b1cfc4e14a0986220a12502c6230b7527e6474800d13f2104c03f8a0514120ee418d82bf117928260068a0513f2104c03f8dcf18a222f423382bf0ab20c6c0338801034608541ad4a058856104c23b847b077628140cf88be940b003403e81e893fb066c23d49f9801a373c66c89ad11da104c45e84671146272a4fac19f03d127c61c7833493c30ee474d4467801a0c8c3f28dcf16fe106c3ef80110fda1edc2338a1513ea003419187e5137e1f7c008875b1b9e2dfc0bf87ed0f6e00944bf89d108ce28544fc8a0113e22134427902f0b1a0bd417d8d1d13c245a24fcc00d006600c444b8c23070a0e044dc841f07620bf488389c493eb0e1c1d4835501be27124f8c00d06461f7c00887e5137e373c5bf87b7001a0e54404841b0eb605fc0198035004a25fc4e889e913861bac40881f706b202ec06f80e5138a3c4431781e11a7e204c09a80f5209927a636f88930e852786006875b02fe00c4017802513a221344278ef50b2a0bec4dc89c921ae03d408089c514320ef406f863702c1276e3058f6f111e22247ce4467937e1d6c23349d391321d0a233c41b0646274c1dc821b06b2068c0ca88bf08ce31324e9c9bf177a32624acc3ed1161243624d84931719231634785a90bf7230c7b185da8bd3003401980350e8a1d244e186df10421cf229bcc110986148424342578112017c0d9825688c3179c2b485e480bf1bac517805e84af40245b8825d05562e5a0d9c22b209e1c5a097c0f70bca06c409a4089840a017e0fd8b8e80bb0ecc2148f4680b7080419c402388620ecc1bd401381f204d2006c0130c4600340098f110c1600346538f6e80431b7c41b91dc8027003412b8a05025e017c00989e10762271c1db89b9040e0ed43b180231412226c0d9805d00b610ec0108a111052310447288e7139a10748b28c6d1f5a072404492030dd50226097843b242d00860068257140a04bc02f801313c20ec44e383b71372081c1da89f11cb61d8c21d80231412226c0d982fd225609744e582231c7a1b7c4198743070a27f447284b301de1a842f4401d90662372009c01313d242a400e401f91ce237200ec01313d206cc00f8021231600344e6801d08c222c200ec00d139a095c502801d0dce46fc788802314120034097889f13961b7c44d81b3112216a41b9401d8046282400689cd00be04bc00989e91cb6095c50283af13721d8c44f89cb0dbe226c0d9801f00421bac3db87c91422208400e82ef011227d401c826104460d6444887af079a17ea044c05f025e004c4f483ad13e2008c504877510fa161c0f084610db1007612b8a050ec604bc44d800d1f5609744e48223198d004e12b8a05001a02247888013041200744f888c5141a1f1429b8b890021007612b8a05041204bc0118a091136017c72d800d076626e43b1801d139a16ce1f98334803b04bc21481b300b600348fd84031456)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x22fc45e83410f6e236c8fa91e692eb026404b809513e20cdc0fb80bb051225d40ae46e580f601e403b85df06ba49a41de87c7077e299c1c38097012a4994077815d01761b945378cdb1516349e1f6833699b7300c67f8a871a4e29ea372c6111d0a0ce424486e503ee336c53d5269812e025403b9258a4cb026c04a9265150e1d6c3b38a7b14d6264428a8a6f0966499e30885e6a4cb224c6018a8b0c2e227c2f38a8324c712cc81052618132025412083b70519497e3b88990a4bb025c04a83b102c5496e1ea88c29d0b025c04a85bd01760324742525982ca058c05381248e8322143a0525787423a2292ac89b1121494e07185d6a4a3137428a4eb38132025c759524f875a0d52923c31710f545fe3b9917ea483102419183dc803b224c00e505786ca03fc07c8361036a1c5c25e8cab2302244c0fd890720ad1f5e44f867f0b722ea406587d7116117b61c085ed06fd48961ab83530342489291ec32306a648ee202840700cd48961628066a42f24144de521586562802909c43d054220ec904c8e5240722143d751fb91120f7c1f281a5056e019a30ec61d1a0d47b62d88a00a39715640d28066a3870c8c8b14193832605f28e0c40b117946f645f88bb081a31828ddcb7f083622fa8dbc777235308fc39d51a38fa6350a8cfc43511bd4666474883f232f10cc46e519394c6003c500518b91da0c5c4415183864a1b7c4448ea4a2ff1ddc403516381c60d528a5c01b00321bba8a4c39f07da25645d4889f066a46fc81e87d7855e24342a0805313661f5a8a0c0dd01ca05f2897c5a9233233ca88ec60d210142a60598f86a13b295c00789c4a1070e241b0508183be1a04369507b8a2e460c28950718342039a837c80b159d41b65e18b1ca0d314146714f2787ce107c04c80951e4d41663db88ba9e4f0cd422e843103ee081c5318a5b1e4e0d82827c6e302560ea40f090459b2e115267fcdc919fd40e617d8d4c8b6708242d94ff1891218bc2ef81e1024e16d450b809b012a022c03c807713b201ec2ed85d3017618fc09a813b09be03dc0798ff114ee1a8c2f18ee51c1e40a4259853f0cea1274288898113161d144c6890f0992095c01f4ff18912174c2ed862f03c202ec09a80f30bbe049c31f84df0b6a285c4ec8ff10d42383c29f9029093a26045c8805b206f297c06e8dcea05312042f14ff199e6176c0548dce9fcf01e403b807b0b52178c3518a769fbb12242da8fdd0176176c7f0c5ab1b9d3f76240862f03c2285c4ec81350276178407984e51b8e14fc24e898113162e4448781fb007d3f6e24485a70bb602ec09d90e709ca29aa7e8c7b7108e230c1f3845a99bb182c1c3824f09be316c52b8637076e29cc66e8a6291ef1b8c1968099012a015c47b8fd114fe3b64111821f05113f565118a869fa30e1c305889318062a1c51186df10662e8439d8c6f14e6088c5318361083e45ec47248f7896623dc53f889318062a1c51186df17f720cc39c48f7812a026c259851109121b8c0958387013201643a486e90dda1edc0fb8169051236a41118a870e2e211c25788c30c720f9c47b8a56801b00345fd4fad801a45fa621c00d18851fa600687e896cf00345b34fab801a3f527d3c00d22c532c60068cb0988f00346234383801a0e0a7d1c00d20d93e7e00690809f3b003481c4f49801a3e9a790c00d1fa13b9e0068ff080ff003403f4ecb801a3e7a75ac00d1f45314e0068c5280fb003403e4031801a00c2040c00d010100ce0068032806b003401a4ea5801a3d2274dc00d1f3935160068ee68fff00343ff4b9f801a2e7a5d6c00d175933c60068cf098c300346304c3d801a30f220ac00d0829309e0068c2699b3003466c4ba5801a2e925f8c00d17e1019e006806696ff00345bf4ba3801a2e8a66ecd290c16285c04589d90e8a1de43c08a7f150e3044511878d19ba130c734842116e225844e0866f1c9616e45d4835f135a49448c04cdd982234a450b808b13b21c542f38ed910260d7c11989af20d1316e04589d901920784137813b20be242401f4bb3866e0f9c45f4a11921a1baa4edc1a503320f824d6d1a30b7521be1c780f912223d2c1b191570bce0d948b0871321e911c60068889111e22340198035005e373c4ed87b714222ecc4df89ad0e7e270c238874918b600447b585db0a223afc43788be98b700345d989bf006600d4444888d135a1cfc4e184710e92276c3db802f19ba3dac28885531a8911c60068a1118b622fc44789db17663c042ed8033006a222444689ad0e7e270c4df89c90e961edc03f802f0dd607dc74d806101ca271c7af89b905120a2c438847106393a6e0068033006a222444689ad0e7e270c5d989bf13921d2c4ed87b71b9e31845bf80111d36272a62dc00d111e28444ed8bb31e02176c4e48033006a222444689ad0e7e270c0188dcf1d9606841a2801116fe039c4e58c39187e28624d6c00d1d4a2ecc50889db111e373c4d688bf1d6a14142ed8ebf03422dfc62d4eb5942226b445f8bb313b61edc6e78ecb1d693c062ab84aa9d97223c3fa8ebf0956176a75ac00d13921d14444888d006600d475a8010935b00343a28bb313b61edc444888d006600c401a886b002226b450c8c0513923ad63c1859519f61d0a4d6c00d1d4a2ecc4df89db10d600444d686a10c161d1450887b7114e16d4444888f111a) (ReplayFast.packedGroup 6 0x29fc36e8a83100a2a2c8819285150e202c6e4888b110a4a3463185fea51b201454586db0dba440c9428a87251634244428e7511ca107c5398a7f1506202c6e48dcf0136025403d860b24f2295c1d481e10db2115438a859507ce12cc53588c30dee1442945c6db00f6177c26e880515161b748819285150e372453f8a83013602548d68a6b0a224a2624484a5250f3b6c5375285813602643f788e71105440e36d8a7f100a2a2c04d80990e8a1bc48818a870ef629ac9418d09097a1c5440488e710fd4a0e4028d8d1515440e36d8a7f0e8a373c04e86dd15061b8c4028a8b142e27644058715250634242fb91ad09861a3c5358a6f1db61dfc87a849f14b626048818b90a5071d1436d8a7f0dba2a0c405871704461c5425986f50de2373c4028a8b1116221404c80951176230c1f3927f14b60a143bf838708d629ac53384bd096e12ec53981d50c121a8471141d5813a022c4ec810d0232295c5318b750846075422a527f900a2a2c37888c307ce22ec3a286db14fe1b74541880b0e2e088c38a8dcf013a22344428a17011627646f691030456298c7708a6705fa0e9c22d8453035e107c8c08385023229ca938c6f31116182c93e85d30c4629ba6e4c6db14fe2014545874f1b922a1a402d271100a17dc1a0866d114e2234442927f1162227c1f38a831c5e236c6e787a7250305ec1f1527f900a229c3e48a871c5e377293ec6171a1149ee49680cc93c3026404b809500f20e1c0ad810b14c609341cb8395071e296c53389e114bd49e644588850c6e043422852218dbe222c4429220900b373c402807900ee01ec450926f14ed49ce3e48a86a4df222c5e3526587ea0cd274fc7c10dd52eee446888507660dfa402c8a700ae01645dd87b724f229fc93d926514d649f4402879f1b9e49bc93f92731d3d49fe445809b012a01dc03d805909ba1b042878669095e02a42eb526f9776229c02c805724f249ec53f926514d649f44028dcf14f61d243db86a10c161ba474f848924e629cc814926ea4fb026c04a877b0dee144428b85ef1f2d49ee02b805910061b74403527980ae016436f86db1009499693284df17761edc453888b00ae016453d8805095633dc74f8a6f1b9e49cc2e985db24bf035c31f4bbb9776497c53f86df19f9497e31586a100f201dc03d88a11a0e346453b50379c2a21fa5ddd03717762a1c92f888b0136026403c807700f629ac3bd87750f0229ec53f8a5b24f249cc33f8a7314de174c2ed86391f22295c41183ab1b9e21fc06e88eb0f8e299c1038ff1211949e681b8bbb150e497c535877514fe1e0452d877b14f61d14350888b0136026493c8a6f0ba6176c31c8f9114ae208c707887f11d6299a93cc6a1011601e403b89d900f6188c84c86cf0da6228453b86b514e616ec85c8c1124ef061488bd1170b2d49b64d085969777222c93685d314de19fc5dd526da4da2eec939888b0c7618fc2ed927581ae373a939c07900ee01ec35a867314ed2eee44f8a830dba2eec74f526da4da49c69328a7aa4db49b4539860b0d421d6c3e48a230dd240a46e78e9f24df14fc26f888b011601e403b89d900f619fc3428a6f093a176c31c80dd1316295c3e38053074616ca74fcdcf111a222c03c807700f622c445083e714ee05ec74f8668a4db01e403b807b0d6a36c2935c6230b7140de244888b00b2499453d84af095649ac543925f0e8a1e042828a5b0bae1bb41039036a4d712243ad8e38a4d3186c68352658dba33f292fc09b013221f44668882a3cf29dc33280af1b9d3d660bd86689c3709341444ddd813602643db87c11c3535864118a829a1f02ec09d4bcd8132025c6874b9d885611f2372c07b00f201dc2ef835d24d20d3453383bb0f8e1b9452d88930132025c4748b9d07ce343a5cec35d24d20e1c04b809500ee27c419b8207017629ec0ae86db024a27ce0598bcc869b1b9452d89f318062a1c3b482fd0bbe0d74934844507820d341c3889308a6107c20483231c822e724f9c5df06ba49a437284450782025c04a80771ac227cc0718325024a05726d8c8a114ed27ce44985df13e53586545805500b229bc34f8f58869b177c1ae92690dca11141e08a5b0136026404a83e70c2e0d343b687690ec629ac5438a7b0a2e37744148c0310fa1c0c6b48a6f15160d6433f8bd4869b177c1ae92690dca11141e083e714b6224c191834d1ac227ce54589f31eb236c45374f598c2e177c04b809500f201dc03d867f0b7602ec0ae80ef024a179472580b3015e1a843328a769b63025c04a807701c605742eb80b3024927ce387805500b21cb42fb869f0db627ca6b0c89318062e7454388bd06820bf43db8f5911b50d362ef9269088a0f041f38a5b11260c8c1a68b9d151623bc4148cfd00f21b7c66dc2450e752e7630b809b012a015c02c8c03150e230c17e87b71af629ac28a851709662e7440084af1fce2ec25cec48924be1c0c5378d6106b10d3619188930e1e1cb436d8e2f112237344598db1069a1c1a372c07b00f201dc2ef835d24d20ef43e383bf14ce0e1c372897507da2a2c6018a8707d60fa41f38d291126015c02c8cdb23ce49943db88010dbe2e72932c70f0e5a230a8f3cc03150e0f9c1c388930db62e743db8707118609a46e688cf0e752e7650b89d923ea435c42688551012111c5ce4cdb98062a1c4498a1713b2)) (q (ReplayFast.packedGroup 6 0x8c41158a63001600fc77080bf14ce07840994e57900a2a2c0ea812b11860f9c45d81b9036223a453383a908a9115e16a8e57037206c44028a8b03aa04ac3db88c307ce22ec6c688e9150e299c42384569caf15b440488051516075409587b711860f9c45d86a10bbe03b45378885142e025c04a808b16e2245c4d58d990d62363447488e50cde2a1c533841f0b76211c72b8453017639ea6ccc8051516075409587b70c6e295c6cc8e5781da29bc0ea8a7b0116276442287cd203e473c5cb4d3183aa29ec3a480ed14de1a8429b85df0e1e222c4428a17011601ec07781b70c06182425984d709fa1c5438d86370ada0b5452b8921126e395c37684931a62041c832c09d1b9d395e11180ed14de075453d8a170132025404589d903ee07c4144906514b514de0ea8a7b0e9203b45378a17011627645398611182214dc5358bf91a1a126425e8d07055e16e42de87150e36179c29d818d05aa479229bc07b0e1e13740ea80ed14de29cc3088059095e2014545812b1116026c04a807900ee1444287853701de17943508e5723cd433605786649caf03b453786111c950dde0ea8a7b0e921c3c442807904461c5c126880906ee239229bc8051516025c04a8537070e395c6e788f314ce0ea41cf8a57219a297a72bc8051516298c1ca8d9d9802299a29bc1d514e62014545812b1b3a395c3db88c30a6e3842866c0d502b514de4028a8b03aa04ac3db88c307ce14dc19a4e758556114a29bc1d514f61d240768a6f0c22285c04589d902d21b9c15782010f1a16e42de85430196030c48a8d1d11f2266433785369caf075453d874901da29bc5398611142e022c03c807713b201ec37486eb1b9e027472b8e750f8d395e0ea8a7b02d207dc38788051516395c6d487849caf026404a8e57050939d64d6890d0b6e063c19b4e5781da0ef431e4d9d83aa29ec3a480ed14de1844608870f100a2a2c095888d110a285c045807913b2088c38b8247049a1e041358271150e0dfc409841f0862299c6e78e1d013a1bec3758d9d0dd224341ab8a5e9b3b02740ea8a7b01da29bc3088e1d111a285c04589d9017616ec2de853f121a297c06a835314ae0f9c097903908a51bee3db884711860f9c22940ed83aa29ec4028a8b0256222c03c807700f603b424486fb0bae02ec6ce86df14fe373c3a480d701ba295c3e383a30dd21edc86688c29cab0e14138837e9c23102452f4d9d950603b424481d514f62014545812b19fe3674705cdf71b1936760ea8a7b19662a1a37dc1d501da122453d880515161bec0b48cff0dd91bee4028a8b03aa04ac53d86df14fe1d2407684890dd21edc46183e711761bb40fb8059095618e452b8505013202546d488e9150e299c1d481e11fa2116c38b82fd04463442076c805151607540958a7b1116026c04a807b0bb6174c07686df0df636742888dc9a1ce13726cec80515160754095888b0bb629ec2e980ed1b9e035c52b807b00f201dc06e87c70746182c053888514d618fc91086a11b522a1c2ca86d703c2299c47488bb117e1e64462cf2711b91bee03b807900f61bec53b880515160754095888b0bb629ec2e980ed1b9e03743e380d714ae0e8c05d860b0dbe29fc02d80a7013a285c4ec88c5244229cc31f8e4b0d46137c07c85e314c6130c5c889071b5207544028a8b0f0a093c01f8e4d1b39231637d81d514f62014545812b1116176c2e980ed0dbe01dc03d86c11b52439c3c146fb900a2a2c0ea812b1116176c53d85d301da373c06b8a5700f601e403b80dd0f8e0e8c05486690f3e231237cc68f0bed117604d8095094a14420eac05900f61b742968a830db629fc4028a8b1116026c04a807900ee440c336845d0cc629dc0ea9285150e1be453984dd187e29ac28884a50cde29ba37cc6db14fe1b745418805151607549428a87101639d46e4807700f201ec44580590a5a440c336845d0cc629dc442809b012a19bc53788db1caa23a453386fb11861c543db86f709662134288859514d5075622e91030cda1b6c53f8dcf0dba2a0c4028a8b1116221404c80950e8a1bc437a88bb11864a0c1f38a87101649fc52d87150e2e1dfc259822314d60a1461f84b709760e1c2358a7314ce0754304445d80f61174881866d00b21b742968dcf111601dc7ac86c088bb117453391030cda1b6c53f86dd150620145458099012a01e403b807b1c1637249428a8710161ad453b866f14de384438b82230df6230c3db86f9109e0a2472b46fb9b921b6c53f86dd150620145459285150e202c38b8223220619b41f386fb14b645bc17e8d818d9a116a37dc88b01320254146828903ee1bec6c085da9c171a8422e8a67220619b436d8a7f1b9e1b7454188051516221404c809500f201dc03d87450de21bd493888c325060f9c543880b24fe296c38a87170d6a1dfc259822314ee29ac142866f0b2a12dc25d838714de1b5c0ea8c391c151176881866d100a2a2c22e86f113ad1176881866d0db629fc03c86dd1506201454588850132025403b807b1b924a145438e751016300447488bb117e237462887b70df20f9c22e87c7109e0cd4147871704a2296a881c8051516221488192851cea4a2c533928d91d2474a945c8051516440c9428a87251629cc04d8095251a1a847118e0f14d6295c31b89910a2e29bc935c48924d54a369458a730db6) (q (ReplayFast.packedGroup 6 0x37e2951c66f0da54a8619385ad113a224289dc1e1075244ea94fc7cd1a394a765d38890a537087c14752998b5a017a94bc7df11754a5611c929383e21baa948c6350c054a3e12682848313062422a528b81760cdc0718a5e972b2e54180528580f201dc03d85a91b6137e644e8df8a50705ec679527f912a29ca93cd0e9066d49c60da85e4a4df10a47595221812e025402a816502c6029c07551e7872a0d9a8f2c77314b5440e50b808b13b240e617a9038a0e71f447eac2fb109d3aee123837a989710ec6254e7b812e02543088e270b76179c05d80ef02b9395e382870b04f61e22708c3b31ded382e2b69072978f16c45e34ca38ed600e41d28ca29b8f12243824d9b8016366619188909ac70fb46d540b5816a373a6a4c88f0b5e34c6074835897eb15842b6884c97df1edc6864b65807e04ea4bac36114c5243e3b98b64900b0bf422d479f86922fba0eac7430e7209c43c54133974e14aa076c0c914ad017e71f8664801703b453781d514f604cc535849900b212bc02f8bf5100a2a2c095800b1c162a1a29bc7b71b19002e0768a6f03aa29ec0998a6b001629fc36f8d25150504ce02f800b14fe01640ea80ed095e026c04a85170e46143a02fc00b14fe2014545805f0d4204cc75d405f8c16017c52b81d5001629fc36f853714f605a40768a6f111622143cf90531b351e7e0ea800b14fe04cc543860b00b203b4257809b012a29cc31d87751b46178a29bcdcf01de04346954133801629fc36f81d5144629ea02fc00b14fe1b7c02c81d501da12bc53d809b012a049c31e864109a214443ba8fd48017201454581d50256002c099860b00be1edc45d88c31b1a23a41f38a8714ce14dc52b81e107521e6229bc13303aa03b45378805151604ac02f87b71b1a2a1c6e7800b0a6e1c3c03c807700f618dc93c8a6b0d6a243c7114799a2aa1b5a02fc1d514f61d240768a6f0266182c0058537142e022c4ec86e91a1a1bac24d849314d605a431b8a571b9e02743cc8a67210207841d48e0f00be34fc2db89150276242c01f479983aa29ec4028a8b0256221403c807700f6300447488bb117e31443cc88c50f8d04ce29b81d514f61d2438780ed14de2014545812b1116221403c807700f604cc53584d717f2343430287b711860f9c3cf811314c6358c3e3838f040e296c4ba8d8d0f051e7e1f380ed14de20145458a571b563842099c0ed03aa29ec3a481330a6e01642578805151604ac44688850136026404a850f096617f438d82230f3e22ec46183e71a6235241c08a63045a296c14281f713e2297c6b1c8051ac5352652b83e7100a2a2c4468885070e11ac53381e108aa107c1c28409078534c61f38097012a01e403b807b02c605741c380bb06960cdc3e3479f83aa29ec3a480ed14de0164257809b012a143c259871b0e2a04cc29b85fd0a2e1c3c4028a8b142e025c045807900ee276403d87b70dd21bac3cf8a5702c605741c386e11b9e1f7c04e80d50f0a1f1c1df890d207a299a3cfc4df03aa29ec0768a6f0e921edc37581f103ee1ba424982d50446188c38788051516285c04c8095011627643708dcf0fbe0274543878511ea204412782851212255c5b88387007e08dc1bbc0f503ae04e2099c00b0a6e075453d87490e1e016407684af14de2014545812b1116221404d8095011601e403b89d900f617fc30184b309ae188c28b87150e360ddc6988a5702661edc37484931a921f7c3cf8dcf150e198c04e8119102229dc5318b750cde075c3694d49901214dc0ea805700b220044358e6e9a63221429b888b1c8e180a099c8051516075409588c300ae295c6e781330812087a487c66f14ed04ce4028a8b03aa04ac46188bb01da29bc311800b0a6e222c04c809500f201dc03d8119015e298c332822d14ee296c33782851b8e11ac533400b81da29bc31186a10a6e1c3c445888500f6002c26b85ff0a6e1c3c076807b0c8249e46e7400b9a62075453d874901da29bc35085371116221404c809509be002c0fb81330dd2124c4878e571b3207ec0f88dcf14b61c6c259860906ee04641428d4914c5395e2b6880901da29bc0ea8a7b09261a8429b87490e1e01642578805151604ac44588850136026404a808b00f201dc4ec807b0a2e143c30184b306ee1c6c46d88e511ce1e14142836f14c6373c937809d14ee1a9c5ba4d9989be243c2b686a10a6e177c0ea8a7b0e922014545812b1116285c045807900ee276403d863702d2295c6e7809d11ea23e44c784c70e360b5449086a71cae29dc3cf8662921f14dc2ef81d514f61d2450b89d90e2a1c5c2b484c703e2263c22bd06511e904ce00581d514f61d240768a6f0d4214dc4458885142e022c4ec87b7055e04cc38a8717096615a40f886090bfe18dc52b8e571b9e0464531823520c504ce0ea800b14f61b9c0768a6f0266150c2dc41338ada002c0ea8a7b0dce1edc3a480ed14de1a8429b85df1116221422b871b096617fc31b8d9914ae26a472b85b90cde1ac2005c4df03aa29ec3a480ed14de1a8429b85df1116221437686eb0936124c005871b0e2e12cc2b484c70bfe36644c7400b900a2a2c0ea812b14f61d2437587b7118622ec0768a6f0dda124c24d84df1a621a8429b85df111a222c4428a170116276411184570e2a12cc2b484c70bfe265c6048637121e295c72b8921046a) (ReplayFast.packedGroup 6 0x35045438a1b8eb61ee43748a23259125de25785168a77017c535876312ed115e02f8a6b112601e403b807b0a762a0c22b8e010482296c3b189750f8e25de103809b013244ac3758a870f6e20a43ba887c92eb002c396cf771b9d115e02f8a6b01e2115a2fece4b14ed163e1f38c6c8a77017c53580f112ee305c22bca6307324b0c1b243778ba63e442ed405f88ae2a1c2ca876101e2224c02f837714ce3004474853b109a202446e841f086225d229dc07b00f201dc371870f0e5a23a462887c718021edc3dc88c115063c9c00e437780be115c54385950c5a1b8c387872d112607841d486d70d420ddc3db87b9150620cc472841f20890dde22b8a870b2a0784316876107521b5c35080f11126213440488e5083e25d422b8a870b2a0784316876107521b5c350805f1126213440488e5083e215417a8eb114b61b64371800b00ae016412087430966413c29d92731001017e22b8a870b2a1d84316889315161f242c78d150dc6137c22b805f0f162a1c54587c90b2a1d8409385fd14c6213442a82cf06ed17f64198893001601dc120843100461d0c70888e5016217f408f43778f1a115c54387c90b2a1d8431680f10e1e0e641bb92ad06c90dde31684f30ad60ddc963405f88ae2a1c54587c90dc6015c02c88070b2a1d8431684df0e1e1cb4449800b00f621344048739096613b424c8a6f113e017c541458f909a202453388ef03c21b5c35088da88af1d843168893024e1b8c0058099012a20a422b88eb11ce2a2c50d8a5b0eee350439c8c6f1d0612cc37581f7051e0f0c8c18ecb0b1e29ba765ce491761286e3b0845711d6299c1d488e7151603c401c8261040e297c2c78a6f113e2a0c19189779fc22ec22c7c67f1d8d115e41488930016026c04c807911021ddc52d84570e86091404c809b105222043bb8a5b10fe1edc3b086eb0dd23434103848914de297c190823b8476169c2d485ab1d96469a22bc03907561d8431680f10966115c53184f109661d8424c858f14dd08ee371870f0e5a08ec2e9458f9126002c1308e49040e30d452f4457896600e41d587610c5a03c4371870f0e5a098427984f1040e3bbc244849914be29cc53785a70ba635a411dcbb102d103c6449800b04463bec53580f10e8a1d7450d873a81e308ec53183991df629ac31682231126002c04d809912ee1d0c39d84b308ae1ddc52d8225045200e427984f10b16163c24680f1027207847f38a670f6e23ac43f40f1942e022c4ec80f501e22dca7f3ca17011627640eb81dd21fe2dc2777c0f91dde1b1c09c4e498b4e3f9c53944578446002c44989770e8612cc39d823b14c60e6477d8a6b0c5a1c3c371808b13b22a1c2ca878b049e13b424b845715061ee4962884d10aa4a4c15382d50472255c4aa894d172e259410581dd1c920bfa22bcefb14d618b454385950446002c44989770e8612cc276849914de1b8c387872d00f6016422b87b700bf1eb426a852b0b4e1ad402f44579df629ac3168a870b2a088c005889312ee1d0c25984ed091a1b8c39d878b049e1c3c50b89d9109a0b54949823908ae255a963ca1701164a92956ca17011603d409686d717ea4a9690b881ea4e721543c688930e1e022c4ec81e105f61b5c36c86a117ea239440f841f136e4ab422a49779df629ac404882910662a1c541859509d71ee4426423b864e08ec03d807900ee13ac5338223112610c41be83ad0f8e081c77d8a6b0ec2049c4bb846b0806310454592730dd525de2188893070a002c03b805507be394c0be92a1023d13ae77d8a6b047600e4963862d0446224c0f0813901de3b4211dcc1714b6088c449823b19ce299a11dc07b00f201dc52d92cb0f8e4b1c77d8a6b06ba18b411188930e1e078421d838501de04e46a892a505a608ec60a897709d606e421344eb8ec2022c4ec86d7216613ac48a82090dd94a9621d81e1024e01dc02a845507ce0f7c729817d023e16b495252cba58e3bec535862d0446224c61183af01de0df420f843114ce078409a845501760f9c1aa52c7870e0eac1d483a314b6299c52f843106423bda77dc2231df6298c700c62f1126331c9658c1701de3ada663c00b198e2a1c449809b012a380277dd2c70016088c6638a87112603e453984d10e7e1d0c3a28779101220cc52d8a830f723bea963c399258d38063a188331506288c7008cb2a59712cc26885e714e54b262448516a58f002c1118cc7150e224c387915706c64b1c20f8a6f25921d6c9658a7309a21cfc3a18779101220cc52d8a8304a24b363dc884ea59707c43128a17011627646da84610d5624848318c15040a08e2963c00b198e2a1c4498363083e18bc96386e30e1e1cb404d80951506288c65984890a1e12cc2688a731fce174a964c00b198e2a1c449862f258a2a0c963c83311ca1d0c35084b309a23bbc53952c58eb63682663c8931052331a961c0ef01f2273c53952c19bde29ba95fc20905520cd295ecfe11ed6176a95dc099012e0ecc2148474a573026404b809513e20ce41f380bb08ea3a840ad4dbf8132025c04a816302ca03bc9458dbf06c549be1d6926ea56f1d6c5de52b586a607dc6b8cd710dd54ace1dd91c2931326244b451c9942e022c48289a52392178a958c2ab0562116a957c5430a7a1b62956c18f172d4aae15686eaa5532e5c484803ca54f16a453b52a58016)))) (q (q (ReplayFast.packedGroup 6 0x12246e4850e86d31b8c1fb812b14de189429d8a8707ee239c02f8a7f180e1d246d48a831ab6026c04a88c514d614dc37586e902d2122424985170a1e1e042598a5b0e363d7c51781fb04a6297c1b8813b198e0da2462ca6f0a762a1c1fb85371a190fde1fb8a8a90df1b8c04d80991102208c66b43f794de19fc312853b150e022c4ec83f70faa1f4c6ee88eb14ce1cbc5cb89a11b4a48b2397c0c70b750fde312805f14fe1d2433f853b0116276467b86eb0dd222c424d82ad0b76378c0638b97120626844b7922d07ed14ee29d88430e5e23bc397805f14fe14ec54587c90e8e1ba46aa800b00f201dc03d88c5116222841f382ad14ee10ac6e6886f112a1ad405ac5ad0cca02d4448486f812e0264215847500be29fc3a3848910861b8c04d809514e603c44378a5b0f0a081c2888a5f14d649bc25e8eed14c521be317808b00f201dc4ec807b07724aec3e3886f14c5231602f8a7f0a762a2c3e487470dd21224093807900ee01ec336867f0d0619cc5378a770b52174c2ed80bb118a18fc26f8a1b14be03745c7811f073231d453148c58016015444a88911b3602ac073472f80be29fc29d8a8b0f921d1c374848900f201dc03d872f118a299c6828b650cda19fc3398a6f14ee16a42ed80bb01ba2e3c44a8d9a971f18bc093807714e6047c63a8a6301f204d43628f4a96cb1f245b248c580be29fc29d8a8b0c5e1d1c3e486e91aaa285c04589d903c20ea469f88c514d62e3c70792290db21a845fa83f11d5a298c8fa90d70b2634740db9168971f0ea4244807900ee01ec336867f0ce629bc53b90e70b523fc453948c58e8e1f248d185951af6213436b86d9101220443508685220639bc3558a728e5f017c53f853b15161d1c3e486e91aaa01e403b807b0f8e0e8c2d98201118a25643418a1b091a1cba462c07b00f201dc3e3853b1516017c53f8747074624443e48f5f0b661ba453388c5143614fc5b2c8b107ce2f3250dc53b1516017c53f8747074624442d987c90dd2022c4ec80531316286c62d87150902127250dc53b15161f2402f8a7f1ebe18bc3a383a31222276404585b3172e242401f8053131634744aa8d5504021ba450b88131022244c50d81d7093a04e424080f512d708dc38d48c58f921d1c04589d9234616546bd8b97109a259c40982fe8e5f285c04589d9073a0fb48a98911171d14ee29d83a91b3914ee02f8a7f0dc604ac3a3853b0e5e331c5338b650e2a2314375896b0dd1331e4748c5096cb14ec02f8a7f0c5e1b8c09587471086026404a81e11fa21bac37481f7091225ac38d8e490446176c2e98ff1017629cc09d863304a61e0c688496b83c218bc663472f8dc604ac03c807700f61f1c397896b0f6e22ec4748a6703c23f424b5c07b00f201dc3e3872f101214ec02f8a7f0c5e1b8c095874710863d7c37586e914b607dc244896b0e362d9453381e1198f3f747ed8a7296cb1b8c09588e9117e0f9c79388dd110e49e24b5c48900f601e403b87c700be29fc31786e30256026404a82230e260a2472487830bb6439c05d8a731fe2299c4748bb28e5f14ec2da805f14fe18bc3a38a170116276438b8715205e1cbc7af86eb0dd221344279293041212042ca858d059612744c0898b12aa2e44489896b00a608dc07d8d5105fd1cbe02f8a7f0e8e18bc81787150e2e1b8c0958a17011627643db87cd118622ec1f388e922a6327c53381e10f3227b47a185690372458449091811aa224dc1af81068a7701e403b807b14de14ec404872f0f8e316c3db8b6498b7017c53f87470e2e3434426884f0b1a0b2c50d4b658dc604ac6cb8daa8e5f017c53f87470c5e14ec404902f0e2a1c5c53786e30256022c4ec832d0e5e1edc3e688bb118623a41f38a6703c21e644f6904f08b6458442586810db11cbe02f8a7f0e8e1c54259871714de049c04d80950dd63434374884d109e4a4c53584890926163415382510416143c4a5863d131a177c263453b94de017c53f86e302561d1c093800b0136025402a853b0e5e297c5b28c5b0dd61ba40fb84890a1e18f444a8c81198e352470b4cc787ce22d420988dd1f02299a62dc6e3025623125b2c6e3025629ac68688c58f6e3202397ca6f0c5e03246ac805f14fe18bc53780c90a761d1c093809b012a01e403b807b09be1cbc7af86e918b61224533850f11d218f473786b51b2a29da397c4df14de017c31786e30256210c093800b013602543db87b915061eb467a85110a1e1e1431e824f112a316c53388e9118a230229dca6f00be29fc371812b0e8e002c03c807700f60164259871b0e2a0b54408880b150603c439784df0a761f1c50d87b70f5a14ac35a92989437017c53f862f0192016c50b808b13b23d7c375820920be418c48481d716c91cbe03d84d68a77002c44a8d6908af3bbc44840f180f6137202fc12700be29ac22b853b14be286c3bc8775198e03c45438ecb1df503c602f8a6b14361de452d83ab01e213443978a731c0224045314efb9126002c04d80950e86143c31e8a2300f209141908bb11ddf16bc6e74ecb8dc601642574cc78e561ca46634a1b88ae017c53581270dc6026c04a8ecb105220cc5438a1b150514ee29d883308ae29bc02f8a6b024e1b8c1d18ecb0ef2444452d4ecb8016026c04a8059174218f44bb453b80be29ac371809b012a2a0c29d8a5b0ef2) (ReplayFast.packedGroup 6 0x358443e424b8476017c52b8079069a298c44b83270876092c52d8e0714be0ec41bf837d113e03bc0898a8314e6091c93185e68497017c52b86e30132025402b824b076e4a6a1a6c23b02d223ac533805f14ae0e541a688b10cda19fc18086e914de12241bb434d82d223ac533839506ba08ec005807907da297c1258a5b173a29fc449882919b5092e11d805f14ae026404a83bd177a0a3a11dc16900be295c371808b13b21d143a487610eb633fc3b18a7f14d62a1c5458a5b11263a0c9308d41204223ac53184d114ce29cc2f4834d0c2e027431c8a6f0cfe22c48c789590b763b6c1f88d4a82d305a43a2875b19fe14da0b4c169151608ec1c9805f14ae0da41258a6686d3182c311861724fa29bc53980e32235092e1b48a5b074e017c52b807900ee01ec2ea83b114c62e7453f889f11422a0c53b824b11f530b6005830111212e761168b9d1db12ece0718358973b12cc11687170ad6285c045807900ee276403d88a120ae0d9453b8a7301de2d962d68c1a8bab0c8c1b48a5b074e285c045807900ee276403d889f11422a0c53b85d514c6092c47d8a7f045a1c5c76c8361101215ac20f88e120ae346247dc00b112620cc3a188db09661a8435a85e314e5092e111824b06c2107c00e45d5912e10ec1be88dd003a088c40488fa86d30da402f8a57077a2d941ca8a63177a17525b2c05f14ae0ef41b48099012e025437581f7050a088c2ea8a6306ca03bc0b1815b0c1602ec0718d7f14dd175604a8099050a088c44b8d79087629fc6af88dc84772a2c1b4805f14ae285c045807900ee276403d87c71a7208ec53383ed1c0e296c375895903ee0824336867f0d061a141808d1d00a6240c374833714de262c49784890176033c2ea8007013e182c31a849d14e611842f39169097a298c53f83b71af108ee03d807900ee1f1c545805f14ae21bc1df823b14b521be04c8097173908ee1b48e0682d308ec535807b00f201dc43787c702d2296c371812b11761edc703416980ee21bc371812b00be295c04b809516ca0efc1db8a63176605a453786391a36175c603c5ab0b4e04920b4c07b00f201dc3e38d3902d22a1c53386e30256229c50b808b13b2188c81e8c0711820f9c4f883370412030c508890d0f721f2c68e85b90cde2492603d03d0dc6015c02c87b710021e346018a118c46285c04589d90186301c50885b8980f16dc3744c03a07a188c04589d904de16ec33e866f17df246448d4bb380f601e403b87c71a721b8c09580bb17652d9603d807900ee21bc3e38d390dc604ac5b280bb00f601e403b8bb30f8d2d9603d807900ee21bc3e386e30256017c52b8097012a3cf40b280ef0c1618dc53984610bca392c35086ab14ee2d9409285b121992d9669c8169150e1b8c095889711e6236c46f8a671012107c82c902f109e492c881486f8dc604ac30ec409117d17f60898a73174e17f229dcba71b350dc61de863901c63c2a11dc169150e1b8c095859511761edc11d8a5b1c0e297c6638eb114cd08ee371812b117e0f9c45d87b700be295c03c807700f608ec53783710f8e34e437484891fc20dde94585da86e308ec53786e3025622ec3db805f14ae025c04a83bd01c6059431a8bbd1add08ee371812b17de22ea0b4c37114fe300c3ba8a6b0132026c414887f0f6e36a4371812b0dd23434375848914de05a42e9888f04750dc638783770c4618ac537837114d50dde3878da90dc604ac02f8a57013602541bb8a6b11761edc37486eb091205a42878517096603c43c0871b14b63d7c1168a5f14c6044c92e43779b521b8c09588bb0f6e1ba4686848906ee29ba29bc86f150d0da63e48ddd150d0c0603c807700f619fc33992a714dd017e1b4853715160c0402f8a7f0a762a1c30e88eb0e92002c5b28a5f14ce301c37683a9064638bc4488ff124fd2d9653383a9195a2a2a30eca8b1bba3f7c43743018a6e2a2c29d8a87142e022c03c807713b201ec1808a6711d6377443787450dd218743e382070412080452d878114d60e8c8d1848d122234745c88bcd07ce454a30ec30114ce14ec543839d91d60e4e1fe8bcc860307dc29d805f14fe049c50b808b088a07841ce8889112a225c5398a631ee20e4c07c81351a7e02ec30e8a5f06ae0d641e383e7049e115422d8301059a108c4b28a1b922613148bc461d873a14dc545889500be29fc3a4889714c60e4c5398369180e2d944ac86e90cda3fc21cec53b06d214dc5458c0703c2002c045807900ee276403d861d11220c8c3e3820704120e741f689590d061a1450d4c0780f201dc03d85a70b5229cc53b86a30ce6383a30ec53b150e18744118369001601ec02c87b70f5a2d9452f852b171f002c2d48e1696cb14ec29b8a8b07521f4c3ea81e10116276410383ed1222286a180c45508b60b341804a1b88aa116c5cb82cd12ce0c02462c82311d6474a312c07b00f201dc3e380bb215e0cdc1f383ed07be10ac533461d8a6e34521bbc3770b4e29cc25e8e488a6f0da429d8a8700be29fc371807900ee01ec0958da911ce22ec3db837114d61d2c374848906ee169c2d48a7314ee1a8c30e437191ce1b8c09588bb0f6e36a453f837102d20fde3a486ea86e30dc447386e3025622ec3db8a7f0136025428b8e87091230b437443718dc604ac6d488e711761edc04d809500f61d1437586e902d2)) (q (ReplayFast.packedGroup 6 0x1df45398a6b250a2a1c25e859509da17d46b948f782d2017c53d82151ad223dc48ec0e311f70ef41ab48f780be29ec0b48215025629fc0058a570c5e4a1447d87090efe23da47dc05f14f604ac53f928514ae18bc25288f794d6002c70b8897112a298c7338a728bfb0f9c45845f58cda229c4ac88b114ce0f9c7178bcc82d3017c53d8a5b02d21d5c53f8769150e31e467e45c3912622420b4ca5b025629fc0a08a6302d2359c0a08a63072e08b42e1927e8bab0ab4154825c8b8712cc02f8a7b0136025425e8a6b094a143c31c824b9202295a0b4d28500163a420a0c89700be29ec03c807700f6227c4508a8314ee16a46fd412b80be29ec03c807700f6224c44f88a1150629dc2d48dd7124d017e0b48a63112e002c74a807700f201ec02f8a570282025c04a812b02ca182c0ad80ef02d217f4531412b80f601e403b812b02d2298c44b814100be295c0058097012a0c9c4488daf049616a42d3816314ee29cc07783938c2e392a125c5c31b5d04ae1258409025508ee04d809501de050c6e185e68257092c0b48a630642050411d86e302564ad20b4c14104961b8c02b839302d2297c204832304360d4a0b4c169049623a453385d5083e239c543839314b60bf41ca835d028208ec02f8a570016025c04a8077040e44ac12e89f106722a0c111822d07ce02ec53f815b02ca224c41987431ca617d409245d58726296c0b4824b11d2299c1ca814100be295c04b809500f201dc03d85d50f8e081c1b18e5f067117560b4824b11d2299c1ca823b11ce2a1c1c98a5b05fa114c1f3845902821b8c095805f14ae015c1b48f7f118602ec07187b714de3ac436685ba872705a412588e914ce0e542ea822306c2050412588f714be1024191839306a523de0b4824b11d2299c21184210baa088c1ca81410476239c54386e30256017c52b8a17012e025404589d906ca03bc0ad80bb04de0cdc1f383eb088e3eec71045d582821b8c04c809500ae0a1410f839383ee08ec12586e3025610246b84141870e08ec0b4824b11d2299c4738a8700be295c50b808b00f201dc4ec807b0726298c44b83b1076e0c9c21d87c714b6081c17e912b04ba2a0c111838501de0504089814d14e6185c7258a7721be29bc6da8e890bce1a8435580c311ca20cc53f81b3044e46021c9c387047605a412588e914ce239c54386e30256017c52b8a170116015c02c839314be0ef42048a5b11860bf43db880110aa213c6bd878d0ac6164c69e85d5258e244c1168907007a098a2eac169049623a453388e7150e0bf4453823b01162764210822908a6475c3c888fe87270d741c3823b02d2092c4748a6711ce2a1c45386e30136025419683c1049e0e4c537903d0baa23dc53588fb0ef229fc48e8a110dd2300c244880b18c6143a48ec169049623a4533823b207a239c54388a700be295c50b8097012a022c4ec87b90f961f3460189151a3a02ec061815d01de0d948b48233102223e4260871491f7026c04a805912ed23de31181690496239c543823b00be022c4ec84990b2a13d468690fb007517560b4824b11d2299c11d8387207a188c1ae832d0782093c4738a87114e017c04589d914461e346018a110f961f345cb8909007617546438a6a8bab05a412588e914ce229c66e88f6872705a412588e906ba0cb41e0824f070e08ec53388e7150e1b8c095805f14ae285c045839307ce27c494588fb0c1618d431c8a7314d634a42ca919b0baa1b9c27684f50972247401d48fb812e025403b85d7180e05721c9c24b0dc604ac46187b70726175612586e3025608ec02f8a5702ae4af21c9c16904961b8c095805f14ae002c1c988cb1fc2175c44880d708e10e4e371824b0256230c1c9888f0b5236ec1ef439384961b8c3db812b0476451a125c16900be295c03c807700f62a2c12588430f9223bc1c987c70baa0efc8a18a5a8bab01ec03c807707261f1c0b4824b108623bc54587c90476017c52b86e30136026404b809501162764215847507ce22c4375867f0d061a140fb820704121ba4537890314b61224497828f050a088c2ea88fb14c635e43c180f10c72143a47dc38f06ca0cdc04f80ce8bab017c52b8f9f0c6a298c6f08dbe872705a4125884311de017c52b83bb06ef10ac759434d822631d2125c169150e23ac533824b074e0e4c52d424b80be295c1bb8a871516092c11d807900ee01ec1c98a5b11420d3453b8775064629fc71f8dcf174e035405c810b173a298a29bc6390bad0e4e5458a8704961e041a6ca8b150e0d343e08a830dc605a4125800b1f124404535837700be295c4548ec714de3f840718e2f0bb50dde0b48a87151623ac533807900ee015c02a807b0f8e10741cf83ed11420cdc53b8e3f1b9e31b41958a6307be107c1b180bb174e38aa1a6c24b0476017c52b807900ee01ec1a6862b06d229ac3e387811c0e296a1a6c16911d6299c02f808b00f201dc4ec807b069a1f1c1cf83ed0b66256433f86830d0a0cdc481892f20ca033a1a6c16911d6299c11d824b10be017c52b8099012a01e41a68a6306ee0e5453f86eb173a07dc52d83bd251d0dde191824b00f201dc03d88930eea30b45358ec7114229bc5c78a76869b0c8c02f8a57112e10ec1d888e506fe1a8407781131a55092e1a6823b01360254125860b0c5629ac7b58516869b026c04c87b70f82) (q (ReplayFast.packedGroup 6 0x2e0452d433f867e29cc29d8a7f1132002c02f8a7b016a1c1422b8a870ece16543db870903ee342404b809500f201dc03d87c7109a202439d8dcf1dde3ff44488c6f04d202c40558a6302b6176c1c792c114ad14ee005805f14f602d43828457150e1d9c2ca834315061edc5eb433f8016017c53d80b50e0a115c5438595067e29fc26f876708ae2a1c3db85df001601ec449884d1012135439c433f816a017c53d800b0e0a115c1a18a87187e2a0a099c07900ee01ec351853b14ed02d605a874500be29ec19f87730ede2a1c5ce86ff0c2a2a0c02f8a7b001601ec02c889310661ebc3d68a3f064604cc493461594b6015c10c8a73001601e403b807b18061efc3de87bb1516224c30a86a314ee2e9c6cc46158b2a185450b808b13b2388c85e86d70cda34746638a6703b245bc407880d1225300e0958b8115152e763a280b5067e017c53d877314b61dbc5438a730016015c02c870b0f6e0d0c54188030c4a297c5c0c595109a3ac44048a67198e23a4449834111b518962ca8615142e022c1d0884d1012203c4068eb11126299c47488dd11b6107c21886a114c642f436b8bc506c606b485a433f816a29cc3a2805f14f6002c53f833f150e18948d68a830e160d0e02f8a7b0f6e1f941a14625867e137c3c4805f14f60854135827b0c4a01ec03c80770f8e0e3c5114625816a29cc30a874514fe12f419f8a870b2a017c53d84df0f1208542798c3f150609ec13586ff03ee1894511ca6312ef225c193843b06f9189603d807900ee1f1c04c809713e20f9c19c862515160fb4533842b08e9189602f8a7b214e19b42fb868f0db218940988a56867f02d45398a7f097a1d1402f8a7b0efa0cfc5318d6714b50cfe22b805f14f61df40058977016a29cc53f807900ee01ec19f8a77068f1a8c934433f912e002c5d38c34816b017c53d80b5150e1df43b78a5b067e0e1c1d083ab072e297c52b8a630642227408985ec867f02d4543805f14f61dbc53f877d14b61d1403c8a2314be091c5c08b8f14c608b444a828100be29ec00584570e163bbc04b809511220d1c19f815a971f0c8444e811307620e025c0c05f14f6002c22b870b1dde07dc52b803904c208b4531889d001630d2511c0b5150e115c02f8a7b0efa0cb44f0c05f14f6002c4bbc05710df0864385445780be29ec3db87ef068704ac54540b588ae1edc2ef8d0900be29ec0058895016a230c3858eef060307dc1f3800b00f201dc03d8891068627843e340b58b2a18ac22b886f14ce210c2ef8d09151623bc3e780b51c461b5c33f830103c229bc8028a56816b22542ef8d090e8a002c03c807700f61a84737880910a625dc05a8a7692ef19cc35286a70db2077c881486f88ae1edc4bb8a8b0f762a0c26f884300be29ec0058099012e1c2c44a886f0f5e10ac777892707a20c8c23a827b147d21be005805f14f61c2c0fb8099012e01e403b807b10661e2472b82150f8e21bc77788cf08ea0f9c4f0c9f11bf2298a4bbc5df1a12275a22bc5950bbe34243a2812b109a2154545880908ae25dc541880b14fe224c946497780be29ec20190a688af017c53d88090bbe34240058a6705fa296c3b98a7f10162a0c44a87e50f5e429c1e884568beb01ec03c80770f8e188c2da805f14f604ac54585df1a063b6c52b848912ee2a1c0b485f514ce27843f28a83174e28464518a7693c3017c53d800b0e0a18943a28a5b05fa35ec42789e114d517d60958a8b00f601e403b87c70c46340c52b8977150e3b6c244816914ce17d40958a8b00be29ec005807914b61da417e8d7b109e29ac40489e10fca2a0c4058a7f1126170c3b8873b064e09124f0c80900be29ec00587050e161dc451f8a7f0f5e32f24bbcedb0912177c2da805f14f6002c3f787050ede1dec53f863b1cf523de311808b13b21da417e8eb11af6099485c92a88beb3b6c244807b00f201dc3e386231a06295c2ef85b500be29ec31287e50fde2a0c2fa8a868c4b017c53d800b0e0a1c2c3bf827b0c7648822fac00b0bea189453f8dd70b85189676d84890bbe16d404d80950e9e39ec5ec8da30c7517d602f8a7b0efe1dcc5358c3f14fd05a64748403179904ae03c807700f605a409588a114ee10ac71f8b7a825717d453381691bae04ac537867f00f201dc03d88a1116229dc1f3867f00be29ec00586230b7602ec1ac81f7042a296c5d388910b86225c53f8a63045a1d5c12e844706c117d653381691bae04ac537867f00be29ec1c388b107ce0d4c10a83a714b505a603d807900ee1f1c6eb812b14de19fc03c807700f6228453b89591162299c1f3842b170104ae03c807700f623dc3e3816914ae0e8c095805501ce02ac312412b828205a402f8a7b025601ec03c807711ee1f1c2fa88a114ee16a42ed84a50bae18fc26b8977023a306a4bbc07700f201ec0b488f70f8e228453b805f14f617d42d585db0bae129431f86b5250505a60b48dcf0b56035c4bb83bf1422299a4bbc05f14f625dc6e7812b01ae27842d581f700f601e403b88f70f8e025c04a815b0216298c50892b914cd25de93a816912ee0efc5339285142301ec03c807711ee1f1c0958a7f00be29ec2fa89590bb6175c24484a50c1618d45358a730eaa12f427686c31a0d25de03d807900ee23dc3e3812b14fe05a402f8a7b0132025c04a8165051e182c31a86390e8a) (ReplayFast.packedGroup 6 0x29bc1b4807900ee01ec2d6839c8bd702d4535800b013602542f5423b8bbe342405a8a6b00be43b453d413380be29ec05a8a6b0266342411d8a8b0be61d143bf877b0ee2296c5438a7f05fa096464045f3826629cc05a8a6b0016026c04a89750bd7145c28885f30bd6385a4bac13314e602d4535805f14f612242528a6f1ad222541b4800b00f201dc03d8f25073b348c53b423b86d2017c53d80b514d6002c09587b704761c1424484a518b508ee0998a73064622541ce41338476298c02f8a7b016a29ac005813312ea2a2c09587b7112629fc31287450efe1dec52d8a8705fa08b412e81f70e1612242528a6f14bf19fc76d4975826622241b48a8312ea29bc52f84891db616f433680bb1ad6017c53d87031901297e02f8a7b00161c143848457042a2a1c52d82fd0ed209644498a7e92eb2a0c09988870476298c1b4805f14f602d453584a513221be42ed86390176295c180c1e1002504ce099897514dd04ce52f8a8b15060da405a8a6b013602541808511096604cc2f14301801601e403b807b09123b6c6b48300950708ec531805f14f602d4535800b0e8a1dfc3bd877114b62a1c53f82fd045a097412c81f70e1612242528a6f11e23b6a52fc23b14c6017c53d80b514d6002c09587b70c4a1d143bf877b0ee2296c5438a7f05fa08b412e81f7064630b4944870a8c4b04ac3db80b514d6017c53d800b0e0a297c2528a6e847708ec1b4c62f06d2295a11dc23b112e25d21cec0b514d6017c53d877b150e0e745418eef124d08ee537805f14f602d4535800b0c4a1d143bf877b0ee2296c5438a7f05fa096444b8b5f04762e04894870a84b31edc1a18cbd109d08ee539805f14f602d4535877114fe1dfc52d877b150e0bf419080790e02091c12c83b10bda08ec5ce425994e6295c31e91071c4e107c12c85e6973b0c841aa837d07ce107c2294b8186420d5c1ac83b107ce290c52b4b5f80163bbc61a462594de0c8402f8a7b016a29ac005809b012a01e403b807b0c4a29cc44e8f2514ee19bc2dc84890e121c14288821508ae0d0c25984d114b62a1c5418a7f0ed22f62312c89714de0c845af83b10c492d7e53780b514d6026c04b809516be04cc2f18db5096603bc288912902b52d7e537862594ae07843124a5f80be29ec005812b0cfe1edc6e38eda8c4b002c03c807700f604cc36983018cde4a7453b425587da05061c48334816b297c545825514e60504533805909be02d4312830108ae017c53d809b013201e403b807b16be21f43be876f14b629fc26b83a71702298c116836501de306c6d84b8184aa29cc005805909be02d43128df896bf297c5458e1506010956180845700be29ec04d809916be2e0443e876f14fe12f438d862b16be297c545814114ce017c53d83010132115c04d8b8110fa1df452d876f14fe0e9c05a8489097a13b45c184f10b1604ac29e884305aa08b412a8a63112e10ec8ed8ef1239207640da8458970336141804b5f8602115c04d80990e8a1d5466f887c94bf0c0422b80b5091218ac6c6866d0df22d7a519c22d210518962d384a88c2b365c19a4301816a137c02c84a917020c04541861514fe2a1c3b3862b0b2a02d4244800b1bae31e487e8a728c2b02d426f800b00f6016441987ad095214ac2d4861486032e04543839d15160c045ce88c286032a1c5c0876706021ef43df862b00be29ec0a08a670b2a02d4244800b00f201dc03d83e70c4a29fc4498a3314b61dcc383917103ee1f1c4f88a6304823c242764a33942e022c4ec82fd22de0e9c22d880f101a1cb60ec8d4e8c4b002c61f8a731466375c63c4301950e16541808bd714fd0c0605a84df00b212a4543839d15162e0402f8a7b173a230c4498595028201e403b807b060229cc52f87730e5a296c31287c68603017c53d8a670016169c18087071d6247925c0ca870b2a02d4244805f14f6002c3db83430dfa2a0c315876714be22545c08809101613b47ad8a7e94bf137c03d8a7309aa297a396c00b11261cb252fc7670b2a002c61f8a7f112633ec39c4a33816a016426f84a8873b1eec0954141816a122402f8a7b001601ec315814114be301c545812b0f6e318c6b4839d150e16543b387bb150613b463c8a73097a29fc4198bb10b5228ca63cc8950b4e22421cec141073a297a631cc07151618ac05a848918b747c4537414182822a2c603c05f14f618ac05a8489001639445fd89d708ae1bf45c08a871012165427684b306862a0c4058c0394fe224c39c4bfb8cda342437c9286973b1be4537866d016a12246de4b818f6e115c6be8a868283026c04c812b0f6e050454388eb206d050609587b70c5602d424484df001601ec02c85950f761d9c54184ed028220243d684a90a5616a471f861514fe12f45398d091e2518566eb8bb0828304ac0a088a91c45050609587bb15061d9c3e887cf0b2a18ac22280b50912214c30a83f50d0a46fc36c8a6f030a0cdc1c7814114c518563b385950c5602d424484ed0ad212cc27a8a17011601e403b89d900f6246468e8b9712d21854489915905fe1a9c35581b7074240d412a8a7714e60d9c52b85ad14c6044c60d461589661d9c02f8a7b00160bcc1658a5b0e2e29fc3b9889317f514ee05e8338867f0e7c65640b5816a017c53d800b00ae016438287b708ae0d0c54388030ece14ec53f833f1ce2))))) (q (q (q (ReplayFast.packedGroup 6 0xf9c1f68a8b1c82230a02bc05900be29ec05a8a6b00aa1d143bd8a870ee229fc3bf8a5b05fa04cc12c800b00ae025453784a510dd025602f8a7b016a29ac02a80590e8a1dec543877114fe1dfc52d82fd026609640058057012a14144374095813229cc2da805f14f602d453580550c2e225c02c81330ef62a1c3bf877114fe296c04b80952442026c05d815d01de0dbc6da85e723b6389c404848922de1b0c2dc409b94e6017c53d80b514d6185c3b8809b012a16f424480f10a1d026602c805f14f602d453580550e8a1dec543877114fe1dfc52d82fd026609640058097012a015c11d81130c6e29bc0ae8623017616f4244886e80ab016403d807900ee04cc3e3839f00a9022e44b889080ab01ec03c807702661f1c04c833500aa225c0454055811601e4193800b0be62a2c44883e700be29ec02b8055174e17dc6dc90a70545026602f8a7b016a29ac00581f70e12129453784890c4616e4005805f14f607dc384807b00f201dc05a8a6b094a29bc3378a770116305c44b929c811717cc5458059088a01ec03c807702661f1c05a8a6b00be29ec0058099012e025453183890256182c1408a6f207a05a4093863714e634a4181848909ee16f476d80bb0cda19f41a187070f6e115c543808b06660da436286cd1b6a03bc0ad83c10512088c841844b10aa21443a7880918050da602c8ee52206116a045c07b00f201dc09987c700b20e24694903d142e026404a808b13b20cd41f488f7203e296c1448223210610842248ee516e10d0e03d807900ee04cc3e3805f14f607dc3818614860701ec03c807702661f1c5318059071204ac30580b514d60a0453781690c6e29cc694903d00be29ec0058a170136025404589d90e121c1428881f70f6e115c25983350bea2a1c2f183e90cfa407c35486c522062dc421084588503016403d807900ee04cc3e38a63071204ac30585f3151602d4535805f14f6002c252845d0df21c2425981f71c9243a419c416980b204cc52b807b00f201dc3e38a63071204ac305805f14f6002c0648def03ee367c384412b80f601e403b81330f8e298c2f98a8b016a29ac02f8a7b0136025428b85151322122453786230256134453986e502463a12095c05f14f602d453589910136025428b848901da298c02c807b00f201dc09987c7071214542228099012e137451183c31c8e057405d833903ee386a076c05900f601e403b81330f8e29bc3118445078216f491080ec80b3299c03d807900ee04cc3e380b514d6017c53d800b00ae01640b48a5b0efe04ac53784a51322117431c83690e12182c2598a5708ae0d0c0fb83a310061be472485db11d202ec650412b82d2296c533812b15163004533805f14f602d4535816914b61dfc0958a8b0c4601ec03c807702661f1c0058099012a0a04336830303ee0a3c38483bf09121c6452b430380f601e403b81330f8e0cd41f388e9117d0a060958a8b0502298c1d988f28503017c53d80b514d61dfc311807b00f201dc09987c70016026404a828103ee0a3c38483bf09123a5c52b428180f601e403b81330f8e02d45358099012e189419c833514ae02ec1f383bf1e7a3a8423a412b8c46017c53d80b514d61dfc03d807900ee04cc3e38099012e0254095867f0f6e0c0c4ba8a631506295c1df828f051a07dc111833901760a0479e4a8380f601e403b81330f8e017c53d80c91bde16fc0fb84890e19288e02f8a7b016a29ac3bf8099012a01e44f0c24d051925d603d807900ee04cc3e3805f14f602d4535877f013202541d98b9925750c0e33f807b00f201dc09987c70b6a188c02f8a7b016a29ac3bf809b013202541c3838f07460a345318a570482488431b80f11a1505a618181690be62a2a312c07b00f201dc0998def0f8d17ce09587b706d229bc33f862300be29ec005839d9c761c121b4c0b514d6017c53d800b18ed05a60b48a6686831aa42f1430380be29ec05a8a6b0ef62a1c03d807900ee04cc3e383a10ee229fc533836906820c0c531434180be29ec05a8a6b00f21dc41278431112e0ed452b8341151604ac3db8327073a11ac12383851ca6373a1cec05f14f602d4535807b00f201dc09987c7049e2f341f38dab14de12944f04341912e10c402f8a7b016a29ac3b8877b00f201ec72688e9068222ec46e834310810dde25285da86d3017c53d80b514d61dc41278079048e288c02f8a7b016a29ac3bd8a8700f601e403b81330f8e0e843b88a7f06071d1450b808b045a0d941b081b51e9e37b2125c67f1bc504ce099830314b6092c1d38a66849704cc125830382660e1c05a8a6b00be29ec04c8095042a1dfc147424b94b60e5c9378a62826704cc533836900be29ec05a8a6b012e02541ce87450efe1dec3b88a5b150e29fc125823b16c629bc6638a8b24de298c116830314ae18dc1dd828102c50c0e6f6812b0fa219fc50b808b13b2204440988450d9e1b640d881dd0605092e539813314ce0e7402f8a7b016a29ac3b88a7f0efe296c9378a63045a0ddc1dd824a8bd70eb47c5439d873a04cc533805f14f602d4535800b0136026404b809500ae01642f585170e0a115c1a18803198e104c37c88e90c7a0eec23f45eb873a29cc0998a670bd6331c3128a8a8bd7017c53d80b514d61294244805500b22fec34f439d801635a41ce889511210e762f584890476) (ReplayFast.packedGroup 6 0x411647788da9b2b188c6ca5037808e18ec0b0502b8bc62c6a80dd0b9223d404e1da8c70a0133b3c46e882f17f522e645c835501be3182303c24111360e02300c6010c0d21d643a886b058d3fe6208840f00cd3f9e7f386649fe316a46798fe78cc605d429380669fc316c44e1491f8816247a7efcfdd15260e545484fdd87520e6456a4fdb95420ea457a47f599e21fd47e8c8bd11761a5c74b4fcb8ed221327ddc2fd220d3eb645f88bb0feb1fd474b4fab8086143a7d2c83f11b93d267d2841908363d227d2c88f06b23e942e38c4311853e9e2d385ab14313e9644780e506b13e8e4508b229f3f0f747cec3e3087e05f27c8c40107fe019a7c5c77101293e06445870b094e17147bfc8c31eeb103420580669eb722fc45d840d1885317e3bf8c5e9e93222c0338c431f493c9e4738f259df633c4790c40b1a893c4e4508b189e13228c58f4efb91ce3a82777c43b12ee23941c283b71f0d38361a98e0d06b139d61588e7492470ab44914eed91ba237c1728583001d14de06b85369dcf3b2c55a8757165d3b2e3a48763156d3afe59a87631579002e00591ca9d73002c8fd4eb580164892759c00b24793a8600591bc801b002c0064e9780163eb2621c00b18851fa600587e896cf002c5b34e9580163eaa748c00b1f4d32c60058cb0988f002c623438380160e0a745c00b1f453a1e0058f489d0b002c7904e8380163b9a73dc00b1d69003e005800e9a8b002c6a247ff80161ffa5cfc00b173d2eb60058bac9ccf002c75f4cf1801633c2630c00b18c130f60058c3c882b002c20a4c278016309a66cc00b19b12e960058ba497db002c5f64bf180162fc2021c00b00850116005804497d7002c5f540678016019a5bfc00b16fd2e8e0058ba29ccb1d2410486eb05620cd2730c7751056397e267873c9ca3002c50b800f006a1cf2724c7490dd1376e1db8dda9c8f1f7c3d84e4180161a4434680669c7f16ac0184e2f81c606740cf9163111e175a715c61b1cc9389e160821e9c430edc7fc4e1780163eb445e8e1585860d62700c5f5172d37ee46e8a230709200e0058d451005378644585570ab2176a6eec00b042a45c438485572449375e44288871a9d373e2d7811c9b9b002c91d4dc98d9e43c488b4dbf91422aca6dec00b16fe1eba6ddc5ff0c1218dc08e4db98016103420583cf00ce2e94293866694b7002c44d83810e7e296c39d4daf9b56180c2d385af01d136ae053811c9b5310f41ee82e511c92f860e78be09b3b12ec2c584f29ab30ba412247a18d1a19a23cec00b1ac219b46b48d7f0fca22e45bf87ed0332068c1918d5907c60d643d0879d03ee086c1dc83bd04d209ec3ef87e50f6e36745a388930e7536766ce88950dd62bc45928a9d1b47390c58d4d9d91b61a843758af11b37383c54e4d978016003c2334d85864a3a6a6bfc409117935e644288d50f5935c61ca8e689adf24ac49a4d6980161a4c34a8fad16cd358600591bb11753566005840916ce22fc0d183549a9f002c25290790e0a1c247bc85590586019a6a5c22d230d35262bc852a981b1de46064d4182320e1269cc32b138d34de41f88e49a5734345654d198ede1cea68ac6270ec23a2a688c7710e75342e0ba83e29a1313342ff4a2f8f0228ba682ca8702c5340e1cc8abe99ff228c5674cfd982239a267dc20b046e25544a54cdf845a08cc1054cdd87de0bec229418987e2062445845918b22125c2764cdb9a3a47d44894cd7808218f2664c89f159d32f641788da995b1d843744117822e01f2650c1cb0171321e3d4866a8213042403e4c6b83b2435a632c2430e75318e04e8b9098b70b041ee474b897a1d2c38a4c2d8a9614b260dc60d0d461b3a60bc0610d3d301e00588df14b6236a601cb030c431d7424c86211a6d30063a58747160d2fee005800f00612f365888acd15e6358c54f4ba795a241bc5664b9d821a03ac0b24b99970219ac33181990aa21a7a5c0c5710a8e16825b1ccf516bf19ac33181990aaa1a7a545c23d06f92a1e0f581ed033601040b04a838342107253fc44114e529ee35e883911b529ce41d88dc94df0bac4204a6b87122f12533c00b001e2732531c7b70f5a3df252dc1cb17d5295e020828e945f01041464a2385d2285e0058f9c93d3002c35f800f232600cc01883848faf0ccc3eb49d98f923d7a4c8c38d178925d63a38d54921b1f148c6423b865208ea3a0c00b032a019a39ec7410e791f5e00b87d691ef3f5c7e548f38eba35f2044c0190111218600c890c8df31d5c6f646e5805a4602312c02b2011185604790b48bef281c80945f587363ae22f9c7f11cc111763af902a88af188480d436f8e9a28ba1b4c74d21310d0e44a8c6a860720b48db4281805a456212cc89920a508ee44e8f7482d320cc4f44133876647aa095c32722c903c62bc84d681db1bdc78040b5815e456a04dc6df13950266005800f1385025e005800f14290256664807680f7002c41e8bed00b21cfa03cc0af10c101de005800f1d49017e06b80b880b3002c6324057807a099202ac62323e1002e02c8445026602d4535805f14f6002c02a87450efe1dec3b88a5b1f822a1c53f82fd04b2015c531822d04ba07dc3858489094a1414076405780b2017c53d80b514d601543a2877b150e1dc453f877f14b60bf403d807900ee04cc3e38259112e015c52b8a430876)) (q (ReplayFast.packedGroup 6 0x4ca40b4877f013228ec4dc51079b9a0d623d2d34126161e9421e93050b52397424488d111b21ae499f93250a4e440428288bb14ce26fc20f91070bad1e969a085a9178e198c4df91011cba2f1c03f8081261633cc1e788c314ce14147f8829f0b52198c2448745268622143d288db0e8a45b437687c903ee21d4008534389121ebc4118e399c7200429a0ce5d19ea4cf446c933f8f5a1ec444583db0cd14cf6331866711160f6c3d952d7801e3c4435a8b4323e132d62d88cb5001d44fe78889cd14be2862883c00f0e8a1bb437487c9002221fc3c082ef1372081c3e3925301ca27140339107227e025a72ece5d1176230c205840d00ce152446892d69cbb3974897817b26694cee5e393310cc54ce67ac807ea60b003c2bd8f598b623d6272ed305091210f472e843d260a2f1c9989319266f3ed453349df960a2ae459b8b1f13be2a82994c54909514c063019329260111465fd8450a0db41b45584e5d8d721ad40078a6721f6297c78849df897a3972001c00313bd4cd67da89cca66747c47885305810a3d449825189845a4622998c0811ea14cbe1908356a65b0e3c19b532b95ce2b4c591899115494ca608c8034a64f0ef41aa53258a06153c2cf5323801e0042990c9cb137e32cc008531f801e299c90dc9cb243626fa98ec22d17252d665a48b58a6370c8466553198d72198c98bc5b101014c560578030a62716c403f5311960a189c58944b18a06153c258530f89f212b2986caf107da2b2a985c1cf038e33ca984c2fd15e13df67be8b35167e1ee45a0530785d60b8c3d75305839e071c33353038a0a175a980c5ad113a17fa97fc16102c6066c07552fd90161be2822c8970862411297dc5ad1ced4be61d68352a5ef2c146838b1ea5eb19fc58752f38dda3e3c56792f1840e2ae2977c3bb22c54bb657a910515414bae3768b34a5d32cd459d8abd1d462b4a973c4bd163d4b9659c84bd160d4b8e55d8b3322862b42970c311058d4b7e5a08b3f258a2cd296ec35306b20ef407452db961e2c4c6598b14a5b32c6c5908cb3163d4b5e33392d5879e230a969cb4116462c2459d8c3f167d4b465768af715d22bcc61f8af4a59f2b345638ad1159e30fc5614edf95ae2b945718edf15c14b2e6648ad2a5934b0c7be92c7913e1ba45984c69912631a2961cb41167e32cc59a52c195a22b3c6598acaa57b103403352bb870e0e3c1c09192a573226430252ad912e067c0d192ad001e00bc5fd860b02ba18bc84e52ad801e464c0d181a5255a06640cf866d00c205fc031802512fe27440178035142e2fec4448eb907c6107c1518169112a10ac04c8a19012e0dcc3488f1106c60d845e28bc301fe04041198235138a26e4372815b0bc60ef435487c7135e418295acb7506c14ab64448387071e0d544e352a98d664a9e0bd8080a53b019c2938e7a9a173734685529b839607141f25299838a02bc092528d8e921c5a945c77b18ed4a2619583e4a50f08541dc835aa50b075c36981b702714a0e11588170e2d49fe185842d08f9415e20c87f7117935ae1918d6a981708b438b856b20ae0d941b08cab098e06d4605512f8b5244bc7a88668a4fb1a3c2d48e8b11761f946218197034244bc3348f510bb549d643f887905b20acc3be8318a4e715547fc526f91220c9401a5263911a0d5a930c6db0e721d0c3b9824497431b7c4198ba0a4bb3e9c31a9252a49308441ad523d9cee180c269811117f548ee0ef81e1249125ee4bd8426a463061430a522d81c648fa635cc6b08b148963a1873d0db61e2a910c6db0ee61cea7fdc3a71ff5417e268905ea3f70b9c12251eb99ea14428e5c6bf2395273e5bb89cf0d7e1af45fd51e580622d928edc8e70fe9474e08680b8a3971af450b51c98ec645963e08e069f171b6c7c5512982160f2287fc6db0ee2353a82cc59522dd39660e4832707ca2f8415b82a2941b396435f86bd141a23444668d4113d2223403b4d418d7e1af46a0824320b2223401a8742a0b3090c8ad4d418652003c1218d40941b396435e86bf141a0464194800f088237ea506cd331cb21ad435e86bf0d42202441f8829106623645f68a2313d21f1c4dc8011111a28344e5873f242226fc3b889c91c4616543368f6d109a41645334e59a1fe459472c50ffa2524724220844321fd4726894832911ca1cd46a05165a39223948b280350c12223c0198384a393110422188cf010200c486f51bf87d6116a20bc9d7117e105c62151bd82260ed41bd401f9062007a684c6331a1146ee11e8384a36f08045c8519b8bb23de40735187847a0dea8c1c5db0286174a72fc7791cbd458689486bf22c14606314913a9cbf20f472f4b8d8ef209042688c0d16f21cf4445915b22ca2e328bcc8292461459608d904ea2c344a435e800ea2b70e146a080308be3110c2f8515987da1152487c6db121d454e6048914a28f10a41ef512b833607a217bc92305ee0992894c1190b5e182288fc0bb026d446e4a78914a22f1afc08d87350c1216bc03e5111905223ac470510386420ebc77b50ff89a6003c01a50fd8cde383a87dc00f143143a619083af0c0d437e72880770e46222c30450cd882207a285ec8ef11bd42d60d180e8a1330a3414582bb063941be41c88e4a0cb0c841d78a8aa0c72c2444f8b049d030eac740505f8ef21cf2829c63f0bad413e41e883f17f5) (q (ReplayFast.packedGroup 6 0x3bbe4e1808100fe272401993b5278a208c87d88851de203e47778a00a7870c8c6e6806707ba0a7c9e389be9d0f3b7419186f30e02129c7438dcd27853b7624493c906461d1425284a71b9a019c1ee829f139227344e18011139616544058edca7870f7414f9334a6670874999855519c2338c6e687710ef631640bd93c2a79b27244e1801114324f2e61f89caa78319fc5895333990208749e08f5909123c4403f808100fa188c99953c980fe02049d6c07d26e94d769ae838507624eb29e3c9cb1f1e27328afc89f166d34c619183fd22be34c29e2c82325394f0e38083230efe128c6e6910707ba31640ba8741269a0a7c4dc89cb1386004497e8a00a7830c8c2a48cf51b9a1c041ee8c59220e05ec3a0829f26614eb69d6811ea77f090c1be47a9a5ca2c8218fc65111ca4d9c41d87a9063e0b1a9ded3b916214e269c48b22a77719fc5a053b98cfe2cea9dbd3551e214ed644a92fb1e5a160426b53b3821e2fea976c1b516e118c697686310c3e2bf29d8cb3f23e22c4a9d7ca1717f60dea9d6c1cd038a199a9d5d2750f5d4ea607085d6a14314a48504307860e0b1a9d3c321075e0d4a973cb37160a3fcc97384eca74b199433486b91ea14e8e02283c305094e8658e8dad153d4e7e58f8dad15410aae42982ab10994e765798805156d4e6e5588b21100a2bb29cccb4116762c8c73e8b08a72f2b5c5728ae115c630fc56d5395904623829c9c00f21f602649c8cb83139138067008b70a71f2b5c6838ae0a6674ccc533538d96222c2c9348afaa7172cec5918ef1161127f60d089fca71319fc5854e059c0a198a96bc6b925ae27329c3c47708f60efc78f53859ea24d9c35c88e0a237446c10553838b7a06342dc5309a6122ad29c0c0a700614dfe1e38a4ea6fb0ee41ab537b8f5a0b943d95379871e0e8c548429d90760a72996cadf265a2b2a9bac00f26e94dde03f937594ce02644df937380221f2472453719a3605841df81eaa6df0ca403e536da6da3a364498e8ca6db1b7c51b801d0d7623340b488930f5e0b8403b536b907e08fc3a1536984220d4a9b3c57d1ea144a61c2837d225200c208cc11900614d965918b3b1a0e2c229b1c88f110e0e141be83b121514d76018837ea5db2a6430d8a949f5f2b7c7d786e8a5d3440425585550cc54b6e1038ad2a58f1a3c6705131861e21fa76fc6b90d764c7a71ccc8b0101329e96d8edb25b12d6644c85fe93bf2b7c1c78aca8cb70c9c92a4655853e1eca26cc77d0f0212aa1c6c89911220cac74d4283966e2ae45e18ae2843b196c32a868f0ba21a448348555083e10f421d842b087e07ac10e8701094a441c1c687730efa1694477850709b20a0c133800f012e2fec3e38a67005e329a141c9df008a0a0c96992cf02be3b7c5ac8e3693bf4b4c9678edf16b20d8c1b080ef044605741e1828505de227c97645078d6a4bec5f58e6e871b195410e84a50e021bcc215843d0cb639042d4838d26ba1e221c6c65b0caa08743798e4126ca10ec32d90690caa10fc10e86f3094a011c215869103d617442aa8701220e0f040b2838d1f0a1a3c3b7843b083e12243a289df113e4caa1c6c5a9112a1ad463c8ced0c05087632d865508561a4421f81eb087610f4720868f0ba216a48348555083e12243a291310956141c28192fb1c720b0415a92e9258e087413d92c902ca099c84e80970f8e299c8c9838d03c24562963c2b505820c8c10892c6a5d31e049748323258f0d541f183c72532346a71cc43b087e10ac21e841f0e8a441c96392e926c61de4964829f049a099c5fd8a6702ba38e2133c6b91072099a71cc88d07860a146a983e302f638e29b1c88d0e8a1e145d892c8a5d31d143ba878125d23f049b1829f10461ec4294800f013226e45e19192a58f10fc215843b087a107c3a2936725920a7c3d78839012e2fec3e38a67194f0fb40ae8ca6a5874b1c961535d863e4d742e153678e8a1dd43c092e926c64d9614f88230f5d4d8e7e092f315be2cbc5e18ab4a5f71ad497d51078646441a9b0d36121f54d6e1ed866aa69f072c5fd5347a55a299a9a2cba508163a2a32ac65b19c2338c3bd877f0ee2141c38086f320d215542448745269e4d1c21e842b063e4d6c9b1843b0caa0f049a25363974a36e414f82c6a68b2d0c21f842b087619b420f869f033e49649a253619db63c429afc89f15e94d761eb83cb058d4d1e21d8b430cda4d1a9a7c6b5269d41a62e59068a6b7194446c87aca6ab3b6c50c4ca7994e427232ac41f26aa4d6c447865526961eb43d9869f00ce233c15b8c12a6b730d4448832526b3270c4dc8a0126af0e5c5e153559112232c9a58d690d3d4d4e448832500f930d644b8c34a6a302c4018534f99c641a427c92fa9b0b22246c252d780fe4b5a9a6c35906a60ec4074534b834606941ac532f875e4cba9a4cff9250d4d1e24485b916262c545888aaf263a2b6220ac8e908294d162dc8b15155e2a5c7dd8aeaa6870ec49974e399c7226fa9a0c55509554cf67fc8354a437003c90d530b865202028b6c617164539762dc8b0e8f4b2c5c76d8b228cb739743d286f30cb616a48b688d911ae1ebc1eb8890a2db16a47f88cf3053e0f643d788d5124d196e3d286f31cba45b446c88d7267e1ebc32d83d7124d45b621f842b087639743d286f3260e107c5e3933d010200cc01a8a151402) (ReplayFast.packedGroup 6 0x4b262448d91259214149db52c980fa4d82879cd4704ce155487950bd955e08b456c50a19db62c4a751d10706460ad48504d4784ce1a3c1828555043a12243a292e71a8e4b243478e41217a22348ba817b2791351e10e8305210a099c2aa92e70912351c26c8ea31d714b9e133868f0b960c142aa821d09121d1437984a5276a2d3c9eb90bd2732227c97350bd8d1e390414f86550cb23ae49ba90bca7af099c252821d0b964ed41828555210a1df444b8eb902f626e45008a19139246244e153d5a72243ea9e9c62b16094ede01a80310c014eae335917506564cc2751c17b1d454dd67c883e0a6ab2abc5898b0f24222b1296bc2e505c2274a5f1c40b17c541a6190934c8c9f2d0c3d2889f276112be0ae83c6860b099c329864f0aaa19b410e848920d23ae49ba84af258e1a3c182832b1e223a6c9aa44af8aaa194c75c864f09124eac2578305065601f496b53ab8ca639048ba832b26694dde8c48a18a6eb099c2aa821d0ca63ae483486510c9e19b42449375111a0cac3d98e9b053e39049db53758aaa194c75c864f07ca0c1414f8e4119c10c1e7c8830700cd4dae5828ab91d022a82992c62b15f53e964498fa4a163226c8585311958a081c55750b791264daa850cdcd07b90c1e14d83069dd708f41764e7d960a2cdc58f93111a0d1ea62ba858310fd0f4e3dc87a8860b1bcc44842679dd60f4c133821d09120c1473e90a126ee4c9474e8f590cd242dc03f808107aa1ec446688bb26e94c9624493250a923dd451b93c8a6ef0f4c73e90a1043a3bac182848926ee3a744618f5927914dde1e98e7d21423bac182848926ee3d643d688cd11824f229bbc3d31cfa428410e83050912197c46183df06564f22990c9f114013a76446865f1d39428673e83050d423bac1e98267043a12243a290a109b21e0403180650a923d6485b8033006227444bf807f138627244df8081278a2214446838514021ad487d8b4f097a3bc48778ed909da162c5ed50a187a639f41828eeb1a8e122451b8ea29cfb0c1477583d309121d14850877d0efe1ad451b8a19169e270c0088e7d1391428637983051dd60f4c85093210ef6208c35a8a370f5a28644e189b91392197c25e8c6d1a962802990ceeb2142429c18283d309121e242529320a1430c1477590a126ed4c96334929d87aa1eca850c2670de6428441187af264a0f4414f8927253a232420093aaa6ef0c1477583d309121e2425284a31eea4c8635d92d7146f1aec195817b246e4c12182ceeb07a6099c2448bc70cc6199451b85490a5205e4182932109b24dda990c3051a8e0f4c2448bc71d47271c4df89c31d4626e2904c82324110c1677582671fce0a7c33281790cc614a45e383d3043a1d1437987010f5e2024990877f26524f541ee82c711120c1422889c327a627229eac6630a5219940bc8fe7053e1ebc4048bc717ce01fc04c89c918f24f4e5c18a18a6433bac1338fe7053e28dc5e383d30912273499084a500aa3c42990c6f30f5e208c3c452f7863221fa900d2f7166d44c641888eb22613bae1339201267640947ac8eeb00fe12243a28d8d1dbd3bae99d90251eb23baa900c267267640947ac89cb26423bec900536d806200cc1c3838f06f62802990c26726760f4c24493a50d761ad40bd8175143200444e189cb187e272425284a325ae3b740334a3784ce3b747f343d3946e0f4a743c32b112128de51b821d11264db441984f91e5a13521e9cd470e8a0f4c74387750eee44047ac9320a75b1bb437487c125b54dee5988acf15722b8c10389f0a64312242584e8787a63a1c897817b1dd54c3e2bf85830e853a1e1e9848919ea3d6499043d384ce1bcc3b787730ee23a1c1e9912e9dbb102c46143d382f6224c2e183d31186272475280111372272c4e688090f7616547e54e878ee2099c379848926523d6433490b70cc6170c1e988c325ad12b657292111551099e2d885a91a8e12243a28e87095a099c3c084b084cf099c46188bb0b523a1c67a888b261e1eb43d988cd1db94c3e74385b11dd7122499042679d0e099c6a38eeaa5b74b6c55e4eeb8b5212b43c085b109121d14258c9c71dd626fa133d3d30b523a1c98784b10e8a16a467a85b1111612249ea937b04ce4eb29eac48925914f4e74385a91a8e12b43bc8775261e16c410e936d27a3271c4df93cf802226e49e5d21113954f0e59a8abd2777450c5694e878b5a16a474385050c753ee67dc8b22a71f4eec58a4edd87aa199a743cedd0b5a16c42d48e86a6674f2c0084edd9186100c2d48d470b623b74254806301d616b42448b43005e3c444e3803100fa16f406481eb02ba271289fd38f15b53b762d484a31efe16b42d88e87891244fa402cb3d15ea201455c4d47843a0c8c9998e870aaa17447208dcd1a8e441a743cc81266616a419184891d0e14142e78edd22024ba47ac93c317624cd29e3c32307fa4bba9e1c6a10e8a1e1c19189bf139a270c37681f726fa23ec7248a15138a22a47074edd8e02129c8834e87a66616a42eb80e5043a32047438edd0e8a03749e19101216e122401a807f139a02049b6921aa7870c8c24484a11b9a019c1ee8c59053e0a6c0bc89cd0102486a76ec3230de6170a743d3330b52175c06e80e524a63204191821d09121d1476e8e87278601942a484a1216e198c3c386a1137e27344e28f8f1396)))) (q (q (ReplayFast.packedGroup 6 0xc8c6858066a84f1014189829f04220b1aa12d08128471b3c5cb855f13425062a10c29f1749507e0bc91750e01507619593989b1f014c5cb89a516e2165c6c7541ba0521272a0ccb710b2e076436a4ff19c823fc2981ce410b524c140729302a82f18bc52a54158fc2149c2ce84a10d1a156aa09c08f01221162a04ce41053e50243d85411801e26e2a07d143074e0cd42fa908d07d6150480a540d8abe1c52a05c66d174a16ec36986cf054a49daa04c65907c5501e3ef85270b3a1a4c2ad54058a4e16742ad52bda7f6247c95e54039d2e230aa00cc0b1acd4ffe7eb862314d94fe67fc832327f22dea9fecdcd06464fee1ef93f987ba05d49f853f783c218bc95786d90a7239229fac5970db14fce58b849b0f4a150e2a186e8a7e30a7c03353ef805a00ac38d53ed974a3f9a77fc5270ab505b60b68efe9bef1d142448df7063d40fe5cb88ff207e2dc29f5c2b504354fa60048227098e1c6a9f2c49b0fa61ba29f1c1df0db1159e2b3845e8a3b18bc09d4485890a14729f0c3a10fb226c448c80cb06714f768ec8639215d4f6e0299029131612729ebc0ef02714ebe1d383a915194e4606e91d8a7172cf46be8b0496c318e45b04e91842a1b74748870aa6ef042c018535d8c162d0c7b88b618b522d8227ec60909fa180a9a6cac3071e2b5a990cac5071e2b62982c5a901ca4f5a903c6fd063d3ba67c88ee88f471e8c1f1514787fe0ae41ee4ee9864e451a380ce4119e51bd644290850ef61ad435082830dea2234445877d0e02481c98f930526423ba41f2532182f6197c019935ca60b01848ba840502f64d32903d0850d6a1a8451986530ca2373420283e50f423ba615182e1070a03bc73e889f27151c0635a86a10e0205ec8ba9207263e3ba2133c2671611481e7208ee9a7d239f2380c6bb0d72481a141c77d0e02107c21d842b0505338621f843b087a003c8f642838de63f041414c35845a0d9a380c8850ef61df43a290850d721aec35a870111d63b3c46e8099001e3382380c88d0e0205ec8ba83df083a018c0d28bcd8a5a3d62380c88d110a01fc38087a88caf39f45e693e5113e4f9a133c67f15f5092632b877b0efa092421e843b087e099c330d305178d099e04087a8849308743858249042e0c8c32b82671b9a0ff41a48ee910e6156c33083e505464c4c44888c90cc919866e6852302f605e43308c3526413ba69bb83e505463ba498985470cd14dde0bd817901024c8444b8ecf275d4c863bd877d240f01fc3d4d193013226e45fd89c9006a2d949bb42678646322c1ee817b27c1092610e870b0efa08643be8a3f03ee1dec15d82c1250204ac124808123da099c9ed87a90392233447582ed0782025c3e38a6707da4c828f6c41f087a10fc8c9809926ae26e23d4ca3f25021d1413383dd27b6072444487a90d6a3b3c46e809919c343ec40493908507227c1414cbd8d7232f2519c3df0ca6421232bc77b0efa08743a2870b03ee481c42f93dd0646085c72093e3069e0d246708657119610f421d843f112216b42d88fe1262e47b44e48031143240dc8c2909c8caf0c8c1f286530cae239461a8895253240dc51993e9913e4f9459d93e7961212f45914a3394662cda9f2c89f16762af45848d4b15cd338619183d505464c4c44888c919c14f8e1918c8b02f6195c44888cb07ba4f8603f82a2a40f0874385877d0e8a4f7410b93e11b9a0ff42a88ee927c610f421d843f063221fc404882f232602640079206a7c70c8c3be874507ca05ec32981790cae238461a8809106220bc8c989b91bda02629f0c323191605d4329865700ce22442a893e1087a10ac46a92f6a7c30f74470883105454f763be82190efa28fc160928102564f749efc41f26b14f7651f82670ca64f6e1ee888921094f6651f87aea68b4d1445d5321810201f403f89c7275e4c82940c32b25014f5e72085daa76b0c8c0bd8ce1178d4eae59f8bd916814e660bd8bc722ea0f7c3358e41034a152c34f536b8b5239042ed8e5b0ba52f365e68b3a84cf28fc1338218a42b003c87d861b139147761939214904f209c8ee4c5b98b60862992c0f10c1120962948824a63f174c2ed80e30c7d4b9e19185a902f62f1c06e8ce10d1a085c88352c9a2ea390293ac1f9044e07d260bc065182d43ce31193249dd33ba493a4d4780621822670c66b0a963734645cc5907c60b8c1514a3395722b8c116936a8e0300cc89446f396762af457c8ae714662b4a254c2c108390c16645803484cf0b041f0421d84ce0874963831f043a099c34784a8843b087418f83051d1a224c4729367107a34dc13386f309121d1467085a90cd605e498f46f3843a0c7c1828e8d112623949b3883d1a6e099c3b885551b22338c2d4866b0c9f05e499b44a98aaa1dc42544225844a412a18fcd47063e338413344f995622c746f68ada863f43cc38086f304ce08743278ba5082a102c973877f09f2247c32a8889063d13e610e82670c9e2e945df83052756196427c4bbf911e195c8ba44f9a5ce193c8798d47060a0874335817b09f2222447280810a0701fc42044f98a0613e41338ba508161bcc18285550cda08745df83dd0b0a0a6c9644c878b2a2bea327cd47060a099c2aa821d09124b9c28284f925f6193c34f8175034a276c75c83df11ca223c643464f8cda193a973cd4719c6099a850d0a1163d) (ReplayFast.packedGroup 6 0x23449db8661139a4c16a159304a76f19b479f93610b620cac7538890a6c34c144e64ea7911605ec7539280a60b25fc4e38f11142a00944e89148a607208c4218745053e1ebc3d88529138a10f421f87c70132003c533809727de25fc78889d128564522328c6511f13208c21588c5186a221444487ad278a149c20093fa94672e946c64651986a1e1c10e865111ce501c5d294448ca323ec61a88230ca23bbc0ba8f89260a1ae45199305146e1aec35c8fc110464c0c46883e7267e0a843e389b91bce26fa99fc7af111a0f92981c823260a1ae435d8a3711a232341508a670f8e025c4dc89bf040e0cfa7c4c823110a221c44a8825104e199418c86a10d7628dc464887f14ce2d0ca158fee8ca3208c79f93030ca232f4519cce111b9194698188230ca2018c29393c50f62222c446948514651946981806702ea4c14468865127f622347c45305a10a338429493170cd54c0e4118885111220943d68ce10a964fea797c061104622146de82b71b1530d6411829f0f5e1ec42948ce1138b221474e908491f723ec2d489c5175a1f8c3f086911e5d271647d821d138a30d48e9c061260930d661a80650d1a3bba61ad42700cd271647d8787282a271451dd30300cd271647d8787043a50544118b6106464ff46e6946d2812107c21d8a011372439c7d889c31432271407c8c3491f723ec3f091d314754bd64448354a3a710ac9fe4a3b904623ec4358e0516861f843f18bad14761e044118323080e05d49fe92371dfe221c46b942f1fcd3bfe21f8e0511b632f43508eb5801e43eca1f8098947728ec47d4e058d6a39ba6b4c493280128ee3f087e3175a0c8c203817518da086c75a835901be0f1a47dca3b11f610ac46293f9110a221c2938e0499fb4bd459a4a3b91f635a44118745064628ec031840702ea4ff491b8c6d083e10fc99f86610a52273478889c3004a27444bf8a15137e00c401a8a012856188c5b2839514324d842498cfc947723ec777942714753bbe10e8823278a019c44285271dfe4cfc43988dc947723ec10e8787280a019c1918065053e1014a3693fb0256270c50a89b91402107c51d48fb9ad2208c47d88eb1b8310ac470865316f535a64738d6891f723ec8e9878706464edc6e086411ddd4ede191806303320694a1493fb246e20948f84dc1982e208c9e28dc1110a3b3c46e8cbd23e33c4421f800ea3a723ec60b87810646086c8e991f1269637029ccc00f1e2137061918c1710464f1434f88851116149c78887b1290a03540bd939901720a8484d86bb17f523ee6e0878711f619049db5429834a2234a1753b786463bbc0d2942e9ddf305c3368823278a1a7c442888b0a4e1ec41508eef087e0f6ca42866b197a1a8484e8e0f012d3bbe9e288852136421435086bb213a003c77752f7821a00c247dc32311f6068c0d2932691f70c8c1de8c170cda208c9e2869f110a222c29385510f624bdc47d8353017603541e691df1e5a286297bc27904d609f443f8977290a421479686bb232218ec92c4dc19b82474e3c08c17043647c48e9806303320694a148c6d078d474e43987810086305c10e8823278a1a7c442888b0a4e1ec4a4290851e5a3e5c31e850e9b831e0460b8323043647c48e9934b0646305c9e2869f110a222c29389bf276e03540bd80b9163619ac0778dc0a3e30c8c9a58c1710464f1434f88850b3a3b3c97b51d38f02305c10d832309be0874411874526964f1434f88851116149c3d882a1048e474c9db94852136421435086bb1fae299c007809717f643ec4dc83852326178c04c8c8923e200941d38481181530ae7eb8c2b06d230446e4548591a24d6a9dbc6b50c6e4edc08684fca3a70c8c305935d1d3603540bd91d2a90701041df863725fd520640987170596213aa3fc6e70b7951f61188716a8f723dc2f250f79026211487b8b70a8f325544898d29046d51d6a3a946aa8ef030c430546ba8d622eaa3acb7f0d2a2e8e5d188bea8e71bac43086e8a8e3188c54b546f8c5e2a3aa36c29f250151ae3498f75117951a6170824ca8cf18e42e9546596fe230aa31caf3073e2b32a30c32513f13cbe0ba8f2f1a151876347861ca8bf16842874d699ad23582a2ec5e709862dd41b2545b948e3fc2a2cc7c90cfe188c6aa85bb066622c2a2bc03f250949ce5ea835a8d131a243974d858c6e3614916944f24e64bbaa2ac19b033a0d52a29c17525b93c5e9328f16a8a318bc70781e10d061a1436b8b971342165c2b1940ca89f18e492953f59a3a2e5c48989a103b24fd2a0ccc8110d63a829f4cd1d172e095c4c68b911342506435593e8a89b205438a8569284940ee0e7903aa52f0b8c1ef4e6785360f720cbc68f19e24a5c45d8c611cce065c897d12f23b12fe60fb8bf8a89707dc19e4e878dc23a1aa24c4992289511e3d783d1118551167ba88c0a8872e9432886532883102c14f8655111a0f8aa1fcd071391386644e8e18a87b16a43c08317287a50dc31f83bf1f2211d40a891d8a87b1f8429387a10ab61ec41ea8873270d50ee049808d14e212f427954399f224feaa1bc5a90ba5509e3f19426a86b10141088d5ca8672f1c0308323080a084496e5431810214b2a17c1a3269609ec1aa481b87ce206aa16c03b09e933de59a8b3b161233dc58b542b8cfe3c42650c32b27323284007542980ce37340d1835a9a17)) (q (ReplayFast.packedGroup 6 0x210c3a28f1716864ffc46b84df0f023f04975889f14262cec59a8af9162e2b4c59193f3157a4eb4744890d182216dc6e452eb967e2b3c5248a0b15ea2c4c3d1914891af39f49ea82672712227c46b4f17860a1ad435088e70ca21d142da934f09be1e0478b8e0699fb33f47034f1789be16d47348fc10d6a1a8444f8a1315122be45698b23157a4b6c486861722864bac3e19029093a262c02983eb21e20cf2703cfc116622cdc59f8acf1502282c55c8b1f25e60da470382070c2e40a43e98f16a69f2d3c529d20110bf227c9b244fd902a2f6c38d430591ce217c328874520860c1426f8781269e294c27e8d691cd21e0426f885f2086239c3a2889f142629445448b3b15f22c8c5738abd072a08b438d84c318154f06a098a649ad32cc459b8a811492282c57a8b1315722b8c3d190a1072a35a227ed0430b5a2f2c44a8f2d09fa10f45fd84cd1b764ede5e38c172769294e191878110be410c435821d11ce16a45b083c71f62294c9e0935d276e293a9e0d0431796225408e84fca69f1944473885f060a1e043a28d0aa3ef227c3794d0ba08633ce6798cfd9cd2227c59d8ad315ce2af46f6878f228533ce59f8acf0a372bd41f6937a860b217c473886b043a19443a28787060a146c679943319fa342c734907f8f4a30d69c4889f1869342e3d1907e99fb16b45e588951e5a1994331843d07b611442918d0a99e716a4679931e8a370c1442f904311ce194442187450a3643cc9ea87a319e64d1c67e4cf3978e16b45e588951e5a10f404084508f474f0459f451b91ce1d1442f9043060a2f1c32885a919e6198c0bc80f10f464d3c28d5043912e410a28dc8e716622cfc5678af5073e16cc28d47a3912a1e8c2ff904323ed0c1647386510cda0c1487993c520fd1e9644f8b17161212643d253c5a78a39a29ead3d5278a2cfc5678a811492282c57a914916254f565018a7914822cd45878af122922b2a9e2c89f162e369458443058f0e21ac10e885f11ce1944720868d054a0c145a7851b04223734a1a9107274e0e1c1de93b781764e4e992889f26c14e0e5788b1b15be0c0454e536195f22b9c591830115494c9653f8b1e8a372d3c47387450a36225c5a59325269f39a49a3c89f14262a2459d8b0915ce2c8c99fc4bd0e362e0c40a878f1c561ba42468bdaa64b2cdc58f8b0515c64c9425e871b06be38aa28dcb4f10be239c3a29043210a2d2c20f843d087e4c9428d8e69913e2cd228dc89f142629445448b3b15f22c245338ae715a62c8c25e924b0aba34a484182351cd2244c24684870a363472992cb37163e304498243058d1a39043488787179622547969043083e10f4182922d0422441c2e68dae860b16a444a84510aba0a943a28b4b260a227c44a85a915ce0d8c07787a3060a1822982cb31166e2cfc5678a811492282c57a8b0515c645648d19083046a1cb2981c5ad112a381427e8cbd210a20c49a75215965e341c58d4eef974a1fdc7775209901220c49c95203801e4f5283fcb3116263b1c58241c78b5a1ad444a8e05197a421441881c708a13e2622088dc980f182c5a192fb0b5a1ad444a8c070c053cbe2218a669dff225c8424cf78b521ad444a8e05197a421441881c70a0e18cc22841c78d6a072c0e387a30cd5330e59b8a0b15ea2ae4550836928a130d659d8b170c46304459a8d5b151229445098b0919ee4d9425e8b8309321f14355871b05aa4e0c6a64b958b6e1bb253fcaf515420c0457147a3912a13f499246518ca21f843d1842b118a3e4444493fa8a0b16a470289fd23b2175c282863f0f0e079c47dc3bf08f91e8e328886b175a05d461288231c0a1f8c3ef87b711f6210c53f8b430f461ae435d8b95146e025c53387c728562562612d23711123b3a5cac6bb0d7219b479f8bb5087a4d823d1d1a711b63f9c33588891e7e1e8a53fc651175a208c4358e050fc61edc47d87450b521a447f88b7d0d421aec51b807f0f8e29fc4df87811c0e26e253fc09921f649a44e4487f912e29fa328c823043a194443f88eb1c0a3e246bc842b184a50f2284d1310a12174a43fc65110462e547028197186a1e0443f8d790d42330a6bccff111b60a7c901487f904639043468d79062621fa5cac8e70ca223ec4118745186a093c3c08b950d421ad44688c25198728dc4e489c324d22862612ce410ca60a7c99f4b9591ce16a441188431fe2484c152829f0f5e1ec490488850a52107c21d843f012e299c5a591930f8e026422890fb001e492c61283ed139225fc4df8b832346420c22982d5172930d632885a911f63f0461a8e411fce28dc50a89c7137e26e466189cc9af335e435c859e9af3208c46d88e1110a35e4412907e9ddf2e9434983130b3e21fa519cf2f1465235e6838b3a8ca319443c0882311ae23ac18b842b118a21fc47088850d7241fc3d648d78ca21e044118eef11ce235c47094431b19235e4738823087a43cc77f88871e5e235c9f64eef8ca21e0447d882310863bbc702930311ba238444286b90d76209c5339215001e4c12981c823087a10fc87993031dfe221444388d7104a4f149a38fe69ddf208c42190f326064edc9fc8eef02ea4cfc15094010d721aec51b930514cd500684288871fcd4fe641188430cda3cfc64682a127f21ae435d9361801e4d829fcc843210a4d84443941ca76f210c21e843f1196) (q (ReplayFast.packedGroup 6 0x1ad436e88230fba1ebc629931f1ba1209e10b8e41263d1e9629180668f0f152c33546518ca221ac5d68175184919461508831087a209c4e287b08a0b14a4a2d436991ce208c3ef8a3311b5095e44a8f2c829f194412b814f16623364734414f84ae336412b842b029e1d144758c07038e19441b48c2b0a0a1e1c26f87a50d421ae435d93ff113e284c5288b3b157a299c41885e30a12130c573839718151e964758745113e2cec4db8abc8a0b30ac21588eb0e8a1e040a287a52772099c6838f2917050da63a288eb10862cdc5408a0b16262c7c59f87a3276233cc9f285bb09321e046088ab906d2141435086d324ee1b3a282cccd11c21414571414f84ae23ac0cb8863029e39a243bc3271985142644b8d3a829f095c21588770f0e218c47581970b521d146fb889f16762af44db86b90d76299c7678889259214240a787b707fa4eea4dbcccd11c22b9c282c8091bd9053e475883108660c3c282847708f63ea40a791d890ef218c12b88eb032e071c3a28781169e0c14215889f14262cec5848b23170612f440488150e36237447088970d422b9c77890ef17b521b65848c731645218e328825711d6065c59f81c7163e2cc42da88430e8a185c6fb8a530f0e137c21589b707fa4f1c5bd8f1f08f621b44318877062a23846e08a3b0cbe156a4dbcb3715720da45058a81159e4bcc1d08207228649940d987d3172e014c4db898b093a1204608881d0e29294e12b88eb0ca21d140e38b1f0c2e2cdc3c08b051706202421588e10d42480218fcb170c222c8a182ca7d287629a212bc30504ae35a418f8323038e1d146038a530f0229fc61a86b90d76330c73486a1113e342a6b4d057174a5062685cfd71856284c5288b3b15f22c5c55e93f315ce1794840928306de30440808d4c986b29fc5298781063e0c1412b832d11ae39a468a8745180e071c44f8c2b142629445448b3b15f22c5c55e93f315ce0e9c941836f1bda304440488e1083e387481f4c2b913e2c8a53fca530f02137c18f8745060a301c12b81c70ca2210c5988b371502282c5898b1f18223f2453f86a11856502ca0c4a7f94a61e0426f831f0e8a0c1412b81c70ca2345446b8d6894a70c7c1828257038e19446798a5311ae39a2529c7450ca20c140e3831f19e6095c83f88d79df6415c5d2431f860a065c12b8323038e235c61a86a10d721aec53f8781063e294c661c43b112e40246fd4a7f8e8a1e1c5a78a7f1fae280c5978b0116362e0c25e8ef121de205438d80ef17b6088c56f8897184530d646b8305032e095c19181c7186a1e0468a831f14a7294c734431f8b523dc49ae944f01c60c7c2ab8e410586441a529cdf716c20f1c7d88a4f113e294a61ac7871cd229fe5a785a91bee4c7c720868d113e08442029435220e4e9c1c383bd14a702ec9b048d7860a065c12b81c70ca2210c3a28b31166e2a045248a0b15ea2c7c59f86171bee235c26f878116c22ae46618fdb15420da435586a903c2294c33686830d0a47645cb80bb16e204d411585e10e35294e0f0836927ee1b642cb899f1342244c5cb82f122d5235e58f85a90f0e4c7c720868d04221014a1a9107274e0e1c1de80bb14fd095e18281c70ca2210c3a28a53186a1a8460393ff11ae137c3c08eef1a16095c5978ab515e22c6c56592830bca304477f8b0f210229045018e5d0da61b3c0d685391c01095e4218c070d423bbc68586bb0d72095c77fc66d1df5095e9ff8eff197e095c5228acd16222bcc04c890d1ab60b24a1285e284af3f0465f93ff27de3c5c6ad85e523be3b6c608908709261b4c3678185035a165c12b89a1154e24345cb4f1795d62b149888aaf0da61b3c486908d03be14e49ed4eff963a2c2c4fd8a3915da2ac46ad908125060dbca2693f49ddf4ffc5988b37159e282c57a8ab925d6081c453940e91af1d141828a53186a301c35d86b90d42071c32888430f0e235c9048eef1df5345621d8efe99fb2b3c5408a4914162bd45898b1f167e18448a44c35860a30d43c08cf709be294c0e3865110861d146038cfd1a17227c59a8fc1113e4eb45098a5115122cec57c8b1715a62c8c55e93f3092624349418e891822030c2db80cb27d133f64218b31159e2a045058b1315724bac1039143114e3bec7e48ba5054a4f8261acc3519ef3bec5d287f70816362a679cb31166e2c4c5828b1f1cfa12f424c8d150d86428261ac74514a60c140e38b4f0ca2210c78b8c3527a9071e35a9303038d294e67986bb0d721a843a28a530f02137c1828cf7032e16d43288d0b14ce33f4703c8971d9d342e3a28651060a065c529878119ee16d426f8cf30d42227c7034cf38e8a294c3c08305032e1944685882f19c2421444b8cf294a70c1467b81970ca22d3c97686a114a54c1644b83271bf54bb63a28305032e33dc5a786511e2e227c59d8b3516122c8c5c1880920864d1a78bcb31166e2cfc5678af5160a2c7c5c1839f101216cc4709043083e48043549304860b1944421874511ce0c1435086b51e2e0cb49a78b4327fe4f1426f87811856227c5098a5116762cd457c8b1716464fcc55e90810bca0e9c9418c1106de2e5c976903e86df1f141b74c2b96622cdc59f8af516262ae458f87a327ca30ac2dd53c58e8a2d0c73e907f242b4854580534f864623242d48d86a593194c9644f17860a1ad435088e70ca2) (ReplayFast.packedGroup 6 0x516e2ca903910a551462618714a89b2e444c093b6a88b1aeca20c43f11bd3a2e7458eef9dde3dd2816c7cf205950fe0ee86d2a7c74f8c5cb51bf83be46fa860c6e1218150f617a884ea87750bc77f943780fe0cac0bd9236a86710f421f8efea85f1aec6035429887a10fc04b542787b61ec2a12c7470e2a1c5ca0e84c528f226028f8c43d23e150763a38b830e2a40bc261849ca83326bc68e540f9d220cd2a05c21528130a3c14582db0499235e47388d6a1971b7486554078b0e1b62a02c55f1b9150062209064a7f32f6c5c95187876e461a245c48b090d3b4e4408ed310f529ce2198a72a7e7327c19d53e9901649da4e4c00f13914f964058b12a3ff2ea4a39439b8aa6168219dcd1d122a2e444a780c3066e0cec1cd820c9adb032c6b6518d9f92302c8ff8b9698171f348c6474d8e9a302a6e4c0171b9126b630889aca037010480d4a0d9132283295dcbfb25754f863168d92a6032274980523b811e48ea6a0c4411a813a063b68e80a1bf226486f4e59839e39624f4c89513d14f763f6944094f7225453d4e83a4fa3a0a171c8331c0a1b7c00e8343112a236c35f807705c61ed4983854d00b235243a152b586c6040407f92b499b7452c66d503fa82640fa9b8c60d28f5363e7eb8d8e9b933f5c6e45041a24641024d6c01b1359209e2d48826994305ec650501b8c724dc278bc02f1e2d183e307901aa577285c95d4dfb912e37ea685c68f1a154f6e3a3948099170c8c6455301a62e4c0291dc0152475350641f8d40a7ab1d9c6bd523d913248f286fcbfb21bd456e44b915a9cb3020c72c4e1780ca385a4f4c6bd13d145ce19191729cd339a47974ea380ca3a8a88bc733222d1d763ad8d548b231d742c84c1b8cde306a03dc89300f54efe1cf924a9b0b169c6c24a37946e2f1a98dc89b277d458644a9160a2f3224c8bc45378b5614da5c6c8971719344636d8d108be322542f8527f876649fa92ec5df24b9339e44b8ce6900715644014e21913a388202fc5ab00bd1e862d487a09a6f224c69b4c0d913230320b2c8eb02c9159e34794368a6b14d42b35199875a4c6a487c89b121d117e29a845ea153224c8cc45f38db617ca69cc3231a71064e0de81928bf317e4854400b858a002a9e2cb971a3a2dc49ded34f17214eee1df8a56a773378c36786d90d56078a9dbd0f5093d4ec615382af1a7e1b1c42a53ada09a24840ff88f8a743032c34091dea71f023c048845aa0bb1f9482e53898d564d860ec86d2a69f204ca3e5347902627b438b534590222dc2290c4870bc61aa4290533d8e923f247328c111a3a244c40bc817265f08d438b53038fae0cfa412c7dd10494bee732901528e54bce44b88e506fe20c441793b2a5db2cbc59c8b3724ee2c0a1a8c4b306a14bae9d08ae0a59b2bd457492778f7223ca932c88317ca167a7aacf55161548d6511828ca427135c5b252018a9a1c128fbc80910a547b64098614a34f12cc2c3850ca34b110c87d516b81520654074513b89ba14423acc759156941fe58d8ac71562484458f505795961ee45674fab95962a9c77a8ac09cbb16c472e866a9f531a4c5d28e97058622f2797ce8b1dde3a5a796c499160d0b9e173824c9e5315644034f17806a0204a2f4eff801e26fa5fccbf906a53a7e0fb8e9e870716a434783829ddf1fe434988ba9d23032ca3b495392a6082a734cba51166085c3854e5d8afa14b2700cb1f178a2a826fbc1e11541374610a932e8a0716c498b85029b872c5457b8ad122762a8a6e0caf5072a2b8a6b4cb1d10162c8269dc897246934565658ba7259a2b42685d3dd286d34262dd8f1099fb16342b486ce99e72b6455f8de31521330e29387ac8a8714fc2a14cbd84224e9a629c08117f530d659e8ab922de2bd2612c085010621025fbc41f26ad2f0605d91de970b20e45fb4a478c7a3eaa51dc4cd25f5099e9c7826727124ef461f87a2938b0ee474849b78a52291a43bc897208a2392431c89711be0bac797485789862f6a3f9c1c10396058a3d4c00f234a26fa37ac3b92679195e156818b244d19462938bc08507210447242498082370a0e3c8951a110596418843311c1053e0a7877d0ef6011c37f81c70d421ae435d86b5169e1ea431d86510dea0a0c12487f10ffe215c0ba88771d6a10f45da8dcd1f2206740d0865707820592328c77b0ca243ec00780991e22287c4e447a98d6a1aec35c86ff0ef61df490385a910c61bd414182490fe61ffc7208f79170a4762141c77b0efa22144468ecf19860a0a37ac6ff240e21ac46886f504911bfe3f789c4838f053c68a877b0efa28ec0e386ff0f5209243f888571b2247b447047a98dfe34543bd877d110a3b3c60382828dff34543bd877d240e21ac12486f5180e10f4141c00f0f51071e0a7877d0ef634544db8a3b108620bc0e38283197a23848d388851112107c21582490dfe1ffc0ba86650cda4d2c8fb8cfc850726dc435824911160a0a0e3c9b70b5a071c435824905070a0c9db80809477208c3ee9213104a28ec60390fb001e02648c989c9231226e2603c43f14ff01f4529c5b1283928ee2d68895179611424dbca33136e27164739344936f28cc4db8d150ef61df4903824905061bd44e292e7087a10fc3d44a338fe61ffc0ba8700938b26dc14192e7010126de36e88230fba1ebc14f8ff0904b1b7441248638b52))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x19945e381790e4226d441e93368e43224c23885c30e4250c4472854d25a937d61c188930b521ae435d8df50db61dcc448832b225e272403b941108e200444e585951012299c3dd8fcaa25f224c6fa86db0b522244880c32b00fd37d61c18df51e0208726fac3830f16093c5a788930d761ae435087450b5237d475b8eff001e272487d8011139625fc4e880250b2a4b1471187b90cda4c7c3e3854310aa213485f86d7071e08242cc880d243e3d926fac5a9087a3e942b3807f02f644bc92f85d28f432b446bd8ac28acf3904346868f0ca60a6c9ba88ee8707224c2d483830ace440497486b90d7637d44148e51095601fc0bd87a09beb0e0c24488930d721aec81284d529be1b6c076951d1eb201fc00889bf1ca21d6c46688bb1dbd0e0e4498df529ee507c1c1882911ca10fc728952d2a5f2f1c040552d9ca216a4a6a8e408a37227c28d54d5810205ec33585710af21cf4122831310fa0b14a6a438391264f3c1c1541fa9ee224c1ae904308760c9c41e941f1d6d52c644f8a66a79f16a42b3c6db11220caca7043839bea53dc2d4952d0d1e0e0c2b3866523c22f1c98f88e90c7e05e40ab815501023bfc3e394b1279d54b62d48df5112626d441e878729ee549699b94db82f230b2749c1e51d253b362d48893136a20f43c394f711de511499b4df591261ae435d94db1bea20a47668e5111a20f842d491d92a3f174c31f80d700fd3cfea8f8b4b261a3cfc57a87c115f1547ea8f8af11582450c555551f96963cfc986cb35261a4cb279fcf3f15a64b6c19c4f3f9a4e33221f0ce410d1a194c14d83090b3e3cfc1f054db91261b6ca8f53d1847e48826fad3d129b637d44748c7c9beb536c7be85a90d761ae48ec85d30c7e035c03f89c91ca23bfc3b08df50021536e21588930d724b24446832b29b54f46a92856723c218fc0ab93d0aa4b224c35c86bb11de3b3441f9497801e4cda9e8c63f0b525494347931f0d1e224c35c86bb0b52176c06b81552a5a3b34a4b93d0aa5b233403f8e50aa572c147f48ab8aa53388c58255279c462c02a92c8930d721aec4778f7d1d9a202441f8097001e3bfca8594b100223bd44dc55238b521e1c01780350a9d54863468f16aa3f1ae435d94fcaa3b1a34255551b847e1cf2a8cc32b25913b367668e50aa2f0c8c8838405056a0f8aa8ac1e11539544e2d4832b02f6301c0918bc70b9a02e20f7c43f02f207ba86ec5a90ace174c8cd92c914a51d963b2938b109a213c7d5930924224372a88c4dd0a9d01e603c8384aa1f16a435c85291c7154362d48c44aa17003c017550983d6066c0cf85d6a347468c66d4c45a86e50bc4e387c702f63112a4bd4b11446525a4d3c931134d541e9c8807eaa0b440407687b4aa0703b410e5501a0e20f82a7fc6b918d146a62198fa4988b1ae46224837906e46a2a7ec4d529bd53ee41b87b4a9f320a472854aba9562bd2a7bc43d1a6d3cfe005887c979b3cec79f8bcca9eb2e9479f54f385c231faa78c08300fa0caca3b54ef8bc62b6aa76c57f0b061ce2310c621162553ae2f18b20a8ef51dc1f254e995962c6c56f8991153941fe83f8b20a9cf0a7c3f187ae8f0f05ec3c38bc69e77018c79d4d918f722aea3c3c7871b2153962d894e0a9c7537c02c8beb0e7507be09081ef03a1538601980350e7d188659e862116614a765e38663267600d40178b810a211d463498f75174a1a545bf829f0ea12f9e5f3888f257a1fac29388c3253a199a5f3c89127da2f9c3f688c291e72b5c4798ade8c43188458254df8e7e288c39c54dd8db64cc67819317178e199433181750a524cc4a634ec39d8605d462187052403230c2518f749d87199c76185492401536e26a80330e7d53662be8e38a9af15e428654d585724a02a69c7531b4d33560078fb498ff0cac63f475999aa1d6458054d196362c045978adf23122ad23acc759165d533e444888505422e7aa66c2c3043d532e4438eb90cc9525615c949507c553265e3807e9ddf3bbc45f54c7a98a1c142a68066a98b1c2416187048d6716b4493909b07b21acaa61c06300c2201aa60ca0b14922a046a654bf9406290453c8d4c9a8f00d46a354bd861a08f41465297a52e0f8aa5dc603021a3a6aa5cc21f281152be2d685ff0c061334a5754b78b5a17fc30180f12931153e28a85130a9e1682a5ac94b041952b6a568af4a9672baca4f8ac4a963285c84c54af816a30b63358c2d0cc952b66fb8ff30dad4d569aa8b14a9572cf458293e115412a2e1938437151552a61c48391154d12b655f84ad15c55296a528ae2a94f230c2ad8f74a94b2b7c5708ae527d22b5aa51c41f293d4b3657b92cd15e1528682b8ad0a93f0e241b1549d95be2b8c3dc8ae4a9372afc56a918115213c0e34a8ba518863c0aa4cc0b50cd5525e16f828ca92b0b1420e5493916e3dd42938f58a92300c401983808ea31d4432a419d833a07a2a47cf4d27d55236a1790fa900b2bd46fb8804a9172f1c4e554899b9a019c0ba8c8a8ea319641f044cb8ea2132aa43d43721365216a178098995319b4229845907ce1b3465488c29d6f285c5fd919323ba3adaa40cfd70d9e158c90bd217103951f61f68813271e256442388450fa21f3c22986cf172e4464847547b87d2435aa3cc7b5262e5212a3bd175054551ce3db866d0d9a1e6646183e70f31517e21082f508b1) (ReplayFast.packedGroup 6 0x4a0202fcb2315f22b9c56989cd1322527c195817b154a03bc02f4d4b82aa294c99a4c4b91a61a3c04d85b51a96107c21e843f0876312a6a5c09b11a61a3c0aa885994a64f32413cb4f11a61a3c3468e410d22055404d9027029e216420f843b1c3637346a58a33104e1c326a5c3231a96457c44f8b1f160a2cc457184bd2716468c76c4d4b96762c8c5848ae7166a12f46a58ed9157a468e111831326d2084414483bd0089386e04d814f108605544e38a330e1a12a410982b525024d6242cc09b029e055452990df10b20c8c6e68ea307ba038c14d82b50566011470d8e0ca1bf0d7444b8327208645d4418882f02f23ada42cc84310b22214a6289c7a1be271c8af8edf060a4d7c5a593ef113e2c7c5678ae31a5230446559216942b26f440e49c79676284c5448b2316122cfc5738b351dbe4cfa42cc8df11ca216440490df0e1a07dc4e68a15067e271a86fd0df22be227c3a5cb1f160a1d2c59850df96762c8c5848edf1705409e5a788d31c820a94347868d0cda026c2da88ef25a2437c20f843d087e10ec62583231b9a409c4138b53220e02ec0718b4f25a6460e44f9324a04f2d1c7be9397072a0c149698189113e0d8c59b8a49163e2c1459e8b31020230448d14c4ba5a22d2c625939700564b4c967941322be0fb48ac949f19aa08d419b8f43030a076404f855d204d437e0aa809b11c2237c5298885111233a46e683dd05363b9e040884099d34b4c9678959067e1edc5e78f7c98a716a499d48d398a6234c6744edf8e921d545804ce9832e16a40aa866502f22f1c6fa4c5391a6026c2d481550cc603c43328ce9112a182405781c518a533a604d8155178e4f32625d39721064b3a469c155299113f61828a07148a2c0c59b8b1d16722cbc2ca87b91c4642fc27588550dae150c40683e183b240e20aad0df0136053c0aa819707c213f23acc0e306b513f635d86b9292d0f8635c8831087a0f820aad0df0136053c0cb86bb0d721d6446488d31da613f40aa830f292d13f646988c9110a437c35c85a919d221e43f88d830ffd055686f86b90136053c3ac88c911a63b4c44b81970d6a2d3c35d86a102aa122427e830d013227243aa8ede82ab1d6444b90df0136053c0cb86b5169e1aec35c86a10b524c7c8ec85d30c7e055c8c180e102aa3b9c9994759a1be1ad435d86b901361d64475842b1d9e237404c90fb139220247314759a1be065c62590251eb24cd227ec759060a13f444f938b1f5d312e86f809b029e065c35a85a9263e312c8ec85d3017618fc070815701ae1ffc382870d111a12a44e68a15138e52445a98d269b071ae40ba8d8289fb2cec5098b2316122cfc57384bd0eaa3bc45c190ef09f9312e35a85a9263e437c04d814f032e2d3c35d86b90d4247642e9863f230603840ab81552666312c773d4b90b3e019c9048ee7062648d4a815209a972167c904851b2a070c4c14782c310f952e603294b90a354e2e59b8b1f160a462455c53339676284c5448b2316122cfc59a8a670e9212f4778843d0e2a3b6440a822321de0dec5ed8ae6a1bf026c35a86b921be1aec9e692e99f96003a96ac3bd1bb9497e3aa871aa1bf1ad404d925f23b21ad42d485d30c7e035c04d90df0b52476435a951ea1bf1aec35c86b50132437c87d525fa04a3d649e6521f96960cdc967521d913e2cc286fd333139138163748729965e2ccc5c98b308e43227c9e147019d0e01fa04dc09b0e0220cc36f86b529ee14145e590de8e03026c38088930db616a444886b50656351a380c721013620a470288eb04ae107c0cb86b5112616a4a7b941f1796437c26986090bfe03bc31a80b51b561994380868d29aa545c3bb851b15f22b4ca4f8ae68e43026c39086b5112616a4394883d0f0e351a8e4cae7113e2b8a394c6b529ee224c5e589b51ca21a3ca974721a3921a3c04d86b50e423df43468745112616a44da8809107a1ca43048bfb288a10fc0bc88ef0cd64dd428c82910f2e4e2a8e4c09b0b521ad44498bc71a8d26de419889311b63a3436f8e410d1e26dc39088ef086a01da8d4c767160142165a0875b166926e67e083368ecb1d94971487596822af46d38af88f831bf410e4721912620fc69b88db086623ba1ecc8eb2351065e473819687072d047118b088137224c04d86df106650dc1c185051d1a10fc03b438391261ae435d80768137224c2d483830e8a1c84414876f0eee1f04a7b941f210a345c46d841f087e10ac4dc8e410d1a0a941ec809b0cb214b4a18855d10ea3a7e06e951690eb21d428dc51b199121d65098a8914a22b9c5918b09166a2be45698abd21064b6c37693bf1a5208a424b8d4c90e74dec44f8ae7166a2b4c96d89f081371c8c439876f0e8a19ac2c2817b079e0f6c77f8a6701363a7c43a43d98e4220a444987c10706421421f94f7283e1ddc03b83d90af248721ecc8930e421f041c190850b5219ac1ec85c2937321ac10e876f0eee16a45e3931f1d4a026c4dc89bf139a47244e347c18d721aec3e0868f225f525c7e5c43d2a3201fa3e0c8930d761ae41c187210eee1dbc41485a91df63f2c00780771dfe504453389cb2a061f048a1931f138d3f2e77d85a91d9e01fc475886b065605ec7ac821d252e14b498f8f3a9beb020499b47219bea53dc44985a90e421a3c4da883d0f0e5492390cdf529ee0e0c44985a90cc6)) (q (ReplayFast.packedGroup 6 0xc061cc83008de70c8c21e86f28e031b6c2e1466980be12948e9856798863202053c5050b52017c25291d920f218e485786691af2286c05d86bb0d7210f42b3807f0656029c94b83e70e0231546fd456791de159a6bcc6bb0d72017c0078d790a59159e02f84a523b216a483c8639215e10f42b382e511ba2ed40d091769f6b202c6964a1b8a0a49f4468805f094a47642d490790c7242bc35d86b91436003c23894769437017c282927d11a212942b388c9082a476405d85a920f218e435a8b5105c2409c50d8af51fb62a846fb81351f6a4c92813cb2115a22a8c57b83a303c2004c09a8ae51f6b03bc7554a1b80be141493e88d1094a159c16c82e10d6a16a48ec90790c7242bc33486bb119a23247da8f97082a2e0405d8b510d4201fc19580a7252e0e141f38b4b0786409c02185110e8a437c50d84f9066e3d2c55f5027894a476405d85a920f218e45a89026943735a44058a1aa1bf2a7c548931d1519409e5a5877f050e0a340fb803718960ce45638a8f01f204da2b3cc7f0acd3ed63b886db1a223e2c11f8ffc91b311041c245379092116a282c6bb0d72017c29b88cd0a0a2364a4b4f8d86464b2246cc53705ca236476ecc7f00fd3ade38a8b3a8acb159422f461d913e2cea2b3c5a90ba6476431c90af2a011416347861d117622fc28282c5100114de29b86b90d764ba429b868f0d761ae499b85370ca61a3421e85671d72237275ad4031d2e385274ec53f0a721b3a74ac50d0a1e01043c24e5d8dd22d1c3ad873d047e4b8a72dd2df14a22cd48db8ad29c0b1e1402185109af3018c2508d4a8a6f1aec35c86b50d42017c2d48537001e43ec77f88590022272c3ad87b91f1a35e46d7d44f1b073d2c84e4d7989121aec35c800f0e43017c2d48d4b00c6360a29bc43d0a6e0c8c3908dcd07ba0a6ca44472180be1284a8346f39bf6167e7ef93928a6f1bcc21e87210b3e232444b85371f2201fc0bd8bb48a6f017c031806509424dac8ec817b0a6e02ec5da83e70e0335e4965459f8b3e16a43804d79a6f20cda390c59f0de63df421e805f0b5223bc46e88890e4235e46c191769af32d1c0bd817500ce0a6c1ee82bd05da088c6a584891c09352e2d485d31cb64762390c06300ca12848bb817b26d5167e379843d0d72017c4498c830b3e23bc7be85a900ca128410f807f065605ec63f929705c20b641f3846b1dc2352c6bc8721159d35e67df92788de71bcc21e86b500be16a44eb946b1902230c46483e71eea102c20684a126d6174c8f0832b0a6e31fc30580bb27020b841c28fdf066e2b1c5478ac106022afa6a5c779050d1bce21e87fd0de6342e6268c9d82f601fa625ca91193a2b52537c80b1726213c1538cde94372b841808af28de71ae402f85050b3f14b499c45058b5212842a68d0b0cd1026ea738ff080bf141404d814f00be1bcc4118ff12a1e01943f194e70b3e21f4442831319c22392469c0f90732455c50d450591a61bcc02f809b0b523fc403289a90a0a10ac1ff8a7f14a64feca878889013227244da8451095e28644048b828a0b017c3798ff11352234c04d88ef14de12bc2828809107250bc5fd92132405141602f86f31fe226a44778061013626d46bc88e1110a1fa415f82c3087e14143c1950b142e0a246704a6f80be1bcc7f889a9013629bc41c948494df017c3798ff11352026c4da88e1110a10fc282809893531a3c3f68edc91a750dc02f486791d23a5242cceb7112e464a413c7b1056621f2379c6b5169e026c02f86bb0d721ad435094371d6919861d8837e8a37232446688d10d1e1aec2d494370cc211c444892bd1d3a1fac3d8925b0cd112be3a78755160d05565978b011cc62c6a02fc51b00be2254469868f0d1a3904348815501360c8c6e68da90de610ac25793c704ae3a8ca1788410b9a4c046d746f380be146c19188d30d1a373444a868f1c82055404d8827029e271c42c84ab245a52dc2e6910706aa08441e3451b8a36234c347805f112a05542d4842b14a6351a28dc8d30d1e017c44a868d1c8219b40aa809b104e053c4e386f310b2146c44f93d290b316a45198e1b1a8d146e04d814f112a05542d4915f1dbe227c5828b31159e2bd4571851b12b20cfc18987b70dce219c0fb885890cf202412b887d083e161c841871309d9216638a87170966088c42c46f382aa234c720809b0d1e017c41389c70cda2cec5848b3f15f22b4c3aa839f15ce219c4d481f7166a050410986f3157a111c8d849c78876437a4d4caf915a60e7c584809b16761d545288a891426177c152864315ce219c0fb81410dda1bac1f58497172e34744d4878f0e2a12ec2719169036e1ac2433cae701362cec584875515a62be40a788950b52219c20f86f321063a64189822301de4a449d1486795ce026c59d88950b52095c46f880910ce1c5438b8ded0966088c55e88598c1217fc9d1814d050d209e44a85a911de26d4a1788df087629bc5f585070afa182431a949880bf026c0aa88d31c821a3402f84af0d1e10ac42c44af8856053c475831511c2237c41788890b3e451c441405f91a61a347208691104e172c2e8805f064637347519517220e0d5421f843b253208440f58047095d017e4698b4f0d1e1a347208155013616a46258843029e352c20f843b138e28cc02f8fb51c3705ec3c38e5d0cd615c443e82b3057a) (q (ReplayFast.packedGroup 6 0x104289930d09662d422cfc9c309f7167c35c86bb001e13ec8128d031a963d6270ac0410511360e3ba814e89f7167c053805f09f61dec6818325272203747208c2d1c2913ee05386b90d76167c00788310d6a017c2d48d03064a4e4406e8b611c82194c2ec80b9185a0c247cd889721821dd412184fb0e41340e35c86bb0b3e003c7e586b90b3e1aec681800e89f713ec43e4d03814e065c02f817b1eb20cac21e83df0a5a16742a691311e75167e35d86b9014e065c02f8d030b3e360c4e54e15842e1c326c1c6b90d76029c0cb94b08e4320a43ba873c8b3f1c842cf8d4b887a3e322cfc72123a61aec02f8b6103d2029c8ec859f11d60c3c219847d069611ea2cfc72123b2017c5b086b51f0e4d740538197017610f4191859f112e0dfc1c2834b05c20f72390c6bb0d72029c0cb805f0e42340e24484a500fe299c90d8eff0e8a1d24a7c80988e431aec35c80a7032e1c8499b4ca1876e0104a5e4c07a0360f040af47219f961c825a8ced911a528de9bd930d113e4b6c81349a994ba448452c48d38c3a2cda202c30d1dd5029e46980a7080a50dc48848d3880a029c3478a368acf1d8c55d451b85120a2c18883c2880b146c02f8405094a159c24493c88a3716a428d868f0cca101402f84a1014e05d44d480668acf159c053451b814e1014244805f094a159c28d86bb0d7250dca1d809926e6299a2b3c8930dbe20cc7524405814e159c5a8868f11a6101406e8c06985b002c70a4c078b5250dca878ca0880b234c5a8868f0d1a029ca1b950f285e30b42028eff14ce1734008875d136f07dc88348d396a2301c053868f11a62446a87942f001d234e2d48d032336182c02f8633014e159c5a889b7180e3904152868f0cda543ca17829f213a5434533809910b243ec1d189d1004a00444bf80f90e9e24445e2836522ae107c83a822d225e234c86b880912ca214c7a982fe9a072d44346805f0c7230b678b805e980f50dc0534b518ace029c02f85a916fa198c332852716a2513c2e990e723b2182c05d9437014e05e49fe842b14352d462b389c38492017a3fec44123751d069bc8d03151d159e35d86b90d6a1a84053805f286e216400790fb0e821a342b38f168e83029ca1b88590cd3017c2d485d30acf18e46c1451b814e146ca3a450780820912183c7710db6531208fc579185902f61df8f18814f029c05e811f25ce0c1c202c05f094a390434682170cd2441a183c0a7023e02f402f84a523a610145a8830725ce16a4331866523b2352c0bc87410a46522c500807f1386004494e880b0efe1be4a0844058d1e159a08fc0bd014e017c20284a10a0e1ff47be821d18a639042e585d1023e545c8838b4702f607dc37589be8a0f101405385a90d1e4cea202c0bd180e3904346840502f63a7a202c0bd0646301c72084051af204bc2838df49af310f47334c078a0e029c60380bc9a970194a184c07a722273444f948a8a0f029c05e85a90d1e320433193910a9a50c205ec0a700be02f425282490d1e141c5a8c3070b5221dc21d94d91082294c03f4507814e02f402f84a50b52141c2ec8b51010205ec06b866b170215e4286850f0efe010a5a8c5a9014e1e1c28380bd00be1294a9082488a0f029c05e805f094a092434787370102141a39bc05f0c6618e4a89450780be029c05e84a504921a3c2d4878726690c1e02f88930ee24f3a124c5a90cca2f1c0ba8d4a825f10fc0bc9174817b2d443478f7d0ffa029c05e84890b96087408f8b472585047e02f8893136a20f4a9140bd96a21a3c34680a700be16a41248307017a225c43b83270876430446f8c251122437447786331f22047c6d483851776091a05ec249060e2d1c5a8868f1efa3904152866d014e017c26f85a90b6a02f409785d9233602ec5298e87180e232c215850716963dc48c1412f8c1618cc39b8ba726f2457c4ac93ef113e2a0459e8ae31c024e7c0dc8f4e817b3df459f8b4114262a245288b3515a62a9459d8ae710164de4317928d109a32cc11a858d0b264eac240849d1302263472d8913098e02f4097430796a21a3c7be8e41054a19b4053805f1126507c5bb89b51ee220241838737113e2cf43ad8b308e6f22c4664895907ea4de444f800315022cf45988ae3109e40bc8a18736860f029c5a8868f112626d441e880929ee3df434685a9167e299c21f81791d9a19ac9ba851905221e5a124cb510d1e029c02f86391af20c1c12488771d2a2102124c05f16a21a3c31c90df049144be4da888911c20f741ff88ee9d2b16042bb8e94a1bf2d443478f7d1c8219b402f8cc912b2227c59e8b3115ea1d748a181f71572010418883bf251d09265a38b4116762cfc4058f7d0492161c4264307814e2d446bc805f16a219b4348868d0d1e18e45a380870b423df43fe82491992256444f8b3d16622bd43ae81f7060d09267be93c3167609249d54d7980be18e4347868d0b52224c4da883d0b42536c6bc502795a627c45734d79a9ee2fb4a85850e96a316a4053866502ea2f1c02f933b1a951bce6b8880b28a119a62e68f16814f029c34786bb0d7244ba282cf4b15cd029e28285a9014e1aec02f84a527221ae419187010cd2313c03f88590132504400892fd139519a62d48505014e1ad45a8866900be41e431c84a527223e1c8ec80bb0d761ae447786f3143743ec84e809710b2) (ReplayFast.packedGroup 6 0xcc35a8b430d721a84321931300be08747bf80650a62156c32f84d500fe4a2419589d505c24a5c1f3889101361e0c3718197860a4b449678e7d073e0564840819701de179458e89fb14722bf45908d6917262f642ca8c9f096e0aac19d41979eba02e20accb0b162a2bec8d68b1081371b6c912821f06562d0c04d8a8b070a0edc07794ad1b8605646da8afd1a4a2c6a0accaeb152e321c697409b813a4e8c5a58127032e026c05d80b901de05642db8db525b105660c680cf134e1a2a04dc09b02b20cdc6958ac2832f2d2c5a180a7017602e407785e516162bf47638b1a82b30cdca5040a78b76026e19b8ac480bf10f446e88b500fe05ec7604033814e00cc411805f1b060a1c3488e41175a026c47583fe8137026c02f80a70066208c6c182871c821a445d6830905360564a0a8197285e2444160950b006a17442e6851281370a1c05380330536056402f8d8301350c262cd8529104d026e72080a710461a445d681972a1e026ca17829f1ca222144468a172a161ec4472865919c20f8c18984a905110a1e14d815900be029c6c18033282a208c2d48b7d0cca488c7288099050e513c78f830911d614247fc8c2911c2464c5fb9410861316a402f8287289e00cc0ac80a724460a6c65a8b7d17f600d45b28f6f0cca50547f88175078602ec1604287806605640538823050e23ac21588e0850f16a40198b7d0536056405388232446065c53387c7012e0e7c1f68cb517f60cdc05d833503ee00bc50b805f1b0639443328ff10136271c0ba888510e6239428d8ce082b3017c0538d830066208c35086b50d721aec0ac88eb050e43ec18486911c822eb41ffc31510f50c26053805f1b060a1c4118509232616a41848daf0f8d0c2605385092326017c6c18e51013223ac3348489094a3bfc3a48e490dda1edc103924728210a1e05388eb00be505441185a9061e10cc14388810d2227f48ec85010bad056635d86b90d6a1a8402f80a71b0600cc41181970b52056414d8e51001e2fec53380972a163e5c7b78309213a038c31c950902b90c26a858e5101320ea470781e10dae161c28892510912129477f8e490f6e22bc7db82ef08b50a6ea1b8032850f2eb4033830910f5056602f8159094a122435d86b90d6a1a840538d830066208c3c681970b52190ca1b8911287631147b788591ca2299c87d8099012e2744012897f16920fb4724833713e21f4c3ea90f1210e080468e89991722130c29041598d761ae435a86a100be029c6c18033032e50dc48880972a163dbc01a85110a26161c31c8d2f213904be09c8a54806713ec0ac829b014e0564475803300be2d841438e41062a103c191842b025e27d423d428789f6029c0ac88eb199a017c0198b611386360c2d486651e3e017c5b080a711d610ac1fe8c972222238423d8043105e21a489d415989f600cc0ac86911c821a3414385d10583029c02f83231b9a271c8839517025e0d54108817b03d60f1c01780311a350a1e02f803316c205643468e4109f6029c6c18197064637344e3812f1af20a1c4e19337105e0c8c6e68d79266e166c1609107185a0aec43e42c19ee202ec2e682c10a2d05662d484fb267616a4019805f289e13ec33280a70ba64764873860b01760564418882f078705e450d415989f6410c019832323b202ec2d485d30c16017c87391d3289e198c0538d83032e05642cd85230af214440338dcd0583010c9b483872725056682185a90cca05e48ec80bb0ba6182c02f90e7289e532484e809721f60c048c9403389f600cc0ac829b814e23ac0b2805f0942129424481970b523e44215911111c24e1441786630cd639040bc83151dfe299c90d93871d9507be0208d1a82b300cc27d80a7032e16a40ac9367106220bc33587870c9d056602f80330942129424480a7032e13ec6c1904303de1a4472085d11a060a6c43989c30582107c21e81592086029c2d494d51ca10b0602f84a11a06029c0cb8a5300fe37d214dd043014e065c02f85a9049210f45fd81c72532049419594951c3509268218a5304ae04920f7c4fb18a600ca0accb4b29d24cac8af87491f5e3e3c7004033853613ec02f80a71b0607bc01988eb199a10ac14388e111be20bc44482490d22390418a83ff025e11ec23b950b03d200d40ac851283df029c02f8d830b5228cc12490970e1a31dc720868d056a084c160888d138e386c9ef83dc80670a6c27d805f014e360c0cb88650b3e1a4472089c713860a1c019882f03de4cda019c05f014e360c27d859f1c82271c14388650d1a0a6c0cb8d0300650a1e053819700be16a439b8a3680670f0c7208d83266e166c0198043006a1442019c59b062621f41618033050d219614d84fb00be029c6c185a90c722d443468a37180e05e421f8d030cd63ae446f811f10ca143251bc78702f628dc3354c0789f6029c02f8d83053618e45a88e41138e1a440cb85a9180d340e0bc843f1d722392603c63903d64cdc2cd851700823cfc0e383c1017604940af4b518b52198c3328bc702f228dc29680352a1616747c14a378b36535a4e1c05f112a18cca57487383d618e4603450b8c72453a14dc0a70b3e3904184869109f60594418805f1b06065c2d494f7087a410c14d88e505da22144448223298a35e41f3800b095221f44e183c321ba142c1478872938718e42ec80bb146e)))) (q (q (ReplayFast.packedGroup 6 0xcc5078a4d150a2c5416486a1113e2d0474588c909522b945ed85010f2a1c5a254c32709511406262911d1a5203fc3728b7103ea07f427dd01f172e135685c86ce8163190c01986a10d6a017c26f80a707862d0c21e931301621d145aa8b5b0e9e1da45038a7d163a291459b8af328c62adc88e915f0bc636d459d80ef043a135427d858d101a3b9436781e10cfa2a7c8c38ae101fe14044d78361195234742278c9f17211406224844b028221440fb87b724021c32058c43d00661ad405386a127fe02c456289e7174e2b3456394510e2a1c5c2628db504462f6c07783ff157d02c601986a10d6a2d0c9ff80a7059202c45898b1f15ea2cdc9d085e31b6a0e7c26285011492282c3d18b3f0d9e4e24a3e907321ad140635a8b1f1492282c0198b130592190c45380fa895301fca79838481f7249448d8075271206d433e9418816300cc35086b516864ffc21e93130c86017c26f80a707861b8c16484a90a022c744fd8a391ad22bb45c98bd9073e420444f8b23043a03ec8c08a990162148c2c686cf0a361b5a058c4b3087a13ec03f80af1ca602c408593a507ce2b6c27c915113e21dfc0208dd303ee5022291c4c7131e265c4c18905276e07642dc86d7203e51cc7ea40fb873e1a8484093130dc603bc27d80fb0a46163411986cf0dae214c155867d089e0cea27dc48109f503ee07784df0592131c291898f132e08cc48280fb11e9140601986b51686029c32186a100be137c1e184a927fe10f461d85e31b6a14040778af317261314261822317b60ffc56a450180661ad45a184a90d4236d407785e318764ffc1cf8501172613142618bdb0a451596477930515cd148e98991dd00fe05ec94b8f63017114061cf93a10d4236d42f19119187600cc9ff843d26261b8c26f84d50a0216344068ee5097e1b3c28dc8530556113c33e93f28a030e7c6da80ef09aa16344068ee522de214c0f0844b156e2a7c1b0918715c1135607785e3223230ec16484d5099240a427dc07f0b7a05ec1958b6e89ab263c4cb8905271206d44d7901e895300cc35093ff087a1ad44fb8b0b1622202c5c98bd9098a514411185e501de2f6c1ff8ad887872d0c5a393ff059210f41848b15149a283c5908b3d15ee2b445998b3929d64e847e485e518220e7c48694231b1e03bc68e83d31546244c55d91871a522b92184d3ff06122b145678a2513ce2e9c82b8ac1159a2b2c5638d150e2e40bca288715210213146da82fb20724a4c68e80fd17210c269ff83091626282c58f8b3128b24e846058fc917dd0c269ff83090786280c58d8b2f0bc636d45c984c5098603bc5ed822315be0ffe44b8eaa87871ee4659890d1ab6452c249809b163a35a45768bd909d642042c68d1d131a131a04dd2c504021ee48a58d5b121a32cc88c85e31b6a3a449d088611a3a03f44af8999209a0a5c406809a861328d45858aeb161e2c443dc8f5f258a32cc40582012849029e053931300fe0cac38040a7887a20fc01986b516861a84053874500fe31fc170873d096653ac3ad902a814f00cc41f805f09be1ad45a182c90d424ffc0538b15149a283c59e8af715a22ccca758fc91ada0e7c48684b328460f4c2078aba814f00cc35086b516864ffc41f805f014e0f0c1848b1f15ea2b3c59885e309660ffc55c840f8ef2546a1ffc39f07a7081c5ca8e88861300cc35086b507861a0421e883f07a601fc04e8c7f05c21cf425983090bc64b62184c5e306110f4e01986a10d6a0f0c989877907a64b642f285bd01de02ec258817b065602e21e9c77900661a8435a83c30b6e44041e9807f02f64a5c1f389b920ae2b047588aa687a716dc00d8fc10d0210f4989889305921ad435086cd0b1a01fc2e1809d02f61c94894929707ce4e6c88c85e520520cdc9968abf258a04049d643c389be27dc51a8b0b16262b145878cb30a864b141009029093a01fc6318980814f00cc35086b516864ffc21e883f194e029c03f809d18fe0b8439e84b305361b4c1e185e3163d0f0e2dd85e3030a0c2651c8ac716360b0643092c48537178c58540a780be224c21e86b500662d0c65391010d424ffc98987791f824d543698e9d00fe170c053817b0e4a44a494b83e726f5029e01993130d6a1a8403f809d02f64a5c1f380a7053606145128acb154e4b1424980888537029c19a80bb017203bc2f28a391d222c6a0cbcb43194e4ffc3678ff302aa0b0414d819685832c1c27194ea85371ee4a934197850e388c0cb8ac2850f2c1c6868b32832f549c7118fd90dd626b457e4155990e2c5202fc2c90d6a1a84019843d00be2024466883f050e08745a18643117e3bbc1f38f75168e4bb4298830525a24b3c3a5871702aa1c541cf8159193e307448690811a3a257c4cc829707a6026e3cb85650dd1017e21e86b90d6a1a84019809b1126232444b84db050e087402f8196850f4b4c44f8e7c832f2d0c45f88bb07ce10343db8c43243e4b445a394a509fa0c1496793ef1cfa48544f881591d22397204dc43d262600cc35a8b430d721a8446e88ef043a026c03f817b06563d6429692970a620f9c74386e3032e12bc133cb030ece2ce210ecba50ca62f8a04dc05f087a1ae435a807f18fe1354170873c80bf10f401986b500be23bc64188dd25a21e0c903888504ce33a202fc05f11262324777878280bf10f445387450b46) (ReplayFast.packedGroup 6 0x1b3c36b8dad02021a0430a43d98d6a0f0c0198b4300be10cc16486a107b20f841ff840f967a227c5a043ff888a0ffc5248b370f4616ec6da85e30da604a426281ad24610ffe1ff874f0c390ffe6da85e327fe03bc61d889f16762e4c207822307fd103e59d85a315cd0f8602f821d91d210cc201821d117d0f66222803316262c545888b5507b2105478d43d990162c3c3dc92c51966213c5c9941d054e09444c482fe87871ad402f90a91f720f0c019805f215220fc1ec86b5168610cc22286a10bc612cc1f0840f00fe53cc39e440f8d42178c259840f1b6a30ec22287711efa138c97193c3113e2b3c33f8b3115724e841d085b31bc623da271cc9d16f50f865a183e1167a1e8ca9443e1907e227c2f184b3223236d41648b41161242fc692859509722cd436b86db035a42c42828614878700cc02f90a91e390a5644b8f8880bf017c27186b51f72017c2cf83c3029e194c01986a100be210c35a8b4309c63c742cf84df0592178c6da911927fe0a5433f8a5f0d9e1b4c74e855f0b2e06b45c3429587861ad402f84e300661a845a18f1d1876178c88c93ff1b6a0b2459f8ad315f22cec88e84c509860f8457380ff02022f6c14a43e18d72225c1f0459f8066017c27183c30d421ad45a1885f1cf9138e21e821d1df50f0e02f86bb0d72224c271859f07860f822cfc6b90d6a1aec02f84e30ede224c36d94fc89c7017c2cf84e31b06194e03f8831087a05ec63f8c5905b237342ce887d001615347ac44e380be224c21e801f0d6a00cc5a186a11e3a194c58d8b01166a19fc2dc84e30bc5194e01986b500be10f4449801f1e3a194c58287a309324282329c05f112610f400f86b5185600cc35a859f00be10f4449801f1e3a2d0c19193130d4236d4077807f02f602e405d85bd0932418a2cfc89300be1ae41f0c07f006610f40bd832b003e2f3494b4159855a23fa074d0d71d6102c69088af080bf1ad4058805f00662d0c35080e902b22c744fd8a7114722c2c58f8b211ad22bb43a78b9317b2088c1f08c2b1e5e2344464859f064241941be8ab1070e0ec46d3916f153251cc707459f963a1d3c51c89fb0dc62b6c27c8dd5042a167c74e84811fa6027403f459f8b7a159605d8d6a87c342042ca8457099612ec1f0415981d21ad4058805f00662d0c35081590e8a167c59c84af0eae2aec10a865315ca36b42b28aa28b3f1d143a787670ed22c0c55b859f0ca7225ca00459f842a4bac2b2c3bd008250220acc05f01d21b8c35a80b1065a00cc5a182c90d4205645898a0b14922a0459e8af5166e17942f19269210203bc26284c309fa2b8c44b832108820dfc1c287fd00fe0e1c1d88223157202744028aa11bee175407b90b32789056607486e30d6a02c402f832d00662d0c16486bb0d721a840ac8b15150a293457b8b39182217942f19269210203bc26184fd0b3e2b9227ecdad020203fc5b8892b130603342de8e9d093d056635a80b100be00cc5a186a102b213f42f280ef0592225c190844106fe0e143fe83870762088c5c98af3153e2adc8408e0f03c203dc17e825d0cfa3b949ce82ad0bed13f635a80b102b200cc5a186a10bca03bc9ff8c3b01d2017c16486bb0d7213f4327843d0ca62324745889f0ac9194e35d8a0102f631fc62688ef1dd9193e2f185e51876168c26f832d15e64bac84085b70b1a20348b78853156e0bbc10a877f077a295a2dbc5e501fe04046d691190bc62dc4490892b1812033426490290b7913f65a191190bc617949689397020213f42d1cc1110ae2e4a27ed0811606115c25c84a90f7e17da0acc6b50162017c01986a11622202c38a84c5098629b44fb8b431726088c2f280ef17b613f456c40e98d6a02c40198b430d422d1c9ff80e9163a27ec5858b1f164235a45768b1b25b24fa48408bd909d640bc3dc84930b1a213c26382fb22a503a601986a101622d1c35a8b4327fe017c19682c90d72056427d8c3b0bc636d488c84b301de03a459e8af5166e2cc48408c111f92146c5718897064211041bf906507621e1431e80430a9d167e44b843d064637ec1c288ef0a470b84920451b8986040407f93c50dca1f340ff86ea81d3017c074889f168210f4626817b002103a60588b4700661ad45a186a100be0cb427d8db501de178c61d93ff01d22cbc60884c317262f6c1118adf09fb225c19088d881d302c45a380330d6a2d0c350805f065a13ec6da85e3096630ec164815927fe4b1465981f70912124c0588b470d6a017c0198b430d761ae421e889f09fa102410e80e9119222fa27ec0ef1676159460893f881d310f498983230d7200cc2048c4d043a35ac7438353118605d4074815702a60e6c28744fb96262bac58a8b11161e1ee49628cb310162e4ca0e8da7109e4a4c4c582fb12a505669ff92d1242a13f473e8c1d02b2178c6da90811ab6304497284c30f72202c5c98da7109e4a4c5ed82fb171502c6058805e8953165425c8d7b07c30f8436b43c38db61dc4a6f931324dd02c641f8893087a237468588ee814f130c262838922d208cc69489810dca4edc823405f8d6a029c02f84df00662d0c16486a10c860f0c0588b15150a29345078b21167a2bdc5688b39223a178c6da84c501de10f444f851b16821c4474588c909522b9469480ff052b14043728b71052a13ea28dc43d01de1ad459084c3098a)) (q (ReplayFast.packedGroup 6 0x4e0c4e18d2515fa2b5c1808a9484fb0c8c0ba817b03d64b7413d827d06aa49648b54b5188120c8c5a18b0b16262bac58a8ad9161e4b140fb852d9ad60d4c05d83bd06022a5a0cbc05f1a2e00cc519843f083e224c32c8b49050e065c44585b11d490a1e59e878f050d065e019865900be345c519841f087e1d145a48b4316a21994335866d174a1a4c65382a50a5a50c400d855d013a2d2c0cb8fd905822c6c53c8b3115e22c0470e86ab101e12546a642c189322c145748a69158638741604b5182f6020421f9433139234944e54b4993ee29b451a8b0b27322c4c5758b1515b22c3c57d8ac50aba1ee465993bf27aa125c69490389467224c02f88e5107a28cc4458b5116921dc47618bbf17492d265a88a330b62224c02f88e51a2e19645a484e28acf2d842b38b3296c31da489e4b51946616c4449805f11ca20f44048d170cb22d44449805f11ca20f451985b11012345c32c8b4913f928ce449805f11ca20f43c38a3316c21dc436d94e096c328cc449805f11ca20f43c38d170cb2536c2714b57a0ae3eaa271c83d1012025c5f68eff2a16272c00887b919663bd43ad884d091250442c384e29467224c02f88e5107a1e1c4048d170cb228cc5a8ca57169305e4a784a578db6025c4e494fd002216543b9916f282128ce02f87870cb200cc4fe81790cca31343368ba5054a28cc51bc9c716661d845834a33994e28cc58a8f2d166528ce5a18ca7003606a450d92cd032e23cc50f81d30d8e07444268f5301de3a64a5048f3a93a23ca50fcb491fb21b64a2f859521ae2bf49d08ac294372c4c64384eb161d27f64e48eff139649dc00849d58db6346232fccf51702197c66b850c938f1d6c8d449c395d2349457849b98082502a4d3d2670e260d923eac7d528b926264dd881c92a71ffc3f881752995244644f8af886df2cd46ad8a89187616e42dd84990176418c2cb86d903a6077c0f08d1d154a0dbc55e83bd1e7923666ad890d27422e5a440cc3b06d6347415892aa90e7227c59e48698e4a03ea432d35f15f1217e0198f1c90af1aac9024827872a2d5a3eac6ab0bc203fc38d852116e91aee3928db48a0b30ec88c866918221f545408b3115ea2b3c35d8e4d274217942f1850515c51f5688c8c3b101630fc5c9945122461d2c57887250bca39344ef8adf06be4ad23a5d123258a1ee46ad81f1109e094415382ff1eca259c9d08737929a082a334d119187629f459b8b2f159a19a404d452189261482329c737095e1d3c3ab865315751cde59c87670ed22c0c3298ab68e4b1aac4828b7113164edc76d86c30556407a35ad0bb28b5196621e805f0cb210f4a1b80870d691aee5408b3d16622b3c355918d16e11a362228b4b18764464334871717061c5460886ab0d762a1434646bb8d5611145a591191876448c03a8b7112a21aec56f918d157d1aee89185e1223230ec97e8dd50d72029c56546b9a58a46349d8820a8cd329f459b8b2f1ab619a235ac8e5110e1e1c03f468d95ca2ccc568868ba7424cf2334cb37165e2b3435586a9121a4e846a6465f970247aa32cc2e51db9194e3bf8f031d850f865888b13162a202c5aa8445146a29b458784fb258a1ee49088201284a392207dc4c3098a46ba02bc2fd00ad017e35d86b900be003c35a90fb00661a841f080fb14ce50ac42c84b1813200cc9cc800f006a25fc4e88025005e12c430e8011029e183450f85b9139212247f785108c3b18343a78e230b7240a474e85bb1b6a178c6d690870da6040426281850c2a14149a78fd289630264306800f006a25fc4e88025005e16ec52f8db5143e178c84390810d9e4e2424490291d3a272426285870a221d140a780110a0a3f4c24f934f200d03ee02f86b90d760f8404c84b101f5168e46883848b3f1f1c611941081f7229c01986b90d764e6435a90fb0c1a003c4bf89d1004a1a848c9859f0022235c3e3838f1ada36d42f180ff0202131426180fb012e105477f87491f924cf497d40fb80664e64306919311ae1f1c1c792b5020235b4453864308421bfc07d933d1dfd167e01986b90d764e6435a90fb0c1a003c4bf89d1004a1a846da85e30b3e025c20a89f91dfe1f1c6b685048b3f1aec35c800f0e9e00cc9cc897f13a21ad487d86a11b6a03fc30685e3098a130c0808b751726272c01290810a0a3bfc36e87e51d16510c4618f75119a330a282c0ff098a130c0808b750e9e18347e4851b10261c5a1f0c05f0d721aec0078035142e05a4a4b86bb0d720f84258c35d10b10f8635d86b9001e285c01a8169139600bc258801107c2025c474841513f210ac77f87c719061d6c3dc8809109a450c65992770b0e504424489c909c71de428844b1942e003c01a80332732235c39088290dfe27247288eff09321d143bb84b087c31aec35c86b521f6464c01993990d4218341ca8db5020242040078a17006a05a44e5889312fe00941f08809119a3a2c77f875b0f72356c275884f0b1a0bec66d43e1a32636d407f8e5124c21d1477f92c51a4a356c65989c920521de4044941087b300a475e405fa86e017a1e1c7e520ba1f04385430f93822dc210ec39506c1017e35a830f163e017c10e8c2a861f1ad41e180331686017c16486a107b2336441888eb061e053c28488810b0e3c741f087a30d9d0ffe7c8847687c311146da91190bc6227c59d8ae7098a) (q (ReplayFast.packedGroup 6 0xc245978adf159630fc5ec945117261084053cbdb014d0c2642187b91a4a213c17a868d061118ee16b880b0cd10a1ea09809b165e1bcc56f409ba82638749628d5b050e248c03786ab013640fa13ec843108209f42dbc179087e239444394cb0d26199213ed1931dfe02643e38857121a202c9d0827c87c3210c5a38b1115d62b641f0856590164cba08fc05f112647bc08f446186421182256c1f704b91256120922088c3043c330445d805a00a42f38a3887a71efc17c884e8783244c5c880ff08c10bc636d8893001e01dca7088090ee2295a143d2c512461d6c3dc914b1ab6504c70e827d172e203c7058b7084fb1ee427591f3109d0896016802924ce28e20abcac325821264565411f80be196408f835d208610ec193883d10b205e4a3b411f80be345c4498659006628cc20f843f023e3a2c36d88cf00ee3e2c2ae815704fa0f04143822516422bdc5728ad114d62a8a143c0470c7649640f5869503362f1c092903684fb4c5c6cc422587a618ec5a18b4b078209f41789413050e282c5248b1f15c62ae4567952b1c3a34a48418e75045208921e9c7670ed22ab2178c3c1008e18ec5768ad51582264474c8a9301de40dc92c92ff01a607aa143cb4b114e504c1438ac313ce2a9c70e82f11fd10a1e5a58047050e203c17a885308b2074c92c859503c22a52143cb4b2826011c7ec828705fa3eec7fd845923ae0fa40e981d924b22dc40018a95172e1ef47f44287a8262ac45548aad13c638746948b71135e407c5cb84951db509f64fb8a6d146a2c2c5898aeb15b2321c57d8ac5155e45bc9df8d291fd2203c2fa87bd1a99055e3b994dc823f28cc21f805f1a2e196408f8157107a003c27141578066196402f8d171466107c21f811f04fa137c4538b43050e055c5428a4d141e2bdc59e8ae516662aec47988270ec615746ad8e1d138e1d8c6ad890d21060f4c11493f482af117402f8d17146610fc08f82870066196420f827d114e2d0c5b084ad065a055c53c8adf1662280c5788ab5072a38746d382f19ff605663de87bf11fd055e196841f114e2d0c89181590aba133c0ab8a0b14922bd455c8dc1205e387477a87cd05e1055e2048323258a13ac65981f70b0e12246b58353148e054c0ab850e895b017c68b8a33087e047c143845d083e41fc2568a4115be280c5788ab515964efc2fa916f210634a42db44ad88ba017c68b8a33087e047c14384ad0066196420f827d20fe2d845a18b4b197215948918b5710ae446432f93a126f62bd455c8c3506c20fa42dbc22921ad117602f8d17146610fc08f82870066196420f827d114e2d0c22e8a85149a283c5908af7167a2ccc55d88270ec6356c70e8e0b0b6e0cb44e3c2f10f8a26b2178d03f11fe0bc422948f3887e4c8a2dbcb3d0f1e4b8a22ec05f1a2e28cc21f811f050e2d840198659083e09f426f870f114e2d0c22e832d11e63bfc58d8a7914822b7c5988af1156a4c242ae8857072a203c7fd91d708b216dc03a86c712e221543df83fa91e71174196805f1a2e28cc21f811f050e2d840198b430cb2107c13e88a702b223cc5058a8115ea2ae46e08e1d1ff63f2447f87cd135b248c37548f388120c8c96281f71ad60d4c1e380d50101056621f841f2852003ca08882713a238744bf89cb1ff63f240ac92c488bb017c68b8a33087e047c1438b6100662d0c32c841f04fa2d2c4d4845d1dfe2c6c5208adf1662280c5788ab51596157470e8d29101e17d4112836088bb2d845a589a9083e15942ae865f163e4dec57a8ae315722b3c70e8d2907d2117465594c08cbf2d2c9628cb3010216c45e3832b02f619b42dd80bb017203bc1b18adb145226b455f4565887e003c3e393cb28210a1e449865900be00cc3bc8e51012a133c445865f1c7109f645389f714da4e645898aeb162a2b6458783950f724b143ad892304fa0cb45a88aaf05fa3fec75891d70b2623fa13ecac52622420c1118e5e823f28cc21f805f1a2e196408f8809107a065e00789fc823f017c68b803316860a1c5c3856500be345c0cb88f3050e4b34519843f0cb20e5408f8033170e1024191863b0cb21e2c13e83e3291e35ac5b78352850f065c0198a33087e107c02f8d17168619645a492cd050e2ccc5838ad1169612643b08d89194e16f41038209066619f422a86cd058348ec27a4287938e00cc02f8d17032e23cc32c8a33083e10fc9668b4322463f641438eff16362cc45018b01159615749df88570d690a1e019805f1a2e271c5a186591466107c21f8b491fb22d2c0cb8287013a2f1c160866d194d0a1e21f805f1a2e196404089fc832f017c68b803316860a1c5c381970acb2ccc58384991b1216f40fb8564832f017c14381970cb228cc21f811f9ca22e2c04085b102f60914335811f0e792e2e019805f1a2e2e1c2048323262e0204a9793b502f61a4c1088eb32a2e2d345b7c3bd01762dba5c3cb1315d62c545878afb0f722d447f48aae850f065c519843f083e017c68b80330cb22d2414389c70066196402f8d171466107c21f8b4916863f645a5843f1ca200cc20f8d17170e4c5c04086650cd6047c04e866d0e7a329c11182c115be2bc48418aca970f10fc9538e50832f00cc31d8a33087e017c68b8b430cb21e2c0cb832308122d4413e83e3291e35ac1a980bb070e0ef45b78b331aae2c1a5b7cb43264a) (ReplayFast.packedGroup 6 0x1964421805f208621042be85031c7105b62049241189a05d40bd906902b30ad4151409b8136056467b8b3c82b3026c0ac8cf71641056604d815919ee2b920acc09b02b22d2c1ca88d715ed056602f8659023e026c16880331686056422e816d0eae1d5467b8af7160e2aec5a382f71d160d0420f88cf046a0d9c07c83e08683196416887550eae1d14143885718762a145838abb05ee107c70e8361044608cc38885e701f22a8c0209099077a0d0456842f7968e196402f863b10820bda1f0c745160e2aec5a38aa300820bdc20f908315a20ef4a0542f7968e18ec47288850ca505b614388571876205c0b68af714ca235c37f8b7115822364578416d850e215c61d803305ee1c5ca288ded19ee190c5428abb16e22f6c5ba893f06c6027420f816d15a20c8c2049241189a3d34a29416da74205b217bccf7150a0bdc568832308122a1417b8ad1050e215c61d89a70f2a1e4c07c8aa307c208b43898bdb1576121c1de849306a6085459943e181fe03e4489892918761c6c26184bd0bc21b9484081f5019a4eb427e42f7850e215c61d93a1134e1e5417b823306be0d064d7904a85ef30ec38d85e10a010b4667b8b3882b300cc67b8b148137047c0198b4301362c7c5718dc1166e0564143c4c50681056659b8af5114e190c0ac827d846a10841b0415990ae2a04524830e81d3202c8918c1128a22e4c61f8c3b10ae08d45ed8b711b6a253439287b9258a4634537409b9086047c0198b430cb2017c04d89fb14e228e45858adb15da35a458e83950e9e1be45588b93046a029c0ac855d01d22b1c191840904fa08546b5835301760ef454c81e1026a03d45b8901f0b7509f63a78bd910862c6c96c87b9258a34942498a6f098e26544a840e995da210c6b48b1d0e9e00cc58580a71baa0e5451c8a7113f6196402f903d01d2412a0acc8410b6e43ea074c1a903b2108c87d8e99036e197c36940a785f61efc427409b9086047c0198b43014e0c8c204809b168e1d3c3b48af315c22adc10a8d6b06a602ec1de8301153d026e0538843023e00cc5a1809b0dc632fc143822501d22bcc53292d115aa202c5c194511726304411a87250c9d03a6204832316a600cc65f82870dc60cb445380e910162e0ca288c11224609f42b28e1d05a201bc9a3815906110b4670e91230e4a0b440ec845685a342cc22c82fb207d03a6204832316a600cc65f8287065a210c453865900be29f457080e910ae157416882f71c3a0c243de87bf11fe40e422942f788120c8c20f8505189a05fc0ef836b02f64e7410a92dc85a3215c53e840906460cb4453805f1012203c5b8892112da242c168841f1c3a0f847fd8fbb07f60ac417b8fe900790f8655b821506a62f141de8a9e85a331344728175110a310c640866d1c7639a2143c40906462c445758ad9172642f410a852c8137029c1968843023e00cc5a184fb044a30ec04d8af315aa2bc44058b93046a1d2a04dc033065a210c27d840906460a1c2ae809b072a2d34a4e8bbd15bd026e61d8843065a026c61f880b172609f4a4e8adf17124f6ca69884f25260bec67d427d9016448c5c9945117b2215c97e8dd5046a03ec5b8827d0e49026e61d864308120c8c4538a7d15c22cbc42b92c5013607dc20f84211ad631345b880bb032a05ec2dd92dd203e081455b42879876190c42188a70cb2017c42080e90b6e202c5ec8b931822464c77f912301f60e546f68dd5046a026c847827d929a1ae2053c11f00662d0c13e86e3050e30ec22e80a715e6299456a874f187e202ca288b93182208d45ed86ba814f047c5a5805f00662d0c13e828708ba30ec37188430cb2190c05387450e9e1d9c3b48b5b15c22c0c55b93a110ae03a42ae83e10c1e18ec20f9083135e19a417a89ed05a232a41f385b909122fcc3cb87b711861c341098ba48cd329f45b8904b0bee435c80f8c9f0f7a214422786d88c770f84472952f174a2efca6c460f8aba2adc53e8c3b1086017c404880f11ca2dc420f8a6b135e2a7c80f80410b723f842448e39170215e428840e9908216dc04c40a7823e2d2c02f8033168609f4143845d18761b8c32c80a70aba03a4891860f0c762b3455f8c3f17b251445c9823510d118ee70e91230aba30ec31d8ae128a219a418487bd0f7e40e49e28ca9175119a69c4865f8cda54ba31dce1d224630ec42b86b5061226bc3de903900a6214c22c8ca913161b1c2dc9029276d183e8918c3b0aca215c28286811ada477c56680c128a22dd45c94565a2462b8461f945117260b4c3928db5036a3be2282d1231876215c210845796e20c243de8fe48613448c61d884f109a42e481c40e980be19640198b43023e2d2c13e86e3050e1174053855d1876210c404880b101e2e9c53e8ae11a524e845b88921182a1e3c0748ab706122c0c1f088e5083e420c4d78239203e435c64f86d9089e2152184d3a11a5230ec9ea830920723a6422b85e10c1d03a62fa80e887c322143bf93308613137c9ea82fb0896407c50f40a79876210c42085b72326003c04c87c712fe30fc4058bd928a22e4c6088235014d0a1e421803313ee29b45888aeb15b22b145aa880b17b251445c98d29098a2dd404e8f1084fb00cc5a18843023e017c3218b4707c209f457985050aca2b5213ec033169611743218cbf114e196402f827d0aba0a1c20f863b2246))))) (q (q (q (ReplayFast.packedGroup 6 0x3f4a0bcc03327321d3c533943b0f521d74a2c8657116103a604d865900be05e40ba80e921f610fc0cb417585a220e40ba88da832f0b4484d88e521f6089403e87a718fd05e6168835d08760c9c84d891f257a21645d2852702f2199a074c05f01360b440cb80e91d161b7446782258ea22f9a074c09b032e20e440480e900be0da4453865900ee1e340198b430c862d1c11284fb087e0c3c04c44fb80be0b44453865900ee1e3432188df09fa0c3c03e85b109f50c3e8c9800f050e215c4bf8717046a0c3a27ec0991fc201f427dd3ed292651b20cbc05f01360b440cb88e50dba1f946dc87af2842429a168c887111251d49f688cb123d065e02f85b7013603a40198b430cb230ec112816d114e1e3432188e511b6107c0cb8175012e50cc8c9800f1f920a1c4bf891b1ae22674261852082eb14a498b8174832f16dc03b80990a523f840bad31927da22cc14f87b081d3196402f803301d220e48f8939928ea01f45e394931d4e1d42074c65900be00cc2db80e927322214443852921a251d2074c05f0cb200cc2db88e511b64e642949317263219ac459942680ef224c74688330dbe10fc46d80770a5251e204dc19701d20b4402f8ccd11d610c444b88e5184a026c529817511a6017c4728223101213ec44f8c49167913ee6248b4082eb0c9c21888970cba25da074c09b1f7200cc02f8b430136065c1688f1d0856294c32c80e909f621cc0a788eb11be23844428887105e14040ba89530e0905d621588eb11c2202446f8889006613f41fe8b7b07ba05d4a478d308a0300cc7a88b5e89fb19fc6448a5f22be0a1c84f889f15c62cc456788570e921c5c2498ba916e913ee0198b430136065c168805f1e3a03a42158a53088a196427d84fd07fa0c8c5bd83dd02ea34c410b82a289fb19fc44f8c8923be234c664845d050e427c57180cb01861d3c30e838f10ae51742f087150e36204c119905b0fa20fcc45844fb8cfe210c7be8ca723be227c8af88b1050e2b8c598818b10ae4f6c4ba849b055a5302074c42b0cb2017c5288b3f167603a45a088eb11be2384443882f29b6299a074c74f01d1138e56d838f158d0b46168805f032e0924449809b136a20f402f842b14a6196403e8cd488af2b941c78ad0881f1d6ca2c42d181360b440cb43c1922a347447c83c101fe455a178d3a1175216e45c88943277242e42ca8fd285a3017c12488930cb210ac4da8a53107a01f45334249912620a447588da832f065c44b835d0136196402f90430876237c477882f285e21620cbc09b1f72026c8e480331686026c1688197081e053c42f88650492103c22e82f10cfe297c42b85bb091202ec84f889f166e0a1c22b875715724c0c56782150e1a1fc48834457872a16ec05d8c3b22922b3c13e83950dc62dc44908905130626f440e94511baa23e407f8e6306ca127c11685311572085488342f188ba017c5448b3b05e20d0420f865f072a16ec1b7823506c10dbe1ca8e1d10ae0a1c61d8b71125635c45e28007001203344d7905a8683294c040424990ca4724469864308ba09241a0874924390d061ca8c3b182219fc52f85bb113e2a0459891491f92463c24c8dc9068238742574341872a19fc8c78fc9150216ec42b8421211e53044cd80c10fa909261ca845d1876234c207805f15122cfc59a828710ae1d246ad881716e2244c46c888115a60bc44178249083e3874229903f054e1f143754249810a267c59a8749167e2a244728249110e0dbc336901f0cca198c15281750f490bc632c942f14cd065e04d8fb91126017c0cb882911ca107c04d865910be0d043a284e313aa0bc41118b4b08ae227c1b08ae288af115c57c44e38cb220a4449805f11ca10fc3a28e51083e138c44f8ae316623d843b1876115422ae45828041099e166c288848914bd138e3a2889300be20a4472841f00662b9c59a8ebf1ec21d845528b09262e0104267859b16c614421a0c0331686026c0cb885f1126017c41488e5083e0b441128c3b06822a043d18b3f15ea2b8c6e091df2292387456784af16621dbc17844af9f92463c481892f06c62f1407f80cc8683244442f889300be20a4472841f0cb20d043b789d5113e115a178c6db11260bc222bc2230db62b9c7b09083154a2b4c69c92d504890d06449805f1052239421f8659113e30ec20f8a8915ce2cd4533839510ae356c2ae8e1d068216e437686e90b7a0abc80f890316e225bc2cc845306660fea1a0ca6715ce107c24484991612360c73084cf0b363d84288850715490bc6a728d9885a3026c16882f10e9e234a178c09b1f7200cc5a1809b05a2210c4778f1d11a6089461d80e915021e8c59f8af515c63704143938905e2107c70e8cdd05ee204ca6090491ae10bdea288d7085e3196402f8a531dce2382074c89f01d22b9a168c843032f026c477805f1126236c4048c690cb25114178800f09c6065a04dc05f013605b6474842b0806237c45e8889228e2e9463e411f844625da04dc09b112e196402f8341023e2c848e68bdf2349052600789ca823f0d0404d889700be047c22b8bdf05a200cc32c8b43208610ec40485810aee05b40a48757095e0bdc55d4149864e10ec44b803317061c5c583822312ee0e140778dc3076e05240a685150a1e1f043c2445780be196444b90430876473442043e1a3ae31aa1a0c11f0136) (ReplayFast.packedGroup 6 0x30f44e647939a7a517ca3d845a8f0f1efc88747659ab21cfa3a8c55506b24d2c2e8869a8e973e9c2eb472580662b745778b2b1652208c28446ff806629d2379c6a30d8f00cc56e46c180c21a7235dcdf715e91ae62bd863a8d673dec58c46ab90b616f434fcb0909322cd234ac55500cd1a4e11e8ce68d1b45d454183de8cbb3dd432e83de8cd74da403346698f964a7a32fc7ef251519761958470896f12dc25d8b728cb319d4a1f4657909a1c542c685950ca7120426342518dd6213c94982a704a2446a328cf35165a19bc58b464f80163f4231dc1cd0285188636d8c6f121e10bc5f5437380ce310c7834125824a167c1b9457791d210d423c4373877e51846654125877e0dcc05d8577024a0efc1b980bb1e7a00cc0c98c368c1f2c5c5918b2d0cde32da1b9c3730c72182c0198521028916de1df804113c10dce2db8041077e04940b080d5139a00cc1b945b7824a01041df81610b3f03544fc414380661b0209ec8bd0ab21a6a092d2f727020494190813d0066050c07783bf00823c2c8cc81d30b6e16067918b16827b050c0718e3f0bb21bd42aa944e824b050c09e837101c638fc0f285d9289e04942aa83250de904f6019814301de0efc020858124b204940e9813d064a2d0c665859f0b6f2d0c2db85e19e262c8a2dbd2671c9612cc5968f3514be3c5436c458182860efc2c0459f9616392c58645218a4216ea2c0c1e527023c2a0a1c143077e00c42bbc3250acb0ff41aa453ba692128c738452d8d461872294c66f06a31a8c1a845219e6a19bc59645079ff24924033450580661b044704503874614ea280c6db0ee21c121a8c6111db639fc367848906a113f619183551d6603941618066897f08e44ab895b11ea01d435484bf0bc513ee9a8860489af20e441984d689631b6c78644af8c462c4a20ac1af035a0d8a1b7d14315710da61048b8886834e8443042258fc63dcc43d417591263aa20b6cbfb142e167a0abc83b1a7505363b9917082972aac1d58a92823b2fd4771884c816b0e3c73293a11f920a1c42b8d4c80ef079447d405fa22e17c2019c0b5044a01dc44a805f023a00cc41c8825136900ce112805f016a00cc2158340806701dc05a82250b5a00ca08ec22500ee4aa403b85ad112a089408e8e870101047603b85ad016a08948ae842b0067196402f803301022f1c60b82a3276a53d494040b5844a01dc02f80b50b5a536482140b5823a089403b88950d66047420a822500ee225402f80850b5a1964019815716ca17fc077814b0c6e36ec9c08fdf016a33b45e39477174a1a4c20f84b0829701dc02f8225023a055c5b2865902960dbc0a641578b5a15e471c414b912a134c41e9260823b089402f81750296047403b86e12541052e08e8225010a01dc44a85ad00be052c0a684cd1d0e36ea0a6c89500661904a5b414b844a01dc0a586371475052e02f822500ee22545ef811d168e00cc2d694a5095e052c20f816d16ca17fc077814d02863a640ab840904af0c8c1aa416d8066225402f8bdf21e616b425985790c420da43318bd90cda2c1c6d28b328297089403b889500be2f7c08e8b470f0605b42d6865904ae20242be858125da1c5c3318b650bfe37b41118ba5029605340a18ea321321d9455c8d91156912be5a38b1316222c544058a1a823b089403b865909a604748b091e4823b01dc02f822509a62d9407794ff11d2457420f8033010a12bc08e8fdf016a36ac5e38ba50d2612c6a8b84b106c6526a258d4b315b112be2698b6506df043404042d18c5e51c2112c05f0cb201dc2d6889505e250bc112805f05a201da1b4cb3918062cba187c11123290bde5838ec716650bc60078d4685a322542d693ed053e102c9408d46844b01dc02f85ad0f0e22546a34197a81e16e20bdc8e5248a237a0bcc813265d053e475939481d309140b4409b845a098a03bc09b0cb2017c074814f00ee523429493170cd605ec50c414f86ba225c21d909b14fe216203bc09b00be05e40cb8885110e235403b852926b61ed203bc179087e10ac20f803301d2017c32c809b00ee2d0c8f88a672326003c04c9429285612c44e8802512fe053c35488f30b761d3c17b881306dd065e04d805f032e14a498b8e38832f05e421f842b083e00cc074805f0cb2026c03b8b4314ce464c007809928522744012897f285612c4354814f136a23cc404874f05ed053e21f8a67006647c4215942914be12241ca841f1c3a16ec007897f004a2744421814f260612bc865943a82f3026c0cb8885110e22240bc8839170a2df4005865127f505e60cb8889110e2214074805f14a6026c53f80330cb201dc5a1939914ce464c04c84dd13a20094a15897f09621aac35482251012208c5cc80110e9e3b6c24491df28a2375405d81790dc60b4404b82f128721f1c3f389c507fa0d5438287890776291a168c74f1baa51448ef8edb05a20304731944c85a31d3ca2890f50d521aaca2d82f708421c920bcc03327321d3c76d90f523be299ca1d87a902f248a41f88308844b29fc5338889110e22145cf829f1fce4ab4328869e832f03a402f8a53013629fc019865900ee2d0ca43909b11ca237c9cc8a672326202441189d1004a0044a15897f11de1d3c76d84450912477c87a94511baa02ec0bc86e30dba0bc469c87c728720ff41aa87e70776395c84e84df017e)) (q (ReplayFast.packedGroup 6 0x34e43e38023012e0bc40198a770de2003c2dd80bb1142273420493271c1e42721cdc023012e0e54178803314ee03ac378800f006a25fc4e88025142e228445189cd029205a41cd8099002216ec5d485b90196122484189af0466468477f87e50dba1c143bf8e2313910e6e473882300661f7c1cd88dd19ca362c1e68e46873722143d442f190b20bc43788023012e0e54075845305de11540d8803314ee16ec0c281d30176003c01a897f005e27440128bfb142e228c1b083630b32052404f812902d2427404c815b04660ef43e389af066a41840fb85690ada380c14442f18de2008c04b8395006629dc2dd80bb001e03ac01a897f13a2009450b818b05e2228c1b08363029206dc04f8169013208d411986a520c10bc61f380eb0046025c1f482a90f8e34e422c932703c24272075c03314ee17a41cd90fb112a008c04b86f1001e00d45fd80eb1e223e9c61c8c0505e242744e486a103c2383c647866d08cf3bec99140eb8046025c42c8395073643ec20f86f1006603ac007889514ee2744012903d0cde119c22484470da61b643508793239a4c8a233c03314ee008c04b8859072a0e6c87d841f0de203ac33785b9091216ec007897f004a0cd40cb81f71dfe119c239870b0dba064a239cc430ff61f942068e1288cf00cc53b866f112a003c446888f0e161c2417887ef0efe1a840088deb139105b644b816c81d71f1c00780eb189a119c0be819919010e6e0078151139a00cc53b85df083e008c04b86f1006a25fc4e88025142e21642108423114605240b480990d5a0e6c008885f028639fc72583470d4603ec26189c90e2e20240c088e50cde146c78880e71dfd0e6e47388230a0905460198db081d7003c3e38d3928ee05f403084071c25008e0078035005e2fec50b8033004629dc8c980eb0e8a217c991831702a20a3404c83b9077e1d543a487c7213a272477f901d1e2212942898633241643ea075ca17006629dc007803501d602640cdc1690327228c0a44151862e1c84475877710523b4a075cbfb142e008c8c98033001e00d401781931392197c2db819b024a0efc0f3852d0f8e02ec0a880eb071e0ce419b85c903ee0f9c289850f050a1e041cd8473117a3b520cdc88f17f6285c0119193006629dc007909d03d2482c031819b1f4e1bd4788901d0f8d197e0c989c917f6285c0119193006629dc00780350cbe427490590fb112a3014788901d10b61f1a32fcbfb006629dc007802f017a0efc0ad86370c7202ec87d8f110cde477a2dbc19313922fec50b8023232600cc53b86f1001e25fc01789d103a6197c84e8125077e1f1c1c7852d0176054419c87c103ee43ec0a182851cfe392c356846908e6130c5ed8d5f11c114b60078193139204943e381e717f6285c01191930de225fc4e880250b6e26fc80d852d29063c443c090fb016a05e4008465fa32600cc53b86f1001e00d45fd920b21f622546dd8c050d424a8c78845b797f6285c0119193006629dc00780350efe14b484e81e92416018c87d9349112a1f1c602901d1e2114b63878bfb142e008c8c9803314ee1114007897f13a2009409285b703ce406ca4183171e2243ec008866f0a59064e0198a770de2003c01a802f17f60d1c87d88950cbe427461c83bf1e2219bc2dd85b90176122424c815b1dfe079c0c9879505e21a847119323062e1df44134795806629dc337888b111e1e543e392bb0faa0cd40fb870b0f6e310c4588a668fab0f9c44787d48f2b223c10a937c8cbf00cc53b834721f6225426f86f1001e049c3ca8f110c8219bc80e8e9b0b7616e43e3888f0176126432f937c8f2b049c0198a77068e43ec44a800f0b4e0bc43508795002240643368f6d139a27e4474847113ae22fc63c8c2720e237823cac03314ee003c450879490bf003c01a8a170e8a1d6c3a78eff01321b6c449873e90b727e42f44827801e00bc50b828d05120e1c1dc83bf03ee1f1c6f7909c904b10c41bd4817883e420a3eac42b07bd1f0644a8e9a8de31bc431589c88de3003c01a8bfb1ede188c78888951809197e10a8efe8a071fbc6c640e7894a00d403e808100fe00bc073877b0cbe1fbc2898511111618cc31c859d187a43ec84e80970a061f042ed45038cda1a3c7218a7681cf020403f807d0a061b740a480e70d1e2842073c5031116129401a8081005e41e42ed863901ce168428886f10f83230ca01907081cf018c3fc8c8101cd140e25285030f82018c03287f906e61c2c3bf8c8104311f06281808100fa01fc25287c121f6004401a897f005e27442d08f170a22182c31c87450ee21dfc84e80990066504453b852b1cfe392c35684c301e603dc3128b9302921f94a534503810201f403f84a50f8243ec008897f13a20094336868f1a8a1a5c53b82a5298a1fec1838f170d461d1438580990c1618e40fb8217213a1f1c36986590d9e075c2c985031cfe435c68e84c327791f0687386330d2e3c5a28dc03314ee146c2f4c8a114cd146e2f488930132225487d803314ee392c42c86ad001e27444bf8e7f09862f6c38b880910ae1a8c442878d004a146c0c0881326461f7c47387a999ca1eb20c0c6cf0da652045b88593127e266c0c087a78a3e193228dc9d112fe130c5ed8717004a19b433a86711df60044409851a8bd3003c3ad85e926451e96030829f1b791e8e4768c668f2b) (q (ReplayFast.packedGroup 6 0x237461289b58b06050a4d3c57f132b0734007498b9c7a15f43d7497f924e0cae195807c81a304e409d809f01a112c640d84b092af1d1c4a9c81112a35034426492b91ea12445cb491186460f8a47dc835192915363d787b50a9a14aa479c8db11ba3b3c0e7800e91b3178c2f386a31ef5235e1d98c7091ab222c6e6834b0bae15542ec48d3886e3242440c2fd0ebe0972439cb790c0d09463a38c0b0f9a0942434cbb723a1219677988bc90bf10fc21e800e90b71afc007482d95a22a3c5608ac31057165401a482787be451c0cc806681b7036c03e41e9a8aa07a240bc223102d16ae2d5807c903716bc03e4807801e0914987479b8db61dc43cd47c78586086a3cdd4ed29bd167e3e38b248a0f1b7c2a68d490f3505560aa86ce864b22241a940d980c6018420880df250e201a03fc3b900fe0364209832506aa4bd44478d98864b01fc06ac0d500f90366446859f199501fe20983b911d203644748413077201fc9438c510ab2141c0cf8c290f3a3bca03fc8e900fe42d462840d9864a332c1a980d90586019c2ac8c508b6316c403e47d58dbe36623e3c75b1655155e0e78ec480ff020433585570ab201fc03e47c1964a2ca49628b2a80ff03742d585da80fb01f403f466b87723ecc7fc866a81030c94444888f111a4d4c03fc08100fe003a3cdc79b0e711ea62ee85db0b4e18fa3cac5470f590a2651382888f07226c12087770bd11c7e416882b001d1bd626890b7139d1bc655f8aa7045a3b6235bc8931189197e2678fa08bd31b7c8a645c98c720dc41de8e2f232116de587875b1629168e1d8909280b70804002805b066a062c8454569875e50d46a28c808a5b00cc577451b877a01043bf92d52816222419294e08a0b010480581131bb6070c54344d9805200ac238c3651451119e30b86d288a31dfc63b439b8dba1f94178c8bb0e0a155465842bd908e116a10cc443001d066e9f28b1483270c8c20483e31916018403282b90d3632020c0ca9f1672364c581415198021c5a0a4c32308123e7492040999f7a153a04bc409117a22fc6098c430ff60664645403583c218b436c402f96021ee458240119e1e2c3a007c03314ee003c01a80110132285c0cd402586720cd40c582b12371008e19a86eb0dda0ce40c582b10d6d00460198a770bd2003c01289bf004650443ab80110f8e0e841038f5f066a1edc1f388bd11d2216404b822d2106111c12e4011806629dc0088d9703250046387801102920c840118bfb112e17b41d8909d142e0e1420f9411001e27e404b83a7005e4c8c40d8d8a8293008c00789f90de210241918d6b1902383405d866d1a1100be011941117f6285c44b8321070a17b420f83b11f764272008c00f004a26fc011941113f2025c01987570e1e00d401781f727d6086c84686eb00ca1064244852b1b1600443c287b90b42052428887b11392202438f4025806629dc01194110eae1bc400780251e2205444e68859072e08b433785bb017606044fc84091ad6025c0fb825d05fa393c99141818de2003c0128f11006629dc011866f0b7212240a889cd114605243f286dd02da1c2c2958065043105b63f286dd218d039e4098180804b0af4011941110b20094741814925fa3c949914025801e008ca08885901ce2724238803314ee239c008834725fa43ec7d38149112a249a011c00f006a285c0128eff01d6008c04c40eb912612fa011c70f0046136442c4023873605b4378800f05e23c440758023012e00d45fd90fb1f4e2254602845118722724350909d03c2383c8ac8c8f0cda119c4e644d982da03ac0118097210608cc11a8e99001e00cc53b897f13a234a407f86e51cfd05b600782f11e22009477f87c7042a05b48c984d9110a22244498895123a026487d909d01f238ac62f89c889b3285c0078035004a3bfc25f809902da464c3e3821505e23c4401180970de214144e6847101ce3d2448e89c9213a13643be8011230a43ec22881e11909141650b800f006a009477f84bf013205b48c987c7042a0bc478888a709b21dfc4e48d39123a42748c28fa7124e4cd226cc0251dfe1f1c10a839b001e03ac0118097005e285c1458289077a0bbc882909c897f1dcc36d873e82db093c0b6439b8046025c127800f072a0e7c0b68a00804b009415ec15114cd0096371800f05e23c44075803314ee008c04b824f0de225fc01789d1004a285c23882bd0022217c1cd84d9065a0e7c28288bf11861edca668513050a146c3518e4b1cfe14b484e83b72326420c8fa8d2901fe4a4c07d84be8a5b00cc53b920b10b1146e00782f11e22008c01a8bfb142e43ec7d38895180a351c61c85a32745144e15f831c8a0b003c26c8023012e0e7c19682bd00221b8c075802f142e0f9c7138d53066e114c22a833505120a1405d82f5040214147a1909c8a0b074c0078023012e0e7c1788f1101d6093c378897f005e27440128bfb076e07bc0ae91930f0618d48418e99082a1c3c87d80ff097d13663e38409057a1f1c1cd800f05e23c4423886e30066230c6cb871d1de63e7a1cdc00f00660bc478886970a561a640be8d4514ee4f740c942bd801e0bc478886e301d600cc53b8023012e00bc50b88e70fea33c43e383e71c4e0e7c77d8d450d2e0af414487770f02136419b8099139202ec1a38f4321f648fc84e42f1806629dc33788590736) (ReplayFast.packedGroup 6 0x1a420bcc74702f1071e2d381c690eb0c9c46945a38642168a06ec8331bbd01f606e807c82e305c403e417782ee01f206bc0d700f902ae055807c816f02dc03e40ad815a01f2054c0a900f902ce059807c813b027403e4719874a46ca33bc4cd0c6e1802302c6290e310e0e44a80e79036181206cc7e506522c5c31180d881a7034c03e40d98fca036459d80e7065200cc5968b170fba2d043a787b710ea19dc0af85b9109a20241c189518d423a7243ac7e50fba2d0459d874f06522c5c06c80e70f6e22544a8884f101221d420f8a4b91de237243ac7e50fba2d0459d874f0f6e0364427881110261fa457c8b6701ce2a245288a1302fe11642298b6f15ce21d456983e91496527a43ac87501cd2dbe3ee87e5112a23bc43f4b67874e0ea41ca839f157a2a945738ad301be37424a8c7dd0fca1fa40bf803315f22d045968a8914a2284c5b3881120721a9c3f28af9006625445964b678fca284c54487e902fe2be43ee8b410f6e00cc5968a510cae40e45b2c6a712a319bc9b046578e9e25421c1c8ef1cdd0ca619480e681b3039c06c8329912a169c4bf40d98fba1f9407384450bbe2d0459d8033165a2a2452887e902fe1f9c3db8b170ca2188c44a80d9083e0ca47a286a10da606bc7a743298c461d3c2dc844515122944509884d109e163416683830da606bc30a90d706520be455e4383909e0b34426858d0d4e2484604865681b31f943ee8b410e9e2c5c31180330ca22cb45288a130fd205fc3f387b701b2074c0f386d3154a1a843538329157a0e0c42782f9208103663f28033165a1f743f480d91bc62b4c43ac8950dba143640d8d988707202444a8f45208a4d5c57340d98c4616ec05d844516821d3c528817f0f6e2a9406c8b091c4616546be856d0d4e47b436c40d98c6e405c57380d915a63a640779357017a2af206cc0d926ae2af2194c6291bc616ec56980bb2691057e33b85390b7103de194807c81cf1f9459180e7154a187c0198b2d0fba2d0459d874f1512294450987e902fe1edc5b0815f11de2be44f983a91c1e19c43568e4b1e9603dc5739039112e387c427415f8fca00cc5b08b2301ce2a9430f8b2d1c963d2c0778ae7112e10c4307815f064e3caa0afc89711ad039e3f28b230fba2d0459d8033165a1fa45b0916d0706039c22281e70a1a2c8c59d8a89142617043568e4b26ca130c0778bdb02bd14365448a5114262c5c328861c82bf1d3c0708639094a07bc68d815f0bba2af401b83870cda1be413188490d9d039e1c187e522da00cc5b087dd165a2c8c5a08b3b0e9e1fa40bf87b70f1a2be4725936510ae039c31c8309894a16ac7bc40e7965a170426186ad1512294458b865101ce0c221c1c7e522da00cc5b087dd024e2cb45918b410dc62b9c1c18af90a1a2c5c32885b91c463a74814849f0a42392c843938921122602286c7dd0fca0e0c47787b700662d848b688970a1a2024699450d96822cec3a78875109a1c542c39365096618e4252877f0a190e0e3f287dd00661fa40bf81e70706225c218860f16ce41bc5b2800e96cf225c36e8b6726162dae2d5889096cf225c0a18b65a6de3b5a307c0870106050c0ab4383876a11148b68b61024e2c8c59d8b2d14a22c5c32883830a421ab4725860f017610c407781ad0c2a3cf41648eba96c701045b54b61965a1a8c5914753963a1d4c5584b5f85420bb24f9caf903c22a92090c9f302412d5e7bb807c96a31d4c75849d38446274a04ac837012908ee11d807c82e705cc03e4b4d86560f7a41ac3e728950256007883501292d261a9841318a222f40d18fa905862dfc2ac88030d352cfe2ac847908ee067c15f806694bf1a8c52f407f882601fc45e4aad998e156445e4a8d8c2e178c76d84670d9e40a40f1855f12862a1e4c684c89507221444685ec94ff02ec8e34a6f81be466250fc033143d29ae0719198830f061c0c784668d23038434885d694cf2d044508a5f80662caa52bc0e326851fce45f869916cd1c8e1bf816302c21fcc07081ea821b01f4391810d2571294e0e794e2948f038c8d54a3b83be1b5a379c6f315b528ce301919102b928467ca8a11167d05f67ad8d450ff64702057c32708763ab446e8583184a21046fd82e502560f9420680af02f9287e5958a1b91462cf250cc6bd105e39ba508c8a3165928065758de31525233641c883b001d16be2d7888b119a3a924fec1cd201127e680e8a98817302e403e411591ba073c46d4031822a00c216dc2e905b621ea3d0c2fd10862b0c3b587a082930c8c2048d6b07c602a40ca814893c7237c21a800e8217042c5598fc11f7e0c9c21489e3241e27e24f1cfbf1f8210a41c38aa707462a3419390931562185c0858ab313c6226c80980ef1c95278e1c38fbf13fa3efc1c389e293fb0b844bb49e3848e25da085caa707462a347e08fbf070e0c9c21489fd021631fc1bd837f05c2278a4fecfbf1f822a9c214936c904f1564005882693f3228455e431b936a2372159c32708ea0c6c15983dc86370c9c18d82d907b9278e44d82468ea31b7c92a43c38fca1b744ee83c30ea11d963b287388cab19543d2857d1c7904f609e88be90cb106c432487f94f621fc764800e93c300cc7e249d581be42524e8c0990a9e17fc30080851b9d27360e781429397107c7dd49c99f86383a3a8c7511185271e019869a937f)))) (q (q (ReplayFast.packedGroup 6 0x89416c85470632309c3d140138b7e004c1d383ab072e0e845328a5514c2297406a91988b7f004c1d383ab0742299452a8a5d0b7e18ac311861714d229b4373cd8514e116fe544909f0cfe15969e38a6c8027012c026806900d601b40248565297e004c3a2824f012202344d4826320a2088c0fb85bf0dce1d0c542808106b20f9c39347438e8a1b7c046809310421dd43a190a514d11c9e0488093271e2994209913915111b9e040835906ae0f9c5d7938f14ca0eec52a82d10c3e3e9a2dfc7450aca093c4d4808101761d14828808d0aca093c4d4804b009a01a4035806d009252fc009808f0b7e04ec52a80e314da51fc3a2809101263434534877510aa2a122dfc5bf14e2206c5d74259903609622dfc61f0c2216fa009c04b009a01a4035806d00921594a5f87450dbe093c0488093110e222444d872711322984538839718ae29a43ba8a85224621544d490510f6e1f2437381f715120af41ac88c3017619b400991df0c3e16fe53680e314a9004e05d80130b7e29b215ec08f07ce104c15e8a6498af0e5c025804d00d201ac0368049297e093c04680930c3626a482884f503ee122424c8a6d00260d642ed800b26961eb43d7854b056e019a009c08f0176038c0098a548acb1d143b7877114d2159444d889914c229c41cb861b19e11596676876f150a1d1436f8091011a159452e83a104c6088c62b91228acb1dc4534876f0e8a15943158cf08acb0eac2b28a5499e32a1436f8091011a024c82884f503ee1224782870a8acb0e1c1d3839714ca298419080d50ac933b63b88a690e8a12cc315808d012613ca675c1f70eb933a6190924e99cf1b7c8334ce5a4561b4a670c3b91931149e2d486630102149c3354cd9a62a1822529d4ed14a5335e89c8a8489e31db42784cd5893e3fdc2644cc990364152658c623175232c42dc4cc386560f8a65cc58d0d4a1b3a65bc65901e62dba65ac89d180932c66b691a099530c8497c4ca387ea1a1445845dd8cda177264ec7b70a01325e2648ff7093913ae2c6880d09d532563f2839b13ba22ec3bf8ce297472e8c79087f2992322345e84ba3974622ea4b8c7c92285015e103876907421e6c48c891512e2242c02b83f8991f226c98d93b306fd322e06b85d890cb219409e4c898fd21c1a4c5c6dd20ba1f9451f870513161eca642c32b112131fe07191630bb212846e64c3f81c630fa1d2c1e1074a04e246ac32311aa1e822bec7af0f6615f429547538ea613e23b5c0870106050ca7b462d874a00e43b581e10c5a165409d9035105602ec6ba4c6f911a01f45274c6b95ea2c144158aa098cf20ac54e42f78cde0bda631cb2f1662202c59941e9885e07a262fd20b15ad316641087ae98a715ec0074c478ef233aa622c8e7142130fe5ee8217188e095a5eec08106ad0a9e4268855054e0b3c7b2452d8d4614b25acc77918dd2746195870091e723cc437cd45083221ba479c5ab115f22bc62180e50836176c3818d76915f01f42d585db094e500a437cd45042e01f46bb47a180fa0d62094c62f0d46392c09484668f371f345c445898d4a19c42c486ce8de301943fc886e8687226412c863702221e6c5ac432980662b244798ad3154e0d0c5668043151e2afc61f8809115e2b14a37920b158e22544e588e7174e1e84194863315961e144e884b30de1272e44a8e6f11ba10f442d48af90122b04553866f115e383c44a86a117ba23944e58ad0987f1be455f432986523a0c36e88e70f5e28fc4ee905d094a1e22479c8a1187d0d0e61f834311422b4a1a1cc3f151e2afc1a188afa4162b1a1a1c8a7187e2a3c55f8ac129522a9c52e89e7144a0d0c56882fd0ed251bc0f08fbb0846108452187a1115e23cc0c586750cb21a845bb85bb158923ce47f90d7255e3ac2457c4d10ed2175415882ad0446369c0b48809159e42ac9628aca8f432a3c56081e115a229744f38ac30f4220b49578675115d0d0e44c882911ce0d0c4794c3f80662b22086c88b021930d64099344985b2a6c0648b0c9857020c02092f71a090c3e44a885b038e0c3c0074a47877a291a614c71b05aa1c5260ec3b122c5305e06b8160982b18dc0208ca11bca206c0f2900b1f7a003a42dc6bd10b5302e3b084f4980f134c6ec4c0390522f2a600c8a717d505be0b78efc97f71ddc120873c97e70edc5f94bf790364bdc95c4bf382262fbe07b8606885b10b4217800e97d700cc5084be791d620a42158c8296f70eb42148c71262a2dea5f1c8851fc51cb636786d30a7a1cb25e6c811108a4f8c87b46ef9a3a19a410486ee835706ac0b54bc78e722efe2598e7e939b15ec4e64bbd8b56353a457c3a500720bf40f0813b1946290c9588333115e23fa5dbc07d1ba1193e3f9864f1ac10476705811c974b090444d8eaa91c7127c68f8596837f0c5c475843118ea2e6447181bf21992e6621883b308ed2e5611b8ed886d31f341b446218ee618847084b8b876e18dc2824b878dd61ba4100892a970b1d7c17e8d3d23ae0f8448986691d612df656f875b15c92de63198d4e96e740a424f44e789c2139c2dc4b418b2a2d025b7d3ef278902d630880b484a3014412840af806602ba290c5b50a412d9e33f88b089d71d6c2754a0d86ba283230cc6272229172609285c88c1b18ac64742878c1a0a1a180c6190601234e0bb94f08e8f1d1c60546918b52) (ReplayFast.packedGroup 6 0x120410586ec86fb0234049849918150c6653c8d0f1ba10c1652a81e90136004c52c808d011e0c149eb90e8860b29a40f4806d00d601a40268049009617dc3aa83048623026c009831114b107a60f494168623003c832841f085a4f020f4c1e905b3185c53841e98c16004c52c83af10360b64315850514d1026e0098a59070e07a453283a9072a2954530809b0c16185c315862314e229a453682c38b561412112c6ff041f023c049924c813707a4532839514c20ea452a808f01261b5c84f86a10dfe19bc351809a83d3083c54488e903d1083e1c3801314b2089452e83a3071e2954530820f0c16185c315862314e229a453681130082305a112c2d9041f097c37f41e9841e0e1c11281e914ba104c5a48cca83d308940f4801314b20e8c1c78a5514c246d47eb860b0c2e18ac5388a69022638842348b62844b08942098a5d071e03dc5304225802629640f48311041e2a140488093117a22fc3db855900ce068c42a87670eb61d3c1128a6914f229f4530853b071e29720f4c01314b207a4530838f00fe29720f4c387058629541d18a5d08260c8423b81e908fd0b0e0098a59112e10c472688dd00ee160c4da8a232379083e1078a5d074629541c78a6105862a248da8fd70026296431583190f0229a218cc01314b2185c3158a71182a29a2161c8a10dfd097e339909e841f004c52c8387041e29541cc8a6104be2a2416c808f0126427c33686730cfe29d4536889f15021b5c350852684bf0c5c8cc841311da331423f842f2255083e0098a59024a29a416c806d00d601a402680490096313c9e394bf041e29b2112c01314b21d6c3a78a7914fa03dc310420f8ec2512204dd0d914d9004e161825f14ca0e9c1078a8501362a24034806b009601b4024804d002617dc3ab824f13521fbc1128d8a8587083c542809b1512239c3fa8fad14da19b4851425f841e2a1404d8a8911ce097c1c3854707420eac52e8a5518a2104c45c88bc84bf026c544820f150a30f453686ff0cde188c034806b009601b4024804d002617dc3ab8091011a023c04982630da208b43508e4d14c1026e1078a8500d201ac025806d0092013400985f70eae0244046809b14ba0c641cb83a7075629845328a5518ea23ac1618113199a03bc1118a710d42097c6da81f714ae29b218cc09b14ba01a4035804b00da012402680130bee1d5c048808d011e098c111822d14c20c8444b82c314ca116420f837d070a0ec40778a550c5e04e2161c897064217aa04dc20f150a01a4035804b00da012402680130bee1d5c048808d0742026c1318a61044610ec1938897070a16a453288eb13fa47a2107c06900d6012c0368049009a004c2fb87570122024c28e8a89041e29741c58319058629e4111822d15021b74530843b064e225c4298855070a20243db87af0f5a410c15082278af62652107c51d15121bfc196820f14ca19cc16c909e841f1474544806900d6012c0368049009a004c2fb8757012202340478093074e4144758826308b21f24113822d041e109c4b9894a8a3b01a4035804b00da012402680130bee1d5c04880930a3a299447485e914ba214c04d88091cda29822f4ccc705b219b484f451d914e01a4035804b00da012402680130bee1d5c048808d074e1b9c13185e914ba0e9c034806b009601b4024804d002617dc3ab905103ee0c841d3808d011e4e3c1f3835906a602ec1d8851d14a91b9e1d3806900d6012c0368049009a004c2fb87570122023c0499051040e214c758809b08b2202c3ed842712fa26ca33cc66f0db117a61168a60871701a4035804b00da0124026801313b217da04dc06900d6012c0368049009a004c2fb8091011a0e2c04d45bf951216a61f6938e8a8f0e841cb8a5d06422982192d2c515090b0e04880930ed21eec42a4013809601b4026806b009201a400994c111461bfa112c3e7271d088644f94c08027224c1128a890442004c36f82c305b3188c315862f0c2e29b453486e714a90b0e84f86730cfe29d453685a91b310af607c81388027004c1128a890dbe29941d382c314f20af454287dd219640cc24481f720a21db45348ce7251629c45368edb0cf21bfa15ec09101261da415e81f71e0a1c1a161c22515120244049876319ae024453283a7011a1d8c00982630446224c2f4422194ba0b0c542804b009a01a4035806d00920884a5f820705b108861618a850442004c36f809101261c1c3db876910a90c66048808d074244ca161c221058640c453c42c394ba093c3718763074226a2110ca5d0dbe093c0fb8a3f0632088416182d918b22a1218cc24f147e1b7c18c8a850fba316218cca5d03ee0b661d082bd8ed24142112c22514f21b7c00987e50e0a122415e8081190219b44378a6d1db612c453842bd849e004c1128a790066262a112c2d914ca1b8c36f824f044a0e1c1d58397074229545308a5d14de0c8444d919908262dfca32889101c60d4c2d893eb0d36152c3d9422585b229941128a850ebe1b8c00986df049e0244046809310aa448c4d4905104c61edc40482bd03ee088c3d688c30e761cf4336854b064a352484f83bb0d1e0b4216cc225150a1d7c37180130dbe093c048808d088a0e9c9c783e7224626a48288263101207dc111873b1112226c192835901aa0f1a112c013049e239c36f88210fbe1ebc3d6887b10f2)) (q (ReplayFast.packedGroup 6 0x4c3a48a7d0ec229a404d808d011e0894538881b113213440488a6d0c463f5c35085ff0c1218dc097409180960134034806b00da012411094bf00261d84534874914fa089453884d116ee18cc3508bf7282e3f5a00fc3330275004e0488a85041e299416c841f003e20a4009401f83d2026c9c783e7020e51a412683dd11120c8c00f8092841f012c026806900d601b40248221297e07a411188eb17ce10ac2fb928d10120b0c46e40938b7e2972048c04b009a01a4035806d00920884a5f80910126083c42a88090f6e1ee43e48a811512097c53e801383d2004c52c823f0446041c530809b112638940f488e523960c3212fc04b009a01a4035806d00920884a5f820f1012210c0f481070e1e51a43d7888505ce2374474838a844307a4083806d00d601a402680490096088454282bd04be17dc3a7834315021b74891880928d21eba1a1c221150a01a4035804b00da0124026825f0bee1d3c7da81e884bf097c534862b04422a1412f8a690ece004c52c86db057a1dcc6e3914484bf004c52c86db057a053452e809b011a023c84b8a6d04be0d0c18642bd84422a1404880930f6e0af453e84690ece29a4428880921560c321a1c81b09a20d0a234c7b704422a14048809310a90af63db8221150a024404982bc86fb1d3c5eb425f94aa0324314813a84431bfc110846914d908861108a650dfe08945388fa7112a0b6420f825f0c1618ac3178a6914aa0b6e2528c8a844323ac036806b00d20134024804b06fa2a2416d87dd04410c26319830885b7004c52c831708fe0894538877d03d2041c5f2924705b6220c9328a232396206c25f8733049912fe6698f9119a111fe1128a71002629643be81e90446041c530809b0fe23cc416d88830b3a29a43158fd710360934350873511322ee21bec01314b21df43f7918b06fa154445d437d984e22f20f4c22503d10c9643785db094e3a5c6bb41e983d229a4315801314b202340498fd70d420c9453c837d096613cc3aa876714fa2a1436d917886fb07a4534862b1fae1a841928a790126023c36c866d14e20b0c0098a5900da01ac034804d0092012c25f85f70eaa4514244837d14da19bc53a85ad19b219921beca71013602340478e731f4e18d42ed8d0f14a90c9653881e914d20b0c04d808d011e024c3b0837d09e629b42598e731f4e18d4097860883d30b0c0098a5900da01ac034804d0092012c0f48a7d064a52fc1128a71181a417c268888b0dbe20241078a850e3e155c469432583d229f40098a590db63034186ca71044b185c11242898b5643fa107c75b224507a60f48a6505861bfc0098a59064a1e0404d8091011e11649c7841f07ce11a4536820f04be182c317861714aa29c47d38041061e30ac186883105da0ef4144425f9fae097c35091cd151111a604780930c4619e2107c5ab08d2182c319820e88d312946a785d9111a02a41ef442f8b5641e2192c32507162a22216c07d0bb50e2e542874f14ca026c048809305b2107c4298855271e202440587b707ce23945408c8d0d420a7c9ff8d4511850c96542874f14ca024404988a711de0b6420f91f711b907a61618091011e024c0f48a850e9e214c40486ff0856237447288e90d422a2433986d483d3026c0098a59011a023c049831914aa07a454488ed187a29b4317813b0db203243368c5114b907a60098a590632295404d808d011e07a40778325027107a60098a5906322954161808f01260c9436b86d903d21a84339867f14e229d453685ad21590c6618b831886af08546ae43258026296418b862b0c5e29a452a8319877e28ba188c403111231f441388bc85b3026ca0942c38586225416c430582e2019a161c6ff112a083e1078a70857b1d3c42a41e9820e298404d808d011e0af2083c1e900262964083860b0c5e18ac311861714aa29a45368a71076e0b0a083c1e914ca041c52e809b00262964048808d011e3f5c350842f14e2427c9c784590b52227433683e7083e2a2419383df1c4242bc52a8139027603bc0648a6d0b4e176c2eb88c31122182427b80ec83d30c1453881e904490c1618281e981ee07a2182c89d002629641d9809b011a023c6388e19025f03bc09741e98026296430b862b0c4629c45348a6d282e044c7108cb5201a15fc216410780262964036806b00d20134024804b03d2041c1828a65024a29a418894bf06fa1592188c01314b20c146278a64860b041c04d83210122023c049938f08b20f9c20f8c1d0b4629b45388c1b0dfd041e0f4801314b2026c046808f14aa0c6452a81e9065a0d7404d808d00d2023c024831114d20c141be85df027604e4068809f1ade041a188ca5503d20c840098a59075e0d7404d808d00da01ac034804d011e012402584df08d20c442fb874906ae29c409d8139013e0e2a188c321002629641d7806d00d601a402680490096090444d910321d21de452d81cb0dbe4e049318311298207dc730832486af0cb404d8013011a01ac026808f00921d2409d80d1017624a4497835712aa261c0fb86ed093a0024261896a88d329540f4809b00262964046806d00d601a4026808f0092012c09d8139017e03bc87485f70e920e2c1128a70885f1a8c37f438b80d201ac025806d009201340098a5901de43a42fb832d06ba177c44e8107184624d449c8223129a264c38d84c70012) (q (ReplayFast.packedGroup 6 0xf8601383e08953004c01384a8816b009c00980b48683009c00983408d6b009c00986b48d17004c95a43d980260f6219dc02700260cea33cc0270026516a332c01316dd189e0138fd28c4b004c7b246218026405230dc02700261a2a30ac027002640e22ffc013004e3a422f9c027002643da2f5c013244d17a601380131ae116fe01380130e9916c6009802719b516b600988fe8b53009c00987d68113009c00980888b3b009c00988608acb004c01391688503004c140455980261b922abc013203d151e0138013209514ee01386148a5b009c00990608a4f009c86b451d804e004c7e74505804e23f227bc02711e913c601388f889b3009c5c844bf804e004c5b8447f804e004c49044718026009c4894469804e004c482445d804e004c48b4075804e004c03a43a58026240a1c5c0131231014e009805286af004c48a434d80262e5a1a2c0131a390c560098624861b009c0098f4e8587004c5ed42bd80262dd2147c52d15d9092612484d100661af442d90a9107e0a3c96b854d14210a3e124885b215200cc36f8a1084930af4124828e857b1344746816917421de48fd428f9132134414787710db60af41dc83570a760d146ee42bd8db61dc43b2428f80662ddc50882898066104c4748864812b1de436f8094805323ac50c802884bf18dca5d425b845208d455b425787760ff419180d506a908862dd80bb07fa095a0b2cab10ed22c82099cb2323be2c5a083c07f15cd00b6016839707fa1b1c04092ef005a0e5c56c866f0c4602041dd88a10b762b9c05d8cca80ff2284363402d864604941dd80d519962af401981251b7d00a60b2800e804f009c1868a50804f00b45168221026629140138029212e01fc52688ed0be61dbc613926511820c546a2407f8266291401382210052425c1a68a30805300b451688e9005100ae3b38d7c8053009c0168a2d0ff2309c11087fb1a8a22fa013c02d145a0884013802914420eac1d08397143a28945358a28805304cc5228029143a00ac03f8a25071e28a45f9845c80ff00b403f8a2c805300b45168133148a0e641d18a29144a104c0834027948200a4512802709b100ae0998a450c2e097a013c22102662914013862f0c2e18ac50e8a391f4e415451840278056009c12d8a210ec6449212dc02d145a08840998a45187a29341a68a3104b61172014c02700520a3c50e862f223e00b4516802b00520a22147c02d145a0884015802901c60a268cc847084bf28e43158343146100b60168a29072a1362016c22105123e9c51c8133148a00b4315862f1462415450e402d84be28841d3828f04420a247d38a3904be28841d38133148a00ac013802d057a415436d8a310eda0e2c1614289851244621c5c1f71b8a13c452684890ede1c22161c02b004e1db4130428984be28841d38133148a0884305861b0c3e28c450e8289057b0884015802714821d8c8938261144a07dc52b425f857a097c9bb8a1c857b04cc52280f70c0e0e1c1db828f88fe287212fc3a908fd096e268877907660464439422184be28841108a29072e0af2110c02b04be2884013822114720e2c512828f146a04cc522825b1462188c2088a410ec609840fb8321058600cc51e85bb01760e943ba8a4d114237142348a50874b04cc5228321004e00a45d08a491992227c50e8a51074a11a69068a2c8823134444986db21561dc441e873f222e537a12dc2211472097c510838b144a0a3c51a82c30266291401580270c4e1db413081f7069a29342dc8ec70912096c520428f851e0e9c2188a2c8717097c5108221147204cc522832d0742283426c425f946a00cc51e866f04be28941108a39026629146f18a1d17e628a41c784d8869b1d9c1c5425f826629141108a3904be2e345148343143a0e643bc8ba1149211fc516807f113e294203fc8e900fd0d0e268863717ed097e51a82c31462189c12f85b8858700cc3378a3c8443088451a425f8266291424484991ce22902107c8dd1cde4c1c42d41338686097c51c841105862874107813309b2333416cce0710b504ce12f8a39026628841cb83a114520d34512413384be28e41a1813314520e3c5128125008a3b7c9f74133822604cc666420f8586287412f8a39145a083c1ca839f1452289421d85a2841f0b0c50e82bd14520b6412f8a3910362e2c10742bd80560af2161c41108d20b0c516847f804e00a4317900e85871044234802b00520b0c5108471086218bc1a1841108d2009c01483b3062e11f40e9813888d3049c1cc83a307520eac5148a25145a06fc5104411949a1d3c9f741338266216a1c5c4df0c563f6215ec02906c9083e1078a30851f0eac1cb82bc808b0ee41ab83b90efa085418b828f1ff210443f88bf10e1a498c25180d500890c36019830c868700cc51e93ef0e9e293447388a114a10c364508a3c85b32884161c75727dd0af650e85a31451097e0198a3d005a39fa110c5df0441089683e82131a890886308845c841f00ac016925e83d32c648868b0c82e719bc585412f8b6205cc05c410786420ebc874938106a9026e4508715164d024e21f809182ee0f7a047cc5f15f902363a28705168d01b63da85070f5d01ae37994ee80d3289ca6687ae809b216c91e404b8d0e3f1a00ac013002a43e401f4049802600540138d4c8027012c026806900d601b40248221297e) (ReplayFast.packedGroup 6 0x1b9a495c83b10b51626351846680a301442c4902f0f96164c33888550d9e1b6416786a703c20bfc489c07512d120d640d8b8a90431d2473a89ac8fef2b3c0648aa08f2703545274759813e0d8a0c1cd4110b505ae40d8bb0814302840c1816a8ddf126c889469d962e1944763469188d226922a6c4bf01de35441a644cf80661b7c419873b0e72133c2a6865585c209122f6c033087a0a844ed87b10a961a722e3d13708f10c4e38b907319bd0b6e30a845a857f030c065879280ef10d403b40fd9c924f6c74e849d01fa26020cfc3bb0eb1054e48980bb1116171c3858835118504fe30b8f7116862d3c3058fa7027e054c7b3925304ae038c2ec8489094a12840e08ab1136e067a0e0c041077a2754523419f995e2c6a0a9cadb071e054c0cf8ab116361d8c51641bd871625a20cfc92b15b6054c58d82db057e2c843ad84890082049c0cf874b03822c7472486ed0bda1f240fb8223164635140de83bf14110b6e05d819e857f1e042448adb02a62c6c09382db163a1d2437681f7033e1d2c2f682231c2a0c4c15f45ed871e1d2438d928d06c20d94655856b036a1786872893708fd0b6e7d385d70383070415fcd451c8217820e0c77900822b6c03082bf05760efc0decaed15b606f40f780ef2532527c20f82da837b01840f581c1037a0b6e1959174857f0104244838f02a62c6c7d38223057e2c846598655163d0afe11f877900821bbc007810902ba06f4410419f808212842448adb071e054c58d8fa7024e0b6c0cf8b1d0d222c843ad8cb30bda2c7c03386df0dda07dc3fb85d1057e088c32ac36106ca107c077901b02ba070c74642bf80820a2c70a83bf057e2bb46938b23258e1952348cfa70d221fde06b85d68d23128456d838f0bda019c34887f7066e0f9c6c546ef899e166c28a469180661b022f6c69101c22c643a586991f45067e093838f02a60b6c25086ef0bda019c070874b0d32067c5918f0b1a4e0efc57646ef871e054c58d87490e1e049c16d8041094212247d389fb16425444042855d066e0f9c7048e651c9207dc3db87cb0f922c8c5fe88c316321a642e88d45203626c407786ef074a15944b783f885b712842448b1b071e3e9c4fd87450f021de40198b21163a2c646598337163e0f9c7048e651c9222840fb87b70f962c8c461866d1a8a26c4377865513f61f2c1d2896f126622841f3888d013a0fe4513810505b6528c1ee4a278d4e105436a884b0dcd26c61f58aed05b626c2495cfa7191517b6189838f066e0f9c19c81f727762bb41f68b230fee362a16dc29f1e11054e7d382da827f2d0c7d38f71169e182c513892b1ece28bc51484a521fe1dec2ec8dd71a9e26544468153027e17b2514cab11636081c3b183a1145128be5a18f711f4e182c6458a2715622d3c5a18f7112563d9c0b28489094a37fc58d492b8c16459c495808101c6293a516c20714533cdc7d38bc8944f2d0c7b88b4f0c1601041db9377182d0aee14582bb0519289636e8d9884432c343288623044128863a6916e943b28fc62d48cb919605d24e6c8dd139a1eb2465ca53003921e640d86088ae3229c508843f087a003c41c855d114210ec56e842b15de107c4ff889f110a224c44a88cb164e2c641ca935715660624592857114ce28742c0861106c60d8466e8e1d01fe040411982350d8d15c63ee877d0f5a15c443c4a1d9142227c4ff841f08562bbc21d8add087e10f4007855d11262c9c44a8b1903122c949ab8ab3072a0d8c1b08cdd0d6604041198235120a12fc564894d07da083419a4189872a1d241b183610bd203fc080823528a212fc234894d137a20743e48b8919ba06243a18cde8bfb17f45a649fd91ca22145cf49d9864647e24ebc0870106050a4e2c32b07b919ae4e284a70cd526c661392e0935303dc08c85ec932b129483d47db871626c43ed49938f722bc24c5c6af0ed91ad60ef81d90d6908963bf869904490c263bf90ed061208966218224930f16ac2ed41c78d7a071a4bec5a721c11b0603286c092e70c8460e496b877a492203cc43b00f231b249cc07d0bad24ae2d58c3e924322cc9d48b7e858f230c1638d449233297c590491795322bb46c98afc922b18d402649138b5617620b0c0e3077a18e4020944f1c7e0582482c0e3077a08545ee4903a5ee057247fc441043123f638590e30e19156e2ad806691f31dcc37848f58ef641f2460c9d7117a1a5c61348b9894a1b74228816c91071d9c3068d7b10f7076430a40fd88e203f426c487390562cca432c4a121cd21869208ac8892b226c24a43778b560dda428ca9f0c3e2c72413cacf071e2b8a410c32b01711fd6409943c8fe34de419a431191d210ac18847d79baa156438a47bb964e341c57f47b58d2e351461390028f2713641a2471188e20d12013c71119be1bb2009c027002632c23b6c013196d1d960098fcc80af004c02b42a780260a9a3afc013004e2f32377c0130ddd1cb601380130e591d36013801318691d0e0098027170d1cd600980271709094600982508cd3004c3344733804e004c8ff47278026009c495405b8026016a38fc013004e41da25bc027002612da011c01300451bfe009802725491b9e01387928dcb009c00991a0804b004c012461d8026009c30e46d18026446a07dc01301f50f06013801307811b1e013801320b5065e0098027032d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1f240399073109e44d417a80bf15920fb4693895912d2063429340bf90861d6c3e48b2700e6213c05f82f520e60cbc1ca8445114e1bac4ae8f94817f0e5422288a7026e107c44f83ef165101ce593875b072a1f2405f880d0ac62ca442a86df112601cc09b86eb088e08049148ac916ae3cd2039c75b0f9202fc2b1885505f627fc4068b2900e60cbc5938395088a229c42186eb0dd2257456483ed1a4e25642ff818d0a86207c49b495d865a082c4a5895504720d8440fc41f07df23bc00e432f8eb61f2477a8eb10ac602fe44f80be826f4a4c1b040bf8eb60e543e491f5103e1bfc4de84150846257422c836105fa4a52052c3bd0efe26e2044c60b027e18ac311862f15fe2c3454d84a50b4e322a025c74f0dd602941f68ac90912012c311813f0c5e2c349168a9a809707dc05283ed15920fbc1f888a707ce1d3c4ff93db12ae04dc586865119de126c02584930b760d3454d80bf121212fc1d4808928ad04de19189ff06a60d641c380bb01c62a6c0f0813b026a04dc0d480f5228231b456e41378a4e01242a186d8814b0f9c57780a5159204dc3ae81f7055a0cbc2f585fd95362bbc6548add07320c8c6708c3706b22acc8a086f9101238a45e586b28bd70f9c5778ac9026e229c4ff8b0d0ca2126c2dd818b0bd50cbe0fb83e70096067c58641378c4618bc58692b3153502963a786eb15de10ac2078b0d22862acc1f983f50e9e27fc197820106664f6c4ab8a29014a21546bd85390a4e2bfc00a834506ae06a44568955130a17f424e8481262a05c4054871b203608dc54d862f01ea04da052d14305fe1894424896512ce150c23887430bfa059c05281ad036e1b52514c84f21ea18922eec7c901760ccc72488b109121772513c77f0dba2ef24bdc62b15fe04fc3178835153525261a18a9a8a0b14144a448fd887625ec21d8897143223f24bdc89712f5286672c89b492f7311446e49398876225c35088fda39a2842343c6871db615044ac437584ae2a6a1adc44919c9012e093832d055a27fc3e4875b2432012c1ad8add04ae23f457783f1068a0d341ba8909007a24e477a8eb11b8a227c2b1910b045a207a49cc04b055a0e9449786d1000a033449c435b87ce07dc1d8835b017624e2314c6291592188c1998939915a16ea314caef055a27fc1968257153618a4344804b0bd523f61c78399072a2b2454d825715dd22960dc8db48f4f1e9c452483789a221e203dc7710db6200c21f807a9007224c9e8843f1f1509d623c827508f51ffe44986db0b563212183c7710db631dc18387dd0ffe16ac2528ffd01ca176c005819922e51e2e06d85da860f16ac3c5808117621dc425285ab060e1b6c63b880308591e2e3b886db094a3ff237ac5ab0ba6175c25080db00cd0b6e2d58938825b01d44bd407f901e12fa036c8a315c500d601a803995c600cc4518adc806b182c01c8aa9006a18e431a86f315ae00cc56e900100fe2b9c4338ad515b627ac73f913f0966224c41986df0e721d143bb8ae50b5639e485f84a9176219b43db9446806b2a44036803515ad041e63c88950b4e1eb407893510c1100d60198add020e289c572859511422b9c4338ad50c8a00d2083c03315ba041c5728a191411041e0198add0c1a22840f0812d15cd01b60368ae1152200e4554860b0c662b6c37986f500662b744f586dd15be027473f86af0d5a1964261810710ce2b547ee81e11c1e42cc33682da8deb1bcc0198adb15222b744f58e4b1cfe1abc356865901e6130c504886715aa3f740f08589216619b437a8adf05b71e2c4618d8d07ce0b6c572478b8e9227ac3db87df0dd62b9469f86648deb1e2c228412d90ce2b52036c039155200cc56e889310661b7c03686f50ef22f1c56d406d8dbe2a4401c8aa900662b7430589eb15ae18fc0368ae50ece1654096877315be22840288ae710ce2b547ee81e1006a1b5c33a86a10d4a1a9c74686151a0104b636f883311261ce441b84d31796003a036c8930eee32ec1818c03001d00e6513806d15be00e43f28106807300cc56e806d15be2b940968ad70ed21b74127860b0b2a28a444a8635152200e481a84f3091212cc38288fd0f1207dc419922504463a02514c24f0de600cc56d8add1cfe44fc2598893106626dc912412d8ed21b74127860b13d618e4252863315223ec456d86f30d5e392c73f865901e61e2c84b870b15c207dc35684c3062a097413082f305f204b429386d68f171f94504406d849e00cc56e860b13d61d8c5138ae5020e219c56a806d0c7218cc54883c715b61bcc7fa81e11f761abc32c8e0f07ce1b5c33694651186018c3db84fd1b4e2afc16b83690a4d01b65138ae5049e041c4338ad50dc600cc56e8ad70f1601b457083471f4e2b6c3168635152101b6019889310661b7c7b4865500d9232e36f88931195289e0838a1991ce2e8a504c8a115cd275629386d8936f19543d7431b912e0c6c666482f8ede294a1e6c43f087a003c41787df136e2f7c2bd83cd0f6126de3ef88850f5e0f361e688bc9363225450c8ecf001e216ca204193881204f40cc819282974ebc0a549af869a22844ff49ad912a206c4bf49a58e1e1d3425f884d0abe026a4b4c423082a1152423c8470e9a06be22981af08b524de1ca8337135e3a647a18357013e4322373ca9f106a2c0a366c0f50ac9063e366845b031e) (ReplayFast.packedGroup 6 0x2ca412486b7165509261d58b2d023e17b456e81491652092430882231c4a3a343508257044118462f6837504922c640a48b2902d212cc12b88d88493224c1d586110ca22c340a48b290dbe2cb408f85ed15ba092457f8deb0d423a3421a8e250866088c47d800e8c23052459485ab06462ec22f6c89716f5143619184b08757052459488e90f3905263c68a11082614343c683ab0f8207dc66388e9051222f40a48d4487571e341d5450d8a1a2cb447480968a1b1e347ca447387fa0c8c45383bb278e0d545868651178100a644a88eb0052216c4189196805323ac44a919f00510dd63178374875723b463e8c3d03250db692e8a9a808b2c9c022874f1655011659387490eae0114592433f88261e8a183c9cb11a2216c15085ed13b63082159c12b20860a8442d42038176038c1808a9a837f080c59682b30ca20cfc5f38b2b037e2b24193843b1c222acc4b887eb16490ace193843b067e38445598be716561da40df8ac9112618440c18203165a275c58c86a108ce227c71181d316522bfc36f883305662a6c3098b0d060e2c941038d5485670c9c70883b51dae0acc2868f8b07ce15ec53188b0867f1844350889303062c6409f8db306ba1844350889303062c6409f820315de0db4564833f165a0fb421d8327023e0e142d5824115661c046f38b24867f2cb44ff8b0d0ca24e846b186871b6a2ea44ac833f2712040c157893306890db6577843b064e224c308818304062c64350836d161a19446da8e0f01de198454d436d91260db459486df16ad0db6101865a837f224c308818316321a842188c3301de06fc6da8b0c8407224c308818304062bbc47484310636072451542038c22224c0c189d70876080c1938385134e05a498a94768407241410183b11536078419682411566088c21d83ab114e224c3088183027e2c6435089ff123a2cac3b482fd0e3242cc22d8d3f030e16b2101c90506da0904559822308760eac30888930306275c09f8b190d4227fc5648a1d0e622c3448e8b2b0ed20bf412e81f9040e080c59286db08e61c2c38384890ee23b6c2de8aff0cfa43bc15f491d91ce3102398c8930b561c045d885c3164a1cc410388dd11ce1f02482c43b0c22224c0c1813f16321a841938db306fd0eae449861103060e1c1d58ab3114b09044bb4825886223a4412889b839a0c6a1d5c3a707420eac5778ac9153610c4474831b06423b5a40fc1f70f81184682194f7107a003c21d8e8d11a514fe0da88a484df18448ef826f0b7a14fc81e83448fd716ac3804795894e37323c1cdcd094e1c2c1a7898689fb10241d793a709fa07dc3f587c08e6f38c4946465b913e2cb22f5c2a10dba2e7a2e4c3b1189a45ac6b5457d8dbe196a2a9c327262a0f9229ccab326ae2c9a286c3b5064e323a23bd3f10af90bae17581cf0b06003a182c2a1053e05dc007852506090b3e2a9879484432c6456e8f4b1535072e3ab8763164e1ffc592414985720522022c045156506fe03e83fd19d104966cf870a823f14341c388a7023e2acc1d583a715de06fc110411f8a1a0494592811f15ba0e546278aee823f14340928b25023e2c3431188a70ca22f546e841258a1a0e1c37182cf0ec21d242cf8aff164e049456e910321d2226c12081cb1cc22a2c0074125872a0e64577812515350b3e08f8b0d114e19442868387059e0e541d48add15360c8423b87c9165610ec44b92f30b460dfc3508db7163111de3118b670dd60f9c0fb9272859f047c5868623114e1944286832d15de0b3c5b386eb0b720ab42f542cf8a1a0e1c3e48b2b062e0ff421588eb08ed047e286811f15ba0e541cc81bf95de4f1c54d411f8a722bfc2868321023e2cac3b381bf0b922a6a0e0c5950f9244d46bd82cf05fd06fe2868905123a2c940fb8d54823f1434190853915fe0e1c5db8b250ec2227c5948783164e06fc57783a9153624740fb86ed091248b458c84bd023e1c6a0dfc50d037e4f1c2864161824a18e40e081608b9314341c383a907322bbc56e8c4f193210a47a38b2503ee25d459345398a1a227c29c8b2b0b922bbc392812507322a6a2e4c323070e0e541d48add153610ec2e492f28a73229c28688430a722bbc477839507522b7454d85c91d5914e62868387189e32646758b248a1b0e1c564839f071e0e8c5778add153610a4193889709c34ddc1bf444791ce1fbc6c58ea10aaa3dd21f8c0ff0ab10c4e44a850c817f0e544ff875b0f9201cc05f8009046639243758dd50e3607fc1b084230e9a260c1f892291e6a150c18985b509c212721f8c3f1088e0d3429c885486271f243ad884d10120c4c37581ff252600240028957088a229c42189ff0e6e2b741ca836506c206d434286648e6f225c226c43b14950c4e2268ac90eb6150c189444d8f9208045c44313a4521f243ad86eb0f921d6c42a81fb156607dc1f387c90eb611342238137274e2b7205fc75b0f9201cc72489ff06263ac442a82fb017e150c025922881eb03d423840bf8eb61f2437593db072a207c4568969134a02fc39b481f8f9248a44ac83f10da10c4e3ad87c900e61bac4ab8e4927b60e544ff8539062648a48c7895907e21b441a68bc3065f108c25f43138f921d6c0398e490a721bac9ed8395115a25a44d2894d017e0c4c4248d80817f1d6c3e48957072a0da4693818d0b6101ce3ad89ff072a)) (q (ReplayFast.packedGroup 6 0x47c0048b2713fe2acc02e8add0d7e2f9c58c813f165616cc3e48ca317121ba41008e9d20520f02110c009164e2f9c2cf41bd80122c9c0de885b107e10cc44c81b3165a320c2d78f9303831b7c64241bd83662cb408f8009164e0114564844513fe275c4da8143037e224c2bf857b17ce2cac1248b250b3e08842d987c9049e328c50886df012a3d0457f8531037a0702124c57f00124984593422180122c9c5f38b2b15661da40df81b3165a01145648b2522ca09140b48b2883670024593824903662c640f2d0a910b506ce12481b300122c9c2ef88e91126079420f8c4111ba00745958809136a2ca415c8261164a1ee4110859f109d08865598009164e06fc17780770441098612485df00122c9c44988e903ca107c46e89b5035231045958045159206fc56e81b3088a01540258b0d0cda46749d08260857323a40048b2703ca107c00e8b29112623744048c411656011456481bf15ba06cc22289ff0ed20f4c9088b2500aa012c586866d233a0a620f2c42b03ca01145648009164e06fc56e8991112623a40d9844513fe310446e801d16562024594876907a64844592805500962c343368299a7424dc20f2c009164e09242ef81bf008a2b2456e8e990d66224c47481b315660efc14c88dd136a079420185768533002459385df037e2b740228ac90c2e0e3c1b082231d3204044c88893088a27fc21a82eb028648842bf8e5f164a1cf40b48aff0e8a1ddc5948b2b1966243485f860d1d3a1d92130ce2315190926004813d164d06ce0048b270d4204f647490a9112631a44f140098856092444a8009165a09240d9840311d223748f4885b05ca22fc4ed813c849300245968249049723b4201842b0622473446e89b52076217479c424980122cb4387824911d210ac18889bf23d109260048b2d0397100c474842b062247a446e8869136906ce0048b2d0293100c474842b18fa22f46a282b91389015647487b5009723a420b4009801205241ae8b2b005204fc58c842b00962c3438780550cda227c594814f118a208c35088850f761794a7386b3033f18e437a4149965600a4475844515ba1c942848ead0f1a286202ac11f00122cac014813f163210ac0258b0d114e1c3c0228ac9088a27fc508889f029e231441187250d42275c4428889112e36b442b87bb0d9e178c2f28b9f049a2a6c18c855f098603fc1488ab30d16072c93a8ded05ae1562025c0091656047c4538045159211144ff86230cfe35b40258a11113e092c2dd8725005210ac0a785a916321a8419a885708ce0fcc3b2404b8cfe188c0048b2b114e28442dc842b12a2053a004c8a7008a2b24222874f00962c3432886231ada00242c9902d0d9e1b6440888130362092c29d4009808a2b243a7804b161a067c08f88a70ca2227c59486231ada1c3c4ff800907162acc4b180550b7616e419981b3053249d415f84810136359c0a4405593fe1d3c0cf8623023e35b41a68ba90e1e01545b3833502621c7c240809a833f0fcc3e88b6680130114564811f00962c3444f8b29081e2c9436e88a70856194431185b90b76092c1278d6d0e9e1c3c22289ff06ae242c4a7803b00120afc1068481066a0cac04d83e707be0f74404830502e21fa43d6400986ae26141a68009269e127c3128d9d099617cc6bd4131902217ca044c13f0bc9012e0228ac90e9e04c41278f95033e09244098811088a09841f988ab115a012c592808905e6164c42a86d90d9e0bfc0d8891285e7093c3a7811f13fe0d5c1a68625121626946bd803f15fe4a145138639153509860228ac90e9e047c098824f1f2a067c12485b5088a27fc19b833501760984458866d0d060a9c2ca86c90d862bfc1bb8b250e8e3abc2ee83570c662614a0d8b1884c320444ff87cf0fa21f24454834d164a17cc36e832b18f204fa124c11f19461a141fa87b70f922114179419f8262093c7ca80451592047c3a78445033e40b4130824919461a141fa87b70f92212c179c337164a061436e84510db218ac57f426187e62e6a124c74f13fe18941658716833f1d3c42784cb0f6e1f2457f8b250dba1142098cf950492088c559813115ba0c9c214870f22b60c9c2148897033e0e1444d8ccc84932acc098874f17262ca438b814995ba0c9c214870f1012225c82188dd0292067c4f482a10aa5067e44b83270c1e091c4bb8ee1076a01e20a4c429112e2374821832718e20e1423582470566275a098c11f088a08b41b08365036a0c3437c404587562cb408f85ed04922c9c0228261278e04c4559889515ba08b454d8901163104c6130819f165601144448249164e0eac5968149165219ac0988ce084c3067c595804504922c9c1d58b2d023e17b41ba8add088a2c341308b25189e2acc1168895163211cc37c8f7b10ae0c341b3419f8bda0dd456e8149165200a42158b19029e095c3508dad1535011630880451655012e0258eae808b092459383ab165a0524594844507fa01145128b2512ea09840fb8b0d033e17f2130c7c912ea18a45b340458bda0dd456e85ab008a215c40d8b18826307dc4ba8b24808b0ff41918249008a2c9c1d58b2d023e17b41ba8add13fe2c3432885bb01760d641aa81f707760ee454d8ab30d1208b412e826105e60be409889d48cb724443d881711759184e3d5857b0af2336448846118292231459442498292) (q (ReplayFast.packedGroup 6 0x6ce3ee8ca4813711c44cf84bf00122bbc3118ec7231e3f2467281df135d020e00e8b27008a2b247ca89ff144a2c943a4809d0fad01ce08f804515923e5435e904320de2b7420f8363103603bc5128609164a13347638afe803b026c40d801d114e06fc56e800915de020c58686511f2a20cc36f88930e1e1dac00781b3165623bc039817511962c943b988068367188c2dc84890dbe197c57f8ec7164a1dbc865401d914e00240418b0d0c4619447ca88330dbe224c5e5843f02f6007435088ef0d9e07a425984e71f422bfa04dcf95112601143ea8ac881073e5436f8893008a2d5c5644045914e3e5408f800915de27fc1f683bb066a07dc19b80bb008a19b4328867f0d0a1a0c2d580830aba06cc04d81bf11262b7449b841f02f6007435088ef07ba0d5c49682cd17962c648438dad019d0b3636f800f02860a8401090670bb640c4a82409b8106229c02286510cda002457783ed023e0eec19b80bb164e0b34608809b1632158c2b686d703c225f454d42cd8eaa1d2457f83771649026e5938083114e0114328866d00122bbc1f6811f07760cdc05d8c1101362c6425d8aff0c661d2a162c74f12a506ce041804511523e54404883310462c9c32b8b2a8107011445486830d0a00245778f9513fe020c4048833104623345938b2b03521d3c30a884e81073e54453811f00122bbc1dd83ed065a020c1e683f508b6456420f82cd08e225a40da8add0bca0c9c8218b1913d20acc0d98875058a05c420e43f593fe0114341868501060f741ab892d079a19fc0048aef07da047c1dd833703b2078423880cf059227b4843809f16320d9442d840c87bb229c02286510b5619b40048aef07da047c1dd833701760cd42d98d3f164a07841bb8a9b12fa2c644e887ba879b011434186850cfe229c328866d00122bbc1f6811f07760cdc05d833513fe24a41a28d3f03c22a6c067897d210e2c62041c0450d061a1408f800915de0fb419a89ff0d421b14821845b22b234fc56e859908461c42022c11f00122bbc1dd83ed066a0cb444f8f9513fe25643db82af07ba06cc1e68aff07ea102c53b80450d42410c56e896901062c9c74680dd083e15e4841822302d1020e3aa827d08ba01d44d589bb0d622e0c40e87cf0ebd01161dd83dd065a0024577811f12b21edc0d983cd15fe0fd41f68335055e0cdc44f89ff1ffe43c43968e230b520114041827d081b410c56e440b87760f74196800915de047c4ac87b703660f3457f83f507da0cdc44f8bcb1632102c3508fff21e21b3c2f1926909ce0112205c8a717962c6421f81a9113e3e5408f800915de410c74688e115ba2c9c477827d0eaa210c03a898917050fd62ae858b001e1b3c5e586a916310f760048aef07da047c1dd833512b20abc7ca89ff101220cc41188cd164e2cac0d487c90e9e1f3c9a3809b0e2e327c67e847108ba252c1a28979041a492c1168426879b002457783ed023e0eec19a8959055e1edc19b832d13fe06cc1e6841f087610fc8ac924b08a63d0c56e8a7703b2166484187590aba327c29684711fd50f36196800915de25643db81b3114e3e541e68b19112a216c0bd43cd9f2a0024577811f077625643db84df065a06cc1e687af0f5a0c141f68335055e0cdc0fb88a713fe4e241ee8893112e45dc5938add02fe09f41f986a10d52238423888ef068a1a1c3e98b0d11ea2c921f9c6cf0bc6157c39643dd82f6237435088ef0d9e178c421853d28090f360048aef07da047c1dd833512b20abc19b88a71f2a221436e817b164a1a8442d92290fa61b3c58c8ee31b9106ce4538f95001206ca1ddc00915de0fb44538f95023e182c311862b0c5e04fc5868aff153622542d5830f087a20ec0bd8337060e45f21b3c36712521d64066818b23a90d9e499847121ca0b541b343ab8b562b7400492f506b2085455983ab078d0ee631990da8757462457f863921b50e36111838ba62a0e12151c4b324c205a446782a310c108a60048aef05fa34f43b4862313fe07dc12e8265045208b459384b116321aa425f8471120e00f47f4859520b20e2c37f85570f7a1b640ef804887170bec69e87690f0e45bc9d8856d04ba08b437f42658ed209921bac323112e0ec421d8c6d262a0dfa19dc7b70a621f4c3e58b2d16563a5c6c542ff83b214fc22a42f981c64c9a179c32123b610240958c6d05e64fac6b5809322810bce27e856885d73a7424e42e59186066466140618db601843b594f725ae206c2f7838c80c31b6c151806500c2102c15a88c30e16271c2e289d085731b6c449883301ba008493085791a9238f447c8c2e84c31b6c12ac8931a2e20bc48e4005800e00141cf8623207a2ea4884833a8493275c69d42219186323414f8d44837b208c47387df1b160f3446e8f75081a22145f48e7a8367021c150843d191a1ec479d852a81071c3c31584df0d42216c3dd8b18808b0024577839f0f6e2ca41f688a713fe2c9c0df8893106603740108add0a32095449b8969055e107c210838b069a05ec46e84bf13761a8442d88ef0b162c6442184b9103215ba004c1b3165a3e540048b27008a01762158e8c808b06cc5968f9500122c9c02281bd0d7e04fc58c8893037e020c3508833181e4982022cb2503662cb40228ac900ba081c0048b2717ce1d74595405d808a2b240d98b2d04422c940de81a90d42) (ReplayFast.packedGroup 6 0x2cac56e8045156601843fc87fb18863dd4039876715fe01ec041883d107e05bc53b408391264f4404b4073803a2cb40308c4302fe0024577803d15921fe47ba87b71652098459581bf15ba011455987730db60e7c4ff80730b320bec0418223047e420c20f80978e3a2712041c8930e7e1cec5f688090352149c426406196520024577803d159200745968261165606fc56e804515661dcc36d839f0e0a1c1c0fb8213066a01841f382e50d2a230a039cb2900122bbc01e8ac9003a2cb41308b2b037e2b740228ab30ee61b6c1cf80730f6e1e3c383885303ee084c2ca833500c22bfc1f382e506e501ce594801d165a098459581bf15ba01145598893109e35ec4048aff27a2200c4698f8a808b00f4564800915de0e7c4ff85f50ed20bf469e80450f1e203c75891bf0a4d01160048aef05fa1da401e8ac9073e27fc8b78da720b2063c3db8aff0ffe14049358b0c807b0074596800915de0cb401e8b0d008a01cc55983a701062cac17e80d50ed22b7405f83231ad60d540fb83c704ba049c111822d164e224c08f87010452025c10b881b03d21dac151411f81aa2b740398ab300122bbc0418b2b05fa0e9c3b4801d165a01146b581f704ba08b45938b2527d61f0437586df106631ea06ac07315660024577808316560bf41d38045003a2cb40df8b270eae225c19084091ad610ec63681f7071a0972041c03d003a2cb4473879d01a901ce022801d165a01cc19083af08120d52039c01d165a102456e8073008a00f400e8b2d065a0024577841f0842108c4308323081235ac0fb821501061f0447380d583263bea041c01d0f1a024c15089c114ee157425f4073807a2c340048aef072a0114311801d165a0cb44ff83231ad64c9c10a8a9b164a07847e4845508b20aa41b585ac808b02ec01e8b0d0c460074596800915de0114336867d0d0201cc56e83950b7a03545928499023e1edc20488bf11ce2cac5c481f70646020c1a9824f077a2a6c0f0813b1a7e005208fc0bb003a2cb4478804481ab320462187e5083606548b9409b8b2a0df2041c03d161a0024577807315ba0e5405d80450cda188c00e8b2d1566020c05f88bf06a6026c47381f701be2cac54d8fbb0ed21c640f08e32817f00742048b2c8137007459688c306a651946218c61103d020e559803d161a0024577807315ba0e5405d80450d0219b400e8b2d13fe0d2c1e388c3117e037c3db88e728ca310c595859f0f822c9417e8eb123ea081469e852680e70c8444b8073015a2242039c0bb00122bbc06a8a9b0752078401e8b0d0c4604d40778897064201cc1d7922e80e702ec0048aef01aa2a6c1d481e1007a2c34311813501de45ac0df8a83069631b2022c03d140a2c3201ec07d003a2cb401e886f164a476c595804516521ee495b8d6a808b0074596803d1a8a21bc2d583231ad63a8c1798bb10422107c29c8adc807b01f42d5801d165a176c244802719022c943db803d0b3e1ba201ec01d23b62cb2013c5db064a129c3819402803b229c0228ac9064600745938073110e225c44a8b19004e19b432888a9007a176c2448e49164a1e541d5403d914e009c328800915de01cc44a8b19112e2b7402282031591009e0398885003a2c9c0228ac91f2a00f401387570e920b345594027807a210c039889715ba225458c813f023e00245778857003a2c9c13e8885008a2b2444f8f95182211c403a894b130226ec40e86f91baa1c5438b945117062acc0d98b25231e026c10580270dd60cec24e403d8106229c039889715ba225458c813f023e00245778857003a2c9c13e8571110a011456489ff165623bc3a780bf11c2304459286a108e2383c71187bb0bc603ec4838a9b007a146c6e28ab2810701cc44b8add112a2c6409f811f00122bbc42b8885003a2c9c0228ac91f2a27fc40488230df22cac559874f017e41cc8168dd528a22e0c59283c115fe08543bf817f191101ce00e8b27008a2b2419188a71f2a047c0048aef13fe020c03988091046233459588ef087e1d3c46f86a112562f8458c813f07ce22c4839934707e501ce041801d164e01145648323114e3e5408f800915de01cc0d48bcb087e2c6409f817b11ba1a845f088ef1c1e37344218a9b0a6249a42f186cf08c2131456e859704fa1a42041c01d164e01145648f95114e19b432888a90b56289403e8b251ae63922039c01d164e229c08f800915de27fc0398b2b11de272c46e88db163204fc20f843b0d424e2423386cf19ba2b740ef827d0a4d01ce0228ac90646229c7ca800915de01cc586808314ee0a8421e89fd0d42050c707830706d9020e0228ac91f2a01f42d58d99144a021c04186a110b62c6409f800915de383c54d801d0b5601145648323114e1b4c0e987bb0c72513c1b88c7f0d82086c46a4189869a49b2041c55d00122bbc00e8b27008a2b247ca8a25164a0c8c44f811f13fe410c8378add083e0d8c0c480ef1632182405c8579079e0f6c32d4073810601cc007408380122bbc31185bb008a2b241918f9513fe0a8421e85eb13fa2c94350918f1f9202748788e0f24f60d5a039c62300122bbc2dc85bb10860074593855d00e62c640418add20861a8436792691d3a40a46e4918f11c5020e0048aef023e188c9c48843003a2c9c0228ac9113e3e5413e80751376207437c8ab30106222c04d82cd964a)))) (q (q (ReplayFast.packedGroup 6 0x2cec3a48ae7175a05fc3db8a1326ae2af4149829515f20e5410e823504661bac3748363124603bc15c843d087e003c2ae82cd1646040407f81b2859b05fc509881b065602740b880b90dca036c58b42b980660a5c151c895136223944388b5f10b50a5e00288a116462d8409f902914262c8c09f8c1105850a56475842b08020c5c9c38bb4852700cc00288a115ce088c173824d299e231410e8af8850f3d8c5694281854210dc202423190862a9457c83a91646187c5098033000a27cc5b08e0f0cea19c435785e51dca39fc36b80f309660a0459d8d07098606242cb8d3f133e11c426c823105250a064148bfa84c320c4007423f8c722652070c0e11886230c114c5d11915085e2e3847c83cb079409e421391b60a5442d402f805e2c1a106c03300090816a8a8af08407077c43d41f3911a1e4a0f4c6d70da619bc64340b1955602c457a41bf95da482c54941b78dbe0a84010850729f506ce39384be832719bc575418d963639e4580418b865637f20bdc52b1c7a152c2ed417395822b0c82c8aa682df2ac457e9059164104d658d8b0b02e63b1c57e41318c2a0e2422d945f07d21c4208fcac111e62baa04bcd450de9020e06b874a807b07dc4ee401d873e37ca004c7611ada3f2468684991b123b1c1578605040e155c31089090b2a50b2002c01d165a00f456489ff000a2c940418b2b1e4e239c0de8b0d13622ca43118b191f92002404b8aff0ec212646c484b5121a16f410082be80130024577803d1592020c595801d165a239c4d88b191e4e2c3431181bd16520014592839f13fe179c2f181b70d4224e468b8add0c362c9a04bc00915de00f456480831656007459688e713622c647938b0d0c4606f45948005164a0e7c4ff84b311fa2b74694861b164e247440b872081070014592803d15920024577839f13fe0da43ad808319661ee42448b89040204d404b816f02f60d1408f84eb026211c440581d9164e1b5c0df88491a7a2b7208fc489023d05ee0048aef19661d6c81785930a86125c74e880b1f322bfc09f8949164d05be01e8ac900122bbc1cf83eb207a0cdc58680bb21e216ac30585d88263257c4cc829708be1e5a04bc00915de00f45648005164a1d6c04187b9026a2e241008cb306d205bc04b81311012257c4cc82970a6a1e5a0b7c005164a1d6c0048aef007a2b2404187b917ea1a8409a8b89040248446598369097e01d44b0899b12b60a5c29a87971012202c8218b2704722b744498cf9210504d6407943c82630014592875b00122bbc01e8ac9073e0da44ff81b9012e492c404902f0689020e0028b250eb6007401e8ac900122bbc1cf89ff124a27040418b27026219a41f5924b03be0cdc9a3845b108e0634425871505021b52098c083164e27fc0048aef007a2b241cf801d000a2c9449289c116520da475793db058a122425f81a903b2233404b80bf023f182c311862f161a2a6c06ac5ab191502fe85986d3068a06345d54097807a2b240048aef0d4206dc0dc9043293e2b72041c9ff00122bbc01e8ac9073e00740028b25124a0354559891b133a2704594875b06d206fc4498add0106025c05f8aff0a3218ac06e80a70f6e14d437440d5840e450c92b8335031619a205fc1bf15ba224c0048aef007a2b2400e89c1124a2ca40028b250eb60e7c1b489ff0106025c57f862b014e1a84746841f24960d143348543092e1512053c6cf1476150c1a240978dbe20cc4498779012a2e8439c843f163204fc259917b1d19020e01e8ac900122bbc1cf89ff0b1a16542c98aff068a025492581a9084212fa002c03d003a2cb4002878d037a1f9449289c11656020c59381bf0571020e00e8b2d0fca1b740418ab3014e02fc04b859515fe11443bf839d161902fe00e8b2d0fca00f4564800915de0e7c4ff866d11860f9c7ba8335066e14c40fb818d20ba0d143bf82af05f64f5457f40978e9e002457780970d9e1b6417a81d9097e1d3492140a7803a2cb4311862b027e2c341848afe812f1d3c01e8ac900122bbc1cf885510a61d340988d3d12f62b72041c01d165a00f4564800915de0e7c4ff85f505fa0114461866d00c20fac1a2859316a245bc40481310f4a188c6a28b0c80c30bf43a7934708b606bc0ef8527144101161f38f7508b614c40ef8344800b0074596803d15920024577839f13fe2ca40228b27000a2acc2fa8757250601845958f2711ce393c2818b0d13620f9c33686231ada2c6419a8ba9050e0bfc0fc852c80c300f456487572506002457785f5073e27fc97e880b17260bf456e916f04460f841938897087616340968385035e4c542c74005965201145938061003a2cb401e8ac900122bbc1cf807316561d3c00240739c9e111c3be83e717a500161278b29008a2c9c030801d165a00f4564800915de27fc5ec880b1726029c0398b0d010600143de859306f900163118d6d0dc60e7c002834506ae253c26c820d09020cd488485b88107088c01e8ac900122bbc1cf81f104660ce456e8c2d076e25da039c061003a2cb40048aef007a2b241cf85ab00e601ee46183e721d63dd2039c80b003a2cb45ec800915de27fc336822515fe18ac2ca84bb0d6a1b62030c01d165a002457789ff0f6e310c3f7817f16561d3c5ec880b058a0df45c980a70b260d144af899903e612143cb4045965200745968261037e) (ReplayFast.packedGroup 6 0x4041f88e7e81a700b43d780330f5a0c1415080051142410c573841f087e10ac1eb800f15f214941ca847701a6221c44a8b2306c62f1407781471549034e019802d0f5a1ebc150843f001e149423b80051142410c573842b15f20e542bc855d07ae107c1828519009e2cd4509805d16460d841b18bc5044603bc0808aa502d2034c59d80b904fa17a411983f10b56121c249858080bb206c71b8608809f00b4019800511421b743d787ad0542013c57c805d20862b9c08e889510362f2c4728a25001e107c56985792472182208ec033000a228402e9043005a1b743d787ad060a0a7c591811d091238f42a48085065611dc0ca88e51d1a0f7c4438eb91676068405c80ef024638ac584819f0b023b6c3228db4832b00cc01686dd0f5a04742a484771c7a1574244800511422c8c0278af900ba410c57387af060a1464509841f0366224c0ca8b3b0e0e4d5c55e877f0bd24f9c24341b3806600144508b23023a0cac24489270b5616043288eda823b00cc01686dd0f5a1ebc150811d087e003c29284770af215741eb841f000a2284591805d20862b9c0278af9060a1464509870b0e0a065449392610b562cec2c09357157a1dfc2f48b0927ce122a0cac3d7083e00144508af915ce0e54443889316764d5c55e821506c64cac077814781a602e208ec033000a22840278af900ba410c5738395005a1b743d787ad060a2394746888711122cec38583df03ee0f9c4f88ad3042a0d3c55e9091017101760278033005a1b743d782a10f5a15ec42d81431c7a10fc02e888906461c2c3828a4b0efa28fa02ec033005a1b743d782a110b61eb42bd8143087e38f431d86a1000a22840278af9060a0f7c1f3805d15a6101c6e694c70e16152c10a834f06921e0c05c8651110e383c5258aa50ef640da02ec00511422be41cf8bd0809f00b436e87af0542013c42d805c809f00cc00288a1005a1b743d687af05420c140278ae7186e2b4c21588e511120f7c1f38f9113e215245e7405d806600144508b23005a1b743d787ad060a30dc56982a1009e2b9c1c7842b0af6050c71e920b154a01741e8870b0e0a28fc13c8e9280bb1b748118be0809f10ac1ae8327208634d462a89e90d7100b601687e90fce013c02e81711dd101760198005114200b406c804f00ba1a843ee842b1126299c3f387e9023a0a843b581b713b64dd440d90ab0dfa065458485db0ca2388a08ec89310b649845df8b22809f00b43ee8231006600144508b23005a1f7406c8893089a1dac0028893177e4982016c7b7028e00b444b843b2086292c0198897064e00144508b7b27861a4c46b885b054500b601980051142051c8428a67166a1edc573823904ae0a04007804f023a0e1c1c7839915a62a9419193c7005a0ff42c08bf9161104763748033000a22845c481a91646284c0d98b3b00ba2d8409f81c91cfe392c8148e9d023a30dc07f8ad3068208041048c97217e0f020d9c44527b6255c22e8979084a0d8414b8362809f08e4140800f035200cc00288a10f6e051c5738257164607c484294c314ce2cd45098af90a260fbc525839516760934442888711122e249ed8b9f053e1ba44ab80671e52122423881b30a62252c07c8365009e337c2d8903d07d649e458b404f809e09443898e7e850300cc00288a10f6e051c573823904ae07c4a6789d711c9095e0f88a67006600144508b35112a272c40d8bcb001e0a8447789d9088a070456993c316760e3c18582ed04464a341b28361036a0c3211cc7b7028e00cc00288a115ce07c40438239112a216c47242398f6e051c01980051142421459a86e90f6e051c01980051142299c59a8b890f6e051c11c8445006600144508b23010e0214573908514ce2cd45098b61027e482c73f88571c963a7455284b304ae2cec44986df00ba1ce4403824f0ef22c245a090bf054d095e5918ae7142605e41f8825704022b4a11cc033000a2284591855d010e1edc0a38ae703e242145338b3515f2144c1ca91f507de2cec12681b3052603e60fb8b23166a284c08080f9154a0d7c76c886d098612f41f885bf04022af45698041077a0a120f8c033000a22848428a67166a1e3420f843d087e10ac0078af90aba0e545c4821d03e247d41b18231164604040d980750dfe256c77a8238846323bc4e541b3a6ae2af41ca836301de2e2449191f50dd208745098bc50bd204040d98aa5092612442388b09162e16c44a580d719be07bc1f591c483673924246868a828f1f845d68033000a22843db81b306ba0c9c44b843b2086142446e886b028e0a5414089e904620edc1bf82a381de0a4a14ac897064e4f0c6e68c6d02560acc0ca82a106aa091c1d88078828f00cc8218897064e0d7400288a10dbe31940a394ed278621646e68be083671f8c3f08033000a228457381b311262f9c36f8af9072a0a5455e917922fe0c0c81084b3044600cc00288a106c239fc20f8b2323963a3214ac033000a22845f388930fc22cd43db824f0ec64f0c3e383231b9a38342c086e90d3e1dd426741b3806600144508ae710862cd43c68b3b03660a541cb822d1db24a342b582d7103a26ec1b281b500e90a56019800511422eb4421878d157a0a5457c842108460a8c76c928d0ad60ae640e846913790a8e019841f000a2284111835f05460a4e591813f1c9506ce01980051142)) (q (ReplayFast.packedGroup 6 0x4be0978fc1169608f450b818b073e0e1c0bd889721a60dfa097c18b073e3f045a583a315260e1c0d98ca1039a0dec10c838716963f040c5839f07462a4c0e681b300820aec41a828f15da04fc042859b21aa18e40e78aeb0bc612cc288848909463b6c2de80f700ce064c05d812f0009073e0c5839f07462a4c1c38fc100820a2c15d821e839b20d40e2c13f01de0a3c2f28aec8367010415d828d106a0a3c576813f21320b746d99186831706cc5a58897158e062c4f0813f070e17940778327070106ce56083a9151e3f045a58835158606cc7e08b4b04460e1c56083a9151e044c5f794630eaa2da40db41bd839e15fc50b41b79f822d2c11e8113103622748e5860883672d2c7e08ac107522a3c0cac0f7028d062e7e08b4b04460904a31818b15861d54639418b8bbe00cc0028b4b112e3f0456083a9151e010409f83871c9603bc193837f0886435431c8ac50cde477c53f858882f710e45a5417791462bd20b3c8e71d59053e12080f7188e0aec16e8ef6828f227408983b7070104ce0899186824b19cc56941218b5601f40904123840a1b62090c2db2682176208bc2d1106a43ca087c4cd0c6e39da07cc895099a23fc75540d390b6234413b40b9837a00b2054c20f1399024644a8bcb0542003c40d885b0af24bdc304402d805a2faa027c26b04f625da016c033000a22840168833119a10fc048804f166a036441d832b01a60f7c05480f9022e2b9c087892b1036237c0e88a25017211bc346411786560e141bf824704e209a4383410f806600144508b23005a233404e88331676208c533874f0352202450981098e2e1c546ea82350ab103e6054802d119a10fc0488109022e00c409040a9806600b4466843f01a6027419583df000a22844198b3b1046299c3a781a91012284c44a889716462b9c05480f901de1c546ea91570ab103e6019800511420cac01688cd087e034c1ef889715ce02a444a888707ce20cc048804f166a036405c80bb066e2b4c03e834f0b020c7c09240d3805a05dc4664091910a222c0bb818a810f10fc03ac32b0121013e0278033000a228401688331676208c533874f101212cc75b404f805a233421f832b0122021c019832b000a228401688331676233421f8075009e2b9c054c395071e2be41fe8ad280eb0cac03a8087005a02740548895125621e2054c033000a228401688331676208c533874f119a06a44048a130151021e019832b000a228401688331676208c533874f119a10fc0d48809142607141ef8087013a045c03a80a9964602260bc87d680eb00cc00288a1005a20cc59d88cd087e2b9c0278033000a2284573889707ce00b44198b3b1046299c3a788cd035220e44048a13039a043c08d8863154a2c8c30f928d04463b846088af9268e11c403a812d12b611547fd823703b619a4949408780660014450802d10662cec4118a670e9e20241c380f915ce34b44bb404f9012225c39b402d810e034c3508033000a2284016832b246e216c09f8b23009e1eb4442888b0bca02240778ae7017210ec69a8c6d18aa0dfc1a5868c811300144508b23027e0cac2f28f4b01de2a9405c80bb01ae1944099404f806600b406980870656022400288a1246e216c591813f0d42013c59a8a130f5615ec71e852b028618ec2a582cf087e070c5f080a9119239fc25981471676048c9b2834709862b9c7a58aa5029e2af4020850f0a2218e43c085810ca2299c52584450c39053e1cb85be828f001473f84b3065648dc39c8169028e2b9c62a837f15f223bc79d83b10eea0d2c55287a90ca2383a0a3c35d1e96091455282710ef209cc584815b01ae1a72054c00511420cac69a88dd19062b9c44380b9017600144508b23027e14849b28f4b162e519c5524089a46e0f943d8843f18a5021e06986a1006600140168167023a222c05480870d7a216c15087b10a3205ec328864c810f00cc00288a1005a047444280d31646021c3508088823b1ebc18287ac810f034c0e48143015200cc0b8832b01de00144508b2301a60724350804f166a00b4043855d0af615d406e87b1027e2cec1ed83d511ba4d940918ae7023a0e1c1c7835515a5048e1bf8385048e235c72a826d10fa23ba08ec005114239fc261834701de284c7a5868b0b7e0b0c5528abd251a4c9c80d82d715a602d42c040d380660014450802d20862b9c06988850dbe239459d841f087a10fc215800f15f20e5409183db0f6215e402e811d1645048e01980051142410c57380d3110a239420f842b15f20e540278b350dbe2cec1b180ef043a08d421e843f001e1574446888b005a284c05c80bb02462b4c14383e3053e1eac0a38b232656040406b847104de16020a3c0bb1142182430184cd0ae6182c3558b1701b617342e7855a824702ec019800500fa36542c040d380660014450904315ce00b43d787ad060a034c07cc395071e2be461b8ad281a700cc01687af0f5a0c1406988e511120f7c1f380051142013c59a8e8d16761d2444a8b230542410c12688e115ce04740918af9186e053c2368ad314ce2d8409f89f102f203e42f2412380660014450804f166a034c472889511c200b43d787ad060a22241ef83e71d1a2cec3a48b2320862b9c509878d088a25a413e8b61027e23bc73f8c11108603ec2348a152519047600288a114260d841b18233046a) (q (ReplayFast.packedGroup 6 0x71c0a7863310be3dd404b87ed044105ce238815f8cd235ea09dc609180a30e43508ac327c22a3a083c28d0315039e47382d902cd018e106829500c5036640a8c1881231c14385877f147d018e1468ac115a22d6c56689e7041a018c561862b0b2a0d1c56380e701e220245d380d901221a8471186d70cde07845628635151d024636e87af0f5a041c048864081e31654315916f109a214c17a80f1097603e4353847f1216049410181e121ea50b2092c6d9255e03ce33a861481e3165442982f5055645bc31584f309da43d491d80f281cf2d6c1468ac115a2018c561862b0b2a0834073824f024a13cc27680f10556214c87a923b05ea03ce30686d90d4e1a9433a804881e308345688b5b00c62b340928bd9159e036436e880901e603c43d64125841a018c5618acd16b60a345608ad1068e2b1c44a84b3097603cc2ca862b13ce0aac42982f501f21a843538e73097e2b142ab861904061b6207cc5950dae400410140f3841a018c5618acd068e2b1c44a8ba70dba0e0c40d93511121039e106806315862b345ad828d15822b443158347158e22542ca8aa7041e05cc7f4848910122e9c3db84ed0dba12cc3d693291f4e09444484063851a00cc5608ad116b62b344f3820d00c600dc0798125154e0bf40738ac7027e278413182651cfe392c115871322de369c15783f307c219d40da852681cf018c5ad828d15822b44079812500862a9c01b8033159a371444a8223045a2afc08980f901cd049601b820d05320a340198ac100821dfc547946f03c204e409d80ef017604940ad8ac50cde383c350881b1c69049656389e11cfe469c36b40f380c600dc106828d158200cc30584ff01e6010454781e1027204ec07780bb024a2b1c31e85890cda0dda092c28d1582083444a8633158a19bc70786a110f1018e1068b5b051a2b04568829900662b344f380630c1603cc3bf8125112a18dc3198a8f158a07843378d9516ca383c65c86d9018e1a842c385930a221854259845908b62f6420f83e7159e239403ac075119904963058ac713c239fc29484b3158a144431c85871a5e2a3a079cb5b051a2b0456880330c16137c3718acd13ce083455382fd024a2b1c4f08e7f1c961ab4261815f0c722a3c0f08a430d5e383c32c80f321660c5433985d50b59057e56389e10c162b1431e866f1b2a306c2dc908102be049c0b6d0871fd904961468ac115a22a9c305820d053218dc319820f06522a3c1e48ac50b1a0d747dd8b65025a0de44bb4063841a0a64031812515a22d6c566820f0b0e143c25984cd17b205b456740d9914203620b6c02d0dba08340b686f104e1083e553828d15822b445ad8eb122de1edc4048ba70dba1ebc1078a3f13ba23ba092c20d16b60a345608ad10532018c5538ac7027e278473f84b30a1e161c5c08eb122de1b3c60d87b7174e049445c8ac480c70a34560820d0efe433c28b85870aa210bc56286230cde14a456388950db2018c83542998912129456286231a45018e3bf90cf0a2e018c2a8842f158a206c97b8d95017628ca0e6cf670c460734562429785162b3a14ac0b919fd0a36146802c852723a413d81ca851b10ac474831111be237410688a3159e24ac0e5428b914608320f9c6db03e50a1e427853d10a509a67ef8268850b3f6c40240af912e02ba128c89504a101e644b80788503019475a40278b56009a125c8e9118100a6014824a836f23a40db427b912a21fa13bc6430d3509ce321852e84e3190c29540058d1e0012137ca2b005909ae1c8873480b718c448b40018002016a0c0cf85030109a65a29382832f065c19b4257a2961d0a128c88f09f509367ef8c4a820304041f8423988620c6a03cc32700f108de42892ea846323fc6fd4117822e2d0a013c86f004d087e44e89a88433224c2674017802e0afa107c895041d084e2408c968033006438f41f180321b420edc0652a2d074600d8626821f1af408741cf912a084a0e6c5a716f107162d3830e837b1b6c63741b788262ab20d9c00b167d06c617491ca832b19bc7634183912e1ff20adc5a70771053e34b8864829b1b6c0a641479126060a019cfc116960e1c0c5839f00662294579412f80821de40a7403383160e7c5a5812f00662bb4869818b073e0e8c5498fc1169606dc0a3403382b6062c1cf803324d22ba2097c18b073e00cc38783a315263f045a58387025e15fc26d889d064e2a2c71081bd028d04be097818b073e2d2c0bd816715f105ee453802c82b700b43508b4b02ce04be0c5839f00662ba431587550e1e0e8c5498fc1049e2d2c57b8595010a2274089881b025e1a84806860915d612cc07884f30076242c4a3815b0db206c46b681e282b719b40c98663000904be5a5818b073e0e8c549803315d22bdc04281130b2a18ac3aa870f1f820e1c3068e2303a619b409784b301e213cc01b8ddb02b618d42f78f570326199c002412f83160e7c0198ae915ee3f041d1808515262d2c0db8194810b1d54576828f1de22e0c85f860d102620440d6853a8067062c1cf83a315263f045a58387106a010409f8aed051e021401987810efe001457b8af10e8e179444b80ef025e18e407b8722825f27bc5758193053102167e08b4b03160e7c1d18a93106a07140c5839f1f822d2c1d18a93106a2bb40208387025e021486a863915d600cc002819306a1) (ReplayFast.packedGroup 6 0x44017819505ee19bc633415f968e1edc2d18113171e403433b88cf0446004401788bb0cda3b1c39441579fb60ea43dc8aa2823f1aec3dc811b83c22a8a086c7b915423eec55c40d195ee264c57a40a984f6225c190809f119a233c2f8811b06fe0ebc123409f90b6410a031c0e70059003621d800c80b723fc44b814709a6046443c400d805a1edc0228063001a016c12585b50642017c09f9103123a225c10685ab1122027c0de8387015203e400188a70d46228c35d8af515420a1485992b10cb216b2054c13f00062cf45908b3315ee24645518e7f0f8a1f0c0f08659074a1b5c772892f031213a4068405b923a0c8402f91030e1e004410682890cde004409f832106ba329c2dd80bb149e0ec402d80a901f32c7c3dc8b1a81531a8c09485e51cfe39e42c48c1b20522a4c0ec810280b72c840948aa28023004458a400d808a0c8444b800d07621382006c02d008a1edc00688e90642017c6e585ab041a016c28084a30912500c3368b430b72047c4e48a9680b700b402287b7001a23a4473832100be372c2d58b43041a1b6c031889701521d1407c88e50d4217e41bf83872956016c5748b07152a07840f4405b9686000c02d8aa315ee43f458a405b9686016c711860d0bc6064c0ec84b900fd03e602288970f6e00b46e586db064202a441f883d001e1cac018c031070902a62d583210e0a338c05988c30f3e0dfa006c6db1b960c8402f8897001a237c46e87050e564d8a04fc32107624ddc30381f280bf225c0a3915d11ca34dc02f800e80c7011419080630486055c220915b13ad018e3db80dd10661b7c05c8d350876047462688ef10ee089c63a404580c61c3c1468ac113ce083401980a9158603e4565815f0e8a1dd43bc8ad1154e0bf44508ad302e60434563813f1c9639fc25988a3159e1b7c419816904461e4444081fb013e001c81486e90f6e04744db835d01ee10ec1ef83e7008a06bc5219088813f39fc04f8a3b1d6245bc3348e0b150d027e73f8e4b0b1a164c264898f09ee0d3404f80a303be19d40c38190821b018c0548ac302be0a34019877909a2283455f83290c6e0434088825882e7018c0548ac302be0a3401987790d4227842688a0d157e0ca431b810d0c020446077811106ca413c4e9415f841a33fc03180a91586224c10686df10662e8439c8bbf158d040e2af84c9131e265c4cd893b0206028c32688a30a66147a07cc06301522b0c1468ac10e1e083436d87ff0ee22b140e68d950cde16e40af86cf02e610445638e7f210e40a42af80f882e70834031828d158202a456187710ffe2b14337815f1be22a3c0b9821919fd05ce1a180410a522b1a0afc0a91586018c36d8771051a00cc44986a113c21344208873f157e088c1b280ef106d03ce3158595147603ca054c20d015233fa079c883101a00aa06bc67101e501fe3df87bd03be1ad41a6807e815318ac26f828d00662b04031870f13ce08343c680b915a2165405488ef114e035c35086a70d4a2784746841f02761edc73a815f158a19bc0ca86190db2077c3ed415f80c61b7c983883301720a342d38c79288e19b448a882c82774f5401582f50dfd035e14680b9015223bc560803315a2018c3c6870f13ce0834711860d0cda19bc0f08ac5151e041c56380d712f9041e31587670c1a0764711866d0b2a28ec10690011cfe12e425486790dfe0b5c37d40a98c560a3456080b915a21d9c03188330dbe224c4f3820d05c605d456389e1015242fc73f90010f6e12a207cc66f0c46365456389e1221a04a484084c9019a24c44cb40978b2a18ac30680f9147607640b94063852e02e4568806315960a345608107159a1d244f3820d012e03c431583470b2a20244088ac7027603bc08c820f157e1a842b280f91476057a09dc29701722b440318acb051a2b041068acd012e0d1c5638895032a2b147d389e70e9203c440988110b2a18ac26f813b0966164427981ff0d42191471a8635105907fe2ca862b0c1a03e451d81d91af61f340244097845603bc04b880903fd025e106806315962b343a489e7251a1c5411180970d46185c07d8abf112e3b420ffcac3041a0a5c05c8ad100c62b2c083802d159a1d244f38811102607fc35086a713c21a8c322904308fe062c04b8abf158a1c6c1af82331b2a188c2dc84930eb213c20ffcac3041a0a5c05c8ad100c62b2c1468ac1020e2b344f382510c2e39fc26181ff014e06b40da8c92814f204c40887490e9a11c44c182eb1c921f3442280a683ff39fc26186171026365460d8b652102421c42285270e9a13dc0ff8b8884a30a5c05c8ad1159a204c408828d158200b41068ac703162b146ca86230cde2d946f885e084572b0c106829701722b440318acb051a2b0401688a70f1a2b343a48393158e025c38a8c29101220440c58ac51b2a19bc10786230b72124c24d8b650d421d3422e893f133602843d3420f841a041c1c98ac7112a2394821841f06c62afa04bc20d158608ac259802d052e02e4568806315962b341468ac113ce2b1c0608ac50c66071c42f80970fda083a060c7491b2a188c33785b909262d942638203132e263406084690cd24f6a115c4b3052e02e4568802d159a08342ae82c5098a217c3db8ac7041e2b14311866f1971083e44a814f0c663dd4739892b0441080e263898f132e13dc9a784688317))))) (q (q (q (ReplayFast.packedGroup 6 0x230c2ed84a101562002023c8a315420c0458f40058646027c6a280e5176607dc2d5814b1762043443791db146e1a5c0d38b4f01c6087c0238973024e0a9434c80050cda024c48f8d7903b607ac007841f253215740ae809d006a534437586ed00360d8412d812115ee2bcc0428ae882431cb435186a70a3a05ba072c14b013e21bc07280a90241086603e886f04233514055c0810155048631f81208297027c43786970296069c04f886f23b6052c0718d450d2e169451b80050646441c7518e1703ee217c46788d1043216142598e7f163e2c6c6d08b208297027c43791db146e19b4196807d01ca0c84006835903ee1bac54e8af110e62c02072c07d01ca027a068cae915ea2bdc068814a83db03bc71a40ed9a8a01e46bc824681cb21bc34b80e51a8902ae055835881cb0c8c88380ab84224dfa04fc09f214e039492e80ab0b564c7a055c09f214e3c04461409f9186027c190897303da31e407687a911e60c842d3805f112e02aa0f6c5ab0642022c076931e82af2c0459982050c19052e04d8af2813f230c191809f0b4e052c63c409f9186476c479809f146e1edc10681ed017609a40ab8f6b263d055e7d386a3114652aa054c32102d6055c05440e59186519478080e50f5108d6190805f0dc108a603c812b05c21c720f6cf010f51069e255922c82e31024191809328ca07b40728171034d081e0e38d7910be216c4e78282813f038c191809f05f20a0410d414b81da10b2086c387040e0c840a58697021a16ac11a807d045108d61c38207047610ec10342298452414a086c10d040d052e1038321070e3a5c4b9835506a603940338211029508a61aa85db09423a5a10fc41912d5081e7ef83870812470a0f7c811183106e60dc9270819f512c385406f80de0bd400680cf16621d6c20f82d305ae4a341938b3700be2c7c35185e501de1bb45d292f0819f00341cf889716621d6c229845907ce37dc636843b064e1bb4103931515720edc1bf406f9662087c00887cb0f9a282c1d2896f06ae24b417a844518022b8c6e0842128be114c0f080cf00de0fea067c759019d01be1cf8f7d0eb61f343e587b71416495c19b8ab907ce0fac4618345069a19b465c85ab0aca03bc1138361046a01bca2f82d50cf2074c6fb802f0c7208a40f742358e5a08ae35384be844f10841974225873e492c49b421f9a460832024c6a301f5000e10680490006287a024cb03160200bc724400380062cdc59787b91959000e7c28b470b2a13b427a800301e212ec4058c631026025c35d8c6b0dda392435392af0cea4ec402441a190020682055c0ab1b0d06860338d450bae068446142198a9609ca0d1c6eb161d02f60d1863700822e7405e420f8db639aa0ffc2a110761eba0bdcdd50e2e1c5411a84b680b301641c78044817b18dc05e405996963efc3a0817b00b22b9418b877d041a23ac03b81ff0fde28220ffc8eb062e491c5f2826080b300b41068059269a2afc2ca862b0ece05ec1d189eb16961114025805511d219b49908e230db2186435086f30d4e35b4737876510120aaa0bdc1ff00b24d344ef8b4b041a05ec57388e9032a2b643f988a3104d07fe0168403169501663a08fbf16960e1c0ff83170f020c644758077199e288c798805907fd07fe0168b4b0e8207fc0e9845703ce277c5be820f15b2219c1458826841f08345a586230cde1b4c2c486a1041e04f457041e783ce310c8f141ff841a086405d81ff1b2a4c820ffc02d1f7e2d2c1c38639017a03bc10f813f03fe138a10fc1c5029e0c2c2198c2708e908667df83871e163cf431b80ef0726138a107c74109c618dc7df804109be27ac55f83870c461d1c10c820f0db215842c985bb01960cc439980530dda21144cb8493098e1c52107c6230e820e1c10742198c461b4c107c1d31d1d07fe37985e483f71a8c3b6410b865a0e8408540db841e07ec0ff802d044a0ddc3bf84a501b62d748578741145600ca06dc02d044a0ddc2d581fb03fe221444688af01b64e0462188bb1186083c1c387410066118c1bf420f805a08941bb80db1886230c1f3877f094a1c340fb85ab115e02ec19e804483ff1dfc3ff8041047d07ee184802c81ef03dc08c818310b618220d8c8e91c9a10c40e781b12379017e02d805e8063224c24a8241121e20f45f688ff01ee00c20f9c5a7200907a6479840906aa0d4c8b581ae839b225c21d8b6b112e1b6c9bb837f070a0edc12382e9049106f640d94ba82cf239c0b38a191a6906d62cb86ce835f244494b8158830f10249208c4d22d60d541ac83af27d505ce340872e82bf18e462e410d864e102460e40c783be0764388409f8812344a031c8a3166d003600680630f6e0114190820d168e3df409f8bff01a2287c07c86a3018e027c1c383af072639fc001815f0f721f343e5810d023e2cdc55081b51dca130c3b6415f9cfe0e4c3518b4718c62cc45978a9d28a21efc3de84c51315031e19083b1013f225c106839301de48ba031c00d00c6011404f80c702af225c22083210232148c1c240c7912e11048328f7d04f623bc1d6821e813f018c0068045005a216c2ef8321041a3934054809f101221042ae815f018e1b8463c40c7802203445a382d1183e05cc26f8175023e055c9588187167a2a8c3e1866f0db236540638188830f1ee459b80c10e2905d64518b3082e7) (ReplayFast.packedGroup 6 0x19b42eb85d30176122419c833709ea0ab4224923b04a6420a010cb010c562ccc2ca8af1140608140ab8123004e1a9c33886750261005600380150c163e14026843d1f4a029c4908020814f182c7c28f2727a618ac58380a719650056003805f041a00540ae817680bf0c9c02f401582ba00140228cc11e4e28dc003820d002a18d404f804d0d420b2400e80bf160e2c140378cb30cda12240f940bf803a286c2ca8e230c1a4004336897d03e602ec24492570581029e2448c8a802b083400a80a391462c1200ac20d146e330450d813b00fa0054036407da9561ee407940158b2a225410686a10d4e1a9400a88e5006f20240158853023e049200ac895083e217c6038e98800f00dc26f8f27000a01141068033027e001c00a89fb15da2c6c59083690eb63c240ae8b1d00fa2b6c193843b123e35140cf8a9903c21b5c05f858d12aa263405191430dd639243fa82010ca62e52051c7b70f3101f64fd827d00de19b401a8a990c7201f201ac06f03c200d436b87151092063a037c6d30d9e32e42c980c6806b078432c86d7017e149c2af86cc802b001401b8033000e04fc793820d072603bc07a88a3186201bc5a3801515e22cbc59886ad006a2b7c193889708760e14307837f0446091c38b83b710262a746cd82050d5e035c0968458806b2e8c2f184c30d5a03ec905868b0e2e2a7420f88090c72248403e88b704410056793806f168e001409f8033186203d40228037000e08341c980ef0bc6137c2da814b006a0c9c44b843b070a183c1bf8223048e093c1db80150d5a1d1c261928d003e2a4c357805103f5007e2f184c3014e06e40ec8c92802b2bcc54f812106d2078435780511dca1854109801508b6007c376403582963c9c0378b47000a04fc0198c3101ea083400385e3008a00dc1c988a702a200d40118ad5040205e40804035800a00cc10685e309861ab461888a30726137c02285b5114e04841b4815f006a4044704820101fa1f2c33483a5002a266426c9087014609343d3866d00f905465d185e309660e4c07782370c72248403e90111c1219b46a288b702a22ada0a5cf2700de2d1c002813f006630c410688a301ea011401b8007072603bc2f184df0b6a2bd459b84c302be01b4193889708760e141bf8223251a202405390430d5e275c55083b7048d01be10688a301ea04fc0028033000e178c2598045006e0e4c0778f271126052c5988af50eb60074090806f15c60c9c21d8ba506fe0f2455c8639202101be598820d1a524e7c31c901115721de4020850b0a9e12242ae86e900de1f2ca6040f5827e0014019820d000e178c2598045006e0e4c07784df1e4e283c5998af71146007459e8ba302962d1c59c86ad01ea2a8c31c807d12424044704866d1a8a22dc55d815183ee1624367829f0082074c2c382c702c609fc28a414b8ed6224c2be88330dbe05a46908244800f04fc0028033006e3c9c022820d0d420a3c48c86a30d4e1a9458d875b1146191458f815d163a001c0bc934715b60f9c193904301262332003c75b06d227ec26f8471097e11fc60480690dd6392410086530e2a052c003849104ae031c1f585370db1052e4fd810d813a13c2034c6690f961d7c92581df07d645547a94037969e3c9c51b8005008a08344538033114630c4034803715e22bb45748af715ea008c1c9926921de183485f820115e615f40a5403780d200140198f2718620834451810d16022c6c01b8b32821b01a400280331e4e28dc618820d11462d3c022801d021a2bf45908b1f2002388c306867503b20d340ae8b1d0e9a03c2086c01d169e3c9c10685b5114e39fc1c9812101de04340978b0502ba2c0c261815f15ae0c9c44b843b070a183c1bf8223048e05441db80a70d5e2a520afcd2901fe029c044415d91260702086cb07167a4b948779001097215f41a6862115ca089c09b810c80d300140198f27146e30c410688a3169e0114350828f1232191435186a70d4a063457e8b1f003a165436c81df00d22c74078874d069a04ee3e58d4280d30014793870f0ed62ec441986df1d1a04ec3d2806907960f5c3db831d058d052e0d68aed13de003456a812701fe14140f1412f841a04841c98e7f24d2041a090c1df0cea1622083c20d2002183408384b9095206b403f410d9a520f0207ac1e1015619640c486d681cb1a84353860909661c5461482b881c702fc07a8564815719c49fb409f913252ea045d0af0cb902061db812e80fb2e8c0af89211efd00de1a38106800b102400240278b161a9436b400d837e2b52002c10d000a0034327807d01c625cc31c8081004e0d6417c81f727d608348ed808b1a8a1a6434b85ab116617642448037021e0714138829c806f159c049891103d64a640ae86ed006e2ccc55a930904c9022e002807d0c720b6a03ec00d0c9e001403e8d450d2e16ac43788b301160c8465e87510086476c05487850f420ad4055809f1c0a172c28a409f89ba15e404f40ab8b422e0404fc8390f61022e10c807c810b0c8c04988cd0f4901f60b8800d800a08348ed88f3001a038c31c808102c22ecc0fb85ab0bb212242b386ed02e9003647991db041a0cb403e8085064200341ac835503ee0ebc2b3809f0cda16ac04582350dd62a746d18af0813f23cc042807d06420d541d783590f8e230a042c07d11e6476c00282110b56)) (q (ReplayFast.packedGroup 6 0x32e484090870f36199204fcb470b72124c2dd8c3b0dde3b1c06c80db013e2c8465c87cd0182037e3af8714813f1a8c9058e7f18360484608908700920334946892f108a027a06dcec716722c7465c87cd0d4639fc543807c81b32d1c37540d788120c8c04988cd0172083444986df012a2bf45df81d4812b1024191809311261b7c04a808504350346044866f0419022620480650646024c0018aeb15b20344044800300ca02e458a85b7041a034465c8aeb072a27dc20483230126233419688951396034c472841f01aa2c440bc882100de09ac35384711296035c3e58669000e212c8eb40d7834604dc1054089817216dc56c8395162a27dc1068b0b0d46215c6f48e7f0726055425980ff01ae2c4400f808881af224c3b5809501d10346032866d01a219b464087b7081201946b08003041a19c433a80b90b6e2bac1ca8b1513ee0c8c04988cd065a22540698da911ca003c20f855d026e035458881a302f2208413581f081ab0c8c0b540d199021edc2049465000602e42db820d16161a8c6d68a9701be35ac0fb81a280cb0194067c3210006102421d8375030d019603288e7018b3eb420483231afe31849a58199035d01961068175041a000c50d88a308120c8c57a8b1315c637045b286ef1b2a19bc05d8cb91ad607dc0d78b890f361edc6408199138e019410d932715421aec0b9945f298102fe2b682b88157188c56c40a78cfa135204fc9a30b2d026e3378623032a06d2048c7e51176304c0d286dd0f5e1eb415b8be900cd022e3298e4881071f943d787ad147e4ca44ee407f9982279a03ed081068a19f4861407b8c462baa03ac67b23f90186020890280a3157c2b0910c808f2abc9888880807303e4590402f99561bfa002ca370dd6362401740038006001401c8061094a1ffc02887e51d061b74228809115561ebc40488c7119a20ec467824700ea011c56a40758ffe1be45794061807200140018033041a2ba403a8af3068e3e9c03d806115e901ee01c807515e60014022803315d218ac3aa80d9041a0d1c5768fa713de000c7938af70b2a202c5c98bd906fa132c85d82ab09661edc165807b0cda388c36c86a10d4e39dc25f8635069a0774549405180720a2c57a40158ece00541064039800a0114019800302fa01f425287ff00721f9436e81ff00a227742288091118e233446781f7048e011c030888f02a6024c31c83e70fe1011e193929b070900e62d5803900063c9c03e80db0ffe05f4002820d0dc6229c023866d1a8a1a5c45b82a500fe04fc0318083163e05946b484f9064e073407640838d4604849c486ad0d9e286c2c988a314162ae4a6087db1026534a03fc15b0c66071c42f80e10115011e00184a5000a011401985fa8073000c03e817d116622d487685ab094a083483c85db0c7202ec1148047007101f60018005008a00cc03e87e500a22334030888f1f022db404940518dba1e942d58d4500a101f62d5820d014601d4793807d0eaa099a03ec003000a00cc0228075013601ec6a282a50cda3c9c03e820d0106225403f809f193603c4711880910161a8482188e515c631ac20f863503da527a03fc62b041a281c59c8b370b2a388c4158cb90db21a843538a9f00fe18d480593d51c6a2b842259238810718ac04189fb163a2c8458f87bd0ebe03c203ec20d024201f204dcf27041a310c0bf80a3013601f47d3409b988605fc0be88b30f6e3c9c03e808301361e2a04fcf27143d026e37b832b18f101f6106834704ce01f2041cb1d1642026c58f407d8c56083435183471c9639fc5038107167101d63ff800280c31b740be804500a235143d288c712fd014636e87e511860f9c7ba84a70bb602ec067404d841e4f6201bc4f709b20184a5a40278c5603c44098595027607bc003402182f204042f240038b56000a00ac6a3025d001e06386d90dae19d41a6822a8007001c001814f038e3dd442f801500ea062a00ac14f1eea18cc44a8f2703420cac1034003800e005400180271f0900567938a37000a005460f8007008a08345788b01165e2ccc0788c63004e00840288ade80073c9c51b8005002a307c0038045041a000c5748af715e603442ca81ef0e8e009c09d8a9300a22b540bc8037069a12fc35381d70c1900de33a91ce8007001c00180278c6a177c041869709560352001c005000e083401380510146005479380050066001c01380510006013424b803680a310ec6fc8327112a04645f18385079208f407b885b09ae410a01bca37183e08342ca807d0d421a9c352803720850136013843b000e37e41938015000a22547938b3902322f8c1c283c9044648cc07b40279e4e28dc0028033002a307c0038045041a01343c68027160e2b5c54a8b0306d207840558179006a1a9c35281310cea0fac062864b0321009e51b8c1f112a0834013805115c22a4407881ef1056204c322809680a316541b4805103de05e409d8097018e191436c405183022a7c35386a503c218b4415945f00a219d42fb402795ca046c5518b3904fa009c0558e6501c61a9c2a680e4809b08340518005008a00cc7938a37041a005460f801d0006001c44a8497143601f435086a70d4a018c07888091016239420f924b1026530200ac00500663c9c51b8007008a083402f801515be2bc45808b330b2a18ac0108635013e1a84711860d2002) (q (ReplayFast.packedGroup 6 0x2c40408a00800b0834387835d001219bc80e8d9516ca16e42ff8065258a001458f8cc915410026387835d041a2d9402f80651641001e0018001161e000c006803315d6001c58a88e7105234d2003c20d0036001c0b484b31cfe2c2c02d81471d19001e1118241008d00060068003114e02d400380ab0c4601ec05c85b70066011430582d1168643cc0048b11162a2c3c4fb88950c5e08340008051006a05fc1f589f1066e4c4405d81bd23220182028c20d0d4e07642118d3d0daa527c42480ef0e2a12cc1c1403584fa2c541b489f700261f2c817874d013a095a009c527069a01e43a686d500a2214a000c3690c1608342a186490c8e191436586c90cea0d341ab8001002606a42118d3d0376233410e82ef01de088c1c184cd10be2d7c007401382621d342b784c10219002636f84d102220e0a003c0b90f1a00cc022820d00fe00245a3800700ea004c5788adf16662cbc3378d9516ca32e413e8ba90b72117425f894101420084a5f854700de412430c82330d46080c38d402187d20cd40fe93b109ee120c3264013800e01d45a386ef0026064c6ca85b90e6617fc01240138dde01d45a3801d0cde36545b28053175216e400985ff1366124c37587d9197219942fb8ae1084208bc10e4007968e2bac56c8b0f16222c540548027000e09f40ef86750242492c1f586d908b632e42118849109611fc38a8e491812194a003c27d0152001c65c806f0d4e01e4238852700d21b6442a82570896113c3ac8336800f02a4013827d0a8619141a28035131a0004010806b00e234f400388491096022c38a406b869a149c3a688530dae0146225844f044900860108e7e801300cc05c807f008a083404b80750cde2ea42dc800915e22bdc2ce875b00450026106804510661c3c05c80091666005c0668b1a802f19bc65c85b90d4639fc73c9029014e3352004cb650cde16e45d48d95203a01d436f870f00fe1e343778009032e124c2ce801d068a0d340298017126626844d980510bbe04140358cf306862b5a035c0cf06c62e241ad4051931a1bbc337805119722e2426480cf00d5014633789191642026c02886ce819f1e343db87d90f5e32e41488471045e07d204bc033017201fc5758ad9161e16dc04b8b0b019b1b7c449881b1909025e05c8b150dbe20cc449820d0d4639fc25981690e72088c023821d0ef2108457d84b9012d02d600180b50183012410640b581820034022820d000602d402e8c3b00ea228c337809315ea2b8c5988b37175216e45a38b3d16ca02a437784931972199205ac0331e6630ec45180ad15ea2b8c5988b1f04fa02d2060c20d00060124006820d01820174451866f16623b1c2dd8b0506861fda060c70f001a00cc022820d00063ccc056c8a30cde282c57a8b31163e3b1c2dd8edb17521a8c065849b09261674886833507d2306c1ab805108c902a610483e90281024e47389b080f31a94115400d801a000c03c8b43112a0b4430584090646024c46689cb01a606f2052cb1126ae2aba04acb11155e066c37c4079801a08340018049914612ba006c00d0092225c19080950fca1b7449380a9014a02b44f2840906ea01e2056c0ad1ba1029605483211066037482184090af62f840a1409f95e62c745b28064812b00340248321112e000c204843b06ea04ac63681e90b920564170838a810b0a3c57685e50da606b4032406796ca3c24032c66f0b7216ec3518e7f0726306c094902909ce040a024c00d00ca1b74189820d0092003403287e5012a1b741968409064632040ff808501262d4c1e1866d119a003c10a85bb0f5a0474292809d0176146462680671c8a107c0bf8127019a24a449e809f0da606ac326409f8d4641b43794049801a019436e83130006003403287e5012a2c4405c8aeb15b20e5458a8b5513ee08345858e7f07261a8c0248f55271a0294557840906460bf425683c2812b1b74449883301ba05343d7865502d23444286912c80cb019402e800d041a10241918e4f16a6365405d8d6b03ee085403188a3167a2b8c55c874f045a097417e8af4811335a43a9406580ba0034106806501763652032c6db08120c8c2e18d6b016e06ba02ec00300370a2c589400d819e019405c832d041a000c2048323012623340068a0315e22ccc5878adf0cde0e546ca85b916ca32e400d85df112a272c06980d511ca2d1c597841f0eb20174240820310560d9c0bd405d872a1d6438a871b06ce0af40f08173091e185422c401b8cde16e45788d95031a2c6c26f86a32416048481480a702d9003603284090646024c466820d01120344763801b15aa2ba46ca80bb06aa0e1c00688951396034c6d488e5001e107c266805c801b022400d80650172083457b8d950176034465c8d6b1d8e2ba456a800d051e2bb404a81270da6215c579818502f214ea00dc08900ca02e410680d11d8e10241918093119a027c2ef88951396034c06a8da911ca2d1c007841f0b72157400d849b092616ec05d8d6b06aa07dc1c38b6501ae2b9457080c107ee208406f40d7864602ec1aa83870aba272c06988950eb2035c15e871b23ce206c71640d78646272c06988951606133440d8d99021e184c54f858503c2501a04fc08900ca02e410680d11d8e0c8c204832d0dde30ec2dc85bb16ca124c05d8d6b06aa07dc06b8b47013e2b943798adb15c2) (ReplayFast.packedGroup 6 0x6745cc401d800223a41d984311c9a225c46e858304f62334742863b038606cc1bf8bbb08f20f443d9854b184d005600083b31c9a07941208824800f083400380151435001e00680070033083400a804900b22d1c60f8015008a0834799866f1b2a16e40ba8001088a229c2ff8022802b000447481cb0027225453d8a7310b6278a003c00d049e0004022820d088a079409e86a10026001c3bc806d027e228c5898b1f273e0104294400780b204fc03f81350146165480090bf18362c3c56c8011000d004e00081e5039500360a480008013023c54a40078b2a1d6c015885519564afc312400580020f9c6138335094600f2001c09515b10006002860b0002000c1688b43112a03043f286dd03fe216c0de4005800e00047278503034a19b41f387ef0172001400680450066083400182770a62024c7998d6d1752018c451833500e62c7c55c85c109860062003c00d00020834001800915d6064c2dc848900262b54451800715e9004e001800d008a00cc106800915d6064c2dc848915ee32e45008ba9000a2bcc00088a711462bd43f289dd03ee0cd400d820d11462bd436e81ff0e9e35b480e89ef00262bb400a88951036216c4b6825f07f22ba415882a91af5004e3a785c109861a2c186810880130034000820d001219bc2dc848900260074003c7e50dba277438283270876001a00ec013112e0d74006804500660834004866f0b7236540618b65203a30c400086e3143632e400e874f1146007c3fb8b1f02260c9c21d83851c42088c55c871b1b8a12042728202803b08340028062802700340228033041a002433785b9091236540618b65203a35b4618800500021b8c009878d0fca1b744ee808d03ee0cd41f4801d0042009400f89ad15b500963378cb907d236540618b6504fa149c2a38c1b0db23754224851c804319bc65c85b91b2a030c80e8ae1002e00bc00a90f50699007600680450066000410680090cde16e424480051862004c4ee81f7066a0fa41f387e50dba02343c68d9501862d946b68ae5167209f40ff801d1baa1b1c2ae8087001d007605f80a70da61b3c2b180c6802719bc2dc8d9501862d9480e8d6d143632e4031874f11462b8c13e84bf08e224fc050802100fa149ca6086a30db243d42a0851d08962152004c00d008a00cc002800900ba004c19a81f70002417436e87e5112e0c9c21d889101660e1472a89e48027000436e889707ce0c9c63680b7112100260008003041a00340228005006630c456c8b1111462c4c36e87e516aa2c54004833503ee277482e801310121eb408e93290a920cac3bf8f7507be107c0524013989203c485e877f15f500260008003041a00340228005006630c4588827d11462c4c5aa8b1507ce0fac1f490a70cda32e403786a10d461a9c5858527002611fc44a881b0db2242c0f0844f08922a5c143885526ae0d8412f854100761c4c2778afa800f013c50e400580021b6c12a870f00021b8c1068005000e017c0048af7002e2bb2004c0070012017c1ae820d000a1c3c03340098002003400187e51066002401880dd218a4ca2003c003041a001400381930b721224004817680371a9c20a86d2802b24d425f810522ad001e106800d008a00cc00280010cde16e4244800900da01d445180068013000436d800d0fca20cc02689dc800f19bc2dc8b651b2a30ec38786e3167a1fdc00b8cb9163e00bc003876706862c12003c48921ea185433c884f193a2c12002c003000a006c00086db001a000c3f2883301ba42ac994820f010500160068003162a2bac4fb803300021b6c449820d16161a8c00a85e315f612cc3b8873910663cca000c00d000600cc0008897000a0b445a1807b022e039c0898623161e4c445578b15000e2202002c00d006601141068003114e00140048c3b00ea00740c98af115e63f245d485b90e921ccc2ce8024803b08340068033000a00240008045003a009c05c8174804f083480e8a9d0cde16e45d48b651b2a2cbc61d889706ba2ccc5a383270876007c58d81131c420e1455a9309044617d438d825d090207e41998036803f19bc65c85b90d460e4c9349029014e0f649a781d0803b00240068033000a0004022820d114e007c377807518760d745a3866f203a2d940ca8ba90b72167424988a3003a065c37586211972015c3328ab70dce027a004c0010012007e05c80e702cd00260018b0f000a2c443a48aeb001a00cc000835d008a083458a800903be19d492583eb0da632e49a386a702590026001800d008a00cc000800515d62c54587820d13ee2c443a48369004e00245858f33064e00d41a6801f0352233482182b310b60f9c19a93110232060a01ac531205e3dd440482b2803f10ec1938aeb112e24243a68717044625dc1c280ef02262a5c1e481e10272093c01f4009961e2c443a489f7112e08343518393003e03bc38b800784463b42002c00106ba0034022820d0e1e001c0028af11b2a032454e8b6500ca2c6c5f98a0c800b001c00180010e1e00340198045041a229c00280b901ce02b2002c70f06ba011410680050012064c500819515d23324042400990661b7c3c68045041a01d43778c3b00120da41a283a5127a26643378d9516ca16e465c80a109261e9c350904280131c3c1ae820d05ee2d945ac8065141a2c82002c20d000a2bd40c98af71386)))) (q (q (ReplayFast.packedGroup 4 0x12c02a860b05a243cc1df81e7017a3c2a007c00111d222548f4800111d2001c025885b08660c2c350866d00021b4c0e98d6480130004003804b0cda015402288e9041a42a40f2813d00120d742188015047206a40e18217076a18f4021813f0e1e003c03289f8801f1a8458581550bc61dc425980988013001c008820d1436000400390a9027a1b6c0078017086a002200bc893100d002610680450002001c02a804b0cda079409e86a1002204fc36785930da601fc47490a91126003c00481270e1e1b8c22288dd101226d40d48f3300ea005c3b28ab1163e05941e940098d4204fc36d83c51c460024369877103a6294c10b400f800204f4350800700aa079409f86db112642a4025866d11d21dcc52994ed001e070c00c81b3001611ec13a826d0e1203ac24484b30b720a6a00cc00111d20bc2008c00111d220cc0484007800223a40038011015e00041498006802300040038e4d112e23a421888dd0b0642a400781c904dd001e003800102920062003c045000e000410684450e1e079409e813f0d42007400f87b7293a00e41258f4b197e00446b68a1b0cde0e4c00b87cd11ed007e0ba88a306dd00764498001027a42a447488330dbe04544034007800e00560008e4d112e23a421888dd0b06005400e8c25108226d4099830b24fe) (ReplayFast.packedGroup 3 0x39340d881cf10b61af435f89f505be11ec1f38c270016155464881190461005600088e900260114007810b0012001c025866d00aa1b8c10684450006365406580c901860054350801100d9005644a91e88023188c65c85b91c46029c00b400f8002001c02a820d002a003c0088ae516422c5448c919d1546286c000805511d20e6c04888cd192a09e403b4011800e0004025801500aa003c09f80590cda1b8c022820d002200643518f0880331b3c2c98e23197211140a2901d00ea16e45d4806d002f1b4c00d853b03c6455c4a189451266260c5b98104802301640008055008a23a46098b6d1929003e003800f0002)) (q (ReplayFast.packedGroup 2 0x2cf44048090800b00044748431112e08e446e82931849000e0228001000e0024007810b001604fc02a804b0cda1b8c1068445000a000c03a8ba9203a01b400886a301122c7a002c045001e042c0048007000223a4609839b000a1e22005c00111d208340098a1b000223a4022800f0216001c02580150862) (q (ReplayFast.packedGroup 1 0xcfc47680c48007000c0148000800b000400181b7198e08340068277033230da001c00111d208340038009001e002c002800315762ce457288a30df2) (ReplayFast.packedGroup 0 0xb400180050002))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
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
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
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
  have Z581 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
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
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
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
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z923 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1005 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1011 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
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
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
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
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1359 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1362 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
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
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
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
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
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
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1598 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2279 := (m.upC 44 0 [45, 46, 60] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2286 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2292 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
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
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2638 := (m.upC 50 1 [54, 58, 18] (by decide))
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
  have Z2702 := (m.upC 52 0 [53, 54, 60] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2715 := (m.upC 52 0 [54, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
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
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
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
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2828 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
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
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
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
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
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
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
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
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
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
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  intro h48 h58 h59 h60 h61 h64 h81 h93 h97 h112 h122 h125 h127 h188
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u29 := (R u93 Z1428 93)
  have u57 := Z2912
  have u121 := Z2913
  have u49 := (R u61 (R u57 Z2923 57) 61)
  have u41 := (R u61 (R u57 Z2924 57) 61)
  have u25 := (R u61 (R u57 Z2925 57) 61)
  have u124 := (R u60 Z3052 60)
  have u63 := (R u127 Z3211 127)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u161 := (R Z3621 u205 205)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have good : Claims4 f s2176902 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z2802,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z854,Z3922,Z854,Z854⟩,(R u93 Z1510 93),Z2218⟩,⟨⟨(R u71 Z310 71),Z2910,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z996,Z4005,Z996,Z996⟩,(R u1 Z1644 1),(R u48 Z2342 48)⟩,⟨⟨Z493,Z3326,Z493,Z493⟩,⟨Z1186,Z4106,Z1186,Z1186⟩,Z1836,Z2583⟩,⟨⟨(R u6 Z635 6),Z3632,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1372,(R u71 Z2003 71),Z2692⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z2833,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z897,Z3945,Z897,Z897⟩,Z1539,(R u48 Z2234 48)⟩,⟨⟨(R u1 Z373 1),(R u61 (R u57 Z3111 57) 61),(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u93 Z1045 93),Z4027,(R u93 Z1045 93),(R u93 Z1045 93)⟩,Z1730,Z2382⟩,⟨⟨Z524,Z3385,Z524,Z524⟩,⟨(R u121 Z1246 121),Z4128,(R u121 Z1246 121),(R u121 Z1246 121)⟩,(R Z1876 u5 5),Z2621⟩,⟨⟨(R u70 Z676 70),Z3690,(R u70 Z676 70),(R u70 Z676 70)⟩,(R u60 Z1390 60),(R Z2061 u112 112),Z2733⟩⟩,⟨⟨⟨Z187,Z2855,Z187,Z187⟩,⟨Z933,Z3965,Z933,Z933⟩,(R u127 Z1578 127),(R (R Z2275 u112 112) u124 124)⟩,⟨⟨Z428,(R Z3208 u125 125),Z428,Z428⟩,⟨(R u70 Z1100 70),Z4050,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1758,(R Z2430 u112 112)⟩,⟨⟨Z556,Z3446,Z556,Z556⟩,⟨Z1298,Z4163,Z1298,Z1298⟩,(R u6 Z1924 6),Z2645⟩,⟨⟨(R u71 Z720 71),Z3865,(R u71 Z720 71),(R u71 Z720 71)⟩,(R Z1423 u124 124),Z2144,Z2758⟩⟩,⟨⟨⟨(R u70 Z277 70),Z2891,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R Z975 u148 148),Z3985,(R Z975 u148 148),(R Z975 u148 148)⟩,Z1616,Z2320⟩,⟨⟨Z460,(R u127 (R Z3261 u125 125) 127),Z460,Z460⟩,⟨(R u71 Z1148 71),Z4071,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1800,(R (R Z2537 u81 81) u97 97)⟩,⟨⟨Z577,Z3519,Z577,Z577⟩,(R (R (R Z1344 u25 25) u59 59) u155 155),(R u7 Z1967 7),(R u60 Z2661 60)⟩,⟨⟨(R u48 Z758 48),Z3904,(R u48 Z758 48),(R u48 Z758 48)⟩,(R (R u93 Z1478 93) u125 125),Z2188,Z2782⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z2806,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z863,Z3928,Z863,Z863⟩,(R u93 Z1514 93),Z2222⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R u121 Z2938 121),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1000,Z4011,Z1000,Z1000⟩,Z1693,Z2348⟩,⟨⟨Z501,Z3352,Z501,Z501⟩,⟨Z1193,Z4111,Z1193,Z1193⟩,Z1842,(R Z2591 u122 122)⟩,⟨⟨(R u6 Z648 6),Z3639,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1376,(R u48 Z2013 48),(R Z2698 u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u127 Z2837 127),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z903,Z3949,Z903,Z903⟩,(R u93 Z1561 93),(R u60 Z2239 60)⟩,⟨⟨(R u65 Z399 65),(R u61 Z3166 61),(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u6 Z1071 6),Z4033,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R Z1741 u97 97),(R u48 Z2387 48)⟩,⟨⟨Z528,Z3412,Z528,Z528⟩,⟨(R u121 Z1258 121),Z4135,(R u121 Z1258 121),(R u121 Z1258 121)⟩,Z1892,Z2626⟩,⟨⟨Z686,Z3752,Z686,Z686⟩,(R u60 Z1394 60),(R u121 Z2096 121),Z2742⟩⟩,⟨⟨⟨(R u6 Z255 6),Z2869,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R Z948 u81 81),Z3969,(R Z948 u81 81),(R Z948 u81 81)⟩,Z1590,(R u61 Z2286 61)⟩,⟨⟨Z437,(R u127 Z3243 127),Z437,Z437⟩,⟨Z1110,Z4054,Z1110,Z1110⟩,Z1769,(R u48 Z2446 48)⟩,⟨⟨Z561,Z3472,Z561,Z561⟩,Z1306,(R u70 Z1938 70),(R u60 Z2649 60)⟩,⟨⟨(R u71 Z727 71),Z3870,(R u71 Z727 71),(R u71 Z727 71)⟩,(R Z1427 u124 124),Z2152,Z2764⟩⟩,⟨⟨⟨(R u7 Z285 7),Z2895,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z979,Z3991,Z979,Z979⟩,Z1621,(R Z2327 u125 125)⟩,⟨⟨Z469,(R u127 Z3294 127),Z469,Z469⟩,⟨(R u71 Z1155 71),Z4090,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1806,(R (R (R Z2562 u49 49) u58 58) u178 178)⟩,⟨⟨Z581,Z3550,Z581,Z581⟩,(R (R (R Z1348 u25 25) u59 59) u155 155),(R u7 Z1976 7),(R u60 Z2665 60)⟩,⟨⟨(R Z787 u112 112),Z3908,(R Z787 u112 112),(R Z787 u112 112)⟩,Z1492,(R (R Z2195 u59 59) u171 171),Z2786⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z2812,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,⟨Z882,Z3932,Z882,Z882⟩,Z1519,(R u60 Z2226 60)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R (R (R u121 Z2945 121) u122 122) u125 125),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1004,Z4017,Z1004,Z1004⟩,Z1699,Z2362⟩,⟨⟨Z507,Z3372,Z507,Z507⟩,⟨Z1200,Z4117,Z1200,Z1200⟩,Z1848,Z2604⟩,⟨⟨(R Z656 u142 142),Z3645,(R Z656 u142 142),(R Z656 u142 142)⟩,Z1380,Z2023,Z2703⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R u127 Z2841 127),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z911,Z3955,Z911,Z911⟩,(R u127 Z1567 127),(R u60 Z2243 60)⟩,⟨⟨(R u65 Z408 65),(R (R (R Z3184 u58 58) u64 64) u190 190),(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u6 Z1077 6),Z4038,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1745,(R Z2408 u63 63)⟩,⟨⟨Z538,Z3420,Z538,Z538⟩,⟨Z1283,Z4148,Z1283,Z1283⟩,Z1905,Z2633⟩,⟨⟨(R u7 Z695 7),Z3816,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1404,(R u121 Z2109 121),(R Z2750 u125 125)⟩⟩,⟨⟨⟨(R u6 Z263 6),(R (R Z2883 u64 64) u184 184),(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z952,Z3975,Z952,Z952⟩,(R Z1608 u160 160),Z2304⟩,⟨⟨Z446,(R u127 Z3247 127),Z446,Z446⟩,⟨(R u7 Z1122 7),Z4059,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1780,(R (R u48 Z2457 48) u176 176)⟩,⟨⟨Z566,Z3495,Z566,Z566⟩,Z1316,(R u70 Z1946 70),Z2653⟩,⟨⟨Z735,Z3896,Z735,Z735⟩,(R u93 Z1459 93),Z2161,Z2768⟩⟩,⟨⟨⟨(R u7 Z296 7),Z2900,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z986,Z3995,Z986,Z986⟩,Z1631,(R u48 Z2331 48)⟩,⟨⟨Z477,Z3317,Z477,Z477⟩,⟨Z1168,Z4095,Z1168,Z1168⟩,(R Z1823 u164 164),Z2568⟩,⟨⟨(R u93 Z612 93),Z3603,(R u93 Z612 93),(R u93 Z612 93)⟩,Z1359,(R u71 Z1988 71),Z2676⟩,⟨⟨(R u1 Z795 1),Z3914,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1497,Z2203,Z2791⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R Z2828 u63 63),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R Z892 u81 81),Z3941,(R Z892 u81 81),(R Z892 u81 81)⟩,Z1525,(R u48 Z2230 48)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R u121 Z3039 121),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R (R Z1028 u5 5) u29 29),Z4022,(R (R Z1028 u5 5) u29 29),(R (R Z1028 u5 5) u29 29)⟩,Z1707,Z2374⟩,⟨⟨Z516,Z3378,Z516,Z516⟩,⟨Z1210,Z4123,Z1210,Z1210⟩,Z1852,(R (R Z2617 u49 49) u179 179)⟩,⟨⟨(R u70 Z668 70),Z3661,(R u70 Z668 70),(R u70 Z668 70)⟩,(R u60 Z1385 60),Z2038,Z2727⟩⟩,⟨⟨⟨Z161,(R u127 Z2846 127),Z161,Z161⟩,⟨Z921,Z3959,Z921,Z921⟩,(R u93 Z1572 93),Z2264⟩,⟨⟨Z417,Z3204,Z417,Z417⟩,⟨(R u70 Z1093 70),Z4043,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1751,(R u127 Z2422 127)⟩,⟨⟨(R Z552 u140 140),Z3427,(R Z552 u140 140),(R Z552 u140 140)⟩,⟨(R (R (R Z1293 u25 25) u58 58) u154 154),Z4154,(R (R (R Z1293 u25 25) u58 58) u154 154),(R (R (R Z1293 u25 25) u58 58) u154 154)⟩,(R u6 Z1918 6),Z2641⟩,⟨⟨(R u7 Z706 7),Z3823,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1412,(R (R (R Z2138 u41 41) u58 58) u170 170),Z2754⟩⟩,⟨⟨⟨(R u70 Z273 70),Z2887,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z963,Z3981,Z963,Z963⟩,(R (R Z1612 u64 64) u160 160),Z2311⟩,⟨⟨Z453,(R u127 Z3257 127),Z453,Z453⟩,⟨(R u71 Z1139 71),Z4066,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R Z1796 u97 97),(R (R (R u48 Z2461 48) u64 64) u176 176)⟩,⟨⟨Z572,Z3501,Z572,Z572⟩,(R Z1320 u122 122),(R u70 Z1951 70),Z2657⟩,⟨⟨(R u48 Z749 48),Z3900,(R u48 Z749 48),(R u48 Z749 48)⟩,(R u93 Z1466 93),(R Z2167 u122 122),Z2777⟩⟩,⟨⟨⟨(R u71 Z302 71),Z2906,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z990,Z4001,Z990,Z990⟩,Z1636,Z2335⟩,⟨⟨Z484,Z3321,Z484,Z484⟩,⟨Z1176,Z4100,Z1176,Z1176⟩,Z1828,Z2574⟩,⟨⟨(R u93 Z622 93),Z3610,(R u93 Z622 93),(R u93 Z622 93)⟩,Z1368,(R u71 Z1997 71),Z2683⟩,⟨⟨Z847,Z3918,Z847,Z847⟩,(R Z1505 u29 29),Z2209,Z2796⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z2803,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z856,Z3925,Z856,Z856⟩,(R u93 Z1511 93),Z2219⟩,⟨⟨(R u71 Z311 71),Z2911,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z997,Z4006,Z997,Z997⟩,(R u1 Z1647 1),(R u48 Z2343 48)⟩,⟨⟨Z495,Z3327,Z495,Z495⟩,⟨Z1187,Z4107,Z1187,Z1187⟩,Z1837,Z2586⟩,⟨⟨(R u6 Z638 6),Z3633,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1373,(R u71 Z2004 71),(R Z2694 u124 124)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R u127 Z2834 127),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z898,Z3946,Z898,Z898⟩,Z1540,(R u60 (R u48 Z2235 48) 60)⟩,⟨⟨(R u1 Z379 1),(R u61 (R u57 Z3122 57) 61),(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R (R Z1053 u69 69) u81 81),Z4028,(R (R Z1053 u69 69) u81 81),(R (R Z1053 u69 69) u81 81)⟩,Z1731,(R u48 Z2383 48)⟩,⟨⟨Z525,Z3386,Z525,Z525⟩,⟨(R u121 (R u93 Z1249 93) 121),Z4130,(R u121 (R u93 Z1249 93) 121),(R u121 (R u93 Z1249 93) 121)⟩,Z1880,Z2623⟩,⟨⟨(R u70 Z677 70),Z3692,(R u70 Z677 70),(R u70 Z677 70)⟩,(R u60 Z1391 60),(R Z2062 u112 112),Z2736⟩⟩,⟨⟨⟨Z188,Z2859,Z188,Z188⟩,⟨Z942,Z3966,Z942,Z942⟩,(R u127 Z1579 127),Z2276⟩,⟨⟨Z431,(R (R Z3209 u122 122) u125 125),Z431,Z431⟩,⟨(R u70 Z1102 70),Z4051,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1760,(R u48 Z2437 48)⟩,⟨⟨Z557,Z3469,Z557,Z557⟩,Z1300,(R u6 Z1925 6),Z2646⟩,⟨⟨(R u71 Z721 71),Z3866,(R u71 Z721 71),(R u71 Z721 71)⟩,(R Z1424 u124 124),Z2147,Z2759⟩⟩,⟨⟨⟨(R u70 Z278 70),Z2892,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R Z976 u148 148),Z3986,(R Z976 u148 148),(R Z976 u148 148)⟩,Z1617,(R Z2323 u125 125)⟩,⟨⟨Z463,(R u127 Z3262 127),Z463,Z463⟩,⟨(R u71 Z1150 71),Z4072,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1801,Z2541⟩,⟨⟨Z578,Z3524,Z578,Z578⟩,(R (R (R Z1345 u25 25) u59 59) u155 155),(R u7 Z1968 7),(R u60 Z2662 60)⟩,⟨⟨Z760,Z3905,Z760,Z760⟩,(R (R u93 Z1479 93) u125 125),(R (R (R Z2191 u41 41) u59 59) u171 171),Z2783⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2807,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z866,Z3929,Z866,Z866⟩,(R u93 Z1516 93),Z2223⟩,⟨⟨Z315,(R u121 Z2942 121),Z315,Z315⟩,⟨Z1001,Z4012,Z1001,Z1001⟩,Z1695,Z2354⟩,⟨⟨Z503,Z3353,Z503,Z503⟩,⟨Z1194,Z4113,Z1194,Z1194⟩,Z1843,(R Z2592 u122 122)⟩,⟨⟨(R u6 Z650 6),Z3641,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1377,(R u48 Z2016 48),(R Z2699 u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z2838,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z905,Z3950,Z905,Z905⟩,(R u127 (R u93 Z1564 93) 127),(R u60 (R u48 Z2240 48) 60)⟩,⟨⟨(R u65 Z402 65),(R u61 Z3167 61),(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u6 Z1073 6),Z4035,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R Z1742 u97 97),(R u48 Z2389 48)⟩,⟨⟨Z530,Z3413,Z530,Z530⟩,⟨(R u121 (R u93 Z1261 93) 121),Z4136,(R u121 (R u93 Z1261 93) 121),(R u121 (R u93 Z1261 93) 121)⟩,(R (R Z1900 u69 69) u97 97),Z2627⟩,⟨⟨(R u7 Z688 7),Z3754,(R u7 Z688 7),(R u7 Z688 7)⟩,(R u60 Z1395 60),(R u121 Z2100 121),Z2745⟩⟩,⟨⟨⟨(R u6 Z256 6),Z2875,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z949,Z3970,Z949,Z949⟩,Z1595,(R u61 Z2292 61)⟩,⟨⟨Z440,(R u127 Z3244 127),Z440,Z440⟩,⟨(R u7 Z1116 7),Z4056,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1772,(R u48 Z2448 48)⟩,⟨⟨Z562,Z3488,Z562,Z562⟩,Z1307,(R u70 Z1940 70),Z2650⟩,⟨⟨(R u71 Z729 71),Z3871,(R u71 Z729 71),(R u71 Z729 71)⟩,(R u93 Z1455 93),Z2154,Z2765⟩⟩,⟨⟨⟨(R u7 Z286 7),Z2896,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z981,Z3992,Z981,Z981⟩,Z1626,(R Z2328 u125 125)⟩,⟨⟨Z472,(R u127 Z3299 127),Z472,Z472⟩,⟨(R u71 Z1156 71),Z4091,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1812,(R (R (R Z2563 u49 49) u58 58) u178 178)⟩,⟨⟨(R (R Z601 u5 5) u29 29),Z3551,(R (R Z601 u5 5) u29 29),(R (R Z601 u5 5) u29 29)⟩,Z1349,(R u7 Z1977 7),Z2666⟩,⟨⟨(R Z789 u112 112),Z3909,(R Z789 u112 112),(R Z789 u112 112)⟩,Z1493,Z2198,Z2787⟩⟩⟩,⟨⟨⟨⟨Z35,Z2813,Z35,Z35⟩,⟨Z884,Z3935,Z884,Z884⟩,Z1520,Z2227⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R u127 (R u121 Z3036 121) 127),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1005,Z4019,Z1005,Z1005⟩,Z1701,Z2363⟩,⟨⟨Z510,Z3373,Z510,Z510⟩,⟨Z1202,Z4118,Z1202,Z1202⟩,Z1849,Z2613⟩,⟨⟨(R u70 Z661 70),Z3647,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1381,(R u48 Z2025 48),(R u61 Z2714 61)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R u127 Z2843 127),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z913,Z3956,Z913,Z913⟩,(R u127 Z1569 127),Z2251⟩,⟨⟨(R u65 Z409 65),Z3198,(R u65 Z409 65),(R u65 Z409 65)⟩,⟨(R u70 Z1086 70),Z4039,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1746,Z2419⟩,⟨⟨(R Z549 u140 140),Z3422,(R Z549 u140 140),(R Z549 u140 140)⟩,⟨Z1286,Z4149,Z1286,Z1286⟩,(R u6 Z1909 6),Z2638⟩,⟨⟨(R u7 Z700 7),Z3817,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1406,(R Z2112 u97 97),(R Z2751 u125 125)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R (R Z2884 u64 64) u184 184),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z954,Z3976,Z954,Z954⟩,(R (R Z1609 u64 64) u160 160),Z2306⟩,⟨⟨Z448,(R u127 Z3254 127),Z448,Z448⟩,⟨(R u7 Z1127 7),Z4061,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1789,(R (R (R u48 Z2458 48) u64 64) u176 176)⟩,⟨⟨Z567,Z3496,Z567,Z567⟩,(R Z1317 u122 122),(R u70 Z1947 70),Z2654⟩,⟨⟨Z739,Z3897,Z739,Z739⟩,(R u93 Z1460 93),(R Z2164 u122 122),Z2770⟩⟩,⟨⟨⟨(R u7 Z297 7),Z2902,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z987,Z3996,Z987,Z987⟩,Z1633,(R u48 Z2332 48)⟩,⟨⟨Z478,Z3318,Z478,Z478⟩,⟨Z1170,Z4096,Z1170,Z1170⟩,(R Z1824 u164 164),Z2570⟩,⟨⟨Z613,Z3606,Z613,Z613⟩,Z1360,(R u71 Z1991 71),Z2677⟩,⟨⟨(R u1 Z804 1),Z3915,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1499,Z2204,Z2792⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z2829,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R Z894 u81 81),Z3942,(R Z894 u81 81),(R Z894 u81 81)⟩,Z1526,(R u60 Z2231 60)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R u121 Z3040 121),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u93 Z1032 93),Z4023,(R u93 Z1032 93),(R u93 Z1032 93)⟩,Z1710,(R Z2377 u112 112)⟩,⟨⟨Z519,Z3380,Z519,Z519⟩,⟨Z1212,Z4125,Z1212,Z1212⟩,Z1858,(R (R (R Z2618 u49 49) u59 59) u179 179)⟩,⟨⟨(R u70 Z670 70),Z3663,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1386,Z2043,Z2729⟩⟩,⟨⟨⟨Z162,(R u127 Z2847 127),Z162,Z162⟩,⟨Z923,Z3960,Z923,Z923⟩,(R u127 (R u93 Z1573 93) 127),(R (R Z2270 u112 112) u124 124)⟩,⟨⟨Z421,(R (R Z3205 u122 122) u125 125),Z421,Z421⟩,⟨(R u70 Z1095 70),Z4044,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1752,(R u127 Z2424 127)⟩,⟨⟨(R Z553 u140 140),Z3430,(R Z553 u140 140),(R Z553 u140 140)⟩,⟨(R (R (R Z1294 u25 25) u58 58) u154 154),Z4156,(R (R (R Z1294 u25 25) u58 58) u154 154),(R (R (R Z1294 u25 25) u58 58) u154 154)⟩,(R u6 Z1920 6),Z2642⟩,⟨⟨(R Z709 u143 143),Z3824,(R Z709 u143 143),(R Z709 u143 143)⟩,Z1413,(R (R (R Z2140 u41 41) u58 58) u170 170),Z2755⟩⟩,⟨⟨⟨(R u70 Z274 70),Z2888,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z964,Z3982,Z964,Z964⟩,(R (R Z1613 u64 64) u160 160),Z2313⟩,⟨⟨Z454,(R u127 (R Z3258 u125 125) 127),Z454,Z454⟩,⟨(R u71 Z1142 71),Z4067,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1797,(R u121 Z2516 121)⟩,⟨⟨Z574,Z3505,Z574,Z574⟩,(R Z1321 u122 122),Z1952,(R u60 Z2658 60)⟩,⟨⟨Z751,Z3901,Z751,Z751⟩,(R u93 Z1468 93),(R Z2168 u122 122),Z2778⟩⟩,⟨⟨⟨(R u71 Z303 71),Z2907,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z992,Z4002,Z992,Z992⟩,Z1637,Z2336⟩,⟨⟨Z486,Z3322,Z486,Z486⟩,⟨Z1178,Z4102,Z1178,Z1178⟩,Z1830,Z2577⟩,⟨⟨(R u93 Z625 93),Z3611,(R u93 Z625 93),(R u93 Z625 93)⟩,Z1369,(R u71 Z1999 71),Z2685⟩,⟨⟨Z849,Z3919,Z849,Z849⟩,(R Z1506 u29 29),Z2211,Z2797⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z2804,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z858,Z3926,Z858,Z858⟩,(R u93 Z1512 93),Z2220⟩,⟨⟨(R u71 Z312 71),(R u121 Z2936 121),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z998,Z4007,Z998,Z998⟩,(R u1 Z1653 1),(R u48 Z2345 48)⟩,⟨⟨Z496,Z3328,Z496,Z496⟩,⟨Z1190,Z4108,Z1190,Z1190⟩,Z1839,(R Z2588 u122 122)⟩,⟨⟨(R u6 Z644 6),Z3635,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1374,Z2005,(R Z2695 u124 124)⟩⟩,⟨⟨⟨Z88,Z2835,Z88,Z88⟩,⟨Z900,Z3947,Z900,Z900⟩,(R (R Z1558 u29 29) u63 63),(R u48 Z2236 48)⟩,⟨⟨(R (R (R Z391 u25 25) u41 41) u137 137),(R (R u61 (R Z3129 u29 29) 61) u63 63),(R (R (R Z391 u25 25) u41 41) u137 137),(R (R (R Z391 u25 25) u41 41) u137 137)⟩,⟨Z1057,Z4030,Z1057,Z1057⟩,Z1733,(R u48 Z2384 48)⟩,⟨⟨Z526,Z3388,Z526,Z526⟩,⟨(R u121 Z1252 121),Z4133,(R u121 Z1252 121),(R u121 Z1252 121)⟩,Z1881,Z2624⟩,⟨⟨(R u70 Z679 70),Z3696,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1392,(R Z2063 u112 112),Z2738⟩⟩,⟨⟨⟨Z189,Z2862,Z189,Z189⟩,⟨(R Z945 u81 81),Z3967,(R Z945 u81 81),(R Z945 u81 81)⟩,Z1587,(R u61 Z2279 61)⟩,⟨⟨Z433,(R Z3210 u122 122),Z433,Z433⟩,⟨(R u70 Z1103 70),Z4052,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1763,(R u48 Z2439 48)⟩,⟨⟨Z558,Z3470,Z558,Z558⟩,Z1301,(R Z1926 u166 166),Z2647⟩,⟨⟨(R u71 Z723 71),Z3867,(R u71 Z723 71),(R u71 Z723 71)⟩,(R Z1425 u124 124),Z2148,Z2760⟩⟩,⟨⟨⟨(R u70 Z279 70),Z2893,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R Z977 u148 148),Z3989,(R Z977 u148 148),(R Z977 u148 148)⟩,Z1619,(R Z2325 u125 125)⟩,⟨⟨Z466,(R u127 (R Z3263 u125 125) 127),Z466,Z466⟩,⟨(R u71 Z1152 71),Z4073,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1803,Z2557⟩,⟨⟨Z579,Z3545,Z579,Z579⟩,(R (R (R Z1346 u25 25) u59 59) u155 155),(R u7 Z1971 7),Z2663⟩,⟨⟨Z771,Z3906,Z771,Z771⟩,(R (R u93 Z1480 93) u125 125),(R (R (R Z2193 u41 41) u59 59) u171 171),Z2784⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2809,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z868,Z3930,Z868,Z868⟩,(R u93 Z1517 93),(R u48 Z2224 48)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R u121 Z2943 121),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1002,Z4015,Z1002,Z1002⟩,Z1696,Z2360⟩,⟨⟨Z504,Z3355,Z504,Z504⟩,⟨Z1196,Z4114,Z1196,Z1196⟩,Z1846,(R Z2593 u122 122)⟩,⟨⟨(R u6 Z651 6),Z3642,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1378,(R u48 Z2019 48),Z2700⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z2839,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z907,Z3953,Z907,Z907⟩,Z1565,(R u48 Z2241 48)⟩,⟨⟨(R u65 Z403 65),(R u61 Z3168 61),(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R u6 Z1074 6),Z4036,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R Z1743 u97 97),Z2393⟩,⟨⟨Z532,Z3415,Z532,Z532⟩,⟨Z1269,Z4138,Z1269,Z1269⟩,(R (R Z1901 u69 69) u97 97),Z2628⟩,⟨⟨(R u7 Z691 7),Z3756,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1402,(R u121 Z2102 121),(R Z2747 u125 125)⟩⟩,⟨⟨⟨(R u6 Z257 6),(R (R Z2880 u64 64) u184 184),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R Z950 u81 81),Z3971,(R Z950 u81 81),(R Z950 u81 81)⟩,Z1598,(R (R Z2298 u41 41) u173 173)⟩,⟨⟨Z442,(R u127 Z3245 127),Z442,Z442⟩,⟨(R u7 Z1118 7),Z4057,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1777,(R u48 Z2450 48)⟩,⟨⟨Z563,Z3489,Z563,Z563⟩,Z1309,(R u70 Z1941 70),Z2651⟩,⟨⟨(R u71 Z730 71),Z3872,(R u71 Z730 71),(R u71 Z730 71)⟩,(R u93 Z1456 93),Z2156,Z2766⟩⟩,⟨⟨⟨(R u7 Z287 7),Z2898,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z982,Z3993,Z982,Z982⟩,Z1628,Z2329⟩,⟨⟨Z473,Z3305,Z473,Z473⟩,⟨Z1158,Z4092,Z1158,Z1158⟩,(R Z1820 u164 164),(R (R (R Z2565 u49 49) u58 58) u178 178)⟩,⟨⟨(R (R Z604 u5 5) u29 29),Z3599,(R (R Z604 u5 5) u29 29),(R (R Z604 u5 5) u29 29)⟩,Z1350,(R u7 Z1978 7),(R u60 Z2667 60)⟩,⟨⟨(R Z790 u112 112),Z3910,(R Z790 u112 112),(R Z790 u112 112)⟩,Z1494,Z2200,Z2788⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z2818,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z886,Z3936,Z886,Z886⟩,Z1522,(R u48 Z2228 48)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R u127 (R u121 Z3037 121) 127),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1011,Z4020,Z1011,Z1011⟩,Z1704,Z2365⟩,⟨⟨Z512,Z3375,Z512,Z512⟩,⟨Z1204,Z4119,Z1204,Z1204⟩,Z1850,(R (R (R Z2615 u49 49) u59 59) u179 179)⟩,⟨⟨(R u70 Z664 70),Z3649,(R u70 Z664 70),(R u70 Z664 70)⟩,(R u60 Z1382 60),(R u48 Z2028 48),(R u61 Z2715 61)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z2844,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z916,Z3957,Z916,Z916⟩,(R u127 Z1570 127),Z2253⟩,⟨⟨(R u65 Z411 65),Z3199,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u70 Z1089 70),Z4041,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1748,(R u127 Z2420 127)⟩,⟨⟨(R Z550 u140 140),Z3424,(R Z550 u140 140),(R Z550 u140 140)⟩,⟨(R (R (R Z1291 u25 25) u58 58) u154 154),Z4151,(R (R (R Z1291 u25 25) u58 58) u154 154),(R (R (R Z1291 u25 25) u58 58) u154 154)⟩,(R u6 Z1912 6),Z2639⟩,⟨⟨(R u7 Z703 7),Z3818,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1407,Z2117,(R Z2752 u125 125)⟩⟩,⟨⟨⟨(R u70 Z271 70),(R (R Z2885 u64 64) u184 184),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z957,Z3979,Z957,Z957⟩,(R (R Z1610 u64 64) u160 160),Z2307⟩,⟨⟨Z450,(R u127 Z3255 127),Z450,Z450⟩,⟨(R u7 Z1129 7),Z4064,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R Z1794 u97 97),(R (R (R u48 Z2459 48) u64 64) u176 176)⟩,⟨⟨Z568,Z3498,Z568,Z568⟩,(R Z1318 u122 122),(R u70 Z1949 70),(R u60 Z2655 60)⟩,⟨⟨Z745,Z3898,Z745,Z745⟩,(R u93 Z1462 93),Z2165,Z2771⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z2903,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z988,Z3997,Z988,Z988⟩,Z1634,(R u48 Z2333 48)⟩,⟨⟨Z480,Z3319,Z480,Z480⟩,⟨Z1172,Z4097,Z1172,Z1172⟩,(R Z1825 u164 164),Z2571⟩,⟨⟨(R u93 Z616 93),Z3608,(R u93 Z616 93),(R u93 Z616 93)⟩,Z1362,(R u71 Z1993 71),Z2679⟩,⟨⟨(R (R (R Z814 u25 25) u49 49) u145 145),Z3916,(R (R (R Z814 u25 25) u49 49) u145 145),(R (R (R Z814 u25 25) u49 49) u145 145)⟩,Z1500,Z2205,Z2793⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R Z2830 u63 63),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R Z895 u81 81),Z3943,(R Z895 u81 81),(R Z895 u81 81)⟩,Z1533,Z2232⟩,⟨⟨Z368,(R u121 Z3041 121),Z368,Z368⟩,⟨Z1034,Z4025,Z1034,Z1034⟩,Z1715,(R Z2379 u112 112)⟩,⟨⟨Z521,Z3382,Z521,Z521⟩,⟨Z1213,Z4126,Z1213,Z1213⟩,(R Z1874 u5 5),(R (R Z2619 u59 59) u179 179)⟩,⟨⟨(R u70 Z673 70),Z3668,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1387,Z2049,Z2730⟩⟩,⟨⟨⟨Z163,(R u127 Z2849 127),Z163,Z163⟩,⟨Z929,Z3961,Z929,Z929⟩,(R u127 (R u93 Z1575 93) 127),(R (R Z2272 u112 112) u124 124)⟩,⟨⟨Z424,(R (R Z3206 u122 122) u125 125),Z424,Z424⟩,⟨(R u70 Z1097 70),Z4046,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1754,(R u127 Z2425 127)⟩,⟨⟨Z554,Z3441,Z554,Z554⟩,⟨(R (R Z1295 u58 58) u154 154),Z4158,(R (R Z1295 u58 58) u154 154),(R (R Z1295 u58 58) u154 154)⟩,(R u6 Z1921 6),Z2643⟩,⟨⟨(R u71 Z714 71),Z3825,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1415,(R (R (R Z2141 u41 41) u58 58) u170 170),Z2756⟩⟩,⟨⟨⟨(R u70 Z275 70),Z2889,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R Z973 u148 148),Z3983,(R Z973 u148 148),(R Z973 u148 148)⟩,Z1614,Z2315⟩,⟨⟨Z457,(R u127 (R Z3259 u125 125) 127),Z457,Z457⟩,⟨(R u71 Z1144 71),Z4068,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R Z1798 u97 97),(R u121 Z2519 121)⟩,⟨⟨Z575,Z3506,Z575,Z575⟩,Z1322,Z1958,Z2659⟩,⟨⟨(R u48 Z752 48),Z3902,(R u48 Z752 48),(R u48 Z752 48)⟩,(R (R u93 Z1476 93) u125 125),(R Z2169 u122 122),Z2780⟩⟩,⟨⟨⟨(R u71 Z308 71),Z2908,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z993,Z4003,Z993,Z993⟩,Z1638,(R u48 Z2340 48)⟩,⟨⟨Z487,Z3323,Z487,Z487⟩,⟨Z1181,Z4103,Z1181,Z1181⟩,Z1833,Z2579⟩,⟨⟨(R Z628 u69 69),Z3612,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1370,(R u71 Z2000 71),Z2686⟩,⟨⟨Z850,Z3920,Z850,Z850⟩,(R u93 Z1508 93),Z2214,Z2800⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z2805,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z860,Z3927,Z860,Z860⟩,(R u93 Z1513 93),Z2221⟩,⟨⟨(R u71 Z313 71),(R u121 Z2937 121),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z999,Z4008,Z999,Z999⟩,(R (R (R Z1661 u41 41) u49 49) u161 161),Z2346⟩,⟨⟨Z500,Z3351,Z500,Z500⟩,⟨Z1191,Z4109,Z1191,Z1191⟩,Z1841,(R Z2589 u122 122)⟩,⟨⟨(R u6 Z647 6),Z3637,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1375,Z2011,(R Z2697 u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z2836,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z902,Z3948,Z902,Z902⟩,(R (R Z1560 u29 29) u63 63),(R u60 Z2237 60)⟩,⟨⟨(R u65 Z396 65),Z3158,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u6 Z1069 6),Z4032,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1736,(R u48 Z2386 48)⟩,⟨⟨Z527,Z3390,Z527,Z527⟩,⟨(R u121 (R u93 Z1255 93) 121),Z4134,(R u121 (R u93 Z1255 93) 121),(R u121 (R u93 Z1255 93) 121)⟩,Z1886,Z2625⟩,⟨⟨Z682,Z3749,Z682,Z682⟩,(R u60 Z1393 60),(R u121 Z2093 121),Z2739⟩⟩,⟨⟨⟨Z190,Z2863,Z190,Z190⟩,⟨(R Z947 u81 81),Z3968,(R Z947 u81 81),(R Z947 u81 81)⟩,Z1589,(R u61 Z2284 61)⟩,⟨⟨Z434,(R u127 Z3242 127),Z434,Z434⟩,⟨Z1105,Z4053,Z1105,Z1105⟩,Z1768,(R u48 Z2444 48)⟩,⟨⟨Z560,Z3471,Z560,Z560⟩,Z1303,(R u70 Z1935 70),Z2648⟩,⟨⟨(R u71 Z726 71),Z3868,(R u71 Z726 71),(R u71 Z726 71)⟩,(R Z1426 u124 124),Z2150,Z2761⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z2894,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z978,Z3990,Z978,Z978⟩,Z1620,(R Z2326 u125 125)⟩,⟨⟨Z468,(R u127 Z3292 127),Z468,Z468⟩,⟨(R u71 Z1153 71),Z4075,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1804,Z2560⟩,⟨⟨Z580,Z3546,Z580,Z580⟩,(R (R Z1347 u59 59) u155 155),(R u7 Z1973 7),(R u60 Z2664 60)⟩,⟨⟨Z777,Z3907,Z777,Z777⟩,Z1481,(R (R (R Z2194 u41 41) u59 59) u171 171),Z2785⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2810,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z870,Z3931,Z870,Z870⟩,Z1518,Z2225⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R u121 Z2944 121),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1003,Z4016,Z1003,Z1003⟩,Z1698,Z2361⟩,⟨⟨Z506,Z3359,Z506,Z506⟩,⟨Z1198,Z4116,Z1198,Z1198⟩,Z1847,Z2594⟩,⟨⟨(R u6 Z653 6),Z3644,(R u6 Z653 6),(R u6 Z653 6)⟩,(R u60 Z1379 60),(R u48 Z2022 48),(R u61 Z2702 61)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R u127 Z2840 127),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z909,Z3954,Z909,Z909⟩,Z1566,(R u60 (R u48 Z2242 48) 60)⟩,⟨⟨(R u65 Z405 65),Z3178,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u6 Z1076 6),Z4037,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R Z1744 u97 97),Z2395⟩,⟨⟨Z534,Z3417,Z534,Z534⟩,⟨Z1280,Z4147,Z1280,Z1280⟩,(R (R Z1903 u69 69) u97 97),Z2630⟩,⟨⟨(R u7 Z694 7),Z3811,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1403,(R u121 Z2106 121),(R Z2748 u125 125)⟩⟩,⟨⟨⟨(R u6 Z261 6),(R (R Z2881 u64 64) u184 184),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z951,Z3972,Z951,Z951⟩,Z1601,Z2303⟩,⟨⟨Z443,(R u127 Z3246 127),Z443,Z443⟩,⟨(R u7 Z1120 7),Z4058,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1778,(R (R (R u48 Z2456 48) u64 64) u176 176)⟩,⟨⟨Z565,Z3491,Z565,Z565⟩,Z1312,(R u70 Z1944 70),(R u60 Z2652 60)⟩,⟨⟨(R u71 Z732 71),Z3895,(R u71 Z732 71),(R u71 Z732 71)⟩,(R u93 Z1457 93),Z2158,Z2767⟩⟩,⟨⟨⟨(R u7 Z295 7),Z2899,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z984,Z3994,Z984,Z984⟩,Z1629,(R u48 Z2330 48)⟩,⟨⟨Z474,(R (R Z3316 u112 112) u124 124),Z474,Z474⟩,⟨Z1163,Z4093,Z1163,Z1163⟩,(R Z1821 u164 164),(R (R Z2567 u58 58) u178 178)⟩,⟨⟨(R u93 Z609 93),Z3602,(R u93 Z609 93),(R u93 Z609 93)⟩,Z1354,(R Z1979 u167 167),Z2674⟩,⟨⟨(R Z791 u112 112),Z3913,(R Z791 u112 112),(R Z791 u112 112)⟩,Z1496,Z2201,Z2790⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z2819,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z889,Z3940,Z889,Z889⟩,Z1523,(R u60 (R u48 Z2229 48) 60)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R u127 (R u121 Z3038 121) 127),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R (R Z1025 u5 5) u29 29),Z4021,(R (R Z1025 u5 5) u29 29),(R (R Z1025 u5 5) u29 29)⟩,Z1705,Z2372⟩,⟨⟨Z513,Z3376,Z513,Z513⟩,⟨Z1207,Z4121,Z1207,Z1207⟩,Z1851,(R (R (R Z2616 u49 49) u59 59) u179 179)⟩,⟨⟨(R u70 Z667 70),Z3651,(R u70 Z667 70),(R u70 Z667 70)⟩,(R u60 Z1384 60),Z2034,(R (R Z2723 u49 49) u181 181)⟩⟩,⟨⟨⟨Z141,Z2845,Z141,Z141⟩,⟨Z919,Z3958,Z919,Z919⟩,(R u93 Z1571 93),Z2258⟩,⟨⟨(R u65 Z412 65),Z3200,(R u65 Z412 65),(R u65 Z412 65)⟩,⟨(R u70 Z1091 70),Z4042,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1749,Z2421⟩,⟨⟨(R Z551 u140 140),Z3425,(R Z551 u140 140),(R Z551 u140 140)⟩,⟨(R (R (R Z1292 u25 25) u58 58) u154 154),Z4153,(R (R (R Z1292 u25 25) u58 58) u154 154),(R (R (R Z1292 u25 25) u58 58) u154 154)⟩,(R u6 Z1915 6),Z2640⟩,⟨⟨(R u7 Z704 7),Z3820,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1409,Z2135,Z2753⟩⟩,⟨⟨⟨(R u70 Z272 70),Z2886,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z958,Z3980,Z958,Z958⟩,(R (R Z1611 u64 64) u160 160),Z2309⟩,⟨⟨Z451,(R u127 Z3256 127),Z451,Z451⟩,⟨(R u7 Z1130 7),Z4065,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R Z1795 u97 97),(R (R (R u48 Z2460 48) u64 64) u176 176)⟩,⟨⟨Z569,Z3500,Z569,Z569⟩,(R Z1319 u122 122),(R u70 Z1950 70),(R u60 Z2656 60)⟩,⟨⟨(R u48 Z746 48),Z3899,(R u48 Z746 48),(R u48 Z746 48)⟩,(R u93 Z1465 93),(R Z2166 u122 122),Z2776⟩⟩,⟨⟨⟨(R u71 Z301 71),Z2904,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z989,Z3998,Z989,Z989⟩,Z1635,Z2334⟩,⟨⟨Z481,Z3320,Z481,Z481⟩,⟨Z1174,Z4098,Z1174,Z1174⟩,Z1827,Z2573⟩,⟨⟨(R u93 Z618 93),Z3609,(R u93 Z618 93),(R u93 Z618 93)⟩,Z1365,(R u71 Z1994 71),Z2680⟩,⟨⟨Z845,Z3917,Z845,Z845⟩,(R Z1502 u29 29),Z2206,Z2794⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R Z2832 u63 63),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R Z896 u81 81),Z3944,(R Z896 u81 81),(R Z896 u81 81)⟩,Z1534,(R u60 Z2233 60)⟩,⟨⟨(R u1 Z370 1),(R u61 (R u57 Z3110 57) 61),(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u93 Z1039 93),Z4026,(R u93 Z1039 93),(R u93 Z1039 93)⟩,Z1716,(R Z2381 u112 112)⟩,⟨⟨Z522,Z3384,Z522,Z522⟩,⟨Z1214,Z4127,Z1214,Z1214⟩,(R Z1875 u5 5),(R (R (R Z2620 u49 49) u59 59) u179 179)⟩,⟨⟨(R u70 Z674 70),Z3689,(R u70 Z674 70),(R u70 Z674 70)⟩,(R u60 Z1388 60),(R Z2059 u112 112),Z2732⟩⟩,⟨⟨⟨Z164,(R u127 Z2850 127),Z164,Z164⟩,⟨Z931,Z3962,Z931,Z931⟩,(R u127 (R u93 Z1576 93) 127),(R (R Z2274 u112 112) u124 124)⟩,⟨⟨Z425,(R (R Z3207 u122 122) u125 125),Z425,Z425⟩,⟨(R u70 Z1099 70),Z4048,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1757,(R u127 Z2427 127)⟩,⟨⟨Z555,Z3443,Z555,Z555⟩,⟨Z1297,Z4160,Z1297,Z1297⟩,(R u6 Z1923 6),Z2644⟩,⟨⟨(R u71 Z717 71),Z3854,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1418,(R (R Z2143 u58 58) u170 170),Z2757⟩⟩,⟨⟨⟨(R u70 Z276 70),Z2890,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R Z974 u148 148),Z3984,(R Z974 u148 148),(R Z974 u148 148)⟩,Z1615,Z2317⟩,⟨⟨Z459,(R u127 (R Z3260 u125 125) 127),Z459,Z459⟩,⟨(R u71 Z1146 71),Z4070,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1799,(R u121 Z2525 121)⟩,⟨⟨Z576,Z3517,Z576,Z576⟩,Z1339,(R u7 Z1965 7),Z2660⟩,⟨⟨(R u48 Z755 48),Z3903,(R u48 Z755 48),(R u48 Z755 48)⟩,(R (R u93 Z1477 93) u125 125),Z2170,Z2781⟩⟩,⟨⟨⟨(R u71 Z309 71),Z2909,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z995,Z4004,Z995,Z995⟩,Z1639,(R u48 Z2341 48)⟩,⟨⟨Z490,Z3324,Z490,Z490⟩,⟨Z1184,Z4104,Z1184,Z1184⟩,Z1834,Z2580⟩,⟨⟨Z633,Z3613,Z633,Z633⟩,Z1371,(R u71 Z2002 71),Z2689⟩,⟨⟨Z852,Z3921,Z852,Z852⟩,(R u93 Z1509 93),Z2217,Z2801⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2176902 ok2176902)
