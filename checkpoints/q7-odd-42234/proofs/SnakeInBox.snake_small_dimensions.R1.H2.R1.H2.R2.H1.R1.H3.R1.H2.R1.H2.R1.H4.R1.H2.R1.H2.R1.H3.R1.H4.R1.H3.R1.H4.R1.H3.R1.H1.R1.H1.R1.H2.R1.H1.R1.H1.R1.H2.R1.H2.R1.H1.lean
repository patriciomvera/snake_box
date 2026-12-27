import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s2448729 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 123158724870216) (lf 286739) (lf 286739)) (lf 3691405331) (lf 5839151171) (lf 139104127639757)) (node (lf 117658348609682) (lf 34638576115739) (lf 8120901705) (lf 17114710206)) (node (lf 12819095703) (lf 14161633475) (lf 9298167940976811278492) (lf 3457359)) (node (lf 1400875) (lf 129207314784459) (lf 15772459235) (lf 3473791))) (node (node (node (lf 385055) (lf 125358687682646) (lf 385055) (lf 385055)) (lf 11363446580124630417428) (lf 12544200349672429731908) (lf 17114718443)) (node (lf 87421711769747) (lf 855786745484361882) (lf 51133398278171) (lf 3178765)) (node (lf 12013854883) (lf 125908377182403) (lf 123710025195735) (lf 3440987)) (node (lf 837765199746654370) (lf 13758980293) (lf 909411) (lf 139649252048936))) (node (node (node (lf 14161191059) (lf 128658162139236) (lf 14161191059) (lf 14161191059)) (lf 11437260579666835849238) (lf 12617996333166656897094) (lf 811091)) (node (lf 4093911069) (lf 851282596235411612) (lf 68725987057755) (lf 3162395)) (node (lf 125906229436579) (lf 113263121064130) (lf 9371954918371161194702) (lf 3457387)) (node (lf 12684992677) (lf 6375989319) (lf 61030211084387) (lf 116560447045686))) (node (node (lf 117110136283283) (lf 66524279119913) (lf 5973401685) (lf 208915598770268)) (node (lf 2214846491) (lf 140200551866527) (lf 123709890977949) (lf 3424567)) (node (lf 95668787273890) (lf 972891882211819716) (lf 123709890961617) (lf 3449251)) (node (lf 16040452267) (lf 53331750412361) (lf 1071986469458493610) (lf 136351925076026)))) (node (node (node (node (lf 1597603) (lf 138551887888456) (lf 1597603) (lf 1597603)) (lf 12148170915) (lf 14430150867) (lf 15906676909)) (node (lf 2214780949) (lf 105016045559979) (lf 123709622509769) (lf 3162371)) (node (lf 1318945) (lf 46734143692867) (lf 69825498701915) (lf 3375445)) (node (lf 10994520702001000833058) (lf 981897982156300482) (lf 15772442787) (lf 100066832859176))) (node (node (node (lf 1695903) (lf 139652339056726) (lf 1695903) (lf 1695903)) (lf 101716973740197) (lf 119311307530437) (lf 17114718383)) (node (lf 120407060603027) (lf 68723570860085) (lf 122610379350219) (lf 3293453)) (node (lf 8338730055520019054755) (lf 125908377247941) (lf 123710025162959) (lf 3342687)) (node (lf 1417261) (lf 14832771277) (lf 7449894951) (lf 109963242962996))) (node (node (node (lf 12013756563) (lf 136355146301546) (lf 12013756563) (lf 12013756563)) (lf 105015642742935) (lf 122610110881943) (lf 1859795)) (node (lf 10805813403) (lf 1135011022027194524) (lf 68725718605853) (lf 3309861)) (node (lf 125906229502117) (lf 1646665) (lf 9371954918370892693662) (lf 3285391)) (node (lf 1433647) (lf 14027448523) (lf 13355938164705535475786) (lf 125356540198966))) (node (node (lf 116560313360530) (lf 136901614297269) (lf 66526426882121) (lf 16980476124)) (node (lf 2080595991) (lf 1144019321196232862) (lf 139103053766861) (lf 3391803)) (node (lf 2751766537) (lf 972891882211803272) (lf 1013431976714698912) (lf 3219847)) (node (lf 8781505959783715651750) (lf 14027448521) (lf 68726792478821) (lf 1736788)))) (node (node (node (node (lf 1376393) (lf 123159530176596) (lf 1376393) (lf 1376393)) (lf 12282388627) (lf 14698602707) (lf 139104127590573)) (node (lf 10330573028833030750216) (lf 103916399583387) (lf 136904298930389) (lf 3227907)) (node (lf 15033704604) (lf 55531042054213) (lf 69825498701855) (lf 3539285)) (node (lf 129204361732267) (lf 5167996997) (lf 13134568224772871192612) (lf 116559507521576))) (node (node (node (lf 1812111379) (lf 136354072559706) (lf 1812111379) (lf 1812111379)) (lf 846777897163571364) (lf 121510330671253) (lf 16040960209)) (node (lf 120409073901723) (lf 11658617006051033448476) (lf 999920078253867210) (lf 3244303)) (node (lf 29140078370853) (lf 1630279) (lf 140202833862815) (lf 3490145)) (node (lf 7315365933) (lf 15906611405) (lf 827433) (lf 123157382692916))) (node (node (node (lf 3556941843) (lf 139654620758136) (lf 3556941843) (lf 3556941843)) (lf 855784546461073558) (lf 999917878962176150) (lf 2039929)) (node (lf 10805813397) (lf 69823216705567) (lf 68725987057741) (lf 3309867)) (node (lf 1368103) (lf 114912455614661) (lf 53332555735073) (lf 3424627)) (node (lf 7449468967) (lf 13893198023) (lf 131407546245291) (lf 1523770))) (node (node (lf 5838725143) (lf 136351858475188) (lf 66526963769429) (lf 139104060407996)) (node (lf 6375858207) (lf 6644359235) (lf 123709890928797) (lf 3309885)) (node (lf 97318121808009) (lf 58829979639883) (lf 827491) (lf 3441021)) (node (lf 97318457409704) (lf 15101206729) (lf 13429720636300764741676) (lf 1867876)))) (node (node (node (node (lf 1417373) (lf 138552693194836) (lf 1417373) (lf 1417373)) (lf 1482805) (lf 14698569875) (lf 69826438324303)) (node (lf 50031738740763) (lf 855787295844221098) (lf 1117015867454570696) (lf 3449251)) (node (lf 11208532131) (lf 117111478853827) (lf 69825364451407) (lf 3490135)) (node (lf 102816082649251) (lf 6241755205) (lf 129757741858980) (lf 125355600674856))) (node (node (node (lf 5570256915) (lf 128657893703776) (lf 5570256915) (lf 5570256915)) (lf 1499191) (lf 990909030104334484) (lf 130857723101360)) (node (lf 1286173) (lf 139100906021037) (lf 999919527894007962) (lf 3277079)) (node (lf 99517145063587) (lf 5839118407) (lf 140202699612367) (lf 3424615)) (node (lf 15906218155) (lf 5436465223) (lf 8120999977) (lf 139650057355316))) (node (node (lf 5704687637) (lf 3825655849) (lf 1777753) (lf 16711876792)) (node (lf 14832345237) (lf 105015911309487) (lf 105180088500219139439820828) (lf 3506485)) (node (lf 96218610196643) (lf 119311039013061) (lf 12986944728738332016672) (lf 3252619)) (node (lf 12819243183) (lf 16040714439) (lf 131407411962027) (lf 119859250413626))) (node (node (lf 118208171532435) (lf 34638710399019) (lf 8120901717) (lf 210015244632126)) (node (lf 14966595743) (lf 15235326147) (lf 139103053717661) (lf 3178821)) (node (lf 792726454291169416) (lf 120410416455883) (lf 811075) (lf 3359103)) (node (lf 3557187619) (lf 6107603027) (lf 15906726061) (lf 2080894))))) (node (node (node (node (node (lf 141841429446674) (lf 125357748158536) (lf 141841429446674) (lf 141841429446674)) (lf 3959840803) (lf 5839151123) (lf 139104127639725)) (node (lf 117659959222418) (lf 11584834534455804051498) (lf 123709622509781) (lf 17114579134)) (node (lf 14966579351) (lf 15235375299) (lf 9298167940976408625308) (lf 3178833)) (node (lf 58827831877675) (lf 120410416439491) (lf 15369789635) (lf 3506559))) (node (node (node (lf 647199) (lf 128657222615126) (lf 647199) (lf 647199)) (lf 11363464594523139899412) (lf 12544200349672429731860) (lf 16040943823)) (node (lf 102815008792731) (lf 1548349) (lf 12765570287955625001034) (lf 3195149)) (node (lf 15235080355) (lf 117111747322053) (lf 123710025195727) (lf 3490139)) (node (lf 1053937981860438178) (lf 14832738507) (lf 909383) (lf 100067638165556))) (node (node (node (lf 10403111059) (lf 136354743648356) (lf 10403111059) (lf 10403111059)) (lf 11437260579116744491030) (lf 12617996333166656897046) (lf 811059)) (node (lf 4093878293) (lf 1135011022429913260) (lf 53332555816989) (lf 3195163)) (node (lf 99517413531813) (lf 117661167575234) (lf 8265145767599913156766) (lf 3195245)) (node (lf 15906218149) (lf 7449731143) (lf 59930565173323) (lf 117659958689846))) (node (node (lf 117110136348821) (lf 8120639541) (lf 53332287348809) (lf 208915598770236)) (node (lf 2214846487) (lf 140200551833775) (lf 121510733455565) (lf 3506487)) (node (lf 100067236446375) (lf 936859236700815496) (lf 1013431976714764496) (lf 3473785)) (node (lf 12819226791) (lf 53331750395977) (lf 1062978719843958954) (lf 138550948364346)))) (node (node (node (node (lf 13020446866) (lf 139651399532616) (lf 13020446866) (lf 13020446866)) (lf 12148170899) (lf 14698586323) (lf 16980484301)) (node (lf 5972959253) (lf 105016045559963) (lf 136904298930391) (lf 3187075)) (node (lf 6509830175) (lf 46734412128323) (lf 69825498701911) (lf 3391829)) (node (lf 10994736874783114616866) (lf 1053955576194228418) (lf 1053967672365564066) (lf 102265856147496))) (node (node (node (lf 1695919) (lf 123159932829786) (lf 1695919) (lf 1695919)) (lf 103916265447589) (lf 121510599237829) (lf 140203773485263)) (node (lf 120409073885339) (lf 68723570860077) (lf 122610379350171) (lf 3326221)) (node (lf 1351717) (lf 954875284611965122) (lf 140202833862871) (lf 3375457)) (node (lf 3020251173) (lf 15906513101) (lf 1612349146315407398) (lf 116560312827956))) (node (node (node (lf 14161240211) (lf 138554169589866) (lf 14161240211) (lf 14161240211)) (lf 855785096552530086) (lf 122609976631447) (lf 1859763)) (node (lf 10537361557) (lf 1564735) (lf 53332555767885) (lf 3162411)) (node (lf 810742502202319010) (lf 44535120453701) (lf 1843297) (lf 3482023)) (node (lf 4228243499) (lf 14027448519) (lf 13355938164705535475754) (lf 128655075131446))) (node (node (lf 116560313417877) (lf 136901614297257) (lf 5973401673) (lf 16980476092)) (node (lf 4228112411) (lf 1144019320927797406) (lf 139103053766813) (lf 3440955)) (node (lf 97318121824421) (lf 1663051) (lf 1013431976446263456) (lf 3375485)) (node (lf 11879702701) (lf 15101206735) (lf 68726792478797) (lf 1753174)))) (node (node (node (node (lf 1638537) (lf 125358553464916) (lf 1638537) (lf 1638537)) (lf 12550824099) (lf 14430134467) (lf 9298226494919463764140)) (node (lf 10330573028833030733832) (lf 105015911276699) (lf 136903762026697) (lf 3326211)) (node (lf 1335331) (lf 55531042086981) (lf 52232909938767) (lf 3359063)) (node (lf 102815948431523) (lf 7315497035) (lf 130307497681093) (lf 117659019165736))) (node (node (node (lf 1812127763) (lf 138553095848026) (lf 1812127763) (lf 1812127763)) (lf 846777897163571348) (lf 990910679573217476) (lf 16040960177)) (node (lf 120409073868947) (lf 103916399665325) (lf 999920078253867162) (lf 3260687)) (node (lf 55528894308389) (lf 47833655337027) (lf 122610245099727) (lf 3514795)) (node (lf 11879686315) (lf 8707854109071898132676) (lf 991305) (lf 125356405981236))) (node (node (node (lf 5704425491) (lf 139654889193596) (lf 5704425491) (lf 5704425491)) (lf 1515577) (lf 972895731106496662) (lf 206716306915384)) (node (lf 12684894365) (lf 69823216672815) (lf 68725987057693) (lf 3375413)) (node (lf 3691323431) (lf 119310502125765) (lf 12986944728738600517712) (lf 3473779)) (node (lf 7449600047) (lf 14966972619) (lf 130307900334251) (lf 109963645616186))) (node (node (lf 5838921751) (lf 136351858475176) (lf 6510288981) (lf 2089087)) (node (lf 10805829787) (lf 6644392003) (lf 139103322218701) (lf 3277119)) (node (lf 101716168319113) (lf 58829979607107) (lf 7181475939) (lf 3473789)) (node (lf 1466419) (lf 1008921229322191048) (lf 15906726117) (lf 1917034)))) (node (node (node (node (lf 1679517) (lf 139652204838996) (lf 1679517) (lf 1679517)) (lf 33538661834773) (lf 8043744303020015894674) (lf 69826438324271)) (node (lf 50031738707987) (lf 855787295844221082) (lf 1117015867454554312) (lf 3514795)) (node (lf 11476967587) (lf 125907571876035) (lf 69825364418639) (lf 3539287)) (node (lf 129204361715875) (lf 7315497029) (lf 125909249589412) (lf 128654135607336))) (node (node (node (lf 82814444134824463330082835) (lf 136354475212896) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 11437260579666835947558) (lf 990910679573102740) (lf 130857723101360)) (node (lf 2214830107) (lf 139100906021021) (lf 1810525) (lf 3424537)) (node (lf 125905424130211) (lf 113812943986883) (lf 140202699612319) (lf 3457383)) (node (lf 11879686309) (lf 6376005711) (lf 6778593321) (lf 102266795671606))) (node (node (lf 46732801187861) (lf 66524279136297) (lf 53332287348821) (lf 16711876792)) (node (lf 14832607389) (lf 105015911309471) (lf 123709890978005) (lf 3522869)) (node (lf 100616656707747) (lf 114912455598217) (lf 123710025212121) (lf 3375481)) (node (lf 16040468655) (lf 16040845519) (lf 129207851638955) (lf 123157785346106))) (node (node (lf 118209782145171) (lf 34638710399003) (lf 66526963769417) (lf 210015244501054)) (node (lf 10671579287) (lf 13624729795) (lf 9298167940976811344076) (lf 3342661)) (node (lf 828755251310133384) (lf 129206509478091) (lf 811043) (lf 3383707)) (node (lf 3557187603) (lf 5704933443) (lf 139104127639781) (lf 116561655005256))))) (node (node (node (node (node (lf 1335443) (lf 128656283091016) (lf 1335443) (lf 1335443)) (lf 12282405043) (lf 6107586627) (lf 16980484325)) (node (lf 117659959279767) (lf 11584834534455804051482) (lf 119311441764553) (lf 140203706269886)) (node (lf 14966841503) (lf 8338874188302428700867) (lf 1826911) (lf 3211601)) (node (lf 58827831894059) (lf 129207314800843) (lf 15369789603) (lf 3539327))) (node (node (node (lf 148439304618014) (lf 136353804124246) (lf 148439304618014) (lf 148439304618014)) (lf 11363464596172608667668) (lf 12544182333624451366932) (lf 16040943791)) (node (lf 120407194837147) (lf 33539064504365) (lf 12765570287955625000986) (lf 3244301)) (node (lf 12013887651) (lf 125907840344261) (lf 140202833862875) (lf 3277149)) (node (lf 1053944579064430763) (lf 15906480331) (lf 909351) (lf 102266661453876))) (node (node (node (lf 12013723795) (lf 138553766936676) (lf 12013723795) (lf 12013723795)) (lf 101717107957927) (lf 12617969311018801217558) (lf 679987)) (node (lf 6241361941) (lf 1135011022429913244) (lf 51133398294605) (lf 3277083)) (node (lf 125905692598437) (lf 117661570236615) (lf 9371954918371161194654) (lf 3309933)) (node (lf 15906349229) (lf 7449862223) (lf 59930565173291) (lf 119858981978166))) (node (node (lf 98966516703378) (lf 8120639529) (lf 66526963769431) (lf 208915598639164)) (node (lf 4228128799) (lf 140200551833759) (lf 139103053766869) (lf 3522871)) (node (lf 100067236438178) (lf 972888033719779464) (lf 8302034753247350751392) (lf 3506553)) (node (lf 16040452263) (lf 1513254010252525640) (lf 1071985919098699946) (lf 139650460008506)))) (node (node (node (node (lf 1122313) (lf 117661971955796) (lf 1122313) (lf 1122313)) (lf 12550856883) (lf 14295916739) (lf 16980484269)) (node (lf 10330573028833030750228) (lf 103916399648939) (lf 136903762043081) (lf 3195139)) (node (lf 6509830173) (lf 55531042021443) (lf 53332690001951) (lf 3424597)) (node (lf 96218878664867) (lf 1053962173398221003) (lf 1876069) (lf 1376296))) (node (node (node (lf 13825851550) (lf 125358956118106) (lf 13825851550) (lf 13825851550)) (lf 103916265447573) (lf 121510599237781) (lf 140203773485231)) (node (lf 102815008776339) (lf 68723570810925) (lf 121510733439179) (lf 3162383)) (node (lf 29139809902627) (lf 1026932878649893058) (lf 123710025162911) (lf 3408225)) (node (lf 7315234859) (lf 14832738501) (lf 991333) (lf 117659824472116))) (node (node (node (lf 7748434236364146507923) (lf 139653681234026) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 855785096552530070) (lf 122609976533143) (lf 1728691)) (node (lf 12684861595) (lf 69823216705591) (lf 68725987057749) (lf 3195179)) (node (lf 1026915284316102818) (lf 40136939708425) (lf 53332690051161) (lf 3359091)) (node (lf 7449468971) (lf 14966989007) (lf 13355929156955920744490) (lf 138550679928886))) (node (node (lf 1237015) (lf 136901614280873) (lf 8120901719) (lf 16980345020)) (node (lf 4228112407) (lf 5033730115) (lf 123709890928845) (lf 3522875)) (node (lf 101716168335525) (lf 58829040083011) (lf 1013430876934635680) (lf 3391869)) (node (lf 11879702697) (lf 14027432137) (lf 68726792478765) (lf 1785946)))) (node (node (node (node (lf 630813) (lf 128657088397396) (lf 630813) (lf 630813)) (lf 12550824083) (lf 14430134419) (lf 1957999)) (node (lf 1269787) (lf 105015911211163) (lf 136904298930377) (lf 3350935)) (node (lf 2885984291) (lf 11953868503918762827842) (lf 69825364451415) (lf 3408215)) (node (lf 129204227498147) (lf 5436448837) (lf 125909316706469) (lf 119858042454056))) (node (node (node (lf 3422740499) (lf 139652607492186) (lf 3422740499) (lf 3422740499)) (lf 828761849185206420) (lf 990910679573217428) (lf 15973843152)) (node (lf 837756402579759250) (lf 103916399665309) (lf 999920078253801626) (lf 3326223)) (node (lf 55528894341157) (lf 5839069255) (lf 140202699612375) (lf 3375461)) (node (lf 11611234469) (lf 1695823) (lf 991273) (lf 128654940913716))) (node (node (lf 46732801122323) (lf 3825655861) (lf 999917878962077846) (lf 2040024)) (node (lf 14832378013) (lf 69823216672799) (lf 68725718556749) (lf 3391797)) (node (lf 3691307043) (lf 119311039013063) (lf 12986944728738600517664) (lf 3506547)) (node (lf 11879702699) (lf 16040714443) (lf 130307900137643) (lf 116560715481146))) (node (node (lf 10256777044239291965458) (lf 136351858458792) (lf 66526426865737) (lf 69826438225983)) (node (lf 10805829783) (lf 13356277955) (lf 139103322218653) (lf 3350935)) (node (lf 101716705222793) (lf 12175256455500821782594) (lf 6778806307) (lf 3506557)) (node (lf 3691421747) (lf 1728595) (lf 16980484331) (lf 2031736)))) (node (node (node (node (lf 1679533) (lf 119861129461846) (lf 1679533) (lf 1679533)) (lf 11363464596172608782372) (lf 1744981) (lf 8523735119)) (node (lf 10404224882845128286226) (lf 855787295844155546) (lf 1794139) (lf 3547567)) (node (lf 15235063971) (lf 117111747289283) (lf 69825364418591) (lf 3359067)) (node (lf 129205167055019) (lf 7315628109) (lf 1062975421309026468) (lf 136350717116456))) (node (node (node (lf 10134659219) (lf 138553498501216) (lf 10134659219) (lf 10134659219)) (lf 11437260579666835947542) (lf 1761367) (lf 15973613744)) (node (lf 1946378261) (lf 139100905971885) (lf 53332555817045) (lf 3490073)) (node (lf 99517413499043) (lf 118210990497987) (lf 140202699579599) (lf 3359083)) (node (lf 12685025453) (lf 7449747535) (lf 8120770601) (lf 1490998))) (node (node (lf 99516339626131) (lf 8120639543) (lf 48934106603593) (lf 16711876792)) (node (lf 8117414157133615939732) (lf 140200551866551) (lf 123709890977997) (lf 3359031)) (node (lf 100617059377319) (lf 119310502109321) (lf 123710025179345) (lf 3408249)) (node (lf 11745452199) (lf 8781650092566125297862) (lf 1071986469458690250) (lf 125356808634426))) (node (node (lf 118209782210711) (lf 33539064487979) (lf 6510288969) (lf 140203773386943)) (node (lf 12819095707) (lf 14161600707) (lf 8265136760400524181660) (lf 3162443)) (node (lf 828759099802173576) (lf 120410282221763) (lf 7181459523) (lf 3408255)) (node (lf 3959873587) (lf 5704933395) (lf 130307900350669) (lf 117661166649416))))) (node (node (node (node (node (lf 1597587) (lf 136352864600136) (lf 1597587) (lf 1597587)) (lf 12550840499) (lf 6107586579) (lf 15906676941)) (node (lf 963870386419851410) (lf 11584825526706189451290) (lf 136903762043093) (lf 140203706269886)) (node (lf 8191210140627843104918) (lf 1613893) (lf 53332690034775) (lf 3342673)) (node (lf 58827831861283) (lf 129207314768067) (lf 15772442819) (lf 98967321215016))) (node (node (node (lf 1433759) (lf 138552827412566) (lf 1433759) (lf 1433759)) (lf 103916265447603) (lf 12544200349672429617172) (lf 17114718415)) (node (lf 102814874558611) (lf 33539064504349) (lf 12765570287405265141786) (lf 3260685)) (node (lf 15235113123) (lf 125908377215173) (lf 123710025195679) (lf 3318163)) (node (lf 1053944578930204834) (lf 14027432133) (lf 7449894983) (lf 1474612))) (node (node (node (lf 14161207443) (lf 139653278580836) (lf 14161207443) (lf 14161207443)) (lf 105015777091735) (lf 12617996333166656798742) (lf 203416228479026)) (node (lf 6241624093) (lf 1135011022429847708) (lf 68725718605909) (lf 3227941)) (node (lf 125906229469349) (lf 117661570228418) (lf 9371954918371161129118) (lf 3342701)) (node (lf 8707709976289488486564) (lf 100949364644900102929465414) (lf 59930564976683) (lf 123157516910646))) (node (node (lf 116558702747794) (lf 101717107974313) (lf 6510288983) (lf 1711436585126035516)) (node (lf 6375612447) (lf 860289795624386718) (lf 121510733455517) (lf 3359035)) (node (lf 1384489) (lf 972891882211819656) (lf 1013431976714764448) (lf 3187075)) (node (lf 16040583343) (lf 14027448525) (lf 1941613) (lf 1638472)))) (node (node (node (node (lf 4899282953) (lf 119860995244116) (lf 4899282953) (lf 4899282953)) (lf 12282388643) (lf 14295916691) (lf 139104127590605)) (node (lf 10330573028832359645192) (lf 103916399648923) (lf 123709622493385) (lf 3219847)) (node (lf 10805821596) (lf 46734412161093) (lf 69825498701903) (lf 3490133)) (node (lf 102816082665643) (lf 5436448843) (lf 59930162520101) (lf 109962437656616))) (node (node (node (lf 1204243) (lf 128657491050586) (lf 1204243) (lf 1204243)) (lf 103915996881045) (lf 119311307415701) (lf 1144045712696787118)) (node (lf 120407194820755) (lf 68723570810909) (lf 122610245001371) (lf 3211535)) (node (lf 55528894275619) (lf 1026937276964839618) (lf 140202833862863) (lf 3440993)) (node (lf 7315234853) (lf 15906480325) (lf 827465) (lf 119858847760436))) (node (node (node (lf 1220629) (lf 138555109113976) (lf 1220629) (lf 1220629)) (lf 828762948696850582) (lf 999917878962176198) (lf 15168323762)) (node (lf 14832345243) (lf 69823216705583) (lf 53332555767837) (lf 3260715)) (node (lf 1026919682631049378) (lf 5436416069) (lf 53332690051105) (lf 3391859)) (node (lf 4228243495) (lf 16040730831) (lf 13355938164155175485482) (lf 139650191573046))) (node (node (lf 3691175955) (lf 101717040857256) (lf 53332287332425) (lf 139104060407996)) (node (lf 6375596055) (lf 5570617411) (lf 139103322218709) (lf 3277117)) (node (lf 101716705222821) (lf 58829979623499) (lf 1859683) (lf 3416479)) (node (lf 11879686313) (lf 15101206733) (lf 68726792429613) (lf 1835104)))) (node (node (node (node (lf 147339658756124) (lf 136353669906516) (lf 147339658756124) (lf 147339658756124)) (lf 6863008549520194945170) (lf 14698569923) (lf 8523735147)) (node (lf 50031738724379) (lf 102816351084699) (lf 1008925627905638600) (lf 3416479)) (node (lf 6644080675) (lf 11953940561512800755778) (lf 52232909938719) (lf 3424599)) (node (lf 129205167038635) (lf 7315529805) (lf 129757741859012) (lf 123156577386536))) (node (node (node (lf 3422773267) (lf 125359358771296) (lf 3422773267) (lf 3422773267)) (lf 846776247694688404) (lf 972894631594852500) (lf 15973843120)) (node (lf 981871590655615122) (lf 139100906021045) (lf 990912328639266970) (lf 3391763)) (node (lf 10773348923201055662114) (lf 5839052867) (lf 122610245099679) (lf 3457381)) (node (lf 12684992683) (lf 5436465227) (lf 598057) (lf 138550545711156))) (node (node (lf 3557007381) (lf 66524279136309) (lf 999917328870719638) (lf 2039992)) (node (lf 12684861589) (lf 11732412989545260630046) (lf 68725718556701) (lf 3424565)) (node (lf 3691372583) (lf 114912455614601) (lf 12986944728738600452128) (lf 3539315)) (node (lf 11879702695) (lf 14966972615) (lf 131407411962059) (lf 117660227125306))) (node (node (lf 100615985488019) (lf 1531963) (lf 5973385289) (lf 210015244632158)) (node (lf 12819112095) (lf 13624713411) (lf 139103053717709) (lf 3547567)) (node (lf 828759099802173604) (lf 12175328513094859710530) (lf 876643) (lf 3539325)) (node (lf 3959857203) (lf 5839167571) (lf 15906726093) (lf 2064508)))) (node (node (node (node (lf 13691617436) (lf 123159664394326) (lf 13691617436) (lf 13691617436)) (lf 11363464596172608782356) (lf 51132995624981) (lf 8523735087)) (node (lf 10404368998033204142098) (lf 846779546229620890) (lf 52233044189259) (lf 3383707)) (node (lf 11476983971) (lf 125907840311491) (lf 105784551419033653416149022) (lf 3391835)) (node (lf 129205167022243) (lf 14027432139) (lf 129757741613220) (lf 138549740404776))) (node (node (node (lf 10403094675) (lf 139653010145376) (lf 10403094675) (lf 10403094675)) (lf 11437233557518980268054) (lf 47834326425623) (lf 15839396016)) (node (lf 4093878299) (lf 139100905971869) (lf 53332555817037) (lf 3522841)) (node (lf 125905692565667) (lf 118211393167559) (lf 140202699579551) (lf 3391851)) (node (lf 15906250925) (lf 7449731147) (lf 1925227) (lf 109963377180726))) (node (node (lf 117108525670547) (lf 3825639465) (lf 66526426882133) (lf 2072701)) (node (lf 1302559) (lf 140200551866543) (lf 139103322218715) (lf 3408183)) (node (lf 100617059360931) (lf 119311039013001) (lf 123710025179297) (lf 3424633)) (node (lf 12819226795) (lf 1712209) (lf 1071986469458690218) (lf 128655343566906))) (node (node (lf 100066162565266) (lf 33539064487963) (lf 8120967257) (lf 17114710238)) (node (lf 14966579355) (lf 15235342531) (lf 9298167940976811344028) (lf 3195211)) (node (lf 828759099802157192) (lf 129206375243971) (lf 7181459491) (lf 3441023)) (node (lf 3691405347) (lf 6107619411) (lf 130307900350637) (lf 119860189937736))))))
set_option maxRecDepth 524288 in
private def p2448729 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x246c05c82bb0b5e091432a884910621f8401681f701be191c3a9874b0e6e1d042c885c90b9604d41b8836f030b061443b44298ece1ab2122c307043210a44ef87530e961cdc2c885b102560914403832d12b2195c003800905f209ac4e042458852124c1ae83190f3a05fc0bc827102b609144bc49df93c2124c4ef87e093c31f4c4efc1f70c8d27764eb860b07ea0ffc21c891b13b610d406684b713b316bc4ec49db85ee0e2a4ecc83109261ffa4ebc0d71235274e31486211086210440985770cd2246c32a82bb019a1164243849309221f744108803106e07dc19a89d313aa0fd41ff882d110612ca4eac647132611024e9c5050a0e259441649d183ee08724e7c92708411c363b0870c939b083432746bb8ec21aea4e5c5db09711b9637b86e49393176c15049c7840a193a4e2c0430535270e1a0800700120bfc4e0c2170c9d26fe103893e937b0bdc2cb494d929a10824ddc409089d235e38788d7043d106e002800908351ac635880249373181433547318e661cc24bdc007016625ea39ec73d0b9526de1908596936b179c31c49b3855219924d8c5dd0c960a6a4d7c2dd0d011a5e34b875c935b251c33249ab91f21cb24d4c2cb0d01269e0308236934b121c32a49a3932a193a4d0c5d90541267e246865a933b0164110499b847626663bf86e18ec21b8239cc7610e71265e23c80590e171c2c21146e38e321ccc3714995800a001c2c549938e2a1dbc3a7472b87ee0cd41888441110a1082389c2a30cc91a7e389869f0e5615524c8c6f30eb5263e0398442931b1c24039869f0e26110a4c3c987043d262e188842093130fdc21049878de61b4a4c2c26b049d260e136865693030fdc211497f89be19b24bec6170ced25ee1c584b892f3162c32749778a1619da440c8810e9925d62f4866292e707f4323434d888a0d34047468d8ed21a3243bc877004925c6039823e92df173c2e5839306e9240e02b821e91f7016448146a18d42005a433c66511f6194a3afc8670ebd25b61fb896b80b2108a345c2630ca51a26345868892d30cd422049678bd2198237ec7670df90b1617b83a1065d0b0e16280190585259620584b292c719b433584f9123524a61f78928808b011403f4961913a0e22309c3b1003e13d4309495f875a0caa4aec95d1002122c3fe495d891a125440f495b875a0cba049c25f001e024a4acc5af0b621e3a1aac45106aa115a43fc4eb10fd255e1ea83c90c79255631f895383b618d24a8c5e70b2d253e1668922929b23543ae494b8382007a4a4c151049d251e467876a928b188433f49438a16248c4a0c8bd08811c5e3b087168de71dec38942d7804a0b5c35987490de523161f888c4927f16043274729828e1ad62c083bd8be616621ddc3bb07791a5639480250d2a1ad249ec2a9050924ee32585de92730bd41a04937856e19ba49ac0b3054124ce303801e8c3b187433b493184d6196a497c4590cb524b62f3866292570c9c2cb49298c0e18fa48dc60b1235219643286d6924f21943864925841a0b7414d49238a1619ea472c68111ca1a0a490c2530cad247e0f1802c923b13042aa43bd877a19da36ac76f0da9246e306801e8d7b1ccc35e4919890e234a48bc3270b352456151829a9227185c2d546998d321d7a360c7670d81244622c8654921f041417543c58cf60f1433c490d840e0a6a485c025013e1abc361c7690d852426249865a8ef31a7c3bc867a920f09a432b4905828e1662481c3f7084924061028269049923fe369877b0e9923f6308801e91f71d7447cc76f0ed923de3ae84c10d2f1a5c3b6866491eb233c36948f3890e1962478c2690cb523be245865491db142433d48eb8a0a1142474c409090614ac22848e784d6195a34ec69d0db5239629f88e18c5200b2385c8e10e15238e36a88e18d2e1d7432948df91a2194a34dc69b0e1d237621288db8442236638788d78e661b6246ac76f0e15234e136865a91a31d6c467c77b0ef1233629a84569197130433248c989221952463c2830dcf1a7c37348c5864e0da2461c5fb0cd523062498654917f123432a48bd8e2e1d843bf48bb8aee191a45cc3ff0a260ce422048b787ea1092449c8930da922d61028269049d22ce36286cf8e921b3a458c1f705520872457c3ad003d22b61fc8646913b0e8c44e48ab8812121c22848a98dfa1d9c37c48a78b3616641d78609003d22962cd8599075e0caa451c3d9113d22862b985e90b911cf63b5877b0e79227e0f3802c913b0e94334489b831e0a7244cc2e105be00b244bc5850c9d2256313867e91271dbc3ae473b8e961cea448c04f0845223e1838596911b016410f488b81b60a6a444c0b30965221e039823c910b220438948838a7614e401648818d3e1c2243fc4e9003d21f615d860090f7177c2f281c510f30e9400f48778d5e1a3e00b868f0d451a26344800290eb161c1c385e290e7000c00b86890ece1a82438c75b0dbb1dec36e486f8d5a1d9c38146018c06180400f486d859a19e20abc15502ae21ae00180250d1a1da435748698d5e0092433c66110cb1a643b8486385f20bdc2ee486188261054005485d90b61ef442e825b028e1e3242fc85f103e11ec3fe485f88ca11a4400485d84a608c442dc7bd10b3095c3d3485790ae2164406846510212166238845f103d215e40b882508b620ea42ac0cb003d) (ReplayFast.packedGroup 6 0x28c651687d0945f0b343de4a2d94521ef2515c0ff016928a6166867a944f009c2a44a258b121516104864e8a8315140148540934710342c3864e8ef7040c040476f8ede120423f88008edf20ec23e88068e931d343a4476988fe20da3b3c837098220b23b0c0730f891d3623f846d103d1c7e38f874d0cc11d663ab850108651d5e21b80d908651d56105840f0c9d1d4603d824c8e9b198c15487b109821eba3a5c1b30bbd1d2641d8467104910fe21f823e8e47046c3914743826622c2399c235046607040a6471f8e3e1982395c5dd03721792391c1b502951c7e3ed84c10fb11bd622e872a802f1bd400b40038dea000a012c74900491a4e3a486928d231d6434846c78eb21b1a38ec7690e851bfe3b486fe8d9b1da436646cb8ece1b2a355c7610d55060e3b7818280771dbc01d47198ede1c7a374c76f0dd11a9e3bd86a68def1dec38e46ed8dee1bb235fc6f70d7d1c0639987228d6f1ccc38c43c78e960f1a323c7570c8d1ace3aa86468d571d4432346a78e9a191a1e3c701078d00ee35b803a804b1acc01240178d56005a352c6a5002d1a4e353801680071a4c00146918d22000a024c049134525ee20c897a922715dc48949db8742276a511c0db0a0622ee00e82c88e9f1dbc3a788ba879f18dc1e7863e9427095444347418e961d023b6c76d0ca51cfe46f89768daf1d8436b46af8ede1cfa351c4d30c32009435787690d46284c2f685eb002d2886192859e8edb1db43ae4a1f81fe0a6a50ec3ff10190236028808c943717dc2fc801e9433065c14c44298852009250bc1b903452856295868289a7134c15786649427198c33082af055a134400b41d183a6074411d4a1185aa27ee288867a80af015c157821e8e4f27ec2cf40c5818a087a354c0170e4e1aa2507c51507fe1102506c64d0535282e260880e8dc707d40398255047e1b8c2234a0991f21c52346c68d000524ee49d8298940f067414c4a058242047c14c4a03898219823b6c76f0eda198a500c29d0426068a437c86f004927fe0cf829893fb0cf422949fb825608724fcc31b0b2d271610a89c493ef104432749f588da20324f9c5b30ff527c61ff880e93df0c942cb49ed85420a64066887a9267182449949a38096268a4f5c86d0f7927a620584e50cda25944f2c4b1038a033444e801e93a7040408288aa93171dc439784d30cca03042aa497380e611ac22248e583c2068a456c4f909ee007a440c4f309ea007a0b9c17306d11d4e00d801d05810ba608282e88e1f116c4c443ab846a08c406b8066844f0eac1f940b993c623944f188bf017218a40ec867f0a56274a0c1c74f0c8d02e64f188bf005a14fc172867f11de1d4c0c1870f0172220445f865704de089c30288ac9103192432b826d0f66218430287ab82761662387c9e3005a040429f88bf0306104c1a0845508b20fd445588ef05ca226438780b90ae2262c32b826d0f521e943d187af0f621eac18884bd084222044b942278cd618fc15e81f0830714fc08082e513c6226445f818308ae0d0417f864f13ca19ac113865693cb18144e1c65704da23fe4ac88ad900616dc3cc470f93c614d420886830cfe2514314802d01fa040425984b908ae13a447f40b993c622fc10c80b90a6a1044341867f113218a401682e50202060a05cc9e311ca22b44f289e3117e226432a80b908b2121c336866b0976181441688410fba204c1fc857703ee01643878422915b278c31086811132270a387c70f115a1ccc3aa49e78c520b7c34049e5917e27824f1c53d112927862d787e693bf07b4314863c931722fc4ac437188de0fe44c540b9938618a4313862101720dc429a841109d21a0c01680fd020212e422b88ff85f60e2a1b8c0b901b6270c313862906e20074016853f0d06040447788ab09f90dc605c80db04320b0205cc9c30c4e18a41b8843d0cd20714302860b0cae094c47f80b893bb0b9434148ff8a6a10442598737819a007a1b8c1f703ea1cda05cc651017218841518371105a210402c8577115a23fc10f49d9837a0b023a9c6310ea5270e33f86810a5614f429f86570caa12344e1826b05ce07644e9c6370c7a182c1f949c3843209bc4c9c2e3005922e60fb81f50f751f86204848708691d4e1f983a90cd11cde39b8633805a226431947378f761b6e01682e50c6714fc34143718cae094c32a85af08b219a430582a30c52189c310895d12360164066821f06e21b6c3ff86f707f212f438884228173189c31480b913a618cc33489d70e6e195424387528e6f20940168409086a1cdc21c4753892616bc3fe4737890a14fc49c86830d5b040422b4633901a205c32a848d0b5e1fea0c1c9c308ad04d60038009138102e631089d30ae218a43138615026a205c40a802d0cd2037c2f3860b1236195405c82bb019a11643ea81f706e2203c1ff818286e3220c180c4b3096a0c041c541358c4215c431381350cd2275c305840b0872276c48d8185819a12da09ac6150c42189c33489dd13ae18a409a8185087509164b98993131d061622c81850cae1244249845912360aec4ec82450b5e2782122c74f0ede1c542d78959100209ac283898f0f7d06162f38849106200b448d80df01720aec3f081f70307191c3a9874f0e961dbc3a087150b92172c45c836f0306061209ac6150c42189c33489dd0c66182c2f38629060e)) (q (ReplayFast.packedGroup 6 0x18144f4c66b0cd20a8c25d847300b2087c36c869b0e6225ac21385550aa6258408683950d4115d63c68a5f0a0a1444287850b145627a42ba4a758622109a2bac679059e21b40fb87eb004a104435c860108e6016425d82210aea1b641fe86bd00ea023c00788bf0fcd27a63bf86d713d128ae52f850b0a1e1444282878d026604b40988a2b0cf20b3c0fb87f10fd61ac44348411105a180443f86110cd60a8c02c821f0db21a6c4b583fb07fa1a42515ca5f0a16141451587eb14d7242c2088600945707dc51549e993a20a8c4f44a2b8efe1b5c515866a94bf19dc3bf86d703ee27a4515c2a3111927a6336890b0cd527962468368921713ac48d48db87ee110a381c3f70d55016e0fb82a700b6087a0c2c093030a1c0c25f40bd843e02f4142489d8d861b340c582870062027a381c703102e1cb62da87908e0709dc272866d0cd2071420582c10c02033406b84b708720f4c2fa89da830b024c3fb81850fd11afe0e6890a8c0319b433489e5096516ee300866a830b09dc272866d0cd2071420589e9030a17ec307801f019a035c25b843907870f4c4ed418589ca19b433481c5081627a40c280d7003e227425b803f145506160e2840b09ca10d421c8493075e0cb400f82f70309024e04987a6854b18142cb427b8e060f9204cc5b50f2d024e3f782a50786024c3d0881b106a0fe425e809910a2098423886530eba23544b54099903612f41fc87a103ee0264423847304be01641f1896b04f604ac38487110a0a1a9c35f856f0caa1234405800f011e01b42cd88a508260bd422b427b897a0fe40fb847307c625ac09681310e12235437b86a70e5a12942518553012e026c179838f10e502660fb85ba81270a941e1809904f6024a416c4cf09961a3a3ffc261043b07dc10e427b8b6a0262049c093103220cc28487ff04f619ea3ffc4bd07f21dfc386896a8127024c41685091062195424685b70ffd20b63f6867b0fd209ee25e83f903ee097c02c896b0e121c4437b869d094a09ec10f45bb826615d612f83e380b2236c4b540938efe1c34049881714b620c2049c77f07c6142440786d70d761c340fb86550cae116424682530ffe0164110821f012604b409882a70a9e25ac2138961061e1a821f1c575101e16ec41683e314ea20ba1f1c7830e621dfc36b81f70caa116424687ff04be0164110821f025a04c415383e30d42299c4b0c3fb07fa1a221f1c4cb07c516ee32a848d0b761ffa2bac77f0e1a15d44b08a5b102629d440a4a5b87f212f44b5496183ee1fa41fc8a668aeb1df40fb857103060fe42dd8655091a1fea04cc79f0f2a14243c884bd07f207dc4b0879b12d61c2437b88cf0d4e1294251867b0cee026c04c82f3059e18541df8a7d0d621e642ba869092d711cc4b5496183ee299a203c4070d210a9615283c312c21e644d28a6a92c30a941e185b5134a297a152c96114b60a944b08a890a121e542da8830951325845424a878afa10140c142a592c20a94542c851150716d43d04a5b8f2e16d441d42a592c20f0c15284bf8f3e16d442742a5854a1dfc34c84bf0fe929062db8806897f102425f845914820c9c21988ad0c22167c0e0866a948316d452044bf94aa194a152c6770c2e0a921f1c3e30aa50a9625f87f2843b0a94098821c92c326941e144bf8bf612fc4568668897f18442c0866b038206dc2ce85df0bc60c841ea8960876f1aac25184a514ce15e41c783b7012e0ddc37e86a0878712fc1e18a5b0fed2a06130865294fb16042fd85dd0cd219ac44e891094b7294c53e883f1052206c41a87b908b612f41fb81f714ea21342bb81830d4e1c54396870914b529f65298a7d101a20743d683f903ee29d4533882294fb29f43d34a7f8112155253eca7514a629f40fb880f105e0fdc5334a7d83ee29d452983ff14ce1fca53ac5810bf619a43358597075a244606d84fc878712fc53a87f70ff21e9c3f7891114a61fac1e187ec94f70b3411e43c387861e32533c57714cd0f0e1e1856f14f615dc1e14a7b8b6e1f9c3f983270bf6165a1e1c3ff03ee27540c186a70d661c543be86d30e02110c33d8677078604ac30b86050b3e166419a83270b02201253cc5b50f2529de30b882294eb1e34539c5b50fe912fe25f87f094e315dc4204a6f8c2e2102536c2d1059e21da535c5ad0f3929a6325824c897f294c3f587ed097e119c3f74a6783061df44be44bf897e1fba37cc5b10f4112fe25f87a68987026c43944bf8f1a12fc0fb83ff0ae2060c3be867b0ff112fe09981f707fe15c435386b30306275436986b70e021df422187f9078703b41678677078610a425f8a67094912fe26184bf0d420a9437c4a6784f61be612f89d080070c5c00186fa85e30bc4211842100aa0d2c1ca86f894cb16c43c346f9862e1be42bd868894c728a40c1877c94c31e7452fc5b110852976408880f0a0e203252dc4230aaa02242214a5990d21bfc1bb4a5787fe110a52ac78d04c21e9a529ca5314aa20ac28a881e94ab1424285881c94a720fc4148507106908ee0fe823a94a306442f04a4f907613044184a4d879a0f5c1b34a4b80160bfc2294a49833e27b2523c3590c712916039844694870974132878894831e5c23d878e947f20fc2608834947b067c50d85de9477286c2ee4a398bca1cac0d04a378206021251ac3d7068d28ce41c84c1105d) (q (ReplayFast.packedGroup 6 0xc9c21b4551919e153e4be87f28a9b26cc4d5855289b30fdc22043c787a20e2a153c2a709610ede2f98596871f1c8c2f1436d88320844327430b841e0bbe2c4864e855703fc02642a781fe12da10ec0cb007e01920e6c0cb087106b62da879e818b07dc06241858bf619ba062c2a7018905a617d83d1068104b60fb82a7120503a613087fe81c30aac33181ad0505003e00787a6817b07f453d408d8cf60b3c16886650cc2154c49082ab072e21da045c5b30f51015e1cf83f2801f1fe4007878c80ab23e44d9400f84be003a011c4cd1415003e3c687ef0046015402b80bd01c2003c369869d119e1ddc0b4867a801f038405e808d03ee0aa413b89d1043a04b41b6867b0efe1df447c86e90e3e26cc007828505060e741fa86a9151a1aac36880210309015e02b869d0eee26cc26087ec80af0b3c16881f70552274410e821f025a1fb4260850913661dc43b587750dee233c398805700a203a40458557077621a43468405076d03a628489210aa621a4347868d071e101425140e1898214244d989470cf5023652f87e88047008c3fc40338b6e202a011c0230fdd009626c86930e49008e535849d03ee0154154802500461e44046825301c219ec3bf877d0e2e23e437489b309a6198c142828309a206b434986c504c61e7432c8459090e124c3c9878f0066027c0748335088d0386129850b0f26098c479879c811b07dc15480bd011a19ec3bf877d0dae23e437489d1043e26cc14282830356045401884d10d4a1aa434986c70da21b1409b809f12ea00840c5408d817a07dc15485110a1e0bbc28587930a1e144405e82a91366198c268854d011a194c4d2879c811b07dc3ae875b0daa1ba446789d1050619e40d7830a8047097c3f4840b093a07dc15480bd001e1dc43b586d70dce233c4e8821d043e0a1414186790cf604b401881cd0a22027c36286cf0c2e062a007c0bd03ee0aa44d986630976134404683c70cf61dfc3be87830d761b5c3748731043e0a14027843508b21a3c5468705004603a4070800e878f05a405ec1f7055202f2048c47f0d15003e2ac8091001e0f9205ec4d30ee21dac36b86e70179015e269886500ad0db6287851103ee0aa40b482ef8ee21dac36b86e7119e087c14282830cf2014435f41698a1e14440fb82a91366198c268808d0d1e1aa4434874502d219e43bf877d0dae1ba4546828482d307dc154861b039a0a0c2f886eb0dae1d0a046c1f7118d01d62da8816804b1e3402a8a6b04be01d422c82cf05a212740fb82a9004a1b5c4e8821d043e04b40278057011601443f4840b086a12ec4d987730ed61dd43a086e7119e1cc40b485570cee0eec1774025893a1bac3b8877f152a26cc369854d004901d624e808d055207dc36b821f00a2015c4e8812d043a0b3c16880750ee61dac3ba87410dce233c39881690cee0db454686a1050e1b2c30c842886db19dc16782d103ee0aa4268892105df21a430b889c82d30b3c16881f70552143c33a86b110d21a44347889d06da17ac2be85c880eb0aa40fb86d7043e014402b8743043a274416782cd05a226cc33184d1151a1a843548a9108521d142878075050e1bb43c286770d4617c203ac6d700ae134435084290a1e1b2c34986b9025a1aec0c2818b0d561a8c2e3840105de19dc03a8781078e15440b48090830b17140c5408d893a1bac3b8877f152a1b4c36c86bd13661344154866309a6127404680258cee127430e82cf05a2009443486c50b41023616782cd05a207dc287850b0a9e009443486c50d721a3c0d68287013e061404645a193661344154866309a60b440fb868f035a0a1c04f80390b421a9a54ac77115292a6e193859e8c3318640c54a998c9e2a5e107821100152a563bf86eb1366134426982cf05a207dc15489d1043a2a34096868f0d520a1c43486d10a1e062c351867695270c9c2194a9193a2087409688728067100c0198442951f0c842194a8d83ee087410f869300621b1404f47ff91c61ffa544c0e50aa929f63bf86d71119231e10e81ad118e1b4a535c05514d61fba4a0c51b12821872535c78d04be297e26689b30ee21b5c0fb82a911192486287892080ab01543d34a2b8ae61ed24f4c66d0cd6184443f490b8a16236a02ac0550fdd23ae30b883880ab01543fb482d87f60ff43464185806601d2049c06d11d501560c28055012515d62fd85810b31015602a87f882630fdc4144055826201542ba8a550f3915d602a813104c21fd2185c1cd10ed0156098849d0f1a15d448585050a22143c28587f508e20c2c33a85b914d6194c3ae86d500b61ba40fb866b0cd20a8c25d82850506015435f430b88e2194c3ae86d5043a016c46a81f70cf20b3c21486b110d21a84416830b00aa1a44096899c80ab0ff402a870a86170fec1858420921707dc3fa84710ca61d7436a821d00b2242c53e821e92430eec2a9490b80b2088409689e88aeb1dfc34c87f508e2194a098c9210f1a15d409881f714561414285867514be2a24375890b0cda0a8c1428095096610443f54a2b8f1a04c45158a8b0c0a1fc2545c5b10f192a2636b89d114fb0a8c485866c9457185413b866b0cd20a8c25d84eb13a20b0436c81bd0e6211cc2a983df0c7504c6098812d026628ac282850b14be29ae3028a6b1041297e30a82770cd619a427582c1037a18da515c1f70fe2) (ReplayFast.packedGroup 6 0x23e4398898913021104330866515760c4c06183390bde1c125b8c90302eb05d40084b6f8792015a436c77d10d92db616681fd04852dae00787a496d30fdc1fc87ad0a6a1eba5b3c48d02d12d96245844e96c7070414c4b618c2e1ed25afc5af0f512d763d281fd0f452d6e1d1838a96b30fdc505866096af12e425880cf01692d5600c850296a7010c05a48a38d06228c33f4b5180462044263882a858b0b1425c84b1019e0eb42814b4f82ba092a5a6c0d705912d2e13582a1023e05825a3c2e3168d2d2629e862b0cfd2d1e3168680968b16c43cf4b4386ca0d9c1d3832e914704044514af783ca00b24c3c07d08a10bc632082f080eb086403a45b987f216e23a8c21915ed13fe0fa8986842308443a844fb89f6006c27f407582ce01d22dcc1f70b712bde339800e951307dc544498784aa261a525c64914952bc62c48af0862b0bb418a471f841a1c7a2c9c59315ed2b0e08d8ac28783010c1e04ab780862ada5a0c99d084e04ac183859e967f07f43a74b3d859a08ea59dc4cd0e1d2ce60278426966f084c3274b358a1213042a94b33841a0b741254b31800a0192597c41b0c9d1d7e23884cd0ebd2cb6154823c9657016412a821e922b0b2c48a4b298a1e1872593c2a90cc52c9617d85189647046c0a648cd88222332590c15b0495284e0fa8a12963f001c0324b1d935a19e22dec2050b792c6e20889cc9217116c4854b198efe1c5c46d4b178bea19a258ac00501692c4e33d80ed0885135e26b8664861f135418784209623047c1504b0f882e193a444c41911112c363bf877d0e1a23e421089518cc20c1c4a84b0b924e2a9235fc4c70d7d1d7e3af86529613019c11b4b07870e12c2582c235007a0eaa581c2ff06812c0617f834695ff02cc14f47058e0a0f9257ec4c70cc12bee05984b695f30be41964af785f22b32481c36712060da221fc645087d2aae555824e95eb03644af8af3800e019a578c19f0bc52ba611a823101ae2ba2577c20704622bb615982b5003d2bae1048585046a08c42cc859b01ae0ebc574c1c5003d2b9e1098ae5842a002a571c26d00212b8624b801106c52b7e20484870865101e1d880db003d1016202840695bb2b6c27a888112360ae43354adb8cda19a415d891a95b30fc424785628e8f005c3a385f08bff102c2ff896495af011c3bd4a9583ea2a5256ac64d0496093c080808085fb0da417e8364808301040344ad381ae0192568c23500820eaa567c0db019e0a72566c3af06592b2e28a867695930e841c44ac7819a02d2562c4ef0cd12b0e0da81a0958318343354abf819e02da55ec233046e09b40a64abb8a16154a55cc10f0ad12aae555824c8d731ae44584ab781f60202318c6310ad12ad619a83ff0a0e1102558c3ff15612ace30b8678929301b44a44ab18a2a110a557c5150cf52ab61ff85070885039e25883db0bb9039607280e70cf52aae0f18160955311844c74aa7898e1992552c3f9098e108a551c4cd136529d60ce82a092db079c17546d9833a0b7c150430d861a1a42212c1e105410d361fb846100b2109410f86d30db21bcc35e834c91af016423088d712d9263623b8a7485ab0fe4230896d0a2a263211ec5c70cc503be16a823d01de19ea550c40b08712a7e22f8652952b15c44ea437585da0dd2544c3f9152914362868a888ddf1a4c37782b0953b0cd44b94a9580b216e2546c6a70eb527ee16889fa9503117c4c04a7b818e030c4c04a738a4a1a0a0e8c2d303a219e2536c19d0bbd29ae08280ff0539297e297889494831acc35b8972930f0fdc2308059130e263a51cc4950ca9282e353876a910b116c1fb898f110a25aa2ffc3d3096d17f62ff85fd003d0bf617e83cb068d21ae19b833910d526ae15e82bf003d22be3358669057a0afc457494b8cd619a42cc80db12951bae1fb84610dd5251e2f98634884b0fdc230805911ae1092481c2f5068d23f61f8856c91b3060c36f48c588c225b2446c29b036e0a823c2c90d053e077c50b40f981f2043a38fc2dd05310c561c883148d1f0ab42f786628b7b09a412540f18d1e03c22dcc2a9098e087c46c8422878303ec03f40f1878203c4434423f847a073c11f433388020ccc222405180a207ec10f45198c9628e2152c5190c3903a61ff871e80eb01d415282a903ee097c44687f480eb0a9400785b900ea11642a5848f1482097c1548a8101d21d743ad88f90daa233c4d98663025a0e7453687850c3916e600787f50b721fc43f48011118a16f246ec45307ae24e2463c48108d6209238fc51512d10a960078a730fee07dc38f82a3118e195422c848b092a1fac3f380590c320fdc36986d90d4e1a6c2b78425060e0c4415287f0918f237432a471f83ee231c32a8459091612543f587e704be01641fb89b90fe204cc38f48dd89221fa2463c9630fd12276302866891270fe425245bd8b7a1f9a446c47900b221963458893043d1ffe22f88da835704540d5818a822f045c09b479d807a01923c2c0250a3229b23bbc76b0dee128a3a2c69b0d651c963f585150fd91a5620584db0869147e34a851e8e3f0c4446e465989221962383c60f11f91c1600b87068ddb102454946eb80b21092367c2f707420cb209fc585027e1662365c56f0b311afe1fc84208d77025414346b990ca26ca30cc25f1119171e432821e8b4310242058a528ab3)))) (q (q (ReplayFast.packedGroup 6 0x5044d583811705331e014852706011e063a08780998b153c3f7850b0fd517f625c80cf0bf932c620580631961330e15481f7050533065cd85fe997f2e6c4b24cbd82a609023c3c7a90b6e1e1a65dc539112932e61a28304996f0b6c622c2d900591de646787791566311265ac213054207a4659c0b100592bfe10a8afe926f24dc0a4887e99632e6c21c4ca5840e02cc6528888995f105c25984b101560df400f4cad81662224446829b09722e6c61d80db19570e8c2814a6d8c4a29b2503cbff140d30ee26e8c3a96c72d8c0a54ca9870a188c2ee4415882a327a653c88d17352d5600e8b54994b12e41d18aed1947243414f81df034532860e082c8993f160c2c2800a993b105c01680b10971326e51787f899332bb41038b08992f1e440a987c0992330ac10381b51921226e15c889a992b14cc29b802c9927081c3274c83990620e25aecac716b925c64b887c099232bb414c4c8f82ba07a24b4c3f712d1096e12d878c81cf105c15380e718ca00b2646c2970bc527262f182970c9d12be32584af139127fe10989fe991712dc14885e28f43084c645403380661e82645c19f054132263f88c878bd21fca642c3291855320e2668814990302c429384b4980b30140164c7398e60202513c02b144d31fe62d8aaa9827102c6288bdb13b600a45fd4733840a09a4609864f023a1cca63ec66518f730cc3e84c7980e602f2463c8c708da1ff263bc6170fe531d61eb834098cf106463340438086002a639c10318e52fc65f8885098e703ec25a41318262206a073c38501cd31c63ed850b0fad31be1028267046131b6075809e98cf00b4633800a93eb27d44128461102d27d623c89f498d70a1c14281cb031531a64b487be98cf19340af825098cb17740f085e298c702bc0054c6187aa276a62fc2a9050d31762298c5b807a002a62cc5890336177a0cac589032a178a62bc7eb12ee1fba62ac4530c9e01ec2c4800a98a312c462884b696bb2fec11b48b991722d72629c2cd0f81314607f8bfa989f20ec2398816989b1b3c19683ad0961312e3f889670fe530466088bae9893077c0ec81c6986b0be417b84170bc62ffc43182950972041461a4c47832e178a622c8230a1620e2621c2eb185f04146174c418426002a22ac3c108a930fe0168ba1070a1782615c207185530f6080802c9877138400f4c3981b2036c11b4c3784ce304a61ac3db005930ce15487a6986329543fa4c2f805203f44ed84b8985b26ac4e04c2b95da08da614c0fd001610642594c15911230542584c27805a0f4c57dc41915f530962d9880a934f082c4d34c238782115a234c46908be1fea610c3a105ee0caa60fc205160a093a60ec7d3183716dc3c54c1995661fca60bc02b05cd305617b800a9827081411a4c118a6600b2607c85b0fe92fee01f8bfa981b105c605c4190015302600d801d058d301e37c8846980b06640944c0385c200b2600c8130b621e425ffc1e703be177a5fec10501fa12d25fdc0cb0169069600c81a497f3003c3f1485f90be201c4128463107524f60fb893c824304843274bf78aee20525fac7d707ee1f525f7cbef10252eae1368baa97e709b41184b45968a2112538c57114e12fc6412850b10752fbe266883697db2fb4230846710212fb640f847310192fae3308be98fd22f9e26687ee97cb0d641d3832a97c71e4c5494be1840e177c2fb8a1b15772bb455d4bdf820203ec1504bdd83c60baa043c0fb0086021a583c417160d2b0615e8ac097b7102c2ff89db096d219621c8433009e11644324bd9931210841fc881c97af192c11a44c38276229204bc09709852f5607f820d054213c40db81a28d831b0404e4bd38c521a024c9c48513252f460ae8250979f0b940164065886e1d5c032423d80b208f22dcc0590fa216e43fb489f87b6041444f441580f6105422b41bf8c7a18d40df81f0979b1b1c3524bcb870e2e0a5e4c20504ce2d3a5e3c8f914052f1619f845497870b743434bc18c4a2efe0f68638977b279c3408bbb8c4e00b25dcc4790d152ede3f08adf01ae0ebc00f4bb3976612ca5dac40b12ca2ece25880ab0702007a5d8c26b00212ebe24389ba94330ae450c4bad892624c2574c267040a2ba212ec25d0f7903e62b680f90ac52eae09c8230975319b4334860b13552e9e0a085988337066c01642bb85760ae400f4ba58cda19a415d870697470ae4456473d8ae625d42f4873c8f271024207840d001619242d985b50b5a1ff43c98821122f04ec48b4ba18c46189401647998b5a16d43cc46ef83621bba55fc29f053203f455f4a8d87ee2a3454f4b9f87f60ff40ab4b9d8bea17825cdc4e709c6007a0a7c1c1029d2e664d5866b172f070c11b4b958a7600b25c9c649075e0ec421c4b91828e24142cd83af15d12e3e2268a36971b036c1634b8b899a259a5c4c0cf16a52e1e50f8451081210540334a1f807a01fa278c105143d13b627684f1003d2e1627184b69707178c2ee81e103412e062da878a96ff188451d85e10d0216240ef81a096fb03641194b7b8c0a27bc4a54b79864e2a4c2cb859b0eae0ec45bbc1c3003d0aae325864902060aaa5bac3d105f60e225b9c00701012d4e07d8b52957702ac14f4993867e113a382c5ad0f6517be172899280f301e4005431382020132061c4cd0a161bd422d83f70efe1df43c1870d0e2e) (q (ReplayFast.packedGroup 6 0x1ef43fc85770a1609122fec7d10fd21fbc2668c7d11661dc4320870d12d61e9a0b1cbed0fd21fbc2668163116616042f986410b2e0c1c2fe4163899a058c45945fd939e31f2161c5fd0c9e0696105800a82c715dc3f940418fa21a0c33f86270c522f3c341805b0cae195422c867f0c4e18a44a282e701ee03f43f4804102531a0c32b867f0c4e18a44a2898302c60b0c324864d0832105c0058141114e069409442c381fa30bc25984b907460e2c2c1864f0452166a020c2c3186609bc3c586490832105c020800b0276229c2cc859b01ba179c18384bb0cce1dd434d83f508411e2e25984b907460e2c6988d068e6f12544c6865c86230cc41ef836080b7016c47787f10caa195c188826b00b612544ac431180b6195c3f487370fba2fd43dd87d706221f4c24a83f1131a15ac539867f197603dc470431188c20c4419a85b712e61e2c38a826d11aa23ec3d247378fe21cdc32a498d87e215ac2b180d51876043c014802716e218fc31e85f90c5d1cde02d86570fd2152c39b84950ae2094c56a898d145e290256ac25314e60b2c520ca41117209b44ac4a4187ee15c40c186df110e16bc3df4241866a09024c6c131101620a43e783351481228625c8b5507462e345be85028e0727843f8405b80b61a0c65d867f0c521954409865704a60b2c4a28a710e061f8c40c8cff104e1f341fb81fd0c8e1b94443470380b61a0c65d867f0c521954409865704a60b2c4a2870304d209b45388b8b0ee21dac37087eb192e0fdc3538d2d104707f43de470380b61a0c65d867f0c5219544098615128a29c43818b8a90271044246802d01fa040469284b88e072f3c3b888b905ce1c0c35580fd06d60fd425c47038ee21dcc35587410e060fdc41088a110451c0e40988a110290ff6381877e80b71fbc3fb83fd131a1fa4266805a931b09b44aeca8b0fe11cde2d7895c87fb0ff43f747338b5e20021fec7f70e660ff43f4865b099a12344c647338fee0ff43f484cd0fe215c445987d087fb0ff43998ad4846b019c119823518121cda399c65b091a10443998c2295ab0ff469983ab0e670814259864f00ce2f5c1198733028633ea1d5c2050832105c56a8d1b07552d7e26687e880cf00fc0658066931b1fc44c68b5e912307cc3228891046534ce69c87d091671e9c0fb88b30fed016e24e87d10fd2094c007826b0fe215c402d498d8fd21fdc63e87710e1a1f9c02c898c916731f43b886ab0deb0fdc3f546e78dea20221fec4bb0cae34ec45f849d07fa349c3ee43fd8fde34cc12988ff04da1fc42b887e900b71fe43fb8a2f117231f461987710ed61b5c35588cf0dce0ff455989fb0cf20a0c14287a719da187c0d5805b116534ce134826b1a6534ee69d826904d634f600787d09a771f443f78d398ff21fa43fb87f10f7a1fac061894e9a6b0ec469a4d379436140c69ac3a90c7d34ce00789590fb9345e68b880080930124698c0070832342c25c49ab93d2180c4d54d2f8e8a1082696c7dd1a5716c43c54797906e16c43cb4d29958221fc5d44d278b5e1f4a611c411096612c40b48c2283c7078c0b24d2582d2115a691c81b11ae20a22a2c5850a89348620584db092210ca68fc33507ee09060a982409a3b06ec0de8236848325cc039825904821c6a520c1fd1481346e08c800a92870cd44a14d19866a142c5224d178b6e1e5a68ac269144a0814399864f1556161c62d4d138b6e1e6a688c00700fd314e62987d494ef29dc4144d0f900a185c4054b8994de211a307c8150c2e206a301c60f09d219a2256c4b1171212e20cac87f095a180c0ca4b59899a2d62686c7e9133a1e9a685c3d5071534260a38c369a0f00242c189c09a0b2a343f54c178052305a1c1c029000e0e0c05a84b88e6f070439b4d03809e1c2a459c8b3013d34065818456979716cc3e945fd960e2d541c38b070bfa2f2a67fc68303ce2f3a67ec2e10016336620c8cd899df16046544b7f8c4217cc5bf8cef0c6933ee06682c6992f1f5464b823b0f8125c664b8970973b077c5ce84a9162d33e616586848e8709843a14cf79032117c4134bbd85ba2ef2653c4ab194d320e641884a99eb0b8c3404b8b98962fbc64187e917161fba679c2df1492002a678cc330cc533be4a2853907e52dfe00d801d16fd039e2c3838701cd33b645887a69397192405989cb15fd32c600c8cb096ff007c1c08b7e90fb21f4336481188fe11e4408463b832e2bfa02bc63b00ae178266fc5f719bd32ae25c80d9195533ae109829e99d3077c14d4ce783ee1a9a120c6e50481063e0c7829892c713944b18b170cd2246c4eb80cd17b62a82672c995042a193a590c20f1641338e671800a838f17e40e34ce38b1232a4671802c979700242c38bca99c7189462c472b8b0e0e1c3954ce181a615a266fc38115e132b606c801e862708546568313005933762c38387195229b464e4abb840e2aec00f41c7856607bc0cb8143038d336e4468cbe949316241098a4899b308546564bb597362ed226bc20715da135a66bc00f0fb933564d5866e89af0a6c14c80ab032e007a1d9c38107650abe15784d6964706d45914cd381e60326064810e99a30fc42448562999f07d40c14ad989b62b62666c07b067a002a240c47909021fea574cae9181231ba665c6170fbd33260308aa0830b33240a4887f030933260e085fb0b02) (ReplayFast.packedGroup 6 0x1fcc60d802c8deb1f4445086f50fd1242e38b890a9123249c68a471391aa23e40c1871311211bd602086f5136a34a43d349b5944e0ba428287a716d22404081802d079a0f6c3fb89010b7a081413487eb07ee01b432d845908862c1438a811911f205845ce816b13692da62828bed0fd60fdc60946f58082141429c853b0dea34a43d687b116d200b422d8823048a1e8a37ac0410fee14e429d8c1d0dea2f4c01646f5913e0b9c0ec8c0b0de93076016882385c62f4a37acb9d0dea208a5cecbe70cc1208e3b888230d55255e0b0814716090eae13483ab124d25565e48d14914301243fa454d973a2f4a024c9570092228410c85710aee15343f8834d0fe5153629185270aee23f42a685f30fe515362a6802c91fb15c43f848a18fa2255c02485051142137c33682190cd2071416080d303ee05d43f488fd12aa1ff42d7882092ab0fdc35986b708ba1f9a47ec49511f922864ab80490a46149c28287e90fd60fdc0fb82190fee1acc35386b70ed61174678802d0bce1f9c2a6c3f112a9058e0f686368093255c02487d10a9a15c410c816302ea29c466b88e70241058e10c87f102c61fda2a6c53b0a7215342bb85710ade00b43f987f10bf618b45ff86808a9b1fa445087d085e3190410c845b099a31f42a687710e1a1c5c178844091431fdc3f587ef099a2282113c63d044e18da60dcc1b17a5012602487d0983717cc5ff404992ae1fa42828c1b00911f263df85af0f9101260fb8219001e239c3fc80491461306e4ab87e90a7614e42828bed0fd600b41fb8bd305c6304e12287bc82eb05d432a4c0b8bce18da602c401066e2752351c1c10b3d186e30d86a2875710441d54bd58a961d4256bc10517a92b062038ad692872b044408ba8862702cc189494188c6250a03ac67300e90ce619c89409297137c4a54bf5840e328a5eac02717a92e6600e8b988f0b081c3c24bb7803a32425d5c43118252e160828c289707105c6334b2d842630124b4c1f71659117622e896896fb18b46794b7b83ee317a5b3cc2711112bd61048baa95af07145db4ac98812264a55ac463156929f62058b84947b162451e48c78432303a1c8c651118d0dd61c88374941710c457a49e988962b5a4d9c2f71591101e0e2840692ff07dc2668a0b1365255e02087f491af16b43f846018b5a211a2fec50b12f90ff62f98cee86bf282c63e432f9a0a1fd20cac5810bf6165c2fe859882cb11445b3845680b712342288ccd089d01261fe87ea8083016c0208d2900922c5c26f812111ce34f2090cb170bea19ac43f8d2909be252c0de86370c4a18fc0e086570caa09bc1af817902ca06542c4812080930104694804909be25fc33487531236034c066856907d60c02024c0410caa05d40248411117e252c300417593d2181430186690b0621fc0e081bd0b3e2f9431f404980b60104197865704a6239c6948175097613a4275887f123619ac15181bd0c6e0f3c3178049004e079c0f2808104a207cc00787d50fae235c3d2494b89d213ac43f891b0cd61e2e0de84b4865f0104694832f082222fc32b860104de13a4275887f03de246c25ac63f079e0fca197c0411a5222e402d87d119360cbc4f486050cd221fc32a81bd0382125c31f83590b3d0cbe6948175001e1e2c3f441758cd21804336891b0c16105c06686570caa0cbc25a8301092e255c1e883c902ea0d8a3c5c4bb09d621fc48d81ef0cd618dc1e782a30382185431781e502ee094c3d38d2314fa19e202dc0410cfe1a0c0f38cbb179e0b9c02d80f709be18c4334405b808234a44a280b90caa19fc34181e705960b9c07e805b0c920fd43c546038c0618144a5478b9172125c5bd8a710fd61e9c3de88d91425016e65d89450c0212e43c584e909d601241c5891b00120c0c616866a80830104477805a9027204c32a4a2f8fa21fe451787bd1832266405e405b80b62df432b82690082195424682ce96fb016c5be834d0082127432a84591026061e3fb81870fd1204e33f8683197618a44094b7d917e01025b5c7f916d61d443ea87db08e6061a416cad518350b3e0098ad512b1061e3f787f9099a31f43b9876b0eea1d0446787311242153c3f985110aee185c3d387d1119e19e467382cf07f621a437f882d030e25ba5b8c3a50b2d2bae0a38c6e924f16044e348b382822baa450c9b3124e231239bc6170e9e1df433c404180821fda1a6c8a1071d010602d8041069a22cc39b890700262b5460e8033920e004c56a8033145e1fa43f587bd0fce347c3c64ad5828e09b4520caeb139f05fc0bd81ed02c926362db8788916729cc33f890703ce04a417340c98ad2032425a434d8082016c4598737069a239c4acc7e7129f16dc3c6438f8b0217cc2cb859918420e3a1a6c8b30e6e1fac45c87d10fd21f9c3de87a7186601cc12a834c91f718242cb48b394e6251433f86550cae32ec3148495179e0b9c13780fd0f16192420c84170986002a020c0410fed22962c085f30b2e1664610814902822e0a450c5810be6165c2cc8c21028a04ec5c140418082125c32a47bb828222922fecc210587319456185e2808301043e8423588b60b0a020c5fd008209a410283ab046a228425942c3899a1fac3de87f907ee2c344a7404180b601042fe87e90fde1eec2c085f30b2e166418d8141181616042a282c28f772fb43f583f70fe6))) (q (ReplayFast.packedGroup 6 0x325425c434b87c231dc1a543e1926e1fa21a5c5550aa61fa43de87e70fe61e9c1f0896b021615dc02c8b9f084e0d2c2d541658a9e14140ba80ed0822308c5aa8a2318320b2c66c8c9f12aa193c22b81650426002c25c82f5015624cc2cb4211882208341358b1b0df2160c2c2800b016601ec108804d05b632dc5b38533195522d645a891f120125561e08c9f00fe193c0138101140123d60d1829c91b70f0441bc4b916b612ca3cdca4b0e8b048c128473386ca0be45a146f9841a0b645a745b18b621e6a373c0b3082201ec16c804d053601ae06b806a8c771e8c3e5897d11ea2672311c411089e114417d85c7878212e220cc2db00590ece0e282c88757266c33c435d8b8e1992189c74512d50c36399883684032c644be40ed81da1faa0b5c70d0d56108410081ff061903b61d583131802194411a890306260eac0768d2902d62d143cb87f1099a321c330876b119e1be42fe87f28627260c07642ab956e0a820b5c651046a03b4155890302d50aae1038589033e304c5f08623005a02c414f8cdf15d905ae0768651046a081c20c89ab038e289c328823501da081c1d58d29083219240b58d1513560aac5d081c701660bac0168b67111a0a6c1e6840703e218e2155c1c7040e13c408282ab17da0a8c257804f184e2bea0e3c0b30c92272c5ca84b882d7106432480ed0ca208d410381c7135602cc0b58a27033a12e41c08aba82d7194411a80ed040e0eac694841902d626ac059826d0cb611642c3831317420bac0168b6709ae336414d84bb12b6101c1f38505146a0a8c31c87e906ba2f5c0278c0a86bb19242b7822f02e201341b1806d07ee236c38a87130dce2112189c651046a03b410383ab1a5210640b589ab04da196c22c81c700522b84189849717e6273c577804f07da0d7415185f7184e0eca0b5c5870c92194411a800b02d60b644aa416b8c762e841368587040e00b45b3838502d62fcc5eb840718b61784144890082d718ec01680b30c920e1425c83cd174209b42c3820713de2bfc11985d318b618e40b588b493df18ec01680b3070a12e41e68b671742101c61f8639051205ac2de463b85b601dc480441981da34a41d58651046a081c4f78c131852306c0038419016630745d98029062601746168c030c7624340f88d37170930b61038c13183a00a4189804f17da2bbc118838105462bec25d8c0b180130a6328823501da304c10389ef1a5209b40e38c1b083230740148ae117da0c4c5f98aef009e0a8c2fb83811916309e25d87e91817260438687711815307605982eb005a2d9c14d840719512b861038029062608bc57f84f115c10c4e0598419009a28dc1894c1b8ca208d407682071355304e312819d17c1302e33287f6980702cc1038aed045a0e040268a3709712ece591814d03822bfa5cac38115d92b860598419040e2ecc66c84b905120e04656823293df0db44d5c95100150eae328823512060eaa4c2c53b19f90ff630389ee8757194411a80ed1356081c1d583fd15c2261432485830b0a327c0598b95111a18240a48b5505662e146248b66973b160c0054b95840e32940598a3717ea08b40264985840e2df44c280090282229c00d8c39056a02ac55d890d03320bac014838b17f926165be898516d12df600c8149114d2da6576801f01562fd2570c0ed0756194411a88b316d200744c286490b06196c24b8b4b064a0fb40a38ae1146a32940054b69840e2bb457782330292019c5fa49858c0e165c1d0898487fb194411a820704d222cc32d83fd0c92160c24b8b4b028e05242ca801115562adc64f8bf5194a2bb451a83ed06c52d2e5778b0f8c0e28821fec9cd06da105c00543ab8ca208d407689ab040e16041d583fd05d217cc53685990282052458784d715da007c61a82eb09e2002c20c805d06252c3e1c08985863e0eb44bbcafb001524de26687f68b4f16042fd89370b3103b63f587ef0ca208d4076897702ea1fa43fb87a71206116c30a83f70ff2142c30f86170fe616042f983fd05d229b42ee85df0dea00b4183871501be23f459d8441005e1c242d3886b03f21a9a4bbc651046a26143bf87ef12ee240c3fc44cf899e00b24cac88d034526163f480ed0e1a1e9c3f781750fee133446244cf8a761a0a086c4cf021a1552493c20d1309242e4ca836c8db3242c10a80b30db1248e1c38c9c921718b40ce8b7d0b0e168e1c385e481db194411a80ed0a1b2b6c27484eb0576246c33540ed8f4e1fdc3f589270ff21fa43f88651046a09dc3f7845b099a168c06189230a1a03b4485872e94c708341268b4b04a1168e1fb845b0672030c491897703a6168c16b4a41849a09441358160936b19ec33b82cb0c2a29222d1c50b07ee116c2d18a9492a3161c58749278ca208d4481c9e7197620b65ca882c91fb0e1c0cf800a905b279c32ecc030d0500ce01987a5008223f4291865d120e1f4c009882c91fb010429187dd0cba349a019c7a711fa010429285230066197624a83f10cba2b8c48148fd8f4e1fac47e87e90082149428289070ff20fdc3de88a183fa298a37ac4cd11aa23e44a88b3a846b08d43fa43b7828e2902174c581076d08d63e886f5114215c42b78041124e289c17487a71a521fa43f887eb046a09a410285bd11662e440b042358ae21fc42b787ef046a1fda493c0410a7214ec2bb88fd0ade) (q (ReplayFast.packedGroup 6 0x251429d85250ad2089c0f6802c8ad304a44a2853b197615a44f3802c8ad304a44a2852511822dfc47f455f8d9e164c2f241299976157c09484cf979e133a094c9030abe102c2b481291306133c173c2e70cfa03f425c8837000e002418189c08253157c2b485c90cae09bc26782e70cfa04a22e4c8c111fd15a633f86810a760b9a2afc55f118218a45e981d9044d157e20584db1a4214944ed84b0882f02c4170853b004e00a44c28545082e081c259830116aa23d22aec2eb0a89156e013800b042a15122a8c9ad0ced15164ca82a089ff206c462882888c3065c2fc85de8603288c180845d803622ea1c7c5c90f0219e2020c7e90fd61fbc3fc87a70f7a142c27f403381da00cc292804114e632ec44c434d866a2a52177c02d059f09ac37c423d87a20d82019c0ed11de03b451c8032840300441b4418786962bfc62040698efe1c5c03441758b162732034c7eb0f7a0fdc5544049842a24d2019c0ed0ca201a40248032819307c40d981bd053101a6034870280d70fdc35386d31a1901a6076806b0192148c2938069005a0b3c0ba896d03b2077c49486370c122aea0bac1750156019c4998bb7003e0fbc4a9892882eb081c48682a115da0754494406981da0324293852300d6004c56a802d03da24a40c384e1015605d4151834b042a1954034855f01b905d60768add00d60324293852300262b54016817503da24a40c380ab09c214141a682ef12da2f740b1817d02f2179c129812b027608f460684b706d60802177c0ed00d603240098ad50a4e148c016817503da24a40c380ab05de179c1c742018fd2190c22e81f50f5a1ed40398461040111763e187bf0f96117430b85c90d5e1c521c7c505069a2b7401681ed0caa195c2ae82530c7a078457b82a102f207cc095823c869b206c41487cf09fe1ee211ec7f70fd218ec1a6823d0f590d3627f87a685df07b431f82118aba19520bac5f30b0229b2064c06b01da2b740ba80c900560fac1758cd905de084426e84e118760d3416742ef87d608442708c3b126607bc1e742118ad2334c08784b301a62832064c0ed02ea03240358211059e00b417784dd09c230ec4bd834c85df2224177862302820524657800a85df2bb415a83ef15710b3e1378656842303b40648013005a07b4494818709c202ac180418783da24cc00f8163028a2bdc0bc40c985d217cc6108cdd12be0cac1f780c882eb03b456e8029004e19540ba82110c5e13842b089330c6905d61748217059e30844af8bfc80d703b456e88e7120e19541c781870a46149c2ad802d05b215141778175138a01aa2a2c9e9170505d610689cd05de160c059817515f5061e07688e715ba061c2a2802b07d606fc1ea80c909ba138461d89330c7e06ec2cf88a705f20caa2a2c0ed15ba061c6228cd905de02045c14175871622340ba43b791f621e42cb436d83ea2caa1a6c14919310bbe2268b9d13990b3e10b80b119b21e840054217804e00a44914211816232042598cc7184219245b841878162009c10682db14c60a844468cd9053630ec6578c73001623f408f8cc70b7a05d600d82c881db03b40868535102501ae10a80b3005a0134035834a824307b40ae817c821b0434020850501da10440908175030e2574108821704a60b3c2468a2f00da114c19887f914621dfc39c87f312261ef4162c1530f1908a64cc8a30842f267c1674211882216042f988a50c9e166424682290cb5061e0ba812101da234c136848d00260edc3814175824203b408680410a6e14cc13488b50892196a090c0ed021a0104299850502ea061c09088bf1296104433686690ea6246c06684b70716001c0048303042e27da0c3c7f90fee1fbc518877d11f22d7c63e4121824205d60ba80ed11ce22fc47f417581da04340208537093a05d4108818716d62fe20c3c26b0cb611640c342118b020d3417485f306da0c6c671410d85de03b4246810d0822143432d82c50aa2081c571864f0a8a1ccc19f833d038e0f846728b450b16141429b802d023a188c1518211180d188e1038b0901560d2a0e3c411040e193c0b2800b0166071c29b8b8f005a01342e3c22d06951516103848d082216042a2858307c2002c2998537016600b41a58aed04562c3a2a8c2c505de03b4246865b021a09ba226c585166d0d2e674829e858b03b4177848d0cb61434208820d163609a45d8855106961ccc672833f067a002c65b812705321e6c511844d09620b141c5839f13c90d2e10684110b0616141a54551841a03b4208816512a20d2e02d800b0dce32520edc63f0c6a076c0f842ef92b2043607688bf021901fe005807f13f9084610885510ed508463328663190617a45f7416584260bba086c7030ff203b40ba8211082205941a4848d11a60d2c1f085050a9e16343f7810d08e61fa2086c7830e621df447c877f0e1a1fbc3f487f70fe61e9c26686610cca04344b58059055a17ac1fd8427002e1bec18b43e18822113c2288623067e236a1a5c2e9127e0c6c573416581da05d4108801315aa1fbc3fd83e10cae05943bf877d0f061c3436b88f90e62171c282834a8ff711f423987fa86971ce4386834b0fdd171e1298175184612ec2e384590fd21ef43fb87a70cc207d402c85e71681171e20885c682cb03b41f081648b8f113c22881690b8d0f86208858105d217cc6108a6d1392) (ReplayFast.packedGroup 6 0x34019800d0a6a215c02486d90a0a08d40c681eb0fde1fac3e887f707ee01c42d680b50f4e0bc44bf40718fee1fbc26687eb0eba1d6c3b288d50de61cc4038898083d700343f440b58b5a194c2da825301690636024862d0a9901c653f87fe8093003401985350fd614d40068049046a215c282818d03d61fa40388a9f04a616b42da80b58fe21e340f681470f3605da038c75d0eb61d9405a86f30e621ffc3f988d507ee15dc0c187ef00e213342aa8089130101c601a81c90fc6080c038886a83d700340c68535009208d431487e907ee04a454f8cf510b504a63ae875b11f204a441c87df0f6a2a8c42541298aee1edc09481e9899a31f20c6c535001a012411a88570c5234a467a885b0ca61fcc00680491a521fa41fb875b02bf15dc3e88ce70f4d04a63d88ce70fb501263fa853500921faa047c5ad10410126094808f11ae012429d8539193e0ff45be821316d1023e006853b0fd2023c54f8bbd10b5023e00685050a6a215c3f48129069207243ae875b0eca2354379873109b21ffc3f7808f099a2cec2a98555072a0ee41f280e310dd023e04787f6828716cc40041298a6a00344f388790469023e16f808f15b502d63ad86f309b21faa024c62905be02cc024890d03aa2bb41f68639080e0e9457d408f90fe12ac44d400d912e00342928ad8801b003409487f4801b225c006832711ad0036094800d05d222a2006c08f001a225c205815f1736138c05a8327063210c40a1818d040a271c46d8d1d03d23184313858b095a17bc3a241e9912e102c31186870c7230bc1f4802c831b00340af8897016a04a44b18327097608f20a1c129040e2bb44148142816b057c5cd84e7011e02d449985cc816b0634047815f001a07a405a86290c4e277401640b5912e188c34382e5005a242c273840b07060fa45cd8b57016a002c1e881eb027a0d8c2168c37002107a6094896302be12ec138418d912e023c0af84e3173600340948963040e2bb44148375073206340168627040e2bb41cc802d07d207a461588db037618e20f4c749097610b41b4801103de18e42f381e904f21d720afc129112e057c0478cb11992102c00684b11206327c1db408f8252225c047815f864e22a2047c15f001a225c205808f09ce2e6c13e8933027e23ec2cf85830376002c1f0862707d218e21f0c6f9005909f604784bb02be00344b188970252102c13e85690d0e189c01683e1090a261a2b4c08f097609f40af812912c6003444b840b05ca00b44c983e18e921b5c3fa868b0e0909f64b1812904e3003411ec18d04e108561e884b883d70fa411e415f8252258c0068629011e12ec2738b9b02be188c0c68749041e24cc2cf812b028a30c425f8c7d0c861dc20c6c897090a0f820afc00d027318a416f8686811f204c006c8970a7214ec006802d0c52023c1e18139041601840af8b9b03d6236c31b415f86462f6c57d85690152007c0f588f5148d04e60948897001a023c09c815f09760c9c29a896304e1057e44b8327121504e629c853b001a00b444b808f06462f6c054801f03d604e41e186290ad20d6431e408f801a023c0af820b199201845cd88db0b99057e006808f0a7214ec016862902be139c5cd893303d618da0afc8970c52001c002840b02722a8402f8c5112660e2c2cf801d07da2efc0a5408f801a14d4205808f0416332403084ab009a242c51b408f801a023c25d853512c604a43a4890b041d023e29c800d0a7600b409c81290a6a102c006874912c62a84628836b1216023a09cc00712c602cc57d821505be0a6c22e838a801b220c44b827d06320c9c006853512c604a4314800b027212ec5cd81eb031a057c13841398a7214ec44b83230632002c1098bab041214d40948bdb0ef6069c5638b5d046604e413945cd8292167a13ec00d1962225c4818c9f126624aa047c7f10fea1b9c12e875d0eb623e435786dd0fe61fdc3e885e90ae625d42e687bd0fd609f404742718e92083e369875d03d31b9c3fa415f85c6057c0f4400d801a225c1938902834f0b8c0af820f04a100364418539112e102c4818c9f16f224ac2cd83fd11f611642f3893317362a8410e8ad3096e0e2c004814b0a722e6c2058aa1043a12dc1c580090252258c00681a70e661fd413887f68e6718a417188fc84e3216c63d876c801b07b410e804f025214d416f89250e660a7413881f303ba00343fa4903825222a247ec1ed191d23d60e281c3134d236e2038b9691531fc42d687f48d7b0b8c5e843d187a20bec41b439985be063a1bac2e10162223213cc8f90cc21fda047c279110d003637387650d7a1d7436a885b02ee05f4095800d0f7a08843d68073011d0c5618a88a906e9084e5768212872b0e641ca85528f6f1f8c67387b69177160447d45798af2301245acc6d050d2296367832d0bc20e9c0ea8638913316cc4024897825221e43fa41439856050c119482985ba20a243cc5b30fcd050e0a18272905308345e1888d0c52189c6594813881612cc10e8aa08f37057437347818b5a2102399c0ab01ae0d2c4414213842600b40cc889905311be605788368dcf097432946d78eba1b4e47c867d98961fda321c6d719da1f4231dc20718560acc0da829e8c470b8c34345c9841e225a2c9c58116f115a62058c510869157e24988d2844f1b3c2af85e0825304a465d88c10c42))))) (q (q (q (ReplayFast.packedGroup 6 0x32e0658207005606741a5829905b2079c1e08445046e08cc31481650c9e071c0a681c30b0e121c00e8a5100660e22314c649082610441d2c5df0bca0e941c441c78056081c0b2864f08a605340e18587038e00741c48a50888b081c1a5803f00ce10244d181650015032e1038445046208cc5918299053e03f4065802c888b081c13484451646067c11b88610c9e161c0058c5b007e0a6c3b0802d020a18a4356476180522d24175444585320a7c41680fd169200b2065c03f0196019c05b8409090e14cc68a8b868883110422285070ec1215e3248aed045a10d41d68436906f0b6453a4833933e004a416c29f053203f41754829917a03a227dc03309f608d4388481d8fd61e9c44287bc8e231fa447387ef0f4e1fb43de81f507f2296c38487110d4e1a741b682a30cd617d43028a70902f07d4189481389ce00ca02fc05f0015201e583888900151ffe51887f88f9f2c2c57e45bd840a09a45558027020205842de47b7925e108a3cdc19f19d51dde260877714051e16207840d0016192448b43918722209423588068f0316642cb81490652007a3bdc811189d070e0e1814c8c9b193456844818902205c23b88068d5b0414356474b887610e42048498814b029425b474591be28a2399c48f15251c1623c87e88d0b14ac3424093812602f237cc5b50f191bd655788bd15611b662a487f88daf170c251453f8a7e14f401641d38cee074c33d46d388ca155234ac46d0ca51a2e1b687bc89eb19b427a85ba80d71fac3c682190fe21fa4099806a8cc7305c34083db0d05190e1d784328c7b00ac175462988a212345814603886610d41d78854846b0adc3368603046a13940194603856e19ac33683b10c06081c00286230b76007c3c2803f1731188e00c80d9157908d615b866b0cda0ec43018207157e06e4456801f046a036408d8abc8c07081c15b866b0cda230c3838611019e30e40a08bf4855b17b415686628bfb13542fcc5eb0cc10e561ca842087c712f41fc83e28bd323442fe4401880215f40c14045889e114c29b8533078200b4022834a8b9b10dc1d687e08b171a643734563840a2e42087c2a3154d03562b1856b01aa043a2b4c7930869153620385870b31152600687ec8a87142c28387cf001a1f1229dc4910d2914e600c85008a6b28fc4294525903e209c260881c826304c40068278895b0b2c14c850c84f312b413c880c8a1b326c3e844cf87de076a256c27913e112ae3fb84c70fd108ee64d823a885b00ac0f844178a56158a1f2c9690fa10f864468b4d05350f463308665072602fc377406580ca287a1dcc9eb0fa10ede243840911ba22aa032c029020624e45d7403d881210dc032803d000e22ac63a8452873301cc2338aac8707052400f4379886e102417e437596a220cc41e84bd10310d7e2948bc4865f15fc0c1430582060b9a180c64b0c9a0c12173c543001a152213cc3f907ee2072138c5ad109d084e103823315de018c5bb4049883a00ca006c00d0066012209cc7bd0fe207f41094049809204e2132c5f90e9618da024c0490a4a25120f5c1490b3104e63fa8cbb027201242928265142a07ac01642658fe61fac1328139001a133c3f487d10f7a07f42bb825d1519099665d81391059096e16e8682849709943c641398092149412d824b02721fd212dc2e30d05092e50a81e70cfd04e63f9800d0092149409c87e90c521a140ec863d07e2092c23a845f0ff9092e3f586e70f7a0fdc3ae874f03fa2f2a09cc0490a4a04e2024c00d0066012211acc391611084e3f587f3110e15cc46c418d816220da047c6090c71012604780491129023e024894500920634047802d0d0607ae208810101fa0854466415f813e0454143408f809225140474129832e1782057c25704f1023e3fa87eb05ce096c02481eb04260034047818d07ee02bc0af8029025216b42da87f10f1a003411a814716aa2e34637412987ee04a20afc8570ca6094c46b8129040a22cc5e7824b12ae0932094cbe718fa1dac0af87f2815f07ac1fb82e704b601240478213001a215c3ae812911f22e2c057802904e212ec2668235013109c600688f91716081446a818d00922a044c486650cc21fbc313804f060e0a8c2f386f50d0e342413882330c92327c1238b55009a07c4054863907ce140a057c00d11f22e2c0c680490fde1bd432485830b0a20dc00580af00590b9e04787f684e309c43248c9f096612c405483791266173400f4271938e166c0a08c0c846b08141338b911a12192411a425b84260034047818d00922f0c16e820d0c4e00b420b80b105ce0a8418082b50236047c09388a71666099c3cc4213801a023c10987f30fd6215c3f483f711ae1fdc2bb87ef0f7a1f44266827103fa179c1978d2f06be096c18382f1828e167a109c2130fd50b9e05882e10535084e3de800d10ae023c0f582770fde1fdc3f98577099a097454f832f0eba07d446a88f90cca198453d8212811f023c0c680490d0622545e7427d836a068a047c7f5031a0124047850d05ce1e02047c18d009209f428682e7011d09f628681eb04fa15dc69488b915190b9e44a8d290c06192434182e70cfd09f6694885a84f307d454642718fee1ef40fe8b590fd508f62f98581111d08d65fd84b2842717ac3774203914e051400f418d809202d6314867e80e318844a340499106) (q (ReplayFast.packedGroup 6 0x1fd43248437064e21e232ec5850d3518ce190859c844b238c112408988fe141c55680890da516c60c3865c89f7287c688832d086d13ce06b829c892b132435242e5809625e2171c1e718790b7e33f8cf5030d082e32a848b0fd613cc10582e305ca00b447383eb0c4e06fa105c20b0fa213cc165867309161244098849508b20b7c36f804109f600343df898d02ce260c09c878885bf1ef410587d109e60b2c339848b092204c424a82df03fa060c2bb85b10e361b9427d42df85be13cc2f9858117fe061c4a244fb942609044c187a685bf1fc424a89e0841713cc16f82e1030e082a279c4fb09e516c64028a9d0f9513ce3e884f3092a124422c800d008216c4425882f100a205432b825315121ed44c18d128b6316c42458491092a18cc020849108b2003432b825304d20afa319c57700821f44339813108b2003431986c10d66195c35b82530f121e8c54e878e8f4701044c182be8f131f343e287c10f122a244c187a28d831f4445c81fd13061e22319c16712b116c624587ea89f7279c27d44658b622102221c52d130d09fe1d68af881c7279c4f186328183121c134803c806b141c260875d0eb61d9447c86f30e6219940d8871908ca0ffc22180c10da6060c25280e3006a1a8413f86c08c7f0fc431f47c393ce061c33f473f88ca1cfa3ddc69511a22b2a197c637079e18ba0ffc1ff065d1ece28e8b128f4b1e9407d80048f4b010c07d80068ec32894005475580f60eda388c97d0efe1c5c39c84471292244a34fc5631a1222cc34dc5830015155626084d58a0e1a7c55a445f953e1d7447c84d508be0e6c33040e58a2203942aa468b890a2de2050c07701420132318c0610c9d011620880448c4b1894452462d952e3152315c65100e908ee11c823a84130024104455b815a156a314c86118b9188e6068c1480b7218402d440f841a20da05bc40d151d018620680b68017018400540a7814e002a050c0a1001502b6056800a80f701ec00540b38166002a025c04b001502de207800a807f00fc0054047808e002a017c02f0015001e00380b68107001c0414005800a02da040c0050101184e25587ec8c1704ec0bb45bb82720d322dccae7127d15ce26087f68ac30e643f545438f0a18a227cc98f18d109663c682590f7913ce34186810c5a061a120c7eb0f1a1ef412087e689871d544d1800a817302e43e940a98152002a23ec00d06961e6c621445f88be0fdc4a68a9e86bf12241af44718c8a11c421140c78c96093c0918aaa8183030406386d288ef19b427c85ba8883102c5cd8433086a2f6c191885487c723ac41f413982721ef21c6c29f0696068a1acc52b0cfd097e3d3825f0f190d363f487e708ee0afa19ec7e912d61fba15fc7e90f4e16e43f642118c5618b4016420b912a00b203fc4130012001c4cf848d067a09ac2278453020601fa104c585098505be0278d08827309543d3411d95aa09b4419410d8a1225f205cc47d0fb501ae629881a808305bc15f85f5023a2b6c5d480410cae195412980b90272123451c806b0ce6335c0868358826700a4013862e80d7010408e8ba90cae0afc32a81391472123405c825315b617d40b7806b001a29c41c687ef0f4e1e343f487d10fda07dc09983e280d71ee4423884d0fca15cc035413594be17bc2b0410d841215cc3a887de8173010432a84930415010647382bf023a19b44eb8ba915b6182c0b7804107ea02e44608134817304745d480b904220434388404d809a002a108c0410caa122c248803304f1010615f811d15b6239c05c85f50caa195c129816f0082122c28684408083047433688e7017219545d482a3027212342498040827305bc38140b98caa116432b8253023a2ea456d88e711720afc48d866d01a6275c151860b0bea05bc00680b9042213cc4608a71026a0fd42a1834d02720b2c34187eb0a0a09121a6c7a50fae1f743ed87d90fa6141c1a645438f8e1f0c3df83350a86275209ac439159a2be409a4211842218c433f4211830e08444ef456197a613ee0c3868289e719cc05c8131117205bc53886470d661a7435b87e908820b2c341868b0a0a1eb44c787a2888304e43e8420994561eca08ec2bf0c1a22b443f816f0bea184c08e8711041102d601682e701690d661ac838d8f6601ac3ee43599a562994035c1f700d5082e0b788fe841305bc4ae41f3820a1a0203bc0770015047632a84590cae094c15f860d115a21fc0b785f50c26101c25d891b0c1609a411a898306b219cc05c8663026204741c682090416002c53881f30c8e1acc372869b0d6e1fbc3f5897117b21104183833106010d665388359091a23fa1acca5304f204740f986ab0efe1ffa08ecc390c46047459742c184da08ca15fc6690cd6036c32a82c1003e06f431f8561096a124c07682be8583036c00e84f309ee0ea40ed84fb13060b020b7c60506b2195c334866b01b606f400f83ad0752167c0b781da8d471f5440687c117ee09121acc6050c7e1954334866b0ac234d406d84b5003e0d6435146db96922d1c36d4611801216143dd42bf8cd2244433541a58412069215ec611057a0afc38388810cd11846335866d0c22220202ec05d00151ab630881ea830f14bc0c3463d87b60b9a0c3c531005904960c3834b024a2b92314c4930b251116014863c838f081c14f41c38c9205362ef83d50bc5) (ReplayFast.packedGroup 6 0x19941ce805109290566250802480eb23e4593802f0dd207dc0c180750b8a330a096c02f0fe9025e36a82a913a200bc13187f480a323e4154866509922c9c1ce86e903ee014404b40e18356330a04bc1170305015604b88f905521994593839d0bce003437481f70fda060c2b7815900aa1fcc2ef818101c233e414140e183ee0aa4374802311f22c9c2f38097005e1fd40ac8665073a00343f6818300aa1fcc070865f0c2612ec29781870a6231645a389b300c204b202ac57f0bda01520acc62101eb1d3c3f9409791f20aa433284bb00460034374865f03ee184c3f683ff09421fac142852b090623a416584170ace1a141f580f511c1008e2a4800d005e23e41548665149e008c3b38263055223e433284c9164e0e742f386e90daa07dc458812b035e1a9402886cb030501563748a870b8a025a028c4a1080a04545bd4023801a163447c802f00a220c44158b27191218841548665004612ec2f386e903ee038434082cb198606042ef864900aa2d2436d89b3025b231c43240e18bc206044d48282812f025c143405191f20aa446587ee805f00bc02888f9164e322437481590bce0aa433284bb01c1045e0d78bcd022d015602a867e81c3082c46089450c421a041658105198606042f0822707a62b7c05a40558d020b2c0828cc305ce06041e985e0805f00bc3fc4051805e014400687f880a31fb4154802f0caa038410580510daa197c0fb805506ea130424387c7103e0ffc12a8183116215bc0958577077a28ca070c8f911aa197c41a847d0922122c40d84c709fd014632a802f11f20aa432f8051106a11f455384911035014610588e70cae094c3f786d5116204ac35a81f70caa116447c82a90cbe086413b878d03721fcc15f86670bd6121c09680510fd61004548402f805e23240ac402f8fde056437488f90552197c0fb84d3164e19942f3839d097600bc2c680e1025606bc2cf86b50d521b243a88167026e06e408a86bb17b5038601788f90552199425d88cb02b21b540fb89d10446013c07087ed04a623cc484821908162a8421a832108b204e43f587e7152e142c097c3350e2103860178159055207dc2c688f90cca2c9c1ce84d311961ba43a380e1059a1fb43f982e90642102c28d87bc805f1fc447c82a911961fb447c8b2719120aa433284bb0bce056436a81f704ee102c073802f0446013c21c87e1086a124c19686cf0c4a313400d801d095e29f415383db162a0684113402f91f22c9c2f382a90cca12ec073815908161a3c2df839d09a6232c37481f7025e163c35486930da21b1463580950966141428e87bd061600bc04f802105a2062c661451d859a228466180390356008404f451b8b022a620acc0330daa0aa40fb851b101e056430c87c511ce1e5228dc7e911f20aa455341178b1e045a1c6c327091e10dc21d864909760e342ce43c19736329c44683c11155145e18c8513963e10da27dc0b3053d1366573829e89af303431183c3096d086e10d8470898723e415744af854e0b9c2584477895e2e8c23b44af90fa19a223ec5350cca214a052cc0d01b6035c0528387009911ae26d80b10a4e2592199c0090b120cca22dc1c101ae007a20cc7250ced0c46387845b060e154c18884d8864b16042ba85fb0586165c4d98325063600ac561833286f308341bc8369043a0fa41f0840f083110fe573864e88270c842dc43e58812121c5d78453020613ea1c6c5e70ccd09fe4e6820d134601840cf8333038609fa1b6c2070986067c43d879a8667177c2f183d5071109fe22e8243996e0a6211dc1f50d4d088620484870fc209fc21b41b98ae61fb20c9c20d12a2102c4e6830b100e02cc20784b70bfe00b45c284ae82ef122c2098b6508a614b4688415985520db20a9c02b02b22cb2074c46b01d1054610e83e081231e9c2c285830c9210cc21b8757009e00fc09c80910b3e192c2f3840707621c1c00f87f703720a7c1f2409181221fd42c185850c9210dc09c803f086612ec3ab87a70b02192c095865b04de051445687f705921ae41c687d0812319243de865102a21e9c42c81f50b6a16cc3c687e7064e2a4c21b8757009e24cc2cf812b028a088427686d50fde1d7404841518cba1a6a09ec5070a161b62065c5130a2e1ac2022c0330926011447887bc808b00cc249800d0ff2102c11c81510efe1b8439c813d0fd6157c12c878d02a608ec3e882070c9e196c42b80450662244c3f985930195054600687f909ae00ca09ec00d0ff200cc3708717027a34843f7850b02a2119c522898f0abe08e43c6825902a610fa09ec717047200343fc8033027a12ec21884db09ca1fbc3fb850b02a20c9c18c87f1034a135c3be88f90cca0a8c1608a8a82a31adc3f3413d8e721c5c370800d0ff200cc09e80730a0a142c28d851d0fde2b643f3833508d60ccc4b986410c8a100c0ab82430cea16aa09ec71708fa1b8411c840b001a1fe403986b70fce0c8c2498319003e10d40d2800b032604f43e886b318f22db4118825902a206f40bb46b7866a11ac522447d881600343fc806309ce10d429d845909261fbc68c87e68327081c11c840b001a1adc5768193015611f414d4193840e08e4576801f15ea064c3c68259095a01cc65e46b786460ca438144d78816153c518867b136a0b2c26b83810bee138c25b80e701651ace1298c788d37))) (q (ReplayFast.packedGroup 6 0x1a43d3867b136a081c16584ad0536065c0338abc804322fc3f7811d0ff2107401987ed0a1213340af87a7044601a451886770cf6153c103861505960ba42f98581004227b4523819d03e1088e20e87f900661fb4284865b044609843f54223946219ec2a789b5040e0b2c17486b5127e0c6c115804b053504763f7841d00661fb4111811d0fe215c41fc84cd102e1ef2111c41d00661e9c3f787f90fda142426688d3091a1ef412a87ea823b057c3f787f9083a13343de87a708e600cc08e8279027a088c3f5415f8b1a1fbc3fc841d099a03b43f683f90a120cf43de847300b21c2438681f50f9e233c37b8771062619dc2e0815e88d70864234c7ef099a04f440e439d80661fb212dc39d04b510b602087f684c31dfc13087828777286c0cb80b30bc2103c1c2802c84f70eec214827a883f029c026441984160e7419f4417804e0b842a244058b0626f21ccc64b0731100606687a487d700cc20588908733160c0598cda867f1a0c33f82e10c4e02d20ddc649086905f61f6836882f705ec0dd817c80b7124c10689a3081218b4185833f00b601ec2a3802705b60e62130c70d0e2e09821e8c6ef0cc901960328ade877b10242438adf0eae140209dc5810be616642cb813b06422b9c31843b78e462d8a1cec2dd10462ef4081839981fe298a1c6c02b004e0b9a032c7e100ca0eda155c2ab12010df654b807b15550d9600585bd16e50bf6193836506d20f2c58082fd16f10c96103819f0c610c0e535854681830c0c19080c08607102406085c90ea90a9e27b878b1159085e0308438842b14f456441c5803a14e20c7cc49031d06360ed84b5085a0fca052c329014905ce19383b1075205cc54d413f812e2b5209bc0b309ad039e0a3826716950296303859e8107102c01380b1014a00240e28083040e151408284b90606193a041c1c5014a0024058840b01061394153896509ae0df419282bb0c1a19ba041c1c5014a002407380b10816020c2828137031a1df447c813f09ae10ca09fc4bb0cf904de0528009038a02c40138083020a1514325813f041e00a42058493026e0a9c2158cb8826f07140528029081612a44ed81368107009c05881c5027e083c00687f908d6039c052840b12ca12e425d84e70606273404187f718961dac088810705961de20c6c00d0319083e2058c95042a2eba09fc1c501ce02940588027081604fc64a89650972085425d8303139a009c64a89bb08b2083a0e2c0a50816085c1c38587054e2e6c0cb8c47038a29aa09fc0a5001202c4013813f041a0b6c2a2413f801a11ac07380a5081604f43fb87f5181e04fc0c6c54f0ff104fe3bf877d0d3223e43298c4b08b2217c25d8054826f10e41928019163d029605880a512ca2b9c65f800d027e065c09b81bd080e102c25c864f0bae18da052c13f15ce102c0828103194e0294153413f88162b9c014818d020a02c4150855b024e193a073c40b027e039c18840a581620a6c44683810f42029400f40e7871a17cc43a80e7032e2e6a1c6c3210b06002409f80b1004e151410388fb197e0c96004802708162e6c0d182a7087229ac1be82bb16990c4622685b90ab50b4620583210b722f6a09fc0b1020a32fc205831105a202c40828cbf0202102c61783210be62b9c09f804c862302c40828965197e102c21882d1805223ec45d858303190a1e2c1858509f501e603c804c850b20ec4128bf10a0e003441842618e620c42111c7ed131e1c5c3f7826104450a0e13087a684ab0ffc039846704aa2ab2130c1f507fe299c1cc82610e2a15c447c871902bd09861ff81830e2a0e6212ac71704471c843b8877f094a128c51483d081d31eb43d780e90f510116022813d8fde04f43f5421f95e20e8c19941eb8d020a8407f863c836f17941e983a4835f1e9422940398a5200e20d5c59b0b3e192c2c285831266017411b41a18b06271a0c5c4850ab106160a388af0b3d059e2c085f305d218d41f589b30bb9057e2608a030cca128c25281b1072602fc3a3415988d21ff423a880c826f009c0148243105904b60198418822f121419387850ead0456324886101c304642cc40c58f86279c31385b0813f1e14549409784ce1a7a03acb25152d015618c843280a315d402886ad0bf6165c1618325074230844568cd480a3169c0c24025836e2202010c58103d5000602a8025000200bc542400180ea01440b38055004a025c37488f9055207dc41f88cb164e19940d7839d0d26045c3628183013e00840008115116901d602a8025005e21441318055004a1b5415481f7043e025c09588f9005e2144612804f00b2206c1c6860080a30154012802f10a21b5447c82a9018a1992012c051025a23e415486650daa08645ea8a550ea201d40124051825a23e415486650daa059c02880c584c60312028c8f9164e0aa4332839d012e06bc37481f70d26045c3628183013e0b4402880210002057a04fc8f90552199404b86e9198624f408a84a1004100e6296802c8043025c47c8b27035e0aa4332839d0d521b4435286c70d261b1437481f7026e25d46358039013e008407580e0804b03140fb809711f20aa43328b27073a045c0c181af0a961b5410f841f00a2009203ac09711f22c9c0d782a90cca0e7437486d503ee1d0c3158261127a087c062874700ea107c0ac4051812e23e459381af0552) (q (ReplayFast.packedGroup 6 0x19bc49d81971159073e0e782d6825b074c09641f3897610cc1ba41eb93fe1e8407f81e3819a00120e8c0ff082d03561f8848901a904ce57683290b3a0504117821680ab018402a8132837f182454d41b5801609d20c9c20d048605e620082a082d707d40e8416787e218d20afc4010531055e241852b11d2228c227414f8d0622542f7411d85ba0834313863d060a03fc08e414b802a1fda09cc21d08b60a7a099c061086610d4191805f003d04b63b2873101ca248416b40358eba1c6447c84c114061b5c01a408d8e5e1dc43bf898b0aa61984332808d072e1bba08ecad716220942085c25304ba158c12541058b0a192c391814b050e0712008c327091e0fc407a8369028a004207ac327091e0fc4276809f040103be1b784c5094503963b287310eb6233c07240eb890a2f8a061c151086a030c21b40c9828a2a6a03fc07f15ce24c42a181650192078c22289d3005a2e840f6819d01d6053c56081790c720d5c1ad8629086d03ae27d834b0606010c22840c98812054421a84370782030e1d68501019e222a048c409064e024434540bf802a23043f440b789a217e204ec0150fd22304017c0150fd201a410c87e70caa11642438013027a1fac19a809d0ff202dc3f680bf0fa2003c01787150efa111c518867b18ae153c036826b059618540908b21049a2a5c1c38518817f027403480b70fda1fe43f380150fd2195424387eb066a04f422c80bf0d6e1ef4043820d0fe61c44135894e817f086438d87170dca1dfc30e897d0cee1fcc04387bd027207d407786e30af216a40ab840313a902de04e87f900d200543f48655090e1fac09e84590fce1fbc10c83ff156a1554141894106721c5438b810b005e1dfc0e982d6813b00543f48655090e1fac034813d0fce1fbc10c800d0fda0ffc55a809d0e2a1fc401187d10cae10643de826f03ea04ec07a409d8ae200343f687eb07fe0cd42318a9513aa1ef40fb825b0fa1021e1068083081605945d081931346204c1dd8b9a80d32324019404b833e27fc22e83328093124426d8d2108160b4405b844d016500ce3f48015883a005410587f900661fb41fc84c700d2195422c848b00922c34096861502ce153c28a8a768093012400a8069120e195c20e804b0c2219544c1820b0c92192c2c08583010e02fc06180c9013a171c026409d80ce029c499809d070630aa064c02d05d6157406480a712660f3a061c027026606fc1f78be515da20b405681ab036a2fd205fc0150416012432a848b120e107401987ed07f2260c02580be810f01a42c0864b002a082c02486550916241c20e804b0c2200cc3f683f91306021c04280270202151405fc50d0481027600e84ce80d3012c4e18049802a23bc04e80490fda005410580690ff1027600a88ef0472239c024804b04be1e1c3f684c707f2005410587f9013a1fac28a88c500421c2204ec04b083a197c13b834c80d31e9c26387eb05aa1ef2025ca39002b01a400a8983013a22fc008804b040e0cfc4f380bf09e2041457682b30d0207ac1f681db0c42068c1d78009146a0d8a025c015013a22fc09e841d17da012c00687ed07f21f4406189450c4202d633181f30169030e3f587bd0fe615dc12240bf93ce0cfc05a863d07d206fa04ec06913062562034c06900960054006841d0cbe038c45f85ba80d311a4025c65704d219541298015083a1164006865f04b60afa023c20d0cf619dc165861516c229242f982e90b0224fc2ef8863009606740238a62802b10741ce87ef0ff213341fc850900d209dc00a88cf0dee19ec33b81d313f6128c25283bf01360a0443486a705e615ec3464015802a1fbc26687090ed6199463e82a3040a0272034c7ef0ff214241fc8015047213343e88021041a1c243b58665054601a43d3809d84d208cc02787b680d31fbc266841d0e120fe419e4021919e1bdc33d867703a6128c25280eb077e0b5a00ac41d002a0e7200bc307167100563f784cd0ff201a43be88f90cc214241fc871909460e4c33281b1094a02fc3c187310042163400a82ed002e1bec18b846f069e2cd200ac0690efe1c343f783f9002a107426687fb084101a63f787f90a120fe40108015099a01a404e8421060e0ba42a7409d883a1fea034c7f90a120fe426687090e1a1bdc3b886610cca06c425280bf09460e4c33d867703a603ac1df88768043005402487ed0f921fbc3fc850907f21334010877f0efa23e438c86611896199425184a5072616fc05f81b10e8e1aa42b886f10d5622840fa82b080431fbc3fc850907f2133433d867714520b2c30a87d100421c2438686f70ee2128c2528661013a312a010c7f90fde142451487d10cee185433d82cb07f2133401080690e421dc425184a50cc20276332836b012a179c15189b080d31fbc26687f90a1219dc01085bf1422074c1fc8069100611bc1878b29084221a418486ff0e3a0ddc25187770e0217c43ba81b10cc901a6508850903a60fe420e857116521ac43fd816a8043343c1b88a6e802b1fbc3fc841d00661fb428488bf0042005451687eb01861fc200ac0210fde1fe420e80330fda14241fc8349099a1f4403487710ed61dd446786f70e6219dc33d81d30fe2128c25283bf01d615c443486ab0d8600dc04e8015017609ec2ab4069883a00cc3f687ef0ff22a9c1518021099a312c45f850908d6) (ReplayFast.packedGroup 6 0x2324280405b837610e424982268093008402482950526268c0638061016600fc05380fd00b6286c2f080cf071226cc1d18438819f11141e9867e818f012414a816508160a4c4d1858901fa008402d83a5036e251422240c1833e101c10f404980820124043c7f7010b02743d3407780c20214025c4870b99012602487ed046a1fdc10389a305960084025864907ea018420483250f360a8c57682b506da185444f805b005203dc17087f90cf21df447c871900ee087c578813306d60e841cf807f027a128c2608347061a124c1b0407f8922159203bc92d0fed012e10389a30042059464989bf0ec20134080804b00b601dc0cb8289157901de0e385e117262bb202dc21112d9012e2ed81c715da0e8c1d0843880930084006808305d601240ef81c715da0e0453e4049810600341658021088a0bac4b6804b12ca232420584770106003401082e700ca121c024404b801a1fe420584770fee008425d84db17361cac09282a3080e1994528876b0952233c33d813d090e113c0b4804980fe09bc484402184c200840438049018e016a024c0c700ee008410682610816193c02480c10096160c2c280b30a8a0e341cc404b8042003402087f704c20124106840b0c9e012c063807704d203042c1858501661fe404182cb05b2091c3bc802d009a1dac2ff843100be12ec49986650b3e0a8c08240c780ee2ec4134802100820834130840b0c9e124c22080190a2e031c2c285590166054417e82d9041d031e067802100821fdc006807704c209a424984410032031c598853b041a102c32781bb0976312c3b98741024e048c0898c890352012c2b787f9010609dc1508ca704a20a6455b82a3037a2b243cb8cb5005a18540e485510a22143c43486cd0312172c23240cf804201043fb800d00ee09841348493088200640638b310a760834205864f037612ec625876b119e2ec43fc82cb196e091c5268451027a19ea063c07704d2098424980210816110400c851702e901de130890904c20084106840b0c9e1964025805b0b0a160c063865b18b601dc215813680ef008410682610816193c2c285830166012c020843909c6139c5cd863b1266167c650810480b723fc025c02100821fdc00687f904c208345d6826b00960b2c32d88f300261164248813d0ef21dac02d84bb17361fac0f787f302fe259c0a280cf1005016e02582cb04c22eb4135802111e6196c248800d0ff2083404182ef0026016c3bc87350816193c493812300821fdc09e8459076a15bc24e841d0bfe02ac059828b0b06097c6448c6f025601dc2d78821019f04bc42040779a1e200c402838f062a164202dc249156e05ec660404b859e09ac010820d04c2102c3278083164209342a280b305fe304455b40478766012a010c25b004100f608f817914090086216804700d21fe43f6826104ee00f4010848712621e5c28487ed0ff232245e3877d0cee2e243f987ed09821fe44b3876b119e25f2021c269121100863f6813d19121fe411c82750ed6233c33b802107c500f602380690cbe098410689a301d2050413f858900b6117401e83230d9e0e9c3aa8541068601dc14c829b033a010c520407785b60b64067403d80b60984074865f028209fc324820d134601a410980770866030c01e83a907460b6c16c85410686033a03bc65f00d203a4109805b08ba09840a0827f0b12192410689a3090e15041a18077087208740a8840f053e0b6c01685db0bb2070a03bc261090e007410689a307520e8c03b812904d6076a094c20d11ce2aaa03bcab700ee103c067cba107ba00b202dc26101d2197c0a0827f0b12192410689a300d21fe43f6805b027a04a4109875908b2063400981390872140406780db009a0a6c03682cb0dea19ec140881e8273098410689a300be316c00f8aab032e07bc09c817e831b098410689a304d612d40c681bd038a065c14f803f0871084e130890909262ec41bc412984c203a432f814104fe192410689a3008e01a41968909175a124c5d880c305b60b645d0802d07d20d9c31c8b75025207c202dc261041a268c034865f00b61d541de4141808e098410689a30cbe01a43f685e70bee286c13a876b119e050402d8acd07790506130820d13461fe409e89b50cf618c405382cb0ba60a82074c04704c209a4484814101d217dc57682128283098410689a300d219242c487611a2a0884160854106862bb40a0807705de2e841bd81c387ce0f720a0c20d12020a2c02640e984c208343278325038632dc0c98900808f197c130820d008e17cc2c0827f0c62050435a40478cbe01a43fc87ed04c203a4023883910020a0c22c8487027a207c414897c850724c468b40e9864e24242498bb105fa27941f683bc808f1fe43f6850904c203a404b826b11e6011a074c26101d2121c478802f805e1e9a074c7f90fda1424130820d01d209a447888b308b20184555806d06ca2adc11982b515da24cc194843907520a0433b867b0c2a0b2c31c82ab03aa1512140c77f0e2e2ab43f540e98ff21fb42848047805e011c45e80e884f71dc438b8ab10fd5008626087eb07fe008213aca030fdd0986020803380661fda12fc009081a18c417c8255963e10e2122c37306de21ca121ca070bc6177c41683d5048509062f98581125608be2ee8b6f0c69088e32e85951909085e2c186328403)))) (q (q (ReplayFast.packedGroup 6 0x83400682dd007a2ccc129811300da00dc329875d0eb623e435786f3008a149402140458c2a01b400687ed14ae2ab441c8043093e15dc2e740438cca0a8c492862701f600b201bc005001a1fb44248825149e0a1441d83ff14ae1c5438b8719178e129425185ed0b86060c4c580370489010600287488067040c29f8080805f26bc01782dd041a00cc0208043084a1512021c00d0f4a006406688e50e3d010616e820d04a2189c57b4033805e0b74106800d006600fe14c81e3054100ce01781e1177500be014802f020633fc5e1402f85ba0834128802f17862b5c07f8b10805f001410682dd04a2213c017855b02b606b2017c029041a00240e88cfe804321140028270802b19241718d00800b01043fb8085000a005402089190065001600a8005002600bc469804b092d00564ac8005800a1fb40238020800b005401780050fa2003407687f90abe242412982690f7a14340fe87f30c2e0b141d540218042010c1304021893a00540178005007e09b42af88d3133e116413c8a5d0d45005613080150abe008200ac041008a241c00a4045934a004c022804b827e1c0a022c7f7005e04f43fc8219009601141f587ed09821fac3f38467156a1c5c04640458ff2001412c82290089012e01787ee808b00143e887bd017a01cc3f54015841600144a28621016a2d2412086810812121c29f81df03b2089c02b8757143500160028041013a1fda002c03f000a10b400a87e90922234c3d3403f885a00543f480218f1a16dc46087e6800b00fc09e800500421ef43f587a70096003402287f90fce153c3bf87170d6d012e3f780050fe600fc3f580410fee04f413b87ed03720ffc02587e7156a118c26a871511f21c645e384a50bd602ec1e8404b808202fc3fb4049823609f2023c041029500fe4d28260805f01a4216400580821fdc00a80050fd1006e3f484bd0fdd001623b8049005e0184205803f009200bc03089ff0f42033450d8049005e0184023801b027a102c3f687a1012a0fd40108af106d6129c3908717000a116424984f90fd50016024802f00c21e842058af113fe033400280291366030421d822d0cb5011e024802f00c21e8420589ff019a001407980c103d612442b3403f8f4227fc0668046805f00bc0b2803f009602b45d0404b807e01244d18587052e01342f182f700962b3c0e6404b807e268c14b8587009a178c17b837f02ca012c103805504aa11dc2804055807e268c14b8587009a178c17b82070922144a026ca1b005e00fc0518ba08097020c43a403f809200bc03289a3040e11dc043401b805e0124010840902ca00fc00d80a700c9006e20484870eae006c03b403f809a10240b2802f0092015400f804b007e016c032cae7134210fa02dc40900aa007c02589a3040e2c7a01fc03f1346161c1bf8c8c80ab01342048165090e01240cb805508661f84074864b15ce0bdc623405580921024243804d00aa0ae40cb801d0042016c446864b15ce311c43a82fb02ee140202dc0490812121c02680550572065c00e8165051e033c0634055832e0a6414e864b15ce311c43a82fb035d01362048487005e01242e88ac1053a286c00c8acf0c0500be02480211492018402d8197009a192c573802f090e0154032801f0eae01de18c832105ea0f92032c3b10c8501562ee886306fe1d5c00f402f80b601341468207009200bc1008086805f11dc0268ae700ca0bd401780491492018402a8077086501560268ae700ca0bd402d802f0c9601245248083032e0184276805500ef124c1a2406580b617542f3804d052e0a3457380491492020c0cb8301063a007c02087f700ca10ac32a40658fda195422c8491085e04f406e810904ea1dd4398891d0fdd00be032804d15ce081c02d819700922924030807706760bd421c88ad005e1fda03bc05b0baa01245248083085a232434087f90fda179c2a083dd04ea0f7c3ba86550e62116459a87ee80cb010402d85d5009a2b9c0248a49010601843fb85e70c961fb451d80d901a201dc03287ea80ef0c04217865480cb0cc417a83d7079610cc343807f08b21fe45078a0904e90156219875907620e8c2ee404d809229243188021009a268c02d819700ee0154032834300c210d462d805f127e10cc57c83a701fa176c041819d11921a042a0811107ba041c0164077809229242498061127e1c0a026c04901fa0a6c1518a4900c2268c02d80830fda065c25d80db115a13b400f87f7075a01dc080804d009610dc036830508b21a1c3fc827b0cc9040602d80491492065c45680fd00c2268c08040778092292402d8197115a03f414d80db003e01844d18021005201dc080c76107c101de0308077009903f602d8049149218c42ed80611346020c0ce8197014e00fc056801f005a012c08084ed075a0ea421b849301f904060248a490c6201844d1803f00b6065c053801f00960674056802d0bb6020c0dd84390922124c1d380fd86860f743408540810706740cb8083176a2e6c01683d30bfe25dc14b895080b70124524805b019e192c2d18ae6819f268c05982a080b70124524805b019e03a64d1803f0541033e02d8049040e2b9c58f821d09e5016e067805b07620e8c2f0405b8092033c567805a819f01245248061086a10e42498413044d016e00f84610092007c52480610c96160450c805b018f) (q (ReplayFast.packedGroup 6 0x1814026864b152e165c18f84050406033c076404d811a05ac30281110176172432785830096105402680a901d2015431c81ef13b2007c066866e804705ac046802501a608144e3804b0046141403f854f0efe1a643298253049605741274023811a271c02585c90c0a115c228802302ee0d4c07a859f04560524050866e829b00940a6805b02c905360b5813702ee1be209bc7f90c2e04dc0ab83b8826f02ec0b5410781a61fa2079c0cd026d02ee5d28107019e1c1a012c0190176235c2fa80248177235c56e8605128616d42d9878d0fce18fc0f781ed07e2059c440862f0ce20f6c67089d8804b19a405d89430bea2b742c088c30cd200943a980f31101009658b802509e903ce0e0814d0bc6153407940c3919e3062058c0b1018603aa0bcc08d017e2734025845082ef342457580d70e0e06120bac03d0ca505ce04680bf089d02be1fb86790f6602bc0e74171818600b20b6c0a901d5034e0b580d3113a26e430288ad03822a6a069c0d302d622744dc8605054d05ae46b801880eb0c2c03a864e82af162c3bf40ef812a03bc0a5c14b01622e82069c0d30e06181456240d389de123c06940f98812055a069c3f101f215b4069866c82cb1fbc3f585e90ca50586638854e808301043de87ef0ca626442b0415f8eb6233c0a8415381de0f0c07541518fde053e284854e822f025c46b40c9822e24cc54d80c9003e05f40b88d34829702ac0a18a3d0165050e04e85870bb90506000886c827f192c2c380b3053d04f62ee8461012a007a091c0870206041409141398412024209bc09501d904ce05580ee825f02b4043873282531f3400387e2824f0cdc3444125820a2184229804b13f201ea091c0b301d5047e34182df0c4e17ba08cc9050231047605a80bd003d046e169842882332df41f881da822b0bec1e34005952e001463f4113846608dc0a38032822303ac02b80cf019a10141c58d0b003e0f24084c1ef011d041e5d2866b019a0aea082c5850f55040e2c189b68203051c48282230b3d028606780a081ff053c08e89ae8017085c00540f583420df2063c459005200dc37680408143033400f4049846208cc03381c70696012203fc0c7014200b2018c14f104614fa008c011037e03d2001c57f0afa235438c8981131201fc4498031000500d61ff875d006a17ac5e340fd893a140207dc49d09f903ce24e838881df12dc3f640ed89621fb2075c4b30fd903a663187ec816702cc3f640a981521fb2070c4e30fd9037627387ec819f13ac3f640ab81561fb2058c0b10fd9033627487ec818f14dc3f640c38a4e1fb2060c5230fd902fe29087ec817b13843f640bb89be1fb205ac4dd0fd902b626d87ec81470e143f640a18a661fb204ec3870fd902561c087ec812330343f6408d88221fb2043c40b0fd9021612b816a81071214048408182e6027a03fc3f901dd01f654b80a080ef10f407540518b020142038c4090d15009e013815280db099c2b140698812062a017c143005d00ae67b802a80b7098c3d3405789721fb202ac3d915ee18bc0f38250809b115c1e583550681012e2c1858500f5001600281b4808f00143a54045800a0e42021c005090100fe00284be807b00144fa4037800a1dba019c00504e500be002883a805700144274023800a126a006c8f9001a1fb463d88cb0fb6008c3d84029800a1dea00ec0050fea007446b4021800a09743fa401d8b0218842f985dd001a01c41cf83c9080a0e22003c00905ba08340068021004e007412881a703ba0a6415082e5019a001a00ec0210056002416e800d032607740f0819916662f0c129802900f621844e684490a560be400c81f30fee312c3b88699003900a6010800d00560b740c981e1178603141c64021800a083416e8021001a00a401b81270c9e00bc0048a61041a003416e8021005200dc093864f005e00243cc402f805e00cc492402f85ba2c844f48bc30c2a094c106800d007a00dc093818102360024151802f00fa106c01f87930fee3224236876c807f001442788490e7a210a019c2dd13d22f0c106800d007a00dc093811b01f600be3138b2c80531514021815e8043031410682dd049a094c004800d0fda008464482750ee21a6400c801d8ca616b43b44019800a1fd2004c033041a0b741288009140a1c7c0ee8a170346007400c81b3041a0b741288161040619242c18311005a189c5e183cd0c71002610682dd00660944004811f03ba0a442a24009841a0b7415080cd00660944017800d12660114023804b02c214fc0048119007e167c014811508ae11441a98340809700bc0198045019a24cc062820d05ba0934128802b034e07940eb8861009a18e42cf83a700960fcc1a88452809b08ac1db404b874e291c1f94047818a083416e8251008e05840f2838d1785011e10682dd04a216140704045800a033449980c5012a0a8c10682dd049a094400686bd04ce056c0b6859f05920c1c0228749008e018406484990185011e00687ed0ce62d4409886650ee21dac38686f70842297425240458a7e21842288bc308ae0d4c313893880670b74106800d006605e414c403380660b74106800d008607845e187c3071a01ec22585831399010e2a281a300321e92019c2dd041a003401b8199006500de5ef803e806706040628033178600dc03e8bba806f00bc0198bc30082) (ReplayFast.packedGroup 6 0x194a017c019001e05ac0088c25001e05ac017801100be01962da85b30f1d017e0568087002203b402286530eb6233c09d8065126602ac02f80ea80cb02b404380b1024614140608677005a18540b1402f801e01940b58011008a194c3d3802f00910196076800e80c324cc068856680b30114329802f8eba00045e5400f80321fe43f7800f00c200a43f480490ca605ac2c6875f0f4e1d7447c84cd0cca06c43ad88cf0eca1cc449080e511aa1abc13b84c3043601643f98c190aee185c086802e80b31d7446a85bf0e8e0e6c02c842680c31fbc01486530eba23e43d3804703d20122023c0db00021f5201dc96102aa244a017c74f005e00ec16b83fb0dfa072c4b7400f801e006201dc4d3016e03fa017c75d0eb623e446784d3008d003e0178a83005e003c0b58b8100ca1d34329875b0132233c662803b00c216844da4065805e0264017800f170205ac032847f0ca50196204875b119e00ec43c8409064e121403487570f3a114402fc5050a9d00ee12086150cee19e428285090596014c01d8064808f0ab405b80fd0d4100be0b5802f008e1ee43d887ad0e7e18541208b60808f1fe4024802f0e9a194c3ad88cf0eba05ac000804702763312023cc5702c21854120402f82d601dc045816b00ee03840b58077184a05ac03b807b020e027c023802f00ee0ca4190805f081201e42f3893300fe14245e3877d0a9d01e603b83290642017c20484b503de007c03f85090a9e00dc0ab405f95ce10242c085f3045e080c0828ba1014e017c03c404788120ba401b86e70eb6233c3f7854f0a0a14240238933015603740754047820a040c2cf8ae702560514023409f817201f203dc7f902d601dc01b86530eba23e404f84090fa20834050802f01920ca4190807b0bce24cc501807e80f708342048105096a01ec0f7801f00be107a064c20d014200dc329875b119e1d7447c809f047203242f389330eda280c055891518310326329875b119e0414081859f0256051402388ed0a1213040964077864e1214064807681c316cc06740a18be624fc082806080ff02ac06e8152808f02cc02380dd01c2007a023c037008e048c027807f01420892083c0010eba194c017847b101603ec3df40ff855a1a8204fc1f7055200043ae865308b21d3420480370ab2027c02784bb06b903b62418409015a02fc0b980ed00a205a207eca110c3619dc33c850f023503ee00086df0282169459e4015802a03f2003c015000d002600a800881eb0054255402b802a00aa079c01515d100fe00a803e81df005460440e9802a212a06dc0151031034e00a883c819f005440440cd802a209a05dc0150a0502a600a82c6813700543cf4093802a1d743ad818319ce07d409440898dba233c16680930cf501f6329875d00021f42037c5df04ca18dc0ea81f080ab12ec263805080a702ac50d814a80a302fc668404d817e02342284049802a1fda01dc09d00ad00c604680ed01d605a422a402383fa0fe404d806f00a600ea00dc3f91439005600d80150031006e0b5801b1372227406d8031004615240698bed01f6038c3a9401582d6006c4dc889d01b61814018802301a62b74440804913b2070431f81590a5628541ac8015114d00c600c816b0036008c3d3854901a6016c00e89b9113a181415184bb00621ef43f487f303ea0fe42bb8d2f0c8e0c1c34e8726806305ac00d89b9113a036c00e80230a92034c09a803101f603fc3a9404994be006a019c20700660122012c52f030e17bc5e440238032008c06989430051008e00d80230062009401188d70ca605dc12540258eca1cc43ad86f30eba235401280d3003619cc0988549009a12f421180890fd5013646b8023057a05dc04c40258046235c06985b502ee1e42011c8d7004a008c02840258dce008c00d8549020e1d743f983f90f7a2cfc3e840238036152408383f90046235c15b820710ba1c2c02781128047235c25d889c8037006401280d300521fe4069801b00b6194c03e80230b7e01543f484bd0099006e00c87f900fa008c2df802501a61fa43f7801b1022013432985ad0fe21604085404d8a120fe43ae875b0eca039446a8719119e1cc402684210946074c15282ed14b101f6011802501a605ac05d80ef00a201f400780f480fb033407980ef0b0217d408281950aea165c04883fd0586051418d82030146033c054866f01d2116c03e82e681eb008c05d80ef0fa103ce046893e819b03bc2c085f5152e0274161857481770064069802302d602ec02885810bea009402d87d1001e04140ca85750b2e02441fe81450636080c05480e90a0a1fe43de88110e8902ee01185f5019a008c2fa814b05761e6c04880f30176243c0ce813f17fd02ee15d829d032e02ec33740f38bea052c15d80e900ae065c04e84d881df17d40a580f3019b033404a80ef15e20242079c40f041a0aec3cd829b053e024416d8197005a007c05180cf026503a607980eb0177033c00f40a185460d2a011c0230031013626583948047009406980290ff20134011816b004a034c3f483f900aa142425e815f0ca6016c3f9814f0efe299c2da870d08e205bc3c64055804a1fba026c02501a600a43fc80230dce1d6c467802502a1008e01280d300521fcc3fc813702d600940a6802300b6194c3ad88cf0176153c282804d001e2e02026c08d02d6))) (q (ReplayFast.packedGroup 6 0xf4373875d11aa1fa445b81528037000c00d8015006900a60018045007e19242c1806700b1005e018802911ae002c001801f0dce1d7446a88f90fd2012c33282a30046005c026404b97d200c646b800300661be2012c025009624cc018405980b20054499805500a600dc4af81528067002c02d80a512660094017400f803e0d2c00780ea800300cc000405b8202000202ccaeb0001015e089800080ab1ca4000405381ce0002026c1ab0001012e32e8000808f0174000404580da0002020c611000100fe684800080771c4c000402f98560002016caed000100ae4868000804b018c0004023846e000200fc2070001006e1598000802b0ad4000400b828e0002002c2670001000e000800304a60054125802111ae051c6848aeb01e6035c05481bd000a002c0008d0915d6035c57980ef028e03cc178801f0655002e0058000801b00a4021800d007900560018021002a092c00140158002000c129801511ae2bac0a38d0901de307c06b815d015207bc0234015822e0002007c0c102e10026329802f0e99000e02488790df20024007800d11ae00441a4858d003a00542a4803d0ca6006c01e87d10fe603d43de87eb00061fa2007c8790012008c01288d7001e1be2012c00900821522007c02f0052194c3ae88d511f22fac2f3800e8047000446b802300ca051c04b806d15d603cc2c180ef06560bc2011c8d700121be400fc001040a051c04b806d1a122bac1338b0501de035c534801f0bde07bc31383e9011d00560008025023d003e000854905e20c1c35f87e8800701cc0fe875d0eb607fc0c18023150e1b740018691047e032a006c52b0029002602487f9001e143400488d7001a00043e887bd0fd207f41fc85b50e6e1e3439487f2801b003c46b87d10f7a00343f5802f10f1003e00488d7001e00043f480f50b6a1e3457582a308f2219a007c00111ae025c37c40098ff200fc2868009001e00ac061875b02e900ae000803f001e002446b8729005a18541dc877f0dc21a6402a802a805b00042f98581028606943278ba70121003e01f850d0012003c061875b0075003e000800f007e143400488d70b0217cc394802d0efe1b8434c802b08f2194a016c0bf011a10f42a583b914620f1430a861f0286177c2ee851f012a028c06f802d0336064408e816d003d00fe2d987e70b6a00fc007800911ae1e340008045028e099c5758d090c9a03cc2cf803d0546019c43384bb02a5011600085810be6046201fc00f11ae16cc2da87e700021224026804b00da1e32007c7f90012235c01f808d001e16d43c6850d11ae00a4329875d0eb623e44678beb07722acc2f380010c2a1ca448282f10f96332c31a858317ca022201fc0010e9a194c3ae875b11f2233c5f58c570bce185430b87f30b021ca4037400f8012235c046800f0b6a1e34000814715d63424079859f01de035c03380bb02a5002646b803f025e3094000803f11ae04bc00480450ca61d6c4678065012e1ca428683b9156629dc665800d0f9500fe3fc88d7007e143443c802f064e1d34174865301861d6a01fc00111ae025c01f874d0ca61d6c4678c570c2a185c12087f2807f235c0178064801f02342c0800e806f0bc400040318f020002017c00100e21974034402b80d6325a004c483017e00240568030801f271c000400d8d2a21c463c40098906102421e80ad0ad202fc2218bfb01d50006000805b003100160ad860a80030064002800f00021e9c00e816b001200342d980cf002200ac3294009800a003c3d3801d0a9205ac01b801b007a01f4004802f0ca61f045fb823b0eb500de000800f0a921e9c002816b0022007401b8899008a194c3ae87eb0f7a15dc1ff8cce806f001c02c40058092003c00080e30a561e9c002807d008600561f880d5007e03dc50a400581f2003a000c00f0f4e00742a4816b000a1d34329800d00020024020400d8a92033407483ff0aee024a002c049001e1e9c2a4805302d6003c00e800510f2020c0b5400588121524003800d0eba194c22c8037018e01a45bc821501b2192c2c18585009617bc00a824d01020012029c0570fd100d64998a21003d00be263899680031d7400087db0fbe1f5c2838034801f006443c87a7001e05ac017804900a6015e26383f9132d014e00887e8808f24cc1018581065d00fe29684890ad500ee3828652805f00643fc87a7008e09dc017803f007601243f487eb007a1fcc1fb845f153e15dc30b83390eba1d8c3ad8a8d11f21cec46786f303f207ec15782ad015e1a8409389128077012443c802f0fd22ee4007848902d600bc023803f0fd205e43ad88cf0a9e1d7447c82af0dba1d8c39d87bd0fe630640fa80850bfa0ab43a780f100761a8201fc00f02d6011c01f802f00a61fa202aca9f14f1014e01e86530eba23543f5823d0dd500fe2f980530b0202fc04680eb00ae12ec05a80bd023a027409e819715ce185412182a105460b2c58e8203007d011e3fc8019008e00bc02487a70fa200043ae8174808f0124023808b005e01240238bcb00021d7402f40478f4e011c0078489011a02fc028817308a202d405e811516a6015a023c02f008e01542da8bb90f210156017804702d6003c046805500ea03ec3de407587e217cc5e08581091204942218ba100e901565dc87d4808f003c3ae88f9008e015463e405f8086) (q (ReplayFast.packedGroup 4 0x1cb40078001098e1b9c1518696801300340018005003a001c52180650a92235c00f80250022015c04c8009054623da006c0050a92005c26383f911ae000c00e8007004200cc006801f002a1c2c3b8804f0025002e002854907f2235c001801d000e0084019800d0016007c00d8d030045005e00188d700661fa2002c005009100563868699154a1b9c027803e800b001437c400f88f21cb2002c03111ae000c00f800f002a010c4f983f9098e001401086e70e161d7402788f90027043c02b4005801e00c400a89f3098e0fe446b80410086004c02a8003003e011401f8005024215bc033803b0a8a1df41658c190ff1005600788d7001600c4001801f00a6006c0108023009e005400b83f90e0a1c2a00bc0310fd1005646b8003003e002c00d802300a6005c010800f00aa00c425d84c71036183c3dd880d091200542c28105004e00e4030401591ae002c00d804d06360fc4001801f004601540238c5b126600d41af81ef031e18bc047400f91ae002c01880030052005c01581390082003c05a802d005e282c026400f8016000c00f80150046019c007401580060154005802d002a181c45380370b0602cc0a9402b91ae00c4014801700060154005801f07e2006c011804d009e019c1a5802b007a111408e862f021100f6183803100a2) (ReplayFast.packedGroup 1 0x6400188d7000a152400085b50b66026c067803301b6002c25e80c501a5000600180050a92003400e80070012))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2448729 : (runProg 6 (evenMask 217) (s2448729,get4 s2448729 0) p2448729).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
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
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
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
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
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
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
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
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z967 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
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
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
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
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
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
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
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
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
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
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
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
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h32 h51 h52 h58 h59 h61 h64 h76 h96 h115 h120 h122 h123 h125 h128
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u116 := (R u52 Z2647 52)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3913 u32 32) u96 96)
  have u66 := (R (R Z3914 u32 32) u96 96)
  have u3 := (R (R Z3953 u32 32) u96 96)
  have u67 := (R (R Z3954 u32 32) u96 96)
  have u8 := (R (R Z3989 u32 32) u96 96)
  have u72 := (R (R Z3990 u32 32) u96 96)
  have u12 := (R (R (R Z4019 u32 32) u76 76) u96 96)
  have good : Claims4 f s2448729 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z4105,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u57 Z1232 57),(R u57 Z2078 57),Z2787⟩,⟨(R (R Z522 u67 67) u76 76),Z1440,(R u12 Z2243 12),(R (R (R Z3259 u123 123) u125 125) u128 128)⟩,⟨(R u71 Z729 71),(R u65 Z1684 65),Z2379,Z3684⟩,⟨Z1004,Z1886,(R u121 Z2519 121),Z3884⟩⟩,⟨⟨⟨(R u7 Z295 7),Z4125,(R u7 Z295 7),(R u7 Z295 7)⟩,(R Z1293 u58 58),(R Z2138 u58 58),(R u120 Z2834 120)⟩,⟨Z607,(R Z1480 u125 125),Z2283,Z3372⟩,⟨(R u65 Z832 65),Z1727,Z2409,Z3737⟩,⟨(R Z1051 u69 69),(R u70 Z1938 70),(R u52 (R u51 Z2595 51) 52),Z4047⟩⟩,⟨⟨⟨(R u65 Z403 65),Z4148,(R u65 Z403 65),(R u65 Z403 65)⟩,(R Z1347 u59 59),(R Z2191 u59 59),(R u57 Z2926 57)⟩,⟨(R u6 Z647 6),(R Z1528 u96 96),Z2332,Z3441⟩,⟨Z880,(R (R Z1795 u67 67) u115 115),Z2429,Z3806⟩,⟨(R u70 Z1100 70),(R u7 Z1976 7),Z2701,Z4066⟩⟩,⟨⟨Z457,Z1390,(R u12 Z2227 12),(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨(R u7 Z688 7),Z1576,Z2359,Z3575⟩,⟨(R (R Z947 u67 67) u115 115),(R Z1846 u116 116),Z2472,Z3861⟩,⟨(R u71 Z1152 71),Z2016,(R Z2750 u125 125),Z4087⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4111,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u121 Z1251 121),(R u121 Z2093 121),(R u120 Z2792 120)⟩,⟨(R u12 Z528 12),Z1456,Z2254,Z3317⟩,⟨Z739,Z1695,Z2385,Z3707⟩,⟨(R Z1025 u5 5),(R Z1900 u69 69),(R u121 Z2532 121),Z4033⟩⟩,⟨⟨⟨(R u71 Z312 71),Z4131,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1297,Z2145,(R u120 Z2841 120)⟩,⟨Z613,Z1488,Z2304,Z3378⟩,⟨Z840,Z1736,Z2413,Z3757⟩,⟨Z1057,(R u70 Z1946 70),(R u51 Z2607 51),Z4051⟩⟩,⟨⟨⟨(R u65 Z411 65),Z4159,(R u65 Z411 65),(R u65 Z411 65)⟩,Z1365,Z2203,(R u121 Z2942 121)⟩,⟨(R u70 Z661 70),(R Z1533 u96 96),Z2339,Z3495⟩,⟨Z889,Z1799,Z2433,Z3823⟩,⟨Z1110,(R u71 Z1988 71),(R Z2721 u61 61),Z4070⟩⟩,⟨⟨(R (R Z471 u66 66) u76 76),Z1405,Z2231,(R (R (R Z3205 u122 122) u125 125) u128 128)⟩,⟨(R u7 Z697 7),(R Z1584 u96 96),Z2363,Z3591⟩,⟨(R u52 Z967 52),(R Z1851 u116 116),(R Z2485 u128 128),Z3868⟩,⟨Z1158,(R u120 Z2043 120),Z2758,(R (R Z4091 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z188 u66 66) u67 67) u72 72) u76 76),Z4115,(R (R (R (R Z188 u66 66) u67 67) u72 72) u76 76),(R (R (R (R Z188 u66 66) u67 67) u72 72) u76 76)⟩,(R u121 Z1258 121),(R u121 Z2102 121),Z2797⟩,⟨(R u12 Z552 12),Z1462,Z2261,Z3321⟩,⟨(R (R (R Z791 u72 72) u76 76) u96 96),Z1707,Z2392,Z3715⟩,⟨Z1034,(R u6 Z1912 6),(R Z2566 u58 58),Z4037⟩⟩,⟨⟨⟨(R u1 Z373 1),Z4137,(R u1 Z373 1),(R u1 Z373 1)⟩,(R Z1317 u122 122),Z2161,(R u120 Z2888 120)⟩,⟨Z622,(R Z1502 u32 32),(R Z2323 u125 125),Z3385⟩,⟨Z856,Z1746,Z2418,Z3762⟩,⟨(R u6 Z1077 6),(R u70 Z1951 70),(R u52 (R u51 Z2651 51) 52),Z4055⟩⟩,⟨⟨⟨(R u12 Z424 12),Z4166,(R u12 Z424 12),(R u12 Z424 12)⟩,(R Z1374 u123 123),(R Z2219 u123 123),Z3052⟩,⟨(R u70 Z670 70),Z1550,Z2343,Z3524⟩,⟨Z898,Z1826,Z2450,Z3837⟩,⟨(R u7 Z1129 7),(R u71 Z1997 71),Z2730,(R (R Z4077 u32 32) u96 96)⟩⟩,⟨⟨(R u12 Z481 12),(R (R Z1424 u76 76) u96 96),Z2235,(R (R Z3210 u122 122) u128 128)⟩,⟨(R u7 Z706 7),(R u1 Z1656 1),Z2368,Z3603⟩,⟨Z989,Z1866,(R u57 (R u51 Z2490 51) 57),Z3876⟩,⟨(R (R Z1210 u72 72) u96 96),(R u120 Z2054 120),(R Z2776 u56 56),(R (R Z4095 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u70 Z277 70),Z4121,(R u70 Z277 70),(R u70 Z277 70)⟩,Z1269,(R u121 Z2109 121),Z2820⟩,⟨Z596,(R Z1476 u125 125),(R Z2274 u76 76),Z3333⟩,⟨(R u65 Z821 65),Z1721,Z2396,Z3722⟩,⟨Z1041,(R u6 Z1923 6),(R (R Z2589 u116 116) u122 122),Z4041⟩⟩,⟨⟨⟨(R u1 Z386 1),Z4142,(R u1 Z386 1),(R u1 Z386 1)⟩,Z1322,(R Z2168 u122 122),(R u120 (R Z2908 u116 116) 120)⟩,⟨Z633,Z1516,(R Z2328 u125 125),Z3427⟩,⟨Z873,(R u51 Z1763 51),Z2422,Z3787⟩,⟨(R u70 Z1093 70),(R u7 Z1965 7),(R u52 Z2662 52),Z4062⟩⟩,⟨⟨(R u12 Z437 12),(R u12 Z1383 12),Z2223,(R (R (R Z3101 u122 122) u123 123) u128 128)⟩,⟨(R u70 Z677 70),Z1571,Z2351,Z3569⟩,⟨Z925,Z1836,(R Z2460 u64 64),Z3854⟩,⟨(R u71 Z1144 71),(R u71 Z2003 71),Z2739,Z4081⟩⟩,⟨⟨Z513,Z1430,(R u12 Z2239 12),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨(R u71 Z721 71),(R u65 Z1676 65),Z2374,Z3632⟩,⟨(R Z1000 u116 116),Z1880,(R u57 (R u51 Z2502 51) 57),Z3880⟩,⟨(R u57 Z1225 57),(R u57 Z2070 57),(R u120 Z2783 120),(R (R Z4101 u32 32) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z4106,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,(R u57 Z1234 57),(R u57 Z2080 57),Z2788⟩,⟨(R (R Z524 u67 67) u76 76),(R Z1450 u61 61),Z2250,(R (R (R Z3260 u123 123) u125 125) u128 128)⟩,⟨(R u71 Z730 71),(R u65 Z1685 65),Z2381,Z3689⟩,⟨Z1013,Z1889,(R u121 Z2522 121),Z3885⟩⟩,⟨⟨⟨(R u7 Z296 7),Z4127,(R u7 Z296 7),(R u7 Z296 7)⟩,(R Z1294 u58 58),(R Z2140 u58 58),(R u120 Z2835 120)⟩,⟨Z609,Z1481,(R Z2297 u61 61),Z3373⟩,⟨(R u65 Z834 65),Z1730,Z2410,Z3739⟩,⟨(R Z1053 u69 69),(R u70 Z1940 70),(R u52 (R u51 Z2600 51) 52),Z4048⟩⟩,⟨⟨⟨(R u65 Z405 65),Z4150,(R u65 Z405 65),(R u65 Z405 65)⟩,(R Z1348 u59 59),(R Z2193 u59 59),(R u57 Z2927 57)⟩,⟨(R u6 Z650 6),(R Z1529 u96 96),Z2333,Z3443⟩,⟨Z882,(R (R Z1796 u67 67) u115 115),Z2430,Z3811⟩,⟨(R u70 Z1102 70),(R u7 Z1977 7),Z2706,Z4067⟩⟩,⟨⟨Z466,(R u12 Z1391 12),Z2228,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨(R u7 Z691 7),Z1578,Z2360,Z3578⟩,⟨(R (R Z949 u67 67) u115 115),(R Z1848 u116 116),(R Z2482 u128 128),Z3862⟩,⟨(R u71 Z1153 71),Z2022,(R Z2751 u125 125),Z4088⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z4112,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,(R u121 Z1252 121),(R u121 Z2096 121),(R u120 Z2793 120)⟩,⟨(R u12 Z540 12),Z1457,Z2255,Z3318⟩,⟨(R u12 Z746 12),Z1698,Z2388,Z3708⟩,⟨(R Z1027 u5 5),(R Z1901 u69 69),(R Z2537 u115 115),Z4034⟩⟩,⟨⟨⟨(R u71 Z313 71),Z4132,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1306,Z2154,Z2846⟩,⟨Z616,Z1490,Z2306,Z3380⟩,⟨Z845,(R Z1741 u66 66),Z2414,Z3758⟩,⟨(R u6 Z1063 6),(R u70 Z1947 70),(R (R u51 Z2620 51) u59 59),Z4052⟩⟩,⟨⟨⟨(R u65 Z412 65),Z4160,(R u65 Z412 65),(R u65 Z412 65)⟩,(R Z1370 u123 123),Z2209,(R u121 Z2943 121)⟩,⟨(R u70 Z664 70),Z1534,Z2340,Z3517⟩,⟨(R Z892 u66 66),Z1800,Z2435,Z3830⟩,⟨(R u7 Z1124 7),(R u71 Z1991 71),(R Z2722 u61 61),Z4072⟩⟩,⟨⟨(R (R Z473 u66 66) u76 76),Z1410,(R u12 Z2232 12),(R (R (R Z3206 u122 122) u125 125) u128 128)⟩,⟨(R u7 Z700 7),(R Z1585 u96 96),Z2365,Z3593⟩,⟨Z978,Z1852,(R Z2486 u128 128),Z3873⟩,⟨(R u120 Z1193 120),(R u120 Z2045 120),Z2761,(R (R Z4092 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z189 u66 66) u67 67) u72 72) u76 76),Z4116,(R (R (R (R Z189 u66 66) u67 67) u72 72) u76 76),(R (R (R (R Z189 u66 66) u67 67) u72 72) u76 76)⟩,(R u121 Z1260 121),(R u121 Z2104 121),Z2804⟩,⟨(R u12 Z553 12),Z1466,Z2263,Z3327⟩,⟨Z792,Z1710,Z2393,Z3716⟩,⟨Z1035,(R u6 Z1915 6),Z2573,Z4038⟩⟩,⟨⟨⟨(R u1 Z379 1),Z4138,(R u1 Z379 1),(R u1 Z379 1)⟩,(R Z1318 u122 122),(R Z2164 u122 122),(R u120 Z2889 120)⟩,⟨Z625,Z1512,(R Z2325 u125 125),Z3386⟩,⟨Z860,Z1748,Z2419,Z3763⟩,⟨(R u70 Z1086 70),Z1952,(R u52 (R u51 Z2655 51) 52),Z4056⟩⟩,⟨⟨⟨(R u12 Z425 12),Z4167,(R u12 Z425 12),(R u12 Z425 12)⟩,Z1375,(R Z2220 u123 123),(R (R (R Z3075 u58 58) u59 59) u64 64)⟩,⟨(R u70 Z673 70),Z1552,Z2345,Z3563⟩,⟨(R u51 Z907 51),Z1827,(R Z2456 u64 64),Z3839⟩,⟨(R u7 Z1130 7),(R u71 Z1999 71),Z2733,Z4078⟩⟩,⟨⟨(R u12 Z484 12),(R (R Z1426 u76 76) u96 96),(R u12 Z2236 12),Z3211⟩,⟨(R u71 Z714 71),(R u1 Z1659 1),Z2369,Z3610⟩,⟨Z991,Z1869,(R u57 Z2493 57),Z3877⟩,⟨Z1216,(R Z2059 u72 72),(R u120 Z2780 120),(R (R Z4097 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u70 Z278 70),Z4122,(R u70 Z278 70),(R u70 Z278 70)⟩,Z1275,Z2112,Z2821⟩,⟨Z599,(R Z1477 u125 125),(R Z2275 u76 76),Z3337⟩,⟨(R u65 Z824 65),Z1722,Z2399,Z3724⟩,⟨Z1043,(R u6 Z1924 6),(R (R Z2591 u116 116) u122 122),Z4043⟩⟩,⟨⟨⟨Z391,Z4144,Z391,Z391⟩,(R Z1344 u59 59),(R Z2169 u122 122),(R (R u120 Z2909 120) u128 128)⟩,⟨(R u6 Z635 6),Z1517,Z2329,Z3434⟩,⟨Z875,Z1773,Z2424,Z3789⟩,⟨(R u70 Z1095 70),(R u7 Z1967 7),(R u52 Z2663 52),Z4063⟩⟩,⟨⟨Z440,Z1384,Z2224,(R (R (R Z3102 u116 116) u122 122) u123 123)⟩,⟨(R u70 Z679 70),Z1572,Z2356,Z3570⟩,⟨Z926,Z1838,Z2462,Z3858⟩,⟨(R u71 Z1146 71),(R u71 Z2004 71),Z2745,Z4082⟩⟩,⟨⟨Z516,Z1431,Z2240,(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨(R u71 Z723 71),(R u65 Z1679 65),Z2376,Z3641⟩,⟨(R Z1001 u116 116),Z1881,(R u57 (R u51 Z2503 51) 57),Z3881⟩,⟨(R u57 Z1226 57),(R u57 Z2072 57),Z2784,Z4102⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z4108,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u121 Z1246 121),(R u57 Z2081 57),(R u120 Z2790 120)⟩,⟨(R (R Z525 u67 67) u76 76),(R Z1451 u61 61),Z2251,(R (R Z3261 u125 125) u128 128)⟩,⟨(R u71 Z732 71),Z1687,Z2382,Z3690⟩,⟨Z1019,Z1892,(R u121 Z2523 121),Z3886⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z4129,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,(R Z1295 u58 58),(R Z2141 u58 58),(R u120 Z2836 120)⟩,⟨Z610,Z1486,(R Z2299 u61 61),Z3375⟩,⟨(R u65 Z835 65),Z1731,Z2411,Z3746⟩,⟨(R Z1054 u69 69),(R u70 Z1941 70),(R u52 (R u51 Z2601 51) 52),Z4049⟩⟩,⟨⟨⟨(R u65 Z408 65),Z4151,(R u65 Z408 65),(R u65 Z408 65)⟩,Z1350,(R Z2194 u59 59),(R u57 Z2928 57)⟩,⟨(R u6 Z651 6),(R Z1530 u96 96),Z2334,Z3446⟩,⟨Z884,(R (R Z1797 u67 67) u115 115),Z2431,Z3816⟩,⟨(R u70 Z1103 70),(R u7 Z1978 7),Z2707,Z4068⟩⟩,⟨⟨(R (R Z468 u66 66) u76 76),(R u12 Z1395 12),Z2229,(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨(R u7 Z694 7),Z1579,Z2361,Z3579⟩,⟨(R (R Z950 u67 67) u115 115),(R Z1849 u116 116),Z2483,Z3863⟩,⟨(R u71 Z1155 71),(R (R Z2034 u8 8) u56 56),(R Z2752 u125 125),Z4089⟩⟩⟩,⟨⟨⟨⟨Z141,Z4113,Z141,Z141⟩,(R u121 Z1255 121),(R u121 Z2098 121),(R u120 Z2794 120)⟩,⟨(R u12 Z550 12),Z1459,Z2257,Z3319⟩,⟨(R u12 Z752 12),Z1701,Z2389,Z3710⟩,⟨Z1031,(R Z1902 u69 69),Z2541,(R (R Z4035 u32 32) u96 96)⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z4133,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,Z1307,Z2156,Z2847⟩,⟨Z618,Z1499,Z2307,Z3382⟩,⟨Z847,(R Z1742 u66 66),Z2415,Z3759⟩,⟨(R u6 Z1067 6),(R u70 Z1949 70),(R u52 (R u51 Z2649 51) 52),Z4053⟩⟩,⟨⟨⟨Z417,Z4161,Z417,Z417⟩,(R Z1371 u123 123),Z2214,(R u121 Z2944 121)⟩,⟨(R u70 Z667 70),Z1547,Z2341,Z3519⟩,⟨(R Z894 u66 66),Z1803,Z2436,Z3833⟩,⟨(R u7 Z1126 7),(R u71 Z1993 71),(R Z2725 u61 61),Z4075⟩⟩,⟨⟨Z474,Z1416,(R u12 Z2233 12),(R (R (R Z3207 u122 122) u125 125) u128 128)⟩,⟨(R u7 Z703 7),(R u1 Z1647 1),Z2366,Z3596⟩,⟨Z979,Z1858,(R Z2487 u128 128),Z3874⟩,⟨(R u120 Z1196 120),(R u120 Z2049 120),Z2762,(R (R Z4093 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u6 Z262 6),Z4118,(R u6 Z262 6),(R u6 Z262 6)⟩,(R u121 Z1261 121),(R u121 Z2106 121),Z2806⟩,⟨Z580,Z1468,Z2266,Z3328⟩,⟨(R u1 Z798 1),(R Z1715 u2 2),Z2394,Z3718⟩,⟨Z1037,(R u6 Z1918 6),Z2577,Z4039⟩⟩,⟨⟨⟨(R u1 Z382 1),Z4139,(R u1 Z382 1),(R u1 Z382 1)⟩,(R Z1319 u122 122),(R Z2166 u122 122),(R (R u120 (R Z2906 u116 116) 120) u128 128)⟩,⟨(R Z627 u69 69),Z1513,(R Z2326 u125 125),Z3390⟩,⟨Z863,(R u51 Z1754 51),Z2420,Z3775⟩,⟨(R u70 Z1089 70),Z1958,(R u52 (R u51 Z2656 51) 52),Z4058⟩⟩,⟨⟨Z431,(R u12 Z1378 12),(R Z2221 u123 123),(R (R (R (R Z3099 u116 116) u122 122) u123 123) u128 128)⟩,⟨(R u70 Z674 70),Z1553,Z2346,Z3564⟩,⟨(R u51 Z913 51),Z1830,(R Z2458 u64 64),Z3840⟩,⟨(R u71 Z1139 71),(R u71 Z2000 71),Z2736,Z4079⟩⟩,⟨⟨(R Z500 u3 3),(R (R Z1427 u76 76) u96 96),Z2237,Z3231⟩,⟨(R u71 Z717 71),(R u65 Z1670 65),Z2371,Z3613⟩,⟨Z994,(R Z1874 u5 5),(R u57 Z2497 57),Z3878⟩,⟨(R u57 Z1220 57),Z2064,(R u120 Z2781 120),(R (R Z4099 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u70 Z279 70),Z4123,(R u70 Z279 70),(R u70 Z279 70)⟩,(R Z1291 u58 58),Z2117,(R u51 Z2823 51)⟩,⟨(R Z601 u5 5),(R Z1478 u125 125),Z2276,Z3339⟩,⟨(R u65 Z828 65),Z1724,Z2401,Z3733⟩,⟨Z1045,(R u6 Z1925 6),(R Z2592 u122 122),Z4045⟩⟩,⟨⟨⟨(R u65 Z396 65),Z4145,(R u65 Z396 65),(R u65 Z396 65)⟩,(R Z1345 u59 59),Z2170,(R (R u120 (R Z2910 u116 116) 120) u128 128)⟩,⟨(R u6 Z638 6),Z1525,Z2330,Z3437⟩,⟨Z876,Z1774,Z2425,Z3801⟩,⟨(R u70 Z1097 70),(R u7 Z1968 7),(R u52 Z2667 52),(R (R Z4064 u32 32) u96 96)⟩⟩,⟨⟨Z453,(R u12 Z1385 12),Z2225,(R (R (R Z3104 u116 116) u122 122) u128 128)⟩,⟨Z682,Z1573,Z2357,Z3572⟩,⟨Z929,Z1840,Z2466,Z3859⟩,⟨(R u71 Z1148 71),Z2005,(R Z2747 u125 125),Z4083⟩⟩,⟨⟨Z519,Z1433,(R u12 Z2241 12),Z3257⟩,⟨(R u71 Z726 71),(R u65 Z1681 65),Z2377,Z3661⟩,⟨(R Z1002 u116 116),Z1883,(R u57 Z2505 57),Z3882⟩,⟨(R u57 Z1229 57),(R u57 Z2074 57),Z2785,Z4103⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z32 65),Z4110,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u121 Z1249 121),(R u57 Z2083 57),(R u120 Z2791 120)⟩,⟨(R Z526 u67 67),(R Z1453 u61 61),Z2252,(R (R Z3263 u123 123) u125 125)⟩,⟨Z735,Z1693,Z2383,Z3696⟩,⟨Z1022,Z1895,(R u121 Z2531 121),Z4032⟩⟩,⟨⟨⟨(R u71 Z311 71),Z4130,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1296,(R Z2143 u58 58),(R u120 Z2840 120)⟩,⟨Z612,Z1487,(R Z2302 u61 61),Z3376⟩,⟨(R u65 Z837 65),Z1733,Z2412,Z3756⟩,⟨(R Z1055 u69 69),(R u70 Z1944 70),(R u51 Z2606 51),(R (R Z4050 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z409 65),Z4152,(R u65 Z409 65),(R u65 Z409 65)⟩,Z1354,(R Z2195 u59 59),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨(R u6 Z653 6),(R Z1531 u96 96),Z2335,Z3491⟩,⟨Z886,(R (R Z1798 u67 67) u115 115),Z2432,Z3817⟩,⟨Z1105,Z1979,Z2710,Z4069⟩⟩,⟨⟨(R (R Z469 u66 66) u76 76),Z1403,(R u12 Z2230 12),(R (R Z3183 u58 58) u61 61)⟩,⟨(R u7 Z695 7),(R Z1581 u96 96),Z2362,Z3589⟩,⟨Z951,(R Z1850 u116 116),(R Z2484 u128 128),Z3866⟩,⟨(R u71 Z1156 71),(R u120 Z2040 120),Z2753,(R (R Z4090 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u12 Z161 12),Z4114,(R u12 Z161 12),(R u12 Z161 12)⟩,(R u121 Z1257 121),(R u121 Z2100 121),Z2796⟩,⟨(R u12 Z551 12),Z1460,Z2260,Z3320⟩,⟨(R (R (R Z786 u72 72) u76 76) u96 96),Z1704,Z2390,Z3713⟩,⟨Z1032,(R u6 Z1909 6),Z2548,Z4036⟩⟩,⟨⟨⟨Z368,Z4135,Z368,Z368⟩,Z1312,Z2158,(R Z2858 u115 115)⟩,⟨Z619,Z1500,Z2317,Z3384⟩,⟨Z854,(R Z1744 u66 66),Z2416,Z3760⟩,⟨(R u6 Z1076 6),(R u70 Z1950 70),(R u52 (R u51 Z2650 51) 52),Z4054⟩⟩,⟨⟨⟨Z421,Z4165,Z421,Z421⟩,(R Z1372 u123 123),(R Z2217 u123 123),(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125)⟩,⟨(R u70 Z668 70),Z1549,Z2342,Z3522⟩,⟨(R Z896 u66 66),(R u52 Z1811 52),Z2439,Z3835⟩,⟨(R u7 Z1127 7),(R u71 Z1994 71),(R Z2726 u61 61),Z4076⟩⟩,⟨⟨(R u12 Z477 12),(R (R Z1422 u76 76) u96 96),Z2234,(R (R Z3209 u122 122) u125 125)⟩,⟨(R u7 Z704 7),(R u1 Z1655 1),Z2367,Z3602⟩,⟨Z988,Z1860,Z2488,Z3875⟩,⟨(R u120 Z1202 120),(R u120 Z2051 120),Z2771,(R (R Z4094 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z4120,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,Z1263,(R u121 Z2107 121),(R u51 Z2817 51)⟩,⟨Z590,Z1471,(R Z2271 u76 76),Z3331⟩,⟨(R u1 Z802 1),(R Z1716 u2 2),Z2395,Z3719⟩,⟨Z1039,(R u6 Z1921 6),(R (R Z2588 u116 116) u122 122),Z4040⟩⟩,⟨⟨⟨(R u1 Z385 1),Z4140,(R u1 Z385 1),(R u1 Z385 1)⟩,(R Z1320 u122 122),(R Z2167 u122 122),(R (R u120 (R Z2907 u116 116) 120) u128 128)⟩,⟨(R Z628 u69 69),Z1514,(R Z2327 u125 125),Z3403⟩,⟨(R Z868 u2 2),(R u51 Z1760 51),Z2421,Z3780⟩,⟨(R u70 Z1091 70),(R u7 Z1962 7),(R u52 (R u51 Z2657 51) 52),Z4061⟩⟩,⟨⟨(R u12 Z433 12),Z1379,(R Z2222 u123 123),(R (R (R (R Z3100 u116 116) u122 122) u123 123) u128 128)⟩,⟨(R u70 Z676 70),(R Z1555 u32 32),Z2348,Z3566⟩,⟨(R u51 Z916 51),Z1832,(R Z2459 u64 64),Z3841⟩,⟨(R u71 Z1142 71),(R u71 Z2002 71),Z2738,Z4080⟩⟩,⟨⟨Z512,Z1428,(R u12 Z2238 12),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨(R u71 Z720 71),(R u65 Z1673 65),Z2372,Z3620⟩,⟨(R Z999 u116 116),(R Z1875 u5 5),(R u57 (R u51 Z2499 51) 57),Z3879⟩,⟨(R u57 Z1223 57),(R u57 Z2067 57),(R u120 Z2782 120),(R (R Z4100 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z4124,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,(R Z1292 u58 58),Z2124,(R u51 Z2824 51)⟩,⟨(R Z602 u5 5),(R Z1479 u125 125),Z2278,Z3341⟩,⟨(R u65 Z830 65),Z1725,Z2404,Z3735⟩,⟨Z1048,(R u70 Z1935 70),(R (R Z2593 u116 116) u122 122),Z4046⟩⟩,⟨⟨⟨(R u65 Z399 65),Z4146,(R u65 Z399 65),(R u65 Z399 65)⟩,(R Z1346 u59 59),Z2185,(R (R u120 (R Z2911 u116 116) 120) u128 128)⟩,⟨(R u6 Z641 6),Z1526,Z2331,Z3439⟩,⟨Z878,Z1777,Z2427,Z3803⟩,⟨(R u70 Z1099 70),(R u7 Z1974 7),Z2700,Z4065⟩⟩,⟨⟨Z454,(R u12 Z1389 12),Z2226,Z3158⟩,⟨Z686,Z1575,Z2358,Z3574⟩,⟨Z935,Z1843,Z2468,Z3860⟩,⟨(R u71 Z1150 71),Z2011,(R Z2748 u125 125),Z4085⟩⟩,⟨⟨(R (R Z521 u67 67) u76 76),Z1434,(R u12 Z2242 12),(R (R (R Z3258 u123 123) u125 125) u128 128)⟩,⟨(R u71 Z727 71),(R u65 Z1682 65),Z2378,Z3663⟩,⟨(R Z1003 u116 116),Z1884,(R u57 Z2506 57),Z3883⟩,⟨(R u57 Z1231 57),(R u57 Z2076 57),Z2786,Z4104⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2448729 ok2448729)
