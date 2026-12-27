import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1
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
private def s2458786 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3350935) (lf 155653) (lf 155653)) (node (lf 1351717) (lf 13422755912) (lf 1351717) (lf 1351717)) (lf 106115557138605) (lf 122610379350219)) (node (node (lf 385041) (lf 3277119) (lf 385041) (lf 385041)) (lf 58827831894059) (lf 6644342851) (lf 14564335777)) (node (node (lf 7822122132367603810436) (lf 1966085) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 35737416605737) (lf 8560226109437932765320) (lf 131957033337000)) (node (node (lf 6241361941) (lf 16912449553) (lf 6241361941) (lf 6241361941)) (lf 66524279021593) (lf 8781650092566125297862) (lf 131957436268718))) (node (node (node (lf 1089541) (lf 3326223) (lf 1089541) (lf 1089541)) (node (lf 125906229436579) (lf 128658162139236) (lf 125906229436579) (lf 125906229436579)) (lf 69823350956079) (lf 68725718556701)) (node (node (lf 1695919) (lf 3342673) (lf 1695919) (lf 1695919)) (lf 1053944578930204834) (lf 55531042054213) (lf 7181459491)) (node (node (lf 18143619751945) (lf 12080021511) (lf 18143619751945) (lf 18143619751945)) (lf 8855301943827497287824) (lf 129207314784459) (lf 1071986469458493610)) (node (node (lf 4228128799) (lf 10201579544) (lf 4228128799) (lf 4228128799)) (lf 34638710399019) (lf 5704933395) (lf 141303419314385))) (node (node (node (lf 1368199) (lf 3277089) (lf 1368199) (lf 1368199)) (lf 11342766243) (lf 35738356162593) (lf 16980353229)) (node (node (lf 1812127763) (lf 3285391) (lf 1812127763) (lf 1812127763)) (lf 15906218155) (lf 7822338331541218279556) (lf 130307497435301)) (node (node (lf 7969822190145161576584) (lf 1966087) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 33538661720085) (lf 7315628109) (lf 139104396091627)) (node (node (lf 12819095703) (lf 116560312827956) (lf 12819095703) (lf 12819095703)) (lf 855787295844155546) (lf 119311307415701) (lf 8389492796))) (node (node (node (lf 630789) (lf 3211569) (lf 630789) (lf 630789)) (lf 97318121824421) (lf 106115557105825) (lf 122610177917086)) (node (node (lf 46732801155093) (lf 12080021509) (lf 46732801155093) (lf 46732801155093)) (lf 4228243495) (lf 113263053914246) (lf 7047258185)) (node (node (lf 102815008776339) (lf 12885426193) (lf 102815008776339) (lf 102815008776339)) (lf 1515687) (lf 6375989323) (lf 9298240007368016167084)) (node (node (lf 12953329817) (lf 138550948364346) (lf 12953329817) (lf 12953329817)) (lf 68723839311917) (lf 51682550005782) (lf 69826371108926)))) (node (node (node (node (lf 548899) (lf 3326217) (lf 548899) (lf 548899)) (node (lf 29140078370853) (lf 125358553464916) (lf 29140078370853) (lf 29140078370853)) (lf 139101174472861) (lf 122060556427466)) (node (node (lf 385055) (lf 3195205) (lf 385055) (lf 385055)) (lf 102816082665643) (lf 3615931174303144902723) (lf 1153043565163249824)) (node (node (lf 1677910035) (lf 16912449541) (lf 1677910035) (lf 1677910035)) (lf 106114751783085) (lf 1663051) (lf 59930565173323)) (node (node (lf 12684861595) (lf 92369177608216) (lf 12684861595) (lf 12684861595)) (lf 12416622761) (lf 14027448525) (lf 132507192107217))) (node (node (node (lf 565253) (lf 3277077) (lf 565253) (lf 565253)) (node (lf 125906229502117) (lf 15301853284) (lf 125906229502117) (lf 125906229502117)) (lf 11732417495893935505438) (lf 14832853205)) (node (node (lf 270353) (lf 3277149) (lf 270353) (lf 270353)) (lf 3020251173) (lf 97926681115941660810297348) (lf 55531981545509)) (node (node (lf 252219172996677640) (lf 12885426183) (lf 252219172996677640) (lf 252219172996677640)) (lf 3557187603) (lf 129207314768067) (lf 68726792478821)) (node (node (lf 6375596059) (lf 109962437656616) (lf 6375596059) (lf 6375596059)) (lf 34638576115755) (lf 6107586627) (lf 9445818464107210014896))) (node (node (node (lf 79790579942186610048679940) (lf 3227941) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 1384489) (lf 292768064398032928) (lf 9298154428528259072156)) (node (node (lf 5570256915) (lf 3219847) (lf 5570256915) (lf 5570256915)) (lf 12684992677) (lf 8412670172896167501956) (lf 129757741613220)) (node (node (lf 50031738740763) (lf 16912449543) (lf 50031738740763) (lf 50031738740763)) (lf 270245118056103956) (lf 14832738507) (lf 130307900350669)) (node (node (lf 1318945) (lf 16107601972) (lf 1318945) (lf 1318945)) (lf 35738222026805) (lf 120960776315028) (lf 141304224653533))) (node (node (node (lf 9887797121271134814212) (lf 3195187) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 128104984289445) (lf 141300197695649) (lf 14967087265)) (node (node (lf 83418980840616371454885892) (lf 12885426181) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 11879702695) (lf 468414498119122952) (lf 7047028777)) (node (node (lf 837756402579759250) (lf 14227767313) (lf 837756402579759250) (lf 837756402579759250)) (lf 1368215) (lf 7449862223) (lf 1957999)) (node (node (lf 2885984291) (lf 119859653066816) (lf 2885984291) (lf 2885984291)) (lf 95507501207548606221221916) (lf 14564270233) (lf 17249050817)))) (node (node (node (node (lf 1597573) (lf 3260685) (lf 1597573) (lf 1597573)) (node (lf 88253503491431971867082756) (lf 138552693194836) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 9298023808194401697964) (lf 122060489179290)) (node (node (lf 1302673) (lf 3162443) (lf 1302673) (lf 1302673)) (lf 129205167038635) (lf 111063963566275) (lf 827491)) (node (node (lf 10671562903) (lf 139271) (lf 10671562903) (lf 10671562903)) (lf 132504104607919) (lf 12175256455500821782594) (lf 495455339820105802)) (node (node (lf 14832378013) (lf 109961363914776) (lf 14832378013) (lf 14832378013)) (lf 12416524441) (lf 14027432137) (lf 132507192074417))) (node (node (node (lf 1613957) (lf 3277079) (lf 1613957) (lf 1613957)) (node (lf 8412526040113556504708) (lf 15704506474) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 106115691405471) (lf 121510733455565)) (node (node (lf 1319057) (lf 3342687) (lf 1319057) (lf 1319057)) (lf 4094042157) (lf 125907571876035) (lf 486445941139456068)) (node (node (lf 88520954912905) (lf 14227767303) (lf 88520954912905) (lf 88520954912905)) (lf 1482805) (lf 5167996997) (lf 68726792478765)) (node (node (lf 3468267126628559306774) (lf 128654135607336) (lf 3468267126628559306774) (lf 3468267126628559306774)) (lf 279256166205571098) (lf 51132995624981) (lf 9445818463007429755056))) (node (node (node (lf 6198790635083801870468) (lf 3227943) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 26940786663433) (lf 106115691421857) (lf 6376087583)) (node (node (lf 10403111059) (lf 139269) (lf 10403111059) (lf 10403111059)) (lf 1433647) (lf 5302198343) (lf 7449665575)) (node (node (lf 10404369013426501156891) (lf 10200743953) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 103915996881045) (lf 14832738501) (lf 139104396091621)) (node (node (lf 10625612834976808796176) (lf 105565599039546) (lf 10625612834976808796176) (lf 10625612834976808796176)) (lf 33539064504365) (lf 6376022087) (lf 140754468700348))) (node (node (node (lf 1286277) (lf 3211577) (lf 1286277) (lf 1286277)) (lf 8560118009301034123428) (lf 9445602264933595545760) (lf 17248805073)) (node (node (lf 99516339626131) (lf 14227767301) (lf 99516339626131) (lf 99516339626131)) (lf 12819226795) (lf 128107668906183) (lf 66527500509225)) (node (node (lf 1286173) (lf 15301640209) (lf 1286173) (lf 1286173)) (lf 35737953542169) (lf 14966989007) (lf 69826438324303)) (node (node (lf 3422871587) (lf 12885884992) (lf 3422871587) (lf 3422871587)) (lf 106115557187757) (lf 52233044189211) (lf 3187075)))) (node (node (node (node (lf 1335443) (lf 3211535) (lf 1335443) (lf 1335443)) (node (lf 99517145063587) (lf 16107913306) (lf 99517145063587) (lf 99517145063587)) (lf 9298023808193998979228) (lf 51133398294557)) (node (node (lf 1433735) (lf 3342667) (lf 1433735) (lf 1433735)) (lf 129205167022243) (lf 46734412128323) (lf 876643)) (node (node (lf 13745439023113) (lf 10200743943) (lf 13745439023113) (lf 13745439023113)) (lf 132504104607913) (lf 120410416455883) (lf 130307900137643)) (node (node (lf 8117414157133615939732) (lf 128653061865496) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 106115288604825) (lf 8855378520966094717072) (lf 132507057856721))) (node (node (node (lf 319495) (lf 3277083) (lf 319495) (lf 319495)) (node (lf 3154452519) (lf 16912449656) (lf 3154452519) (lf 3154452519)) (lf 12819325087) (lf 139103053766813)) (node (node (lf 1543675923) (lf 3309933) (lf 1543675923) (lf 1543675923)) (lf 7315365933) (lf 117111747322053) (lf 486445941139210276)) (node (node (lf 6789122479188201341064) (lf 15301640199) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 33538661834789) (lf 6241787981) (lf 13429720636300764741676)) (node (node (lf 14966595743) (lf 11275321384) (lf 14966595743) (lf 14966595743)) (lf 103916399583387) (lf 50583239802900) (lf 6577340466))) (node (node (node (lf 368657) (lf 3244331) (lf 368657) (lf 368657)) (lf 3837174995301750325284) (lf 141300197744817) (lf 8523603999)) (node (node (lf 46730922074131) (lf 10200743941) (lf 46730922074131) (lf 46730922074131)) (lf 7449485359) (lf 647239) (lf 60480119423014)) (node (node (lf 120407194837147) (lf 12080021521) (lf 120407194837147) (lf 120407194837147)) (lf 101167217803412) (lf 1695823) (lf 139104396091565)) (node (node (lf 12953329823) (lf 125356808634426) (lf 12953329823) (lf 12953329823)) (lf 68723570860061) (lf 6308905030) (lf 69826438225983))) (node (node (node (lf 1679517) (lf 3277117) (lf 1679517) (lf 1679517)) (lf 8560118009301034107016) (lf 1597507) (lf 14832836769)) (node (node (lf 117108525703317) (lf 15301640197) (lf 117108525703317) (lf 117108525703317)) (lf 16040583343) (lf 128106595131529) (lf 132506789159081)) (node (node (lf 2214830101) (lf 1966097) (lf 2214830101) (lf 2214830101)) (lf 66524279119897) (lf 16040714443) (lf 13503584176538449985582)) (node (node (lf 11208532131) (lf 119860189937736) (lf 11208532131) (lf 11208532131)) (lf 103916399665309) (lf 423388948615282714) (lf 3252619))))) (node (node (node (node (node (lf 286727) (lf 3178761) (lf 286727) (lf 286727)) (node (lf 29139809902627) (lf 138551887888456) (lf 29139809902627) (lf 29139809902627)) (lf 106115557138589) (lf 122610379350171)) (node (node (lf 647185) (lf 3309887) (lf 647185) (lf 647185)) (lf 58827831861283) (lf 5033746499) (lf 17248755873)) (node (node (lf 7822230220957683957892) (lf 1966213) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 11215841098488869093392) (lf 8560262138234951729288) (lf 1925227)) (node (node (lf 6241624093) (lf 16912621692) (lf 6241624093) (lf 6241624093)) (lf 11511056563710483300376) (lf 1712209) (lf 131957436039342))) (node (node (node (lf 73733) (lf 3178773) (lf 73733) (lf 73733)) (node (lf 99517413531813) (lf 16107995236) (lf 99517413531813) (lf 99517413531813)) (lf 69823350956063) (lf 12839352759550854397980)) (node (node (lf 927837191354318982) (lf 3178845) (lf 927837191354318982) (lf 927837191354318982)) (lf 1053944579064422562) (lf 55531042086981) (lf 1876069)) (node (node (lf 252219172996694036) (lf 12080701492) (lf 252219172996694036) (lf 252219172996694036)) (lf 8855301943827363070096) (lf 120410416439491) (lf 129758144315562)) (node (node (lf 6375612447) (lf 98967321215016) (lf 6375612447) (lf 6375612447)) (lf 34638710399003) (lf 745555) (lf 141303419314353))) (node (node (node (lf 1630343) (lf 3326241) (lf 1630343) (lf 1630343)) (lf 11745435815) (lf 35738221944865) (lf 16980353181)) (node (node (lf 3422740499) (lf 3309935) (lf 3422740499) (lf 3422740499)) (lf 11879686309) (lf 8412634141899923931268) (lf 129757943210180)) (node (node (lf 7969822190145161560200) (lf 1966215) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 270246767524986916) (lf 3984911095072614334532) (lf 132507057873101)) (node (node (lf 14966579351) (lf 119858847760436) (lf 14966579351) (lf 14966579351)) (lf 103366643761306) (lf 121510330671253) (lf 8389361724))) (node (node (node (lf 368669) (lf 3244337) (lf 368669) (lf 368669)) (lf 128104447402149) (lf 141300197728433) (lf 14967087321)) (node (node (lf 46732801187861) (lf 12080685108) (lf 46732801187861) (lf 46732801187861)) (lf 7449468967) (lf 1646665) (lf 7047258153)) (node (node (lf 120407194820755) (lf 12886089792) (lf 120407194820755) (lf 120407194820755)) (lf 1515671) (lf 7449731147) (lf 8855504637150434525356)) (node (node (lf 7084274890716363292816) (lf 12483280954) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 68723839311901) (lf 14564368585) (lf 69826371108926)))) (node (node (node (node (lf 9518817198302440767492) (lf 3178765) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 55528357437477) (lf 128657088397396) (lf 55528357437477) (lf 55528357437477)) (lf 139100905971885) (lf 122060556427418)) (node (node (lf 647199) (lf 3227973) (lf 647199) (lf 647199)) (lf 129204361732267) (lf 13356277955) (lf 1153043565163184288)) (node (node (lf 2080579607) (lf 16912523388) (lf 2080579607) (lf 2080579607)) (lf 132503030849709) (lf 58829979623499) (lf 59930565173291)) (node (node (lf 14832345243) (lf 98966247473176) (lf 14832345243) (lf 14832345243)) (lf 12416622745) (lf 14027448521) (lf 132507192107185))) (node (node (node (lf 1122437) (lf 3162391) (lf 1122437) (lf 1122437)) (node (lf 6641602578041397330052) (lf 16108044394) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 11732696719070832476190) (lf 14832853197)) (node (node (lf 401425) (lf 3342685) (lf 401425) (lf 401425)) (lf 4094009387) (lf 97926681115943859833552900) (lf 59930430971973)) (node (node (lf 88520954929301) (lf 12886007872) (lf 88520954929301) (lf 88520954929301)) (lf 3959840803) (lf 981897982156300482) (lf 59930565189709)) (node (node (lf 4228112407) (lf 116559507521576) (lf 4228112407) (lf 4228112407)) (lf 34638576115739) (lf 6107586579) (lf 8892402629997261095088))) (node (node (node (lf 79791760533807327459983364) (lf 3309861) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 26940786663461) (lf 292766964886405152) (lf 1826911)) (node (node (lf 3025491222364862709779) (lf 57349) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 15906218149) (lf 1630279) (lf 1062977070777794724)) (node (node (lf 50031738707987) (lf 16912539772) (lf 50031738707987) (lf 50031738707987)) (lf 270246767524872212) (lf 15906480331) (lf 130307900350637)) (node (node (lf 35736342749209) (lf 12080578612) (lf 35736342749209) (lf 35736342749209)) (lf 35738222026797) (lf 118761551593620) (lf 141304224653501))) (node (node (node (lf 1286289) (lf 3227955) (lf 1286289) (lf 1286289)) (lf 128105521160357) (lf 141300197630113) (lf 14967054545)) (node (node (lf 86321931657363) (lf 12885991488) (lf 86321931657363) (lf 86321931657363)) (lf 12819243183) (lf 468418346611163144) (lf 66527500738633)) (node (node (lf 981871590655615122) (lf 14228267092) (lf 981871590655615122) (lf 981871590655615122)) (lf 104465954029718) (lf 4058707078566841499718) (lf 8523735147)) (node (node (lf 3422855203) (lf 125357211287616) (lf 3422855203) (lf 3422855203)) (lf 95509714830349899919622172) (lf 119311240331416) (lf 17248952513)))) (node (node (node (node (lf 1204359) (lf 3293453) (lf 1204359) (lf 1204359)) (node (lf 88255274378863047984037892) (lf 14228111444) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 9298023808194401697948) (lf 1810525)) (node (node (lf 1433745) (lf 3195211) (lf 1433745) (lf 1433745)) (lf 102816082649251) (lf 1613893) (lf 7181475939)) (node (node (lf 10671546515) (lf 1187847) (lf 10671546515) (lf 10671546515)) (lf 106114751766697) (lf 12175328513094859710530) (lf 495455339820105770)) (node (node (lf 12684861589) (lf 116558433779736) (lf 12684861589) (lf 12684861589)) (lf 106115288703145) (lf 132505178579145) (lf 141303419363537))) (node (node (node (lf 1105927) (lf 3162395) (lf 1105927) (lf 1105927)) (node (lf 8412526040113757855876) (lf 1966200) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 12953575599) (lf 139103053766869)) (node (node (lf 1450129) (lf 3178861) (lf 1450129) (lf 1450129)) (lf 7315267629) (lf 117111747289283) (lf 486445941139456036)) (node (node (lf 101715631349909) (lf 14228185172) (lf 101715631349909) (lf 101715631349909)) (lf 33538930286643) (lf 6241755211) (lf 68726792429645)) (node (node (lf 10805829787) (lf 16107503656) (lf 10805829787) (lf 10805829787)) (lf 270248416591036442) (lf 46734814781461) (lf 811091))) (node (node (node (lf 7379382255801213173892) (lf 3309863) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 57727649128487) (lf 141300197744829) (lf 69825364451407)) (node (node (lf 84672462880915) (lf 1187845) (lf 84672462880915) (lf 84672462880915)) (lf 3288719403) (lf 5302198343) (lf 60480119652422)) (node (node (lf 10404369013426366930962) (lf 10201735192) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 846777897163456660) (lf 15906480325) (lf 132507057823949)) (node (node (lf 106113677910173) (lf 109963645616186) (lf 106113677910173) (lf 106113677910173)) (lf 33539064504349) (lf 6376022039) (lf 1153060608667254972))) (node (node (node (lf 1417349) (lf 3227961) (lf 1417349) (lf 1417349)) (lf 8560081976655523119240) (lf 9445602264933595480224) (lf 14966988961)) (node (node (lf 117108525670547) (lf 14228168788) (lf 117108525670547) (lf 117108525670547)) (lf 16040452267) (lf 119311039013061) (lf 132506789388489)) (node (node (lf 1946378261) (lf 15302008932) (lf 1946378261) (lf 1946378261)) (lf 66524816023605) (lf 16040730831) (lf 69826438324271)) (node (node (lf 3422904355) (lf 138551351017536) (lf 3422904355) (lf 3422904355)) (lf 106115557187741) (lf 51133398278171) (lf 3195139)))) (node (node (node (node (lf 1597587) (lf 3244303) (lf 1597587) (lf 1597587)) (node (lf 125905424130211) (lf 14630715482) (lf 125905424130211) (lf 125905424130211)) (lf 1564735) (lf 68725718605901)) (node (node (lf 1695879) (lf 3178833) (lf 1695879) (lf 1695879)) (lf 837765199746654370) (lf 55531042021443) (lf 811075)) (node (node (lf 31337759301653) (lf 10201653272) (lf 31337759301653) (lf 31337759301653)) (lf 7084346957107568115856) (lf 129206509478091) (lf 131407411765419)) (node (node (lf 1302559) (lf 16107372568) (lf 1302559) (lf 1302559)) (lf 864792845361676440) (lf 696403) (lf 132507057856689))) (node (node (node (lf 581639) (lf 3178785) (lf 581639) (lf 581639)) (node (lf 3154436131) (lf 1032312) (lf 3154436131) (lf 3154436131)) (lf 864796144299262110) (lf 14832804045)) (node (node (lf 1812111379) (lf 3342701) (lf 1812111379) (lf 1812111379)) (lf 11879686315) (lf 125907840344261) (lf 130307766132933)) (node (node (lf 7969714099905612644488) (lf 15301927012) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 33538661834773) (lf 7315529805) (lf 13429788191944845393964)) (node (node (lf 10671579287) (lf 102266661453876) (lf 10671579287) (lf 10671579287)) (lf 105015911211163) (lf 46734747664404) (lf 2072701))) (node (node (node (lf 630801) (lf 3260715) (lf 630801) (lf 630801)) (lf 3837174991453258285064) (lf 141300197744801) (lf 12913288357382577569822)) (node (node (lf 46732801122323) (lf 10201636888) (lf 46732801122323) (lf 46732801122323)) (lf 3154468903) (lf 113812943986883) (lf 60479716769830)) (node (node (lf 102814874558611) (lf 12080783412) (lf 102814874558611) (lf 102814874558611)) (lf 103366241058964) (lf 5436465223) (lf 139104127590605)) (node (node (lf 106113677893785) (lf 128655343566906) (lf 106113677893785) (lf 106113677893785)) (lf 35738221977645) (lf 6308904982) (lf 8523726942))) (node (node (node (lf 1679533) (lf 3309885) (lf 1679533) (lf 1679533)) (lf 1400875) (lf 4765294659) (lf 17248788689)) (node (node (lf 117110136316053) (lf 15301910628) (lf 117110136316053) (lf 117110136316053)) (lf 8781505959783715651750) (lf 128107668971721) (lf 131957033566408)) (node (node (lf 4093911069) (lf 1966225) (lf 4093911069) (lf 4093911069)) (lf 35737953443865) (lf 14966972615) (lf 132507192090831)) (node (node (lf 11476967587) (lf 125357748158536) (lf 11476967587) (lf 11476967587)) (lf 139100906021045) (lf 423388948615217178) (lf 3260675))))) (node (node (node (node (node (lf 286739) (lf 3211529) (lf 286739) (lf 286739)) (node (lf 55528088969251) (lf 13422805064) (lf 55528088969251) (lf 55528088969251)) (lf 139101174472885) (lf 121510733373595)) (node (node (lf 253959) (lf 3350935) (lf 253959) (lf 253959)) (lf 10994520702001000833058) (lf 6644359235) (lf 1153043565163249872)) (node (node (lf 7822230220957885309060) (lf 983045) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 11215908654132681342992) (lf 8560262142083443769480) (lf 61030211084363)) (node (node (lf 10805813403) (lf 1032209) (lf 10805813403) (lf 10805813403)) (lf 11511308769138242289688) (lf 1513254010252525584) (lf 131407344681134))) (node (node (node (lf 172037) (lf 3195157) (lf 172037) (lf 172037)) (node (lf 125905692598437) (lf 15301804132) (lf 125905692598437) (lf 125905692598437)) (lf 69823216705583) (lf 12839492372788973043740)) (node (node (lf 1187857) (lf 3195229) (lf 1187857) (lf 1187857)) (lf 1417261) (lf 97926090784102505085681668) (lf 59930162520133)) (node (node (lf 252215324504653832) (lf 12482723847) (lf 252215324504653832) (lf 252215324504653832)) (lf 3959857203) (lf 129206509461699) (lf 130857655943338)) (node (node (lf 2080595991) (lf 102265856147496) (lf 2080595991) (lf 2080595991)) (lf 33539064487979) (lf 680003) (lf 132506789224625))) (node (node (node (lf 1122313) (lf 3178789) (lf 1122313) (lf 1122313)) (lf 11745419427) (lf 292768064666533936) (lf 139103053717709)) (node (node (lf 5570224147) (lf 3252619) (lf 5570224147) (lf 5570224147)) (lf 12685025453) (lf 8412670170696942895236) (lf 129757943210148)) (node (node (lf 1269787) (lf 983047) (lf 1269787) (lf 1269787)) (lf 270246767524986900) (lf 14027432139) (lf 132507057873069)) (node (node (lf 14966841503) (lf 125356405981236) (lf 14966841503) (lf 14966841503)) (lf 104466155389082) (lf 120960776315076) (lf 68726725247036))) (node (node (node (lf 630813) (lf 3309873) (lf 630813) (lf 630813)) (lf 128104984289447) (lf 141300197728417) (lf 14967087313)) (node (node (lf 83417800140907063963435012) (lf 12482723845) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 7449600047) (lf 40136939708425) (lf 8121032777)) (node (node (lf 120409073901723) (lf 13422362641) (lf 120409073901723) (lf 120409073901723)) (lf 12819161239) (lf 6375989319) (lf 9298240007368015970476)) (node (node (lf 1335331) (lf 109964048269376) (lf 1335331) (lf 1335331)) (lf 68723570810925) (lf 14564368537) (lf 17249050865)))) (node (node (node (node (lf 1204357) (lf 3195149) (lf 1204357) (lf 1204357)) (node (lf 55528894308389) (lf 16107864148) (lf 55528894308389) (lf 55528894308389)) (lf 139100905971869) (lf 999920078253801626)) (node (node (lf 647215) (lf 3293509) (lf 647215) (lf 647215)) (lf 102815948431523) (lf 13624713411) (lf 1153043564894748832)) (node (node (lf 10256524826167014998022) (lf 1032197) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 106114751783081) (lf 58829979639883) (lf 59930564976683)) (node (node (lf 10805813397) (lf 102264782405656) (lf 10805813397) (lf 10805813397)) (lf 12953526441) (lf 132505178595529) (lf 141303419363561))) (node (node (node (lf 1220741) (lf 3211543) (lf 1220741) (lf 1220741)) (node (lf 8412490009117514285188) (lf 15704457322) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 12953575611) (lf 16980353243)) (node (node (lf 663569) (lf 3162463) (lf 663569) (lf 663569)) (lf 7315234859) (lf 112713432342723) (lf 59930430971941)) (node (node (lf 88520954929289) (lf 13422362631) (lf 88520954929289) (lf 88520954929289)) (lf 3959840787) (lf 1053955576194228418) (lf 59930565189677)) (node (node (lf 6375596055) (lf 119858042454056) (lf 6375596055) (lf 6375596055)) (lf 279256166205636650) (lf 1744981) (lf 9445818464107209818288))) (node (node (node (lf 79791760605864921497911300) (lf 3162407) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 31338833174565) (lf 106115691421881) (lf 6376087631)) (node (node (lf 10134659219) (lf 1105925) (lf 10134659219) (lf 10134659219)) (lf 15906349229) (lf 4899528771) (lf 7449894983)) (node (node (lf 10404224882845128286226) (lf 1032199) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 103916265447589) (lf 14027432133) (lf 139104127639757)) (node (node (lf 35736342732825) (lf 138550545711156) (lf 35736342732825) (lf 35736342732825)) (lf 35738222026781) (lf 120960574849172) (lf 140754468831452))) (node (node (node (lf 1417361) (lf 3277107) (lf 1417361) (lf 1417361)) (lf 128105521225897) (lf 7121298999747529801888) (lf 17248805081)) (node (node (lf 99516071190675) (lf 13422362629) (lf 99516071190675) (lf 99516071190675)) (lf 16040468655) (lf 468418346611146760) (lf 66527500738601)) (node (node (lf 981886983952629915) (lf 14630469649) (lf 981886983952629915) (lf 981886983952629915)) (lf 1515577) (lf 14027448523) (lf 7449960527)) (node (node (lf 6644080675) (lf 128655746220096) (lf 6644080675) (lf 6644080675)) (lf 95509714816837451367415836) (lf 1794139) (lf 141304157569216)))) (node (node (node (node (lf 1335431) (lf 3326221) (lf 1335431) (lf 1335431)) (node (lf 88255274414894044026257412) (lf 125358956118106) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 9298023808194401632412) (lf 51133398294605)) (node (node (lf 1695889) (lf 3244363) (lf 1695889) (lf 1695889)) (lf 129204361715875) (lf 46734143692867) (lf 6778806339)) (node (node (lf 711652314142883974) (lf 1105937) (lf 711652314142883974) (lf 711652314142883974)) (lf 132503030833321) (lf 12175328519692063703115) (lf 486447590205374506)) (node (node (lf 14832345237) (lf 119856968712216) (lf 14832345237) (lf 14832345237)) (lf 106115288703129) (lf 16174948557) (lf 132507191877809))) (node (node (node (lf 73735) (lf 3195163) (lf 73735) (lf 73735)) (node (lf 1368103) (lf 16913399932) (lf 1368103) (lf 1368103)) (lf 12953575583) (lf 121510733455517)) (node (node (lf 1712273) (lf 3195245) (lf 1712273) (lf 1712273)) (lf 4094009381) (lf 125907840311491) (lf 468429893160960036)) (node (node (lf 119307280490633) (lf 14630469639) (lf 119307280490633) (lf 119307280490633)) (lf 31339638579237) (lf 7315497035) (lf 68726792429613)) (node (node (lf 10805829783) (lf 11275272232) (lf 10805829783) (lf 10805829783)) (lf 279255615845777434) (lf 51132995510293) (lf 811059))) (node (node (node (lf 7379454313395251101828) (lf 3162411) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 31338833174537) (lf 106115691389105) (lf 69825364451359)) (node (node (lf 1220629) (lf 1089553) (lf 1220629) (lf 1220629)) (lf 3288719399) (lf 598087) (lf 60480119652390)) (node (node (lf 87421711769747) (lf 11274616849) (lf 87421711769747) (lf 87421711769747)) (lf 103366442524836) (lf 15906611405) (lf 132507057823917)) (node (node (lf 106113677910169) (lf 116560715481146) (lf 106113677910169) (lf 106113677910169)) (lf 68723570860085) (lf 5570617367) (lf 139104060407996))) (node (node (node (lf 1679493) (lf 3277113) (lf 1679493) (lf 1679493)) (lf 8560118005452542083208) (lf 9445602264933327044768) (lf 17248805025)) (node (node (lf 117110136283283) (lf 14630469637) (lf 117110136283283) (lf 117110136283283)) (lf 12819226791) (lf 128107132035269) (lf 132506789388457)) (node (node (lf 4093878299) (lf 15704342545) (lf 4093878299) (lf 4093878299)) (lf 31339638497305) (lf 13893198023) (lf 8523735119)) (node (node (lf 6644129827) (lf 12885934144) (lf 6644129827) (lf 6644129827)) (lf 139101174472891) (lf 52232909905947) (lf 3219847)))) (node (node (node (node (lf 1597603) (lf 3260687) (lf 1597603) (lf 1597603)) (node (lf 99517413499043) (lf 138553095848026) (lf 99517413499043) (lf 99517413499043)) (lf 35738356244511) (lf 68725718605853)) (node (node (lf 1433759) (lf 3211601) (lf 1433759) (lf 1433759)) (lf 1053937981860438178) (lf 46734412161093) (lf 811043)) (node (node (lf 18143619768329) (lf 11274616839) (lf 18143619768329) (lf 18143619768329)) (lf 8855234388183685070992) (lf 120410282221763) (lf 130857723322570)) (node (node (lf 2214846491) (lf 10201530392) (lf 2214846491) (lf 2214846491)) (lf 1531963) (lf 6107603027) (lf 141303419347121))) (node (node (node (lf 1122439) (lf 3211553) (lf 1122439) (lf 1122439)) (node (lf 10846892702916925472774) (lf 16912466044) (lf 10846892702916925472774) (lf 10846892702916925472774)) (lf 1581121) (lf 16980353237)) (node (node (lf 3422724115) (lf 3162479) (lf 3422724115) (lf 3422724115)) (lf 11611234469) (lf 125908377215173) (lf 130307766132901)) (node (node (lf 7969822190145161576596) (lf 15704342535) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 29140480991253) (lf 6241755205) (lf 13429788191944442740780)) (node (node (lf 12819095707) (lf 105565196386356) (lf 12819095707) (lf 12819095707)) (lf 104466222637226) (lf 414377900465750036) (lf 68726792364093))) (node (node (node (lf 237573) (lf 3309867) (lf 237573) (lf 237573)) (lf 3837174995301750325256) (lf 106115557171361) (lf 14967070927)) (node (node (lf 29139004497941) (lf 11274616837) (lf 29139004497941) (lf 29139004497941)) (lf 4228243499) (lf 109964519030918) (lf 1908841)) (node (node (lf 120407060603027) (lf 12482723857) (lf 120407060603027) (lf 120407060603027)) (lf 846777897163456660) (lf 6376005711) (lf 139104127590573)) (node (node (lf 10805813401) (lf 16107651130) (lf 10805813401) (lf 10805813401)) (lf 35738221977629) (lf 5503500310) (lf 8523726910))) (node (node (node (lf 918828892453732484) (lf 3162431) (lf 918828892453732484) (lf 918828892453732484)) (lf 58827026571307) (lf 5033730115) (lf 14832771233)) (node (node (lf 117110136348821) (lf 15704342533) (lf 117110136348821) (lf 117110136348821)) (lf 1450033) (lf 8560262142083443769540) (lf 131957033566376)) (node (node (lf 6241394717) (lf 983057) (lf 6241394717) (lf 6241394717)) (lf 66524816023593) (lf 16040714439) (lf 132507192090799)) (node (node (lf 11476983971) (lf 128656283091016) (lf 11476983971) (lf 11476983971)) (lf 139100906021037) (lf 414381199000682522) (lf 3293443))))) (node (node (node (node (node (lf 548883) (lf 3227913) (lf 548883) (lf 548883)) (node (lf 55528894275619) (lf 119860995244116) (lf 55528894275619) (lf 55528894275619)) (lf 139101174472877) (lf 122610245001371)) (node (node (lf 647175) (lf 3178821) (lf 647175) (lf 647175)) (lf 10994736874783114616866) (lf 5570650179) (lf 999920078052524192)) (node (node (lf 1237015) (lf 1089656) (lf 1237015) (lf 1237015)) (lf 97318524526761) (lf 8560262142083443753096) (lf 61030211084331)) (node (node (lf 10537361557) (lf 1187966) (lf 10537361557) (lf 10537361557)) (lf 12953526453) (lf 114912858317001) (lf 141303419363565))) (node (node (node (lf 303109) (lf 3227925) (lf 303109) (lf 303109)) (node (lf 125906229469349) (lf 138553766936676) (lf 125906229469349) (lf 125906229469349)) (lf 69823216705567) (lf 12839492372788972978204)) (node (node (lf 139273) (lf 3244381) (lf 139273) (lf 139273)) (lf 3288703019) (lf 97926681079912863791333380) (lf 59930162520101)) (node (node (lf 252219172996694024) (lf 12483354682) (lf 252219172996694024) (lf 252219172996694024)) (lf 3557187619) (lf 129207314800843) (lf 1941613)) (node (node (lf 4228112411) (lf 105564391079976) (lf 4228112411) (lf 4228112411)) (lf 33539064487963) (lf 679955) (lf 9445818464107210014928))) (node (node (node (lf 40134926082057) (lf 3195173) (lf 40134926082057) (lf 40134926082057)) (lf 783718705347707014) (lf 292768064666533920) (lf 139103053717661)) (node (node (lf 3422773267) (lf 3187075) (lf 3422773267) (lf 3422773267)) (lf 15906250925) (lf 8412670172895966150788) (lf 127558718357668)) (node (node (lf 50031738724379) (lf 1106040) (lf 50031738724379) (lf 50031738724379)) (lf 252230719546621972) (lf 13758980293) (lf 139104127639781)) (node (node (lf 8191210140627843104918) (lf 128654940913716) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 1548349) (lf 990910679573102740) (lf 68726725247036))) (node (node (node (lf 630829) (lf 3162419) (lf 630829) (lf 630829)) (lf 128105521160359) (lf 106115288670369) (lf 17248805085)) (node (node (lf 83418980732527781374738436) (lf 12483338298) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 11879702699) (lf 468418346611163204) (lf 8121032745)) (node (node (lf 120409073868947) (lf 13422960712) (lf 120409073868947) (lf 120409073868947)) (lf 1564839) (lf 7449731143) (lf 9298226494919463764140)) (node (node (lf 2617548835) (lf 116561118134336) (lf 2617548835) (lf 2617548835)) (lf 68723570810909) (lf 119311307448473) (lf 141304224686273)))) (node (node (node (node (lf 1335429) (lf 3244301) (lf 1335429) (lf 1335429)) (node (lf 55528894341157) (lf 14228062292) (lf 55528894341157) (lf 55528894341157)) (lf 7084401006900703232156) (lf 120960977551514)) (node (node (lf 9961593105864873607174) (lf 3342661) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 129204227498147) (lf 13624729795) (lf 1153042465383121056)) (node (node (lf 10268893331) (lf 1089662) (lf 10268893331) (lf 10268893331)) (lf 132503030849705) (lf 58829979607107) (lf 61030076801099)) (node (node (lf 12684894365) (lf 105563317338136) (lf 12684894365) (lf 12684894365)) (lf 12953526425) (lf 16174948559) (lf 132507192074449))) (node (node (node (lf 1351813) (lf 3227927) (lf 1351813) (lf 1351813)) (node (lf 8412526037914533249156) (lf 138554169589866) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 106115691405487) (lf 14832853149)) (node (node (lf 1187977) (lf 3318163) (lf 1187977) (lf 1187977)) (lf 3288703013) (lf 117111478853827) (lf 59930162274341)) (node (node (lf 119307817394327) (lf 13422878792) (lf 119307817394327) (lf 119307817394327)) (lf 11289668610479358230546) (lf 1679437) (lf 68726792478797)) (node (node (lf 6375858207) (lf 125355600674856) (lf 6375858207) (lf 6375858207)) (lf 279256166205636634) (lf 51132995625029) (lf 9445818464106941382832))) (node (node (node (lf 110512261243017) (lf 3211559) (lf 110512261243017) (lf 110512261243017)) (lf 22542605918217) (lf 106115691421873) (lf 8523604059)) (node (node (lf 10403094675) (lf 1089543) (lf 10403094675) (lf 10403094675)) (lf 8707709976289488486564) (lf 4899528771) (lf 6644359207)) (node (node (lf 10404368998033204142098) (lf 1106046) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 103916265447573) (lf 15906513101) (lf 139104127639725)) (node (node (lf 10625473221738958618640) (lf 12080627764) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 68723839311931) (lf 990910679573102740) (lf 140754468831420))) (node (node (node (lf 1679505) (lf 3309875) (lf 1679505) (lf 1679505)) (lf 6789194545579406164104) (lf 9445602264933595545776) (lf 14967054497)) (node (node (lf 117108257235091) (lf 13422862408) (lf 117108257235091) (lf 117108257235091)) (lf 11745452199) (lf 128106595147973) (lf 57731139051561)) (node (node (lf 981886983952621714) (lf 14630920282) (lf 981886983952621714) (lf 981886983952621714)) (lf 35737953542185) (lf 14027448519) (lf 7449960495)) (node (node (lf 2886000675) (lf 16107700288) (lf 2886000675) (lf 2886000675)) (lf 106115557187765) (lf 52233044189259) (lf 3162371)))) (node (node (node (node (lf 1597575) (lf 3162383) (lf 1597575) (lf 1597575)) (node (lf 95119098552483) (lf 128657491050586) (lf 95119098552483) (lf 95119098552483)) (lf 9298010295745849426076) (lf 68725718605909)) (node (node (lf 1302663) (lf 3293515) (lf 1302663) (lf 1302663)) (lf 129205167055019) (lf 55530236715075) (lf 6778806307)) (node (node (lf 1253401) (lf 1187975) (lf 1253401) (lf 1253401)) (lf 132504104607917) (lf 113813212455107) (lf 495454789460115498)) (node (node (lf 14832607389) (lf 125354526933016) (lf 14832607389) (lf 14832607389)) (lf 101716973658265) (lf 16174948553) (lf 141303419347177))) (node (node (node (lf 188423) (lf 3244315) (lf 188423) (lf 188423)) (node (lf 2751782947) (lf 1966206) (lf 2751782947) (lf 2751782947)) (lf 12819325103) (lf 139103053766861)) (node (node (lf 1204243) (lf 3244397) (lf 1204243) (lf 1204243)) (lf 7315234853) (lf 125908377182403) (lf 486444291670442020)) (node (node (lf 119309428072601) (lf 14630838362) (lf 119309428072601) (lf 119309428072601)) (lf 31339638579221) (lf 5436448837) (lf 13429788191944845590572)) (node (node (lf 12819112095) (lf 138549740404776) (lf 12819112095) (lf 12819112095)) (lf 105016045559963) (lf 50583239802948) (lf 679987))) (node (node (node (lf 237585) (lf 3195179) (lf 237585) (lf 237585)) (lf 26940786647049) (lf 106115691323553) (lf 8523604047)) (node (node (lf 29138736029715) (lf 1187973) (lf 29138736029715) (lf 29138736029715)) (lf 4228259887) (lf 581699) (lf 57181181886502)) (node (node (lf 102815008792731) (lf 11275477032) (lf 102815008792731) (lf 102815008792731)) (lf 103366442524820) (lf 8707854109071898132676) (lf 139104396091597)) (node (node (lf 10805829785) (lf 119859250413626) (lf 10805829785) (lf 10805829785)) (lf 68723570860077) (lf 6375923735) (lf 1153060608667254972))) (node (node (node (lf 1417373) (lf 3309881) (lf 1417373) (lf 1417373)) (lf 8560118009301034123400) (lf 9445602263833815416992) (lf 17248788697)) (node (node (lf 99516339658901) (lf 14630821978) (lf 99516339658901) (lf 99516339658901)) (lf 16040452263) (lf 128107668906181) (lf 128108474212521)) (node (node (lf 6241361947) (lf 15704662122) (lf 6241361947) (lf 6241361947)) (lf 66524279119913) (lf 14966972619) (lf 8523735087)) (node (node (lf 3615787041520735256611) (lf 116561655005256) (lf 3615787041520735256611) (lf 3615787041520735256611)) (lf 103916399665325) (lf 423388948615282762) (lf 3227907)))) (node (node (node (node (lf 873787397950718084) (lf 3293455) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 125905692565667) (lf 14630764634) (lf 125905692565667) (lf 125905692565667)) (lf 69823350956091) (lf 68725718556749)) (node (node (lf 1695903) (lf 3293521) (lf 1695903) (lf 1695903)) (lf 1053944579064430763) (lf 55530505183301) (lf 7181459523)) (node (node (lf 31337759301641) (lf 11275395112) (lf 31337759301641) (lf 31337759301641)) (lf 8855301943827497320592) (lf 129206375243971) (lf 130857723322538)) (node (node (lf 2214846487) (lf 138548666662936) (lf 2214846487) (lf 2214846487)) (lf 34638710399027) (lf 5704933443) (lf 132507057660081))) (node (node (node (lf 1237127) (lf 3244321) (lf 1237127) (lf 1237127)) (lf 96218610196643) (lf 35738356260897) (lf 14832803997)) (node (node (lf 5570207763) (lf 3211631) (lf 5570207763) (lf 5570207763)) (lf 12684992683) (lf 125908377247941) (lf 128108474179749)) (node (node (lf 7969822186296669536392) (lf 15704580202) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 33538930286629) (lf 7315497029) (lf 132507057873125)) (node (node (lf 14966579355) (lf 109963242962996) (lf 14966579355) (lf 14966579355)) (lf 104466222637210) (lf 50583239688212) (lf 8389492828))) (node (node (node (lf 368645) (lf 3178801) (lf 368645) (lf 368645)) (lf 3837174995301750308872) (lf 141300197728441) (lf 14967070879)) (node (node (lf 46731190542357) (lf 11275378728) (lf 46731190542357) (lf 46731190542357)) (lf 7449468971) (lf 113263121064070) (lf 8121032805)) (node (node (lf 120409073885339) (lf 12483436602) (lf 120409073885339) (lf 120409073885339)) (lf 1564857) (lf 7449747535) (lf 9298240007368016167116)) (node (node (lf 12953329821) (lf 12483231802) (lf 12953329821) (lf 12953329821)) (lf 68723839311925) (lf 6308806678) (lf 8523595838))) (node (node (node (lf 253969) (lf 3244351) (lf 253969) (lf 253969)) (lf 58827831877675) (lf 5570601027) (lf 17248755921)) (node (node (lf 6641530511650192507012) (lf 15704563818) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 35737416622121) (lf 7969930299079227113608) (lf 128108407095464)) (node (node (lf 4093878293) (lf 1187960) (lf 4093878293) (lf 4093878293)) (lf 66524816023577) (lf 16040845519) (lf 131957436268750)) (node (node (lf 93469629776035) (lf 16107765832) (lf 93469629776035) (lf 93469629776035)) (lf 139100906021021) (lf 423388398255423514) (lf 3326211))))))
set_option maxRecDepth 524288 in
private def p2458786 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xcb42028963078e0e2c4a9861316d22dee358897b16f31c9c5bbc7e50f992da6102820b1226234c052849b0b6a002c3f787f1101601a40e68b6896eb25ac5b5859b0d26244c46980a500d6235c39486b11696126c4b385e912a62d842dc862100d2202c3f887ef001602dc080835b078e2db25b9c38b06b12dc619687b896df1f943eb4b6d8e521f025b5c6930e56128c3584b698896095c0944b678d261ac42df85b70e56167c5b04b658b3616ec5b1c0d506b12d8648988d3014a036406f8a5696b7073406e812296af002c42787f391921fca406c80d011d21464bd820112ee1a4c5ad8b5712b6081c4c3876b0492244c05980af014a1b54369823504e61be44b384d30fb61f7417081af0ff3023c40d87f910a208f25afc7170e2614d42884b5792ee0e2434980b3015e09bc11a8b5696bb03741a24b5b8dbe25fa5acc0e1159d2d5e36a876b130d2d561b9832507920d0a5a9c80b00d12d46325868a969f166c5a6c0e10b712d2e3758b3a96930ca452e4b4792c62d163f5897a94bb1fc452e4b4388360f1c2394b4189aa176259fc3df0f852cf6070834496771284358427f84fe0a0c2fc85f7028e052c287850b14ad22464638890882712342a384c68823104c03b841095731f9c59c8ab70eae2ae259cc7d10f9e191c5754afd8b2a2bf255bc409156d2cd659a8b378c821d6c3e64b3595922cc2599c1df0c861a22598c7cd0f9e190c55b4b2f94ea14aa596c55500fa190c3b34b238aa21302581c551098d2bc6578875b0eba2c0a589caf10eb21d5c581ca6700fa2be620487d095e31f343e7840714cd2b761ba8ac7808e04a2533c63914cd2b0e1cc81e1028129de2f4868c948710141ab48cb863211ba400c8fd0e5223e202ec90500ba0e041bc837f11ba2384474836d14860f1c5788ac6887f2ac447c405d90022384085843f121a01744688027004a008c1a38aab02521ed40e8883b0fe2205c43e88cb08520b8417286db0bae1f6a410c08f0852207446088809003042c21f88e9121a24140838025004604a448087eb039223a41c3805d11a2074441d87f1102e232c20d8b0308ea0c6446e4441846a1b6221fc027004a10fc470834706962aac3da83c707be239453b8908887f243448288d3004a008c0108ad5025223c457c8ab111f2200421f89090c7a2b0a21fc43f0f821104480480180460094094880115ba2422400c90d087e10f43dd87c108821fb221fc027004610fc2218b231625110655888f900c2017c01380230e4e2cac46e825f08821f74465876b10421ce440088ba9657089c37a86c494c329844524b298eb2102c3e74b2789aa1b4a53bcadd14ed2c963a0862d0fa52c8e3ee8ab10ed623e448088fd1643089c37a873f0d892b1e5588ac695db15745764b1f87262b62562c393158922b646388ac963b0c342364b1b87de0d5258cc08f1002208258bc3d5075d29de4698029004e008453b87cf0fa2062c393855500fa1adc3ae88f8962b059c3084b1384be2372588c7750fb52c3e32587de961b0fec3ea4b0b8ea601f2584c4050fa1290e1b68a4311a6008456a88f1156223e411383550802100c03e8405097e2424583c6c9160b1c9c3e04a438dca2b544768a4311e12c0e0138023070e0dac11a86e704b52c0625e86c295ff1d5c3d84afd8ea61ec257dc42d077d2bae3ab8aea95f31b9452188ec95ef1a443694af589aa2bce34886d695e31b7c5634aef85ea028a576c55f0fb52bae3ac807c94871b7436f86e711f2290c46e4ae98ed61b6a573c63b15cb12e42e24833918e20ca571c7df0ad21f72570c08f029e206456fc8c910692b763f2890095b717642b387da95b30c6423a4ad787f60efa56ac029004a2b3a53bc8d3004229da569c6990da92b4625f807c959f166c2dd4acd879e1f0a561c7d10f9a102c2068ac2959712cc2e24ac98eba01f255cc6450f992a7601480251539232e46888cb0fbe1f742b48ab8958f2acc47c4ac5863211da561c75b00f92b061e483ac957f14a43084abd87120daa55dc6290c152ae63bb808e956f101c03e4ab58fca1d443e74ab18d222ac2559c22706a92ac601480270d692abe26986d294ef1f441e187cf0c86155453b4aad918a2142555c3251553009c0128346954f1bcc552c4bd0a0d2a8e3a387ce954313642ec85690da52a7e34c87b88c9b168c32684d90bb12a6e1c38a9a953b16742dd4a9b880a11da54cc4050f9d2a5e26c86990eda1b4a42dc8391182216a54ac32507aa0d0a549c55100f92a4625086b4951f1a443594a8d880201f2545c59d0f7129d62a48a7495130b4c1424a8788fa14c428884a71122231c4434a858d8e1b142a9875500f929f62be8a7c95070a643924a818b761ad406a820106b529fe34987290e2129f617c80a294f71a4c38b4a798a9629de160807c94eb152c3e64a4b9496002a539c0d50b7129c610086c894df059c3054a6d89361ac2535c4a10b6d29a6005820f14a9299e31b807c94cb0ffc5284a638e3e1c94166854b00f92986464883c901b20643fac0690fea203252fc7f101b629763f7800a94b714a43914a5981c6295e0058a5580d21fbc463880a94a7205c463889a94a31d3c3a6807c949f0fbc1df4a4d87be1f02525c08f0fe6232440c4a499032023a523c48d0e3929161c88140948712f4520c2270d8d28fe51986df1445) (q (ReplayFast.packedGroup 6 0x307e3278c1d8b46176260dc7b30d6130660ca8686982f077c2394c158d2228223f9c7f300152236457888c9827184c304488b918a222a444c8c911112fee1008bfa982307f41de4c0f809e141a606c2bd077930263b587da94a7294c0474c0585320ef25fec4b10d852fee11a826e962b25ac479838d141e2c5436e8a0d0dbe1b945fd831914122ff44fb4b15871a30241b58235181a282458a89f709aa1b5c36c86990ed2282c506873f06321bd43f587a8962b3034504838d18120dac120824314261bdc58a8769141a0c645ff4b1586d608d4499896b0daa1f6c36c864b0c9e132c5038b15014607640b281c6962b1a64505893311e630142938b15003d30361c68c0906d608d43488c0d14aa27da606c691071a30241b582350daa28343b48c0b86321be45ff4c09871a25ac4798c091816283418c86f508ea11bc0c783f115fa01f2605cc0906d2041c1c68a13126625ac4798a0d063211d423781b5031e0fbc1f8807d181627dc5f7864b0c9e281c2ca81e10c5617ac3424c0b8df209dc138804f0462006408a4c098fd62832600cc010da5301e1e387c0980b1a4434c8a09141612c429284909807168c5034c018f6617725ffc7eb0b2e1eba5fec1df0fd6165c3b087b095670e341f78ab297f725ac47986dd141a1b7c37386e5141226ac4fb831908da0fcc1f8876100fa2fe625d86c297ef08d45fac10706d52c2e1e283bd0312298a3b0c75516151d7e3af807b0ec12fce03c80770ec52fc63058609059a062453a807c97df13542ef4bed8cb21f7a5f5c6470c8a01f25f4c6410c8601f25f3c07900f6103a5f2c6df0dad2f8e1ac8355032604025f0c9db079e27b25efc69116752f7610d86c495df01045774817918e205a5edc48d0a592f66016819315d52f5e01680310b9922f646388bc97ab18b433b4bd3864a0d0a5e8c7290f7d2eee05a80af099613545dd4bcf871a11da5c9c7690e3d19de33180b5016201ac0378677172619245b2868c972718f44b789830c26261c3df87c30e4e0f1c5c94bcd808e13a2552caa517971bcc4bd4b9b8836107c5cd4bc98b462d025c9c64f0b462e4c2fc87df028a106c1d58b9a954b02d40578aa4978f132c2ec4bc58de62c025d8c41f0fb919de4b786770c9e261a41ac6f30f61206e34986b29033206c047470f89aa177233bc96f0b4619dc48980a50c26261c2fb85f90fb61f7c2ec85db05ca159c0d584830182023c40c88c9106a224c387896b0c7a2ec44c1470f970216dc0b98531029a144c1d5870f0f712a6e1bf837912c62a6c4ad4bc3820e04e25e0c08f103a2304418810c977f1bd44ab4bbd8b46176a5b0c01b02ce2d825ddc4ff12cd2ee608385de976f0f1c3e14bb587aa1f0a5d9c6f30d2225ca331c663012a02443148660976325ec05a80b30fb61efc3b487270f592ebe07d8142975b106c3ef4bab8e4e1efa5d4c6990da52e262658b88974f08345474ba5841a1ad25d1c7270d612e860708346973f1d044bd4b9d871e05025c9c5f70f721f6c284870f0ed21c744bb4a9b816602c454d46638c96184c04a8091130e1984331862d0c062e4c4c189630fbe1f0c20d841f078e2e6e1df895e9733166c5a04b938cce25ac5c986131732254c05980b1170203844ad838708ee0f1c20287c313052e6605880af02762e5e06a8b80972b08341a54b93820e25ac2cd864b0bb52e462cd85da971f1d444bd4b8d878e0d0a5c5c59b0b6d2e263b486d2970f1da43ed4b858dd62a425c0c59b0b712dd631687d096d319843454b658fca25ea5b0c52d0c212a063b586d294ab135436b48518ed61b52405c38708ed1fc64288957041a256c52a8b6112ee21444ab897f150229544058b6912a608344ad83c70dda0db4102820b0d262db44c183fb12be2d945ba86931226234c05281cd0bc6259c02387f096eb111c20f898696d308341c5895a901721444ab8a55041a256c405838b12a5202e4288957041a256c100835b12fe21444ab86ed14aa0db4540820d12b6081410589770d26244c46980a501aa2dd4084838712c62da409481cd0bc6259c3f8cb8100161fbc3f8880b00d21cac5c1c49f0d612e0624b8b7f899a13a25b4c85112ae2da45404b7d8b4a29725bdc64b0c112dd61b6812516d3011c2f1896696c30e1c4b14a5590a2255c106895b04020d54540897f10a2255c4bb83c716c229544c18b678e521f1252ac201041a256c5b489530d260fec4af8b650bc6259c1ac80d509aa011c37684e909d614dc52a4b61878e21444ab820d12b62a044bf86ed12ee1a4c3098b6107f6257c5b28b6716f52da607d835896cf08344ad82010a7a0d6406a80fb14aa254a5b2c5a716e12d864bb8b6d130529561c0820d12b60814105891311a6029420289630bc6259c02384970252002c0e68a54950325fc42889570dda08344ad8205041608044bb806b11ae25ac2cd8b6b15022d941ac8355094203541e389670b7217a44a98101070202dc5ba8983080a2da44b14a8192ee21444ab820b040a08344ad897f0dda25ac5b586930b36080448988d3014a0254037806b11ae0e2c4a98b610c262df41ad8a810202126c00d80b7019e002c29687ef0fe2202c03486190c1e25ba5b0cb6b16ce16e424d8b6096fb25dc100885112ae082c102820d12b625fc376869312d6166c5b5836d16ea260c1fd895f0f72) (ReplayFast.packedGroup 6 0xf4c676c0e3068933ae0dc847299d3005c009804099cf1c4c29a871699cb1cfc51a4ce38e961b22670c04709d9337e349872b0e2532ee1068691174e1ddc65d4cdd841a2f4a66dc20d0d71334e2048ab714ea154c3078cd30b992b8616f8ae097e31f445f887cc99b332fc4f34cd794a21f3a66ac57717b5334e0678c5e99a319543298cb30d421fcc6688a48993316742db85f90bee1f7c3ed81490a62158c64c4cd1884a333e3b987dc999b124c2dd4ccb86ee32a61928ca899930d1c2d9c7b30b661ad2663c59f0b422972662c6ef1521330e65987b9198316ac3fb4cbf883e1f7a65ec20d0d222e9c5888cbb8d6a292429f87f4997323ac4b189ed0f9e1f443238a50996f1cec03488ba996b1bc44fd4cb38d3e32c62d487b8995f0c9434c87b90b5616a465686d50ede20643fb8283040607da656c239046e292a655c4930d8e1b0c165822a99530f44653c209068532963a38ca517d61f32652c75d0f9e0b2415f86c90e3e1c8c25b8579165d328e1a283c70fad09fe13f83ac994313544ff4c9f81f2173a64ec6cd0bb1326e2138c99884a203264bc5a30f713256483897f166228b2649c6930f7132460a58a5696633224323864514a22cc24b7c96f002e004c00a889e991f129c005888e991b0c943dc4c8b84fe1c4a63ecc7d029932263e687d108122942643c4251781321630987cc9907128c2db4c818d221ee263fc3c717a531f656f8a4898f731ec1be8373134531ee4d38377137924be1e4892e98f30a2c3904c778ae215ec2824c7585322c2a639c0fd08060d5a638c381008e097a637c76100fa12fc3644c6d85e60bdc0ff4c6b853230cc38f4c6998661c72633c0a10aee1c94495829a98cb15ec2bb849098c715ec27048518d32214262ecc5d18c328c43948a2898bf06fc0b44c5d946231645144c5b8d221ca43584c598d261ac262bca2b0e52288a62ac02f005a0d62629c78d0f2e1c72628c4b909fd2cd625784fe929f02bc02a494b8b9606542e2494785761c7a4a1c03f00820daa49fc07902d124ee364892783f6249a49bc20d152924ce1ac8357059208b2497c32506de08341a1492b8e3a0b043924927857a08aa491c20b151d247e3f48b34803f240c00f491b91e6248a48bc8eb123d2456485891a91af241c48b48cd921e2452464c8ff1199231e47788c8918b238c46348c191b6231245ac8fb118122be46f88b4914b239c457489f91ee229244bc8d7113d221646a8896807b00ac01e4033919e00ca051c02111090156015805480a300ac02840538056014a025c0a7009501260538048809b029c026404b806a012a024c0350091013601a804c802f005c0514015802a028a009c0130145007e4a1801e924724cc00f491f9256007a48dc94b003d245e4a3801e922b253c00f48cd927e007a464c92f003d231e491801e918b246c00f48c19276007a45ac91f003d22be493801e914b24dc00f489f922e007a44bc915003d026604c801e812f025c00f40438086007a020c041003d00f601e801e806700cc00f4885919a007a04dc09b003d00fe01f801e80d32214034400b910a002a421c885108520264428808811f22bc04747fd915e1ff2449c8af113d21f645788969023230440847ff91821ffa3fdc8c10ff52076462881c8fef23143fb4873918a21ca424c8c5109120be462882e904f23144134807918a201a433c8c910cd21be46488b490db2324452486b9192224a42bc8c910ad211e4648846904b2324412481f918e207a434c8c710f921564638854909b231c426482b918e20aa197c86d065d219e434832e903f219c197481d90d60cba40ac86f065d023e40f808e902320740474069902a01a2407c80f00d11ffe408806880171ffc00547fd8ffa002a3fdc7fb00151fde3fb800a97bf1b845ef4b138fce2c4a3f7c0270fdd2f963488be496b70dc45ad4ae98d322ba25d3c6e3174d2cce3f48b32860b02ac182430381560c0a0e8c0a903a1073e05481ce81cf009407340e9804a03a210ac0270429084601382108427009c109410d806e043211ec0390479129e01484a6950f00a454344a580521292255c029095512a601484a88097008c0254049804601222c2c0ad0b090136011804c81cb00940724b2380622c8a581c0311605138602184e089bb010c26e44df8086137a262c0310989015601e80548b3302d42cc40ff805a03fa080c02d0201040e0168102863b02cc18e431b81660c6a190c0b306410c8e059832283c702c40f14051807a0142029c03d00a52a261538a8894fb010c53e4115807e0452260c031098104160168104863f02cc18f4233805e08ca123c041048d131e01884c6898700c426144c980621322118c02f046108b6017822c845f00bc117422b805e08aa5edc54717b5104e01884128fdf1a4434d869d0016084c3f788c710892c562168b14989f013c0a04c4d8a4e1822625c68b0d0a07842f54c4983be11da623c7410f9d31162bf85710f5d310e3d485730f6131060278504987f013c0a14c3d844a09e261dc7190c1d30e625d86ca986f06fc1df4c358b2a1a2a619c7430e8a01f2618c291077930be0c087c2902f205c0474c2d8a361c72615c2c10539300626a8c00985315443644ba989aa2ea2613c4eb09da11ec2554c2587ce1f0a611c0dd07ce0d12610c1810689204e03488af1025))) (q (ReplayFast.packedGroup 6 0x107c20d83250c4a20b42a185ab197327cc4cf87eb1b89150e1bb8325068a0d0c3ed80d5040612142a14b25862e1eb2553c597154d12162d185db0bb212142b38d5083ef0c941e3862503ee20b61bb8aa88c4b252449885ab8fca370a254c4730f3e1a3a0fbc1f70fb60e8c1e883d306ee0c9425487751aa2326c4128d6d0b5616a40738d590fe512a620d841f078e07dc41684a90c4920b6508899313ce1f946e2462587a2109420f842707a60f1c6048811106218943738cbd164a135469944a98fb6109c2b383d306ee0c9469985d9105a20c42d385a5104a358c3fd41f787420e8c1e883d3084e0c942548b111aa2326c6b687b30b5616a43f98203195a07da592ca1d144e36ac50146258fca198c6e78cb889530f441e983c706ee107c2128427064a12a46a888111082074431280d50a8628444b588f313ce2c4c50345438a86374c50e87378fca1f42312c3470246080c24244a98fb61dc42af85630ace35a42ef85d9021216942548a11140e282c3f28b2489530ddc31284a9068e03542e485438c7a18a450e44a9840608343fb8a5d116e203c44387370952150a312c6130c4a228c52e82031a5e0d1a6f6c7d3136537ae1d68de983d20aa414341ed83da084a6f1cd3b0ca6326a3e9c7d31bc60f541928a33128224044bc837719ba332c5da87c11aba150440988b90e7237946f3c3ad0e0e1f726f2cbb507aa1f042a083771aba109c2128c9b0ca6344c69c4de38fa60f545198941120225e41bb8cdd19962ed43e087df0fb635742a08c9b10261dc445c87389bc310942138ccb1aaa344c30b8c989bbf188430f8c9a9bbb186c30e8c9a9bb707843444dd98b3626aa6ebc56d0b313756166840e9ba718a42e44dd182fa07426e7cdcf16ea285a6e7cc890fa218b447b4dc791f632245104db58c861f423e9c7d31365322664486431b8d1f4e3e98db49b9b0354564c5e50b911d6e3ad8ac89b9733f410689709b93264c6e2c1e1071e11c26dec49d09cd36e66de8747005e00c436446638cc637126d4c02d006223cc31e85ce8cc702c405a86630d1d1f4e6d487d31b71371e6448cd7080e2fa26e2c0b1016a1a326e1c63d0fa1370601d80370bb936fe29b8c9a8fa728cc3e98a349b6f097c12d82d506091f4e1bb890312f625e44808941064a0e743278db7143218b46698af1141a288c10686ed19ba0f1c3e987b90e4e1a5434b8cdb094636fa6dccda91b7136fe1928ca919de0d1c52fca5f16a536f65518dbb8812247a6dcca35064a0e743ed8db70bb21b343dc4db7920625ec2cd85a3141a334c50c4da99b5236d66d98daf064a28cc4a0890112f227bc20f83c919522d541a283af075a2b8c3ee8203035202ec0b982df011e204452487f310ba20e41438cb3029d36ce65f89ee9b632bb42b284ea9b5f0ddc1b789f09b5b178c6d5c6291a4d36a63f48a349b4f1b4c3d985d89b4b0f643e14da39116203a6d0c2d905c609726cfc2b70f81367639887c09b371a7411b86d49b3317146cbc48d1b2b151c2614d939aca17326c8c4d509cd36362cd8a12985330a46c64d8f868e16fc67ac20119e9363636486c50f1a1bcc52384c09b1716742db4d898b62203c3dc869f0fed361e2668d80905720ac52e84cd1a65361616b825c9b0718cc2e44d2d911612920fac1f51a593506409885d07aa0c946a04bc78b362f1a6bec3751679350654a8d411af936062d285d89aff009401383489afb0ecc10182869af71cd43fa4d79820e2e426bbc59b0bb134861ba8b5d1a4135d62ba852c9ad735ac3044d738e7e1b0a6b8c7f31aa135be5168693144935b62fc85330bfd35ae0df860e9ad31bc40238d4e890b04243f985a50f7212142ec4d678a121c726b2c187019e03fa6b1c20301ce0d1a6aec3251ab9358634b86950a82295a570c325068a0ebc1d680db03522b826afc7470fa935761e98c209ab715043fa4d5984060d1a6abc7470d912d7619283d316b935561bb8cee9aa70f5c3e082ad0759354621384251491353e576856709d5353639a89229a970eb41d8832d029d35264ad8013002e00544624d4787aa0c945da85f1875e17c43ef4d45834a03040a74d438d221b8c35a4d41834e346a69fcadf029d34f619283d5176a1f042a08ca9184634ee31187ff115134e62a08623115632a40344d37802a22ba69ac01511ad34ce2ef85d9018a0432698c0b90b4e176a697c0d50b9134b6385828680470094011805d024934ae25e86ca9a53029c056834501aa173424984bd12ca1bc42764d27897a1712692cbd31952348e1018a569a4332a43fa4d1f8b4e03042ed4d1d896e171268dc32519520d143ff80bb1072053a68cc37714752b6e32b8ada9a2f159c2ec4d158cae2c42689c377064a0f545da87c119962f4c67783450a82080c06d85b116a6203c3fb87b91066215434f814f050e0eca685c8171a162922669c6330f9a1f446698bf09a23128c4064d0f8fa21f3c3ae8a669a1b037c06c8d0b96a612643f94d0990d62922683c6970d2a1fca682c53d0b75340e2cf85a10fe534060fe829a990f109c6434cff81c6036c5a9880f14ba201c11b804b04b533f605380ab04bd1bbe25086ef0b6e1ecc5484cfb85b20b8c12c4cf989021ee267bc5a101b616e224cc59f093216da67ac4930d9133ce25086b890b7053c42d828699e30a3c38f4cef864a) (q (ReplayFast.packedGroup 6 0x279c2f285e3111a263a242c3d508361fac2428dc9193232bc2f285e31996246446c8951132237945da87c11aba334e5e48d38890b0f54192837519a6283c4b4893111e2332c6f28bb50f822d7454a87db1a72080c2424cd38bc62234449c37516ba2ed41ea87c1195225f44a289050a82345464d488d86ea1a8c1ea832519962ed43e08d7f16ba150466980470de222343ed8db10de20c941ea834501aa2ed43e085410c2635fc66585cd1a52124c64d803b09d1223637880471ad21dac39c88b9111a224c2c28c2699a725944968c9b1bc62c4264ac1f707aa107c64a8daf12c224a44f888e9176a1f046548d5d1a7237746f28b10992b37b43f581f707aa107c20d8c9519a20f4464c8cdc99a307dc2d583d506ea321c65cccdd1411321e1928c86992b37b43f581f708360e8c6e48c99176a184c64a4caf9b8a267264cc36d06ee11c40f0899c992b0c941ea8c879a5e0d12597cdc513212a9e01680310b9d16ce3f586630b2e1bcc282868f0f621e9c362857d03b20c4418b801504550e8e6f6837503ee0f541928a951afe32a41a2820101aa0e8c2d988f786ea283c4b4893113ee20ae6f287db176a34f46b48ddc8b6717242d5c61317690e8e3798b050d8907de20f8ded064a07dc2d583c7074625244c0890913e628e41bb8343068a080c06a85b314222cf406d899f0bd207841c7894f140604e42cd81071722177432b84cd1ae116ce66583770bca267c5ae8aa68747107c19283a313e210242d98a0f105628944bf89070fca2c4c6448a1b145a1674649482b92fe241c48f45b392fe241c55c43a38fca0f1c20f8427064a0ddc6658cdd15520d0c1a282030746355407080db0b6627ac49c88fb12e225cc4cb8407156e17a40f08be90a5e16544fd868b16a6192c41545b386ee0c941e383450746036c070841f0b662584494898f0bd227942cd84d51a2a321c2ee45b38ea20ddc19283c7068a036c6aa834304062aa466587e5084a109c20387cd0c2618b433b8be9119e235447b8c990ca6342a254c0ad014e13b44b243a3878e0ddc192834304062aa466e87e5083e0e7425489eb141224e447d897112e617946698997142a0e8c24287da8953107c2d984a8956b194c3ed45b38c7a1904316867711e62adc4f345ab883e106c19285ab129226044848a3919720ddc6658b5d154e2844070834704062d3c68a85b2954f24244c089490bc6280c378804709aa13ac2748aed1b7d16ae20f841b064a0e742d589f1156a2a9c5074ab592fe241c3f2863d192a334c3eb8a1b0b461d446498a248b572cbc20f8ccb0b5635541bb832515521f9420d87370c2619e431686430cee33dc55a89e911d62584494859d1932335c3dc8cd113d92ad631686770fca11cc18b8be9156a23ea597c7e5083e2cbc47589631672279a597c7e508361cdc31e86790c5a19dc4798473062e2fa21d1c64f142907de20f841b1bda0c940fb83a3120e25fc51c89f10fca2a9c1e38ab70c82165434781e11afa2672553c7e51b8a26740708375156a289410683468747107c20d8325073a0ddc1d183c7167a2a9c4c189f3133e1fac02ac1e1071e11d41628417032e064c34781430b2e0152553c32506ee0f1c59e8cdd083e2cbc3f2866313d623ec4cb8407154e07845f48b338b2a1a3a597c7e50cc60c941bb83c7167a107c1ce8751095219043168197154e27a4207859d057e0b2454f89ed19c61c8c38f8579091a2cba553cab7005600b446d890b83c20e3c0a144a98ea22dda1d1c377083e106c19283a319ba2cf465c87e5156a0f464f58dc5132d0e8e1bb841f08360f4c1e885ab0746289c65c8b4f0c2612a22d9cc9b1aa214f468185ba8953106c20f8cb901c20c941a3820313e61fac4c1890b095216cc3ed864b0d0a1a242cb81c915ba280a2d9c909130225241928775193635446818d051b1d12a63f584a90ec10e8e2d583a28953077c25445ab86ee0c9410686ed068e16cc64043a38fca198c1d183d107a6107c2d5864b156a27ac47c893911f625c46e38b1316662bac50a87d70b3a194c3098c9b0a1617f2416c31708e516ae3f283a3083e106c3e886130c5a189450a87510b5518962ce85f88b5727a447b8d6283ef107c6f681f7120e25fc51c8a0f157227c22a1c0cd01fd07de20f8ded06ee07dc3258543142225ac47989e716662bac2d58cdd123e28222d5ca11078e0f4c1e883a10b5628243f2841f13ce23cc4b588f1126225a43ec8b131912281c505865319be326a2d5c7e5083e279c479896b11e224c44b48427083636e45788a0b140e1f5c3298be9062e11cc33e87b10dba32ba2a1c377083e150c66e882d06ee0c9431283448a870ddc20f8425084e106c1e383d307a2150c10685ab064a0d1c312c0d51ba6193c50e4543878e18941bb85ab1302260c5138cb9022e01445538a030de2011c6d88811011e210443281d1060a04a41a08c7083ef107c6f681f711aa02944c08969157225820fbc377083e106c6f681f719ba150c508896b11e6279c50487511b76358e3f287d717d20c5c239867d197b2e1c3d6454386ee337420f841b1bda0e742a1882d13e61fac65e899f03c20e3c23a82c5082e18fc07c868f0d12374c09e858f0222198265ec37712122524192834506861f6c06a82031ba6121450e482d8fca18f46d486630f9a2ae43a889ea8a87) (ReplayFast.packedGroup 6 0x340178e65122e2f0c46083791cc539961b6802d005e0dcc731c35911c532be2cd85dc978732bc2f48bc29cbf182470fc57f0e3937be0d081a30fbd14ce4838011001e003400f853311d60044007800d006200b401786c90e4e1d4448a87c1149a0f1c1ad88e299870ca43dc45338022003c0068e1f115e1b9c72f88c51cc6366c4818031005e1b243638def0e4e1d4437988ff122a23bc34c87bf0f820f5436986d50e220f941f384cf09a614cc6614e63920637bc47f876b121d39861e383f517a6239a72fc02d005e39761c383589cb306bc4104e1f8022003c0068e1f122e396400f4bc391e623bc016802b0bd6166c26a81e11786177272dc1d90d0d39661c686f51be1394e1c483589c3f0044006800f005a00bc72983c706b623141ef8915003e1d4470f4e53802200340078e530e4e387c00f4e5585c23952661c8d5119e00844078b5310aa224416d87170a221fdc1948cc29caf07c40f383429cab0b542224e5380220034007801f0022003c0068e1f0ea21f0448a455b8ab616126d8c8e3005a00bc6d84de38942378c5a54def806200bc6f74e5183922d42727c02d005e39361fd835a9c97181c390456791aa233c01086d70daa159c52487f50946350c35882050a82340c2db4e498c2e1f0a723c59d0c2e16e2722c6d10bb1329e1ed8ca69c870f6c1a182af855e1112065c0db0195390614b83c49c7f0bbc38f4e3d87be111271dc29d0785348e1048d2299db0f7467644d18cae13442ec4e3990be0c0a6b0c8d5119e00845c586b91ac21ad271bc7f311ed38d61ef8b3c9c6737c400f4e31878e38be30987c29c5b1dc440b4e2b910e200c02580e1094938a63998cdb1c4f14f43df4e2581760532711c49f0a72139a710c399195d387e018802f0dea1b2a70ec031005a18cc2e64e1b87d61ffc43c4e198fce232a6d4c00d0022003c48d85e51b51385e5708d3a995f00b40158cae889b0d64226835a9c2b11f428843e98ffe21e41f44e13809a0492568c0e115a138461f783bc9c1f0db41374e0d8b3a16e2705c5370a722e2a704ce07088e05f40bc8b809c0f060c0bf8b809c0b081c6814e038fd21f42700c3d50f8137fe121843306d537f61ef80db068937ee10783db068537e614b871e8d4b1a943df4df78b6a0d1a352c7b90d4a16da6fac1e108e937c6015802f1be137ce376820d0d6537c618c82789bdf1cfc3644de58d2a1a5c52e4de38f6616ea6f0c319003d377630f8a569b9f1b5c0858cac9b93038c6e3c4a30936295a6e2c5770c1d206e107881a9b7f1d2c3a4807c9b7703ec1ab4db1878e0d6a6d5c4d709b2292a6c7c40b081a01f2549c7cf0f9a102c2068a929aff0ff41ff8beb00fa154c3e64d7188360efa6b6c15f0c1d35a607085ba9ac7165c2824d55891613826a0c2c1078534f61df82bf078934e60d9868685b70b6c0f7828498570efc1e182f1185534be11386c49a530f8c0e6844a9a371acc689c7b5068534160dc81e299bb14c42524a69840e29a2669c3e519a31cd43e04cb98d2e0c9c3dc4c8780761fd447b4ad187aa0d12546c395163523de2b281af1491224e2d284cd0bb920ae06b8329068916ce2e485cb032e2b421e8cc7315190e8e35e86bf0aad07de325868480ab07dc1ea87bb083637b41ce83d108221fac02a83a30b6620ac47b8cdc90570f541928d7d105516ce1ea8c99199623e449c89711bca378441585b287470e743dd84110fd6106c1d18893133a23de2f485e503c20e3c4a78475058a105c0c98139020e23da597c015002e00fa47bca0f0b361c3c50043a387aa10942138325176a35fc1d185b31a0a185c2f48d1b12ca24b468945b386ee2ed46ae832507aa35fc3e08ccb090a16cc2f28969126227dc69c8de5179116ce2428bb507aa1f042a083771aba0c946bf8ccb123225444c88de319a512162f485e313250e8e1ea87c10e4e0c946bf8ccb06ee2cf424285970bc61bcc3d3896912621da46f287da80ab0e8c6f6839d03ee1eec1e884110fd6198c1ea841b0b66015466e45b3874607dc65c8cd0874737b41ce81f70f760f4420887eb0cc6106c1d185b300aa26722d9c3a31bda0e740fb87bb07a210443f5841b11ee16cc4a78d1b165e264247bc3a31bda0e740fb87bb07a210443f5841b0b66253c47b8c86995f07840a14c878822264c597c38f03c211d40a182c50326105a47bcbb507aa184c1bb8c868b670e743dd85b308210e8e0fb83d5064a35f41d1488d8ca62c42242c88d199623c447b43d183ee0f546f68325090a0f446be841f083632bc20f8425084e106c68285e9165d34165da8617064a0f546bf891912a2344a1e8c48503ee0f5420f841b1bda341465c83d1193232ba1e8c9eb0fd60f42682c485083e106c6f68d051a5232be4f887eb195d34a60fb841f083637b46948b2f9a3627943f58b2e9a370ddc1ea8425084e0c943788ccb1aaa2ed43e08d7f068a185c30f85b10b6a1ee42548d1b1a821c2c1d94d2983ee107c21284271a5234bc30b8bb49a5f23a449489611a2534a60fb85b39bda1fac331859707aa2ed43e086130e4e1a3c0f080510b65341624281f719730f5464ac3251af912160fb83d51bda3254242882b19ba17945078377197133764ce899719330ddc66e482b87aa0c941ba8cb90bc624dc6bf8ca9144a24e44b8882b13f5121620f848513e2)))) (q (q (ReplayFast.packedGroup 6 0xe2c46b88c51be6083465d8d4315221262039c59b0a6623ec2f68011001e003445786e300e223ac34888db1182235c5508cff1af61b543b48567021604246f885d3040a2a3c12d82590e4e046417e8d111702240c31080730f5a1f9448a45678a6623ec46d807111d60044007800d115e1b8c46b85ed118235ec6d886910daa33fc2cd8aa11722368c6b081cd0ace37c63bb890e9b630c0410582589ac314cc47d8011001e003445786e300e223ac46d88d5119e0084091812701be0364688844904b20b941028daa9a2314cc47d88d5119e008418082ff04ae34446b04da38cb2243a6bdccff0b3614cc47d8011001e003445786e30d222a8403888eb11b608e411b85d3172235ec0e581af024e09442244d7b847208dc2e9859b0a6623ec37188d5119e00845248dab10da03645c085bb17ae048c251824f039a189c6bd8a8e8ba7235446780210ba533fe2cd853311f60044007800d115e1b8c3488aa111aa233c01085dd17ca1b4c0858109047232b4524849b091221ac35885350e0a14525ebc53311f6166c2dd849b0dc61a4446a88cf00420494094810b02120734656825b04ba082c17f856694bf18a45eb44998a7e126c67f849914bd32ee29988fb041a2e9c6a1834b068e0ae446fc3dd11bd31561e48db096ff011c5bf4bff87c623fe30e87c291bf14cc47d88d5004214fc24d849916a5139632a87de80e3243c29988fb0022003c006802b070e23141c788c111aa233c01084e50fbe1f6c1728071113e168c7358cb90bb2174e08585ab821236aa038c53311f60044007800d0056235c21e8387118a0e3c460838d115e083434888db1be634542728d430a7e235401080710b56042c6f78bef0bbe2e4409184d7094a03746d144e58022003c006802b070e236c1c6838f118210f432b864f0cb2227c038c53311f60044007800d11ae1a4446288af1be6083436f88d5119e01c42d584e50daa1f7411c88208b5714cc47d8011001e003415c8cd3069624540708e7089cb23544678777149221bc3b5853311f608346a1853f004232ec39d835387ce03741a540718022003c00688d70a6623ec36f88af118a2354467802100aa2d746658cbb0fb900ae29988fb0022003c006807118aa243c46286910056106c21688e7064a1f7c3dc859b0ba616ac48d402b80e22ffc008800d001e235c62a88c500e2236c1a9891509ca237c015801e89cb14cc47d820d174e1c9c73087ce86a71394008800d001e14cc47d88d70dbe3154462890f00e2240c01588af174e38cc393810711fe0daa015c53311f600ac0178df1063223bc13784d506a538ce4878011001a003c29988fb11ae345462a88c511b609245d38e330dfe1c9c29988fb041a240c34886df0daa09643b482fd1ce538ce007800d00223154462853311f6236c49b890f00e210f446a88cf047238cc36887dd1cb21f6a719c90f11aa233c01085dd0bbe169473b44e580220034007853311f6235c36f8c55118a243c03888db11aa233c0108e33115e08345d38d430e4e23fc1b5810709ca39d473688ef09aa2fbc37785dd0cae39de32c85a7195939b63938e6d120539d60388bff8fd6240a272c53311f6083434886df0022003c00686d504b21394481876905fa2ffc46348ff801e08d471f885111fd37c637c8df09ce7165c3d64e3f9c7e091a719c011001e00347194e719c3a246a71fc2f71c7d16ae008800f001a39ac44f8e1d17ae16ac48a4e6b8b4639aa710c76b0fb913963758be509ca096a609c2fd0f551bbe24b86950d691266467802106520c9c52e40718022003c0068071003d0d4e11a8be480eb0bf4222407180e2003c0068011005e00b41a988c50932235c29988fb1c4223cc018802b121e166c36f807300ea231c28085070996138463185e90bb215d4460864f169e304c44f40758a6623ec71088f311b60044007800d11ae1b7c24c88eb005600bc37784d511be2f9411a827480e714cc47d85830b2e23bc2508d9080e30044007800d00e601c462a890f083239c43b4876b11921d0438e87e50022126403a87cd0f4e15b4316852a9ce314cc47d8011001e003446b86910dbe1264018802b0da6132c26a88c70b2e1402736c031005600442cb85010f4e15f42704e6b8c9e176a731caed0b091266016802f0932398a715c5b10f7202f40f5881e8933236c36e853311f6388447988eb119e00844818e2b11be1be447784a10d221ac454882b7040e39ac06d80e101c639b429d8541093213b452e8e6f90060122736c8d5119e00843fa8b53100a29740248b7e9cd7235446780210b7616fc3db8cc70a8233b45a94e2b8dba14cc47d88d5119e008410686ef174e350c251849b14be0ca41938a5d0fee33fc1a583db07ba203a67fc53311f6126c251820d11aa233c01080e11c5633fc159825e94bf14cc47d820d11aa233c0108347194e038467f46ef8a6623ec10688d5119e00842508a910dde336c3d987b50d2e1a542a085bb19da329c52f4e218022003400788eb1c422454007800d002231544628b3f0c262f5a734c42310193886018802d0c7a17325e1c64f0fbd241e59f891491b70044007800d06da235c62a88c511b60dcc47548db801a004400789071236235c1b68c55118a0ddc46f837911b6179471049079786241a733c6911ccb166c3dc4bc38b5a0db40168011001e) (q (ReplayFast.packedGroup 6 0x2eec2dc87bf0f8605fc29f82b90fea29245cdc7770db20b843ee406b92e601ac33148e381f61722036c6b50f6a0d1a035cb65130601ac36f8913016a02bc05288d3012a184c33b87bf0c521c9c394896b12ee166c2dc85b711c6124c250876912ce2e6c27f406b8dbe2d944c18d15168a1fb4035895b12c61a4448980b50162029446986870c961f7c3ed841b084610843b4876b1022205c4bb883100da259c26a8bef0dae34cc6df8107046a2af44ab406d816a02bc04a806d093314146aa850680db1b7c34886a3122602d405780a511a6025403786f90f2e255c1be8d4d00da2e6c27f8493148e1ad435884c70e6617245a980d501f6254c24c8d2897371384247871c80db1b7c3488205046e1ad45f28493177501ae5a2806b16ca260a035c33112c602d4058809100da01ac04a87bb07be293459f8b6d08321c9c30989770d0e192c33087db0fbe1da45cd86070e3939c63a484b51cdb1c742be84909cc310b472c8187149d39661c383569ca30c643d44e4f87f60ef26caca471b2938de14c87229be30d641aa81931be138ce1aa8e1d87ee0fe403e4e1386b20d5436286c70326154c6f8c2cd00f9373e14b83bd05f21c7a6e2c3bf078a065c15f807c9b7f369c2ec85df0eea1ecc2d285a71b9d33062aa819700f916a62d48cc09a0f17dc31287df0ac6069c05d817305ca204440c8a4910721fdc683814d1b630cac3dc4da99b46190c5f18aeb18fb0ff43e745ff8bfe17dc0d3817718f9368e3e887cd07fe2baa6c7ca51081a1f426c0c5cd0d820d6a6bfc5970bc61a125c1c733170521a61ea83e5085221a45a94d7b8fba2b8c6f782d9149135862cb87eb0d1d344601480270d71343e46c89511025343603488bb0e7133fe3538d1299f7371430548c192a6005400b8013118133a627b8b22952711ec6c0400d801a2a4a66bc00d1afd0f4600683d0997700346c74b2f801a2cba3adc00d0eb532960068dbe9913003466b4b31801a2cc22d9c00d0b652fc60068bf098eb00346874c6f801a33a2635c00d18dd31a60068ca498ab00346354c33801a31d204cc00d01312fae0068c68812f003404b403f801a00fa4a1c00d1285026e006809a808300340204043801a010a5f4c00d17d51d86006876097c700345f44b0b801a2c2a5ebc00d18652d6e0068be29673003459c4b2d801a2cb2575c00d15d52ae60068ab895e30034578491f801a247a55bc00d156d2c4e0068b1294cf00345334a79801a29e2542c00d150901f6006807c94c700345314a51801a2942532c00d14c92a9e0cb818b078129a62a984c294bf193c3ed490f8a8e14aa483c18902d1240e31e8b7691e723cc00f48fb857a0a6a479c4050fce23cc3ac87ce91e71f9c20287d1001a23cc1c988970fce10143e78aeb0ea20654116835a91e7225c3f384050f9e00345758357032a1f4217fc00d05fd23be32c84230fc11f1e1ef87c691d7128c24d8a6891cf1ed405e87db0fba1b4c36a847b03e20b8471b48e38f7e1f0c3ed87dd02fe0ae42db853f102622e439c86a5067606bc3da80bd073e1b4c36a856503e20b84047881491bf2a8446dc4d711ab1454244484f8d220b7c03985d3109d233e2ee85650bb501ce547892300e5213e6568a4904b20acc3fa45d3847233ec36a45ab8216176c0d181228a67176c72881228933092c12b86d70daa04a409282d9033e16aa17fc7e919110b7e1058073840a295a038c6f3003d00be2cd85bb041a00b424d834706961ed41948e070d661fdc15c880e805b081c193834680570e341b540218c9e32fa008c1bb0229003e3c4868a801b14cc47d88db00e223ac007800d002200ac0168389118a235c1c888c1005e23cc07080310dbe092434888d5119e00842cd8aa10b76128c250849b00e6081c16f83dd1c122d6c0e6882b0896042c3f982d714910b7e46a88cf00422d4c3fa8a5d100a042470940738a6623ec0188a8f0696237c1a3403187b6083c1a5402f8a6623ec008800f001a00ac01688d70dbe0e2446283911182092403888eb0d22236c46a88cf004200bc55385e311de13545f286d305c600c444f8e1d122a0f7c4158e57047a213c42987f30b4a224c5508b41035a023a018c5a31682193c487402f8022003c00686130c7a241a016c07111d600ac008800f001a01cc44f82df123600b4462839b1b52179448a8aa70c262cfa016c011001e0034018802d005e0d6c2e683c70c2618f43e1891485bf14cc47d85a30022003c00688af0dc601c4475869111b623544678021093223042e9820d0416081447188d71542159c4818be50daa135c17f8b811c8e186430a89150fea2d4c7278a4914ba239c17282df18aa0cb41d642ff8a6623ec37188d5119e008406c8dab05fe0b9412e81210891240e29988fb040a082c46a88cf004208e41278a49102e2f5c06f8d0d0c2a1fd22e9c53311f60044007800d115e350c24d84a30dc61a4424c88c10b4601c447588db11aa233c0108aa10ace240c36a8db10ba633ec5c08a490c321fd2481c53311f6159c2d18011001e003445786e30d222a8446a88cf004232b40848e6b121d159e08585668ba7036406f825b04b2046468885678ca22e4224cc53311f60044007800d115e1b8c03888eb0d2200ac46d849880e714cc47d8011001e003445786e300e223ac348802b11b6297c47980730933) (ReplayFast.packedGroup 6 0x25ae223844b05ae0c0a4b3cc1b0b6d257e34b81e70d65256e5ab823c92a7220c21449138eee1f7417080b291a70f5c668489782d2182a35cc2010d6519de00d80fe8cc70acc15c844a82a70ac418140b38d221b52058c7290d262db4052c6b3078e0256100835480df1d043e6406b92fe054c4b5806b12ce178c5df406b930e25fc33180950d72260c037895f079e054c4b580a511a6107c03540af82fa111a035c06b0bca111c3e08953039a2b345e184450a820acc69d406f80de261a04ac15312d602c4057836d06fe0dcc4a9895b012717945d7406f80de25fa048c64b0fb501be05986b90cc6260c037867702a625ac48980a50126024404a806b0bca19b44a9837f0fb61f7447786570c9e106c2108e8d102e25bc436885f0c1229bc44b89770f86150431180631a5206040be8ac7060525de05288d3078e0f8c1f083bd0fea1cbc5ea8976912f19dc059866d14de182435c89830fba106c3e083c71d122f541de406f930e01bc3b5897680df25ec3b480b312fe261c035866d0cee024c048809512e625bc3048a6f0a5201bc44b49738b46258e3278b4080df13544bf86e50d72260c3318153014a234c04a806f05322a0c38f852b0e4e2e7c39f85ed0f7e0f8c1f089731c4634ea331cb47016502d600c8168816719dc35c8983016a02cc058868b0c96261c4bd866312c61f6c3ef876908361eb42398727180d198e4bd86b9130602d405886770d162da44c3815312d617b433185e312ce192c05980a511a61f6c3b487ad0f5e1c9c36e87bf0f820f8c1f08d3b0a7214f46c84b698122025405a80b116d219de0a9896b0c5219da0a9c59b1d22184c0a9897a968b1f7c4abc1ab0bb5054e4ab896302a62d142f489670b5a02d45e5c7eb1796312a748c98712ae258c35c898312f61fac05a80b301621efc3e18727078e1eb42398e8b8ed22ece20d87dc968b255c4b18b450cc5255e35c898302a62ecc2f489670b3638d424e89569c6b0f8c6efc6210f85255e2cd898712ae377c48980a515b639cc40b4ddf82a62ecc2f48967130e25fc4ab86b91306045c05288d3100620ec44d8b53039e341c1be80490dca135473184ea9a0f0f843e082b30895127630f849d0b6d2ece4c3806b12fd255e4c384230fbe19644c3415382a6261a473c6a5094d054e0a986630b36254c35c89830b5a244c05a80b301620294469897b11ce1a2c32587df0fb61da417287ad0f5e1c9c36e85eb17661be4379895712e61ee456d86b31a9a2e9c3df8e8f0bb608146ef808f02122052473c5ad02a6198c2f5897b0b361ae44c18613122602d405980a511a616e42db87bf0e4e1ec43d686dd17661da447387b882a725fc4a9815306fe2d1a458cb191162196a0a9c59b1c6a254c5a289630b36261c7478e8b0b5a261c03585eb09c6254c2cd86b913063a3c5a287ed12c6341c0a9861f0c42244c05a80b3014a024c04888d3012a22243fa83e10f822e7c1598735056e11144b984210de620643d587691d221b9c4ab8d2f1a923a4e070834a9d231ed42cd891311a61b4c36a84d703e2129c3fb80bd0b753a3e08586590bb5341e2cd8d071c6b2b6c4c34d178ad2345a683c9530d72260c71a895b087a166c3dc81530c3e188405288d3130e1fb468383e10fea3a343ef86591d153a3648980a50842108c5244d078b5a01ac2f58bb30d72260c4a981530c3e18842cd8913016a02cc05288d30f822e7c3d587690fba23bc210881914921fd439a89731a5e1b0c4ab84930dce366c34d85bb01b21fda0d8c22106b5054e683859b12a61ae44c180a511a625ec3f58963130e16e406c80df0b6e1f0c3df8acd0a7e0ae43ff87f51072054c0d88e8b9226029468a8a491ce710843bb87dc8363042c32c8def084606c2683c987168a193c2cd8e7312e6244c05288d31a0d39ce35c8983016217b433b80b5012a024433086870c9e166c2d685eb0fda1bcc73989770b6e3a1639f8aa49a0f16e42db87db0936341a5eac5291d092e7e39386b90f82260a5c7c3cf0f812d96080835a95370f8422246b996ca1ae23f8c5290c111ae63318e8b0e4e25fc5c78a9b12a617a42f2896712d625ec3a8874112e61fc425086eb0d712e3e5c780b501622f5434587d1130e192c5cf895b080a0fec4b18cbf12bd2e7e4bf897317aa1f441e38e8b0e4e198c746896b0bc6259c3758b9f1a353a364bf859b016a02c45ea868b0c96198c2ed87d1078e3a2c3938e8d09421bac35c8b9f973e1fc2746c59b1226029446989670bd2254c08480e1169e16ec1a5802d093623ac10687f302fa20140268128971f2e3c745cbd50f993a264bb87dd1762106c4af83bd04f63a1e34c87129d0b0a6444b4e8381a2182a740c7e7161139fe15984449cfb0e241374e7b8e822dda73cc1cb088d39de0b383c29ceb1ca43594c2f87ce30bc1a54e738b3a185c3df85f70e0a1f6a6acc3c7069535560b3860e9797192c5a04bbf80d6261a5ddc3271ab12a9624986c280d702d40578d55177601ac5df8967154a25ac2cd85d909962f2c2824bbf922602d405980a511a613545a085df1b4e1ecc2d385a50ed21dac3ba87df0dae25ec4bb81ab0e7e32b45df87aa97772eec6aac0b5015e025436e86e50932259a5ddc09101260254327896f0162192c05a86870c5225ac2cd862d1306184c32b86591226029446985b70926))) (q (q (ReplayFast.packedGroup 6 0x1ad47c44f8b8ed628b27c4c76b14413e1e51d8a3d13ea273c63d8f40974b2e944e74f839f0628f27c2c65d0c112e964dc8ba514513e0e51d89b9145231846f989ce9f030d541ad838b02013dfe36c84d513f93df6348869914413dce7b986bf1efe15dc7be860e9eff3dcc35f860b1efb0eec7bdc36703fd3dce00e8cfb1ef61464303856d098613dc342868708b63dca7bdc6091ef3106c3258f778fbe28da7bac35506b60e5c0804f738c160edc3ea87ec9ee30ffc03e44f389e6153426045398a7234ea7b7c15f03260f0a7b6c6291afe178c2cb87eb1ba63b143434f6b80fa14845f54f698e3e1d0c5eb8ebd9c3a3af27b3c07900f6105a75bc7eb1d6d3d9611a8f638dbe02ca6dac22707260d7248fc7e91b6a247a7b0c2391ebf1dbc36a4f3b802a3cea599c7eb16653d761868f5b886611d252cc4a116d62a4467b85bf14b216da7acccfb17b6183a7abc5cd01aa0d127aac63318ea1f343a3875b0312064c7a9ccfb0c1e2f6c2e64f518f5a1e9c17382bb0dea0c6a790c07d1e3a3c8253bc59714ed3d3e37a8ee49e9b088c1ae442b910610aa648c14719213d2e1c7836a9e93014c1374f4790ca25aa7a2c66d0cce17127a1c5290e393d061ef84469e7f0e444a7813a9e7b0bac3d64f3b8026005c4664f398f5e1e9c163831a9e6f21244074f358a523b5a799c18f03c53cc60098f2f802a007a2adc4e90ab613b2796c07d097e1712795cb5b020201dc1164f298702011c0924f278702011c12d4f258bca3b642e44f23929e0502767c94f027e1a0c09c4e2d8cbe3b3a705c77d061e1eaa3b9c7731c5936f67058dbc9e4303dc1ab475f8c2e17f2190c0a1013e01f40b585271e3e0c843af82ce9e3f1e8c3cb82ce9e3b100c200807c9c7b182c304815f0a4201f26adc3df1c7a111c5268b3f056635ec0be8d5a9e370ff46184f19871237c278bc99906fe27b2682c68f1a0a1a1278ac7cf0f9a191465d4f13876a0ec4195832d07b20f5c52b4f1184361b1a787c63f17ad3c3610c83549e171f443e6875719753c263da83ac852b0a5400a4f0784821c02782c7a10d113c0e21b80149e030fcc1f8807c9dff21040e74efd8faa3bee1ff8ef987fa01f277bc7d10f9a0ffc3ad4da98fca36a273fc2b91cfd0abe15a82ae9deb1dec3be80129de71c7439182f30ef634da778c6df0dce26ba660ca270dda26da035c06b198137160358dc49be301ac6f84e3380d638ca6d4c06b1b51368e0358da29c2701ac70942ff80d60bfa006c06b0019335e0358cd687a301ac1e84cbb80d632ea3adc06b0eb532960358ca4991301ac6444b3180d62cc26dcc06b1b7116ce03585b297e301ac5f84c7580d631d2635c06b18d531a60358c6898ab01ac62a4c3380d630ca5f5c06b17d500560358014802701ac009401780d6005a5f4c06b17d11d86035876097c701ac5f14b0b80d62c2a5ebc06b17ad2f660358bd8967301ac59c4b2d80d62cb2575c06b15d52ae60358ab895e301ac578491f80d6247a55bc06b156d2c4e0358b1294cf01ac5334a7980d629e2542c06b15090146035805080a701ac0294a7d80d629f203ec06b00f9298e0358a6294a301ac5284a6580d62992777c2b907d13bb636f820f151e0ae41a14eeb8d221b7c3584ee980d618d4318807c9dc703ec7714e758d2639d2773c2c9046134d603580171a693b9603582271a5e1b1c2a98df09c3b01ac70e4ee380d636ec1ac83d10592065c20a4ee1859a0b2c1ae4edf904a20f276ec06b14a21c7a3c3c51d0c11003e3c3800e9a6f01ac00b8d36986f071461b4edb8b9217342f184c29db301ac31d863f00f93b5e391871d05e60a6a76ac06b002a004c00b88a49da70bc414d4d8f80d6363c3e6494b80d612f469386c30d8e252c2aa82cb00f93b4600e852505393b3e035852100fa18bc766c1590c153b2e00d81149d3f06ec74f4ec984020b3a763c69116953b160c681e29d87071475f4ec18c2e1efa75fc1bd0c153af60af83c29d770a4438f4eb98ed6271a74bc6f91d2d3a8e0e28ea29d6f07843464e258bfa17dc0d48e249d6b1be43d84eb3846a02ca758c31708ed3abe03587a90f4e0c5c2ca8be3156e1f5a756c1c101a53aae0ec8d489d5301ac33981df17ae1eb2063c0c702993a9e2bd8aee9d4b0b241de41f383e60a1a2f0c6590fbe06ac2f04ea38cba3522750c4d50dc22bda74fc0d102d12cbe0358013165d29662cf820714b13a760c984189d3701ac00a80170026245274cc04f04f13a5e02782769d2b0bdc637c06b18dd21a61ef886880ab0cc402a47d384921f4a59ec3791679206e396881a8f0301ac0c3807c8eff1dfc050878090d30f9c43440558492015216fc02705bd23ae01388ea9b5700ec6d54c298e7e30a2656c039195939c628b8e7095a30c945684ca786de329a491c6e31245319e2bf8c6698e31bc46384a818d322a026a6c6e31a9923de01d88f69bff0e346ff4cdd88fa33720fac2ad03e934061778d0091f707ec47d456f8a0615bc2834e9180d600540098017122d0046068801095df01ac5774c6f802a31ba746c3f50fa13a2606a83569c4700641108b5a99a321bc5244c1b97b618225eac04706f6097a5dfc92707792e7e00c80fe96d3006c0b44b5781f62d1e1cb835895070f1c4c3c38906a9260e1c9835492ff07ec116497b8bce17224bbc2990e3d) (ReplayFast.packedGroup 6 0x26c80f50219f7a29bc71e860b01360a441db871f059e1e443c1501b8a8e1c8a808c4531b2a3ef4038829f083640440e29015203612c480b501ba02207142298fbd053e106c802871d0afe005c80f501188a63654038829f0fe229bc8084fa39c3a0d6a6cacd951d8601c47d1901b202a114c14f841b204212bc80b50219b2e183c1dd87229f4701c4229829f0fe229bc71e82910e3e3a2c4664ebf8ed21f726cac07108a60a7c20d84131f4635543048d950e3a15fc00b90169b2b0be4523809880e3365403884b7053e3b0c2298fbd0d7e12fc75f8c670836407e0099016834b06944064ebf9f7a106c3058609189a05140b48527114a06243ea891508760f4458b8d4880e3114c6ca8fbd053e3afc0e28c67002e004c0388ff89d7f114c6ca8fbd053e1fc47fc86f31d7e007c626cc4d00253fe68028ff9098140663f890118c1201c48024d95a0360a7c22990191d864074808801319f615fc7eb8fb51b294046325829f08a64064761841b203e12bc808501f9b2e183c0b480771dad36566ca871ca03b18243058d971fae3ed280dcfbd08a540662098fa31eee24fc6338608927f104c49f860e9ff301ec76b4f7785f21c72229c29f1eee114c20d8ff9096e3d6460d8167202f2c3c4664ff9853e3ddc7fc8452a0231f7c4664ff998363fe421b90110de612c400f9015802615dc6aa50118c964044809c65d002d40468028d551f41403e25a835f1c653e8648d8b99118d306e5378fbf0c11114e60d8fa108a6403620d845b9f7628da229cc1b1ff2106c21984530c961f7c32e8f3a87a30e1c1e8835488a70a7c60d843305463ddc22d84bf0d7e18247ac8bdb0af215b47df815d00fa2c9418b8453059d402e5168f9914013ff650289b91ffa2682803d0071c4240264fe89b11ffa2662803c9e3146228f450289cf064a0f543e0869909aa1b4c38383ac9d473fbc51b445b98363fe47bb86bf083610cc1af845b200e1bdc25d86f31f523a8a803d0050c1e05147eb83590c961f7c4f18a3d162e273a22dc45b0c113a8e32e8ea31e7637b476a445b97b615b480284f708b540162a3848d0981400e4f08a3d136e1f4c4e6500193be28ec6f689ca9fff3c741ad4c1b9ff23ddc35f841b087602845ed8c1b0c9640043e6860f1fae0d7c33683591b063ffa800cff9087602845ed829f05d60bc47bb86bf200212dc25f8099200a0d7c307835902ba400a802c0f501e6400e20882cf00f9400660d864b1ff210ec0508bdb1eee1afc20d835f0c1e3f5c1ac8fff8fbe3fd27fec4d51799306e7fc8c1b08753fee01188d89ff3027c5ed8fa29fef0c941e483ae9feb284c4f18a31139e3fce1928ff18d3239927f7c9c91bda2772555caab11c93f5671089ec9eef3ddc14f8f5902ce3efc30483b70faa3f527f6c76b0fc53e56325841b09263e527dfcbdb091a026a7bbcf771d863efc7ac87cd1fae360c27b8d970cda18227f5ca29140a135457b4fbf9eee106c2498fbf0c961b747ca4fe99eb23f5c6e94fe78cd619b43d64fe59fae3d6260dc0a118353f8e06881149fc31dac5174fd9872e0d5a7dfcf59037a3f5c3048547091a3efa7e0c411059d3dde7bb84131f823f627edc22f059d3e7e5148a310d262e927bbc4131f463f347ed8fd908763e7c49f86090c9615fc7f0841b1eed3f863f38fdf089e1f5a49fc017002624fc2634fdf8fce1eb27eec9070fa93f6e2098fd90c12192c17582f91f9a106c7bb87e50f593f662098fd50c113f5e0678f7a9fab124c7e9c6dd08363f463258f949f9f315c3e04fcd89ea15342644fcb8a9a1eb27e4c07900f61052190c4ef0916131214fc321053e3b0c7814fc7843a0b3a190c29f1d8600541788aef06421afc0ff43219f7a0274190801d00323d640b48f7b00f23efe7da84c286430a7c00e83211f7e1afc7e3801502ca07143068bdb0a420a64260871f0de61e0a7e3c2f51f8b0a4c0ff4fbf86420a7c2098fbf038a3c0a7e1cc5714693f063ea83b70c1d3efe30681651e053eee7108a2a86430a7c7dd86bf06422f6c7de8015038a3ef475f80149f7b0be4178871e86430c847df81c51f793efe30681591f7b005457782f103fd3eee00e84c7082601e41904fb38fd61eb27c8cf9114750c861908fa3838a06f4306432180323e8a14fc3211f660a7c27b809f003233ec7bd85c89f733ea407e821d00f93dee0c38168853f027c19080a100323ee435f8f7b0aee15fc38e829e9ef7313404f80a100320a7e67d816900ee0a7c7bd4fb9813e0c8400e8019098601e40b48cfa94ab29545024fb7947a21445174fb589ee172258bc325162d3ece19080a1013e00747c285190ada15dc26084f70876116e342845b0d0d3ec61aa835b07163b127d7c59b14193eb634c8a0a9f572adc3ea4fa99e3a3e9e1c383549f4b166c4ea4fa382d2183a7d0c7d508a61f327cfc4130c1d0c8667d83bb06421afc7bd4f9d9efa3e5a7cdca2113f63e6626a8a809f2f1ad462d89c7041a26c2190ccfb076e1f5420d84930dba0c8432585771c6e3e563ef8f8e9ee70e546dd43219ee633ec1db87d502be0eec00e80190836124c36e86090a32149c2b684c300fa13dc37c86850fd60c84100821d1efa3e347c14f939f2231ec7c98e21145d3e4e3ee8f8d1f12009c62d8975127a27b46ad89c69f2338845164f8f98ba28f27c6cf7d0fba)) (q (ReplayFast.packedGroup 6 0x4074336864b1ba641ec0c9852100fa0afc8498edca0ef41846c19043098e104c03c807b0c1e41dc0b450a1819a00fa836d06d0cda1f32830cd8320864184325893f213f28dc84ccec30fb5403e0b482950afe18326c1d00f1b06197c82f860b09ee13d469c4d83927e360c84c864b0cba1bec27b8f31201e426c2098f310b924274849c7692125427684d8521210e1c7c1459080a1371c741798722a133403c304901d0825425e4f79095997e2772849c7db146d424612182faa11f28444e68b59133d423610b81fea0e702743c19070a04702743c14fd382c6025a6c1c93f00e2408c6c190731fa613dc37d508b84460d52842c7ed0d1606cc0f15073898e13147e6841300f213dc304860f1ad63a7c32e90211bfe090c3f68d0507220daa811c93f0df93f4e7e98f5920d617227f5c57917b511761ac835b1f92117c22e868e9b07184c811493f80e224fc8218d83209a1be403c8547098a417c307907b0faa2ae462f80d120c62f9a6c1cfeb0dfe13dc49f904300de2c4c3ea878d210a12e46c18cbb0326103c15f8edc927f403c839893f1ad6365c27b907983b2358249fcfeb20f224fa844c3d5076524fe7f590890ed21df43bd8f3b127e024480e50899fd61bfc27a84f720e6421425c871f0b9241ec293908721020aec7d95087852a1c7a842c4130e3941ce8079072a107070c069507f851e1c8a839cfeb20e641e682686f900f201ec2a384c520be183c83d8d6b18be006477a8721053617241878fe6a0eb35ac29090710cbe182a838c15902c641c403e50739fd61bfc27b90790972172483a90730f1a197c83250738cbe41ca83acfeb0dfe13dc83c85c920f6149c25c901d0c9641d43be8f3b1daa32fc74850758e3e41fc14a9081051641d474d508180fa0a6c0798098a0ff03f407a807d19e2233483ec917197e229283dc60920d6183a83cc4c7082601e403d86090c1e317c83bc0191dad41d60098d371daa34d46a488b5205a3262839c60b203a1e04067907199e2025a837cb4114053fae7f5904316ed41b67ac8d8320d706fc7eb50638dfe0e24729826306d53fae36e90631fd613dc27a900f0cbe3fa4249900f0cbe19747c78bdb098e183c03c864b2042419c834c7eb062232f27f5d063201e01c4261807900f619745ed865f0c961b7437f860f18be408400c830f04860a8417d87690fb63faa833c7df0fb61dac82b506589ee13d43425063a01e41863048fd308253db64ec841f13d53cf647186091e7a3db282fcd9709861544304505d93c2107c4f9505b93be27c482cc41f1f21415e4ed841f13d9415610689cca08718cc581503f86221eb2810c01302d1403e3148b029fa7182480e8f3d813e2f6a764c9ff175228aa761c76b1455041632e858080e301c431690431d921afc0828ec300e23cf4309841b085a403c4e48a37146a2cfc7ea4f3d9d921afc08290431d864084245848d00e21544317807d207e18441dd83b7059e1e9479e4e3b886e38ea764d0431d923f4c25786fa9d8712343918fbd148e0eec30881c51d853f4e0388ec91f2b184c2498c669f1b3f0c3588fd09d93410c246810500e23f4c774905300e23f4c7749043095e1bfc18a8493020a1234319841b0dba3e547c786111f1a0eec1db8ec8a0a70a443914fd39fa618b40385041969e26727e9c071020a410c246861309263f4c30883bb14b64102828cb8b14253cf678f82cf1e7a1e44827c581002d3f4e8218493038a3f4c7de8a470ef6005a821c0710c52410a826c6f50df2130a810c1c52041412e391871f0a4e1da43ee8f3aa08701c4082855109262c0c59186f30c5e01f48239042a0930a3400f50479f7a0a44822c71f0e46149c3c150438c26410620d8b8b207540e65c5891a9ef30eec3084f7783822cba6daca6707fa31d2633cfaf1eed041603881051f7a3de400e829f18ce071400b4d95959a279a14fc01b0a520a7a082cd951ef212dc08280710d7e124c316801b0c26106c8208db5207141060e2903f8cba199c3328f3d002d36d63098b9d1b6940f6317807c9ef301c4314810500e2365459186f31ef140962cd8a10820b01c4082801b204940ee5058e21142540e617a9031176a27226f6ca3705ea37b45c589c0a06f1f0c4f08a11147227344cf8325167936d66da810107160d545db9031971628426dac35b176e33a65178e2114792e760ca9030820b01c43148104889b3c746da41059b2a1afc0388b2319d213e427a86f30c5a041217ac9d51f4a16da082c551089a065403e82f51f52040c08280cd03c22e7217ac7ed0d1a06dc762843b05ea0bc417582cf082203b47e0c1ff013111362a8862f00fa3f04309844d206540d64ea8a131bda2702819ca3513922ed44ee4fc18fda1a340db81e308762dcc17882eb1f8140c60cb835a9eef16dc5064ec38afe005a6cacec300e236543008f77038a18a4581801d18ce005a6cac0710c523652817c2bf0e4540b61ea83cf137940ae4ec8acd13d540a678e83569e7b0be479e4ec39d8618a403850279e3a3962812c48d053d408e7e18452a043027c0de8bdb0c213b0e038862d1d853f7e18b8fde9fa32e2c5044ec38836124c36e8fd11d8540467e187be9d8701c46cac4131606006c14fc29f0c21114e3df8a34853f062c0de816880e3106c14f845300e2365435f8fbd202212dc7619021202a) (ReplayFast.packedGroup 6 0x124c36e87e50fd21c046e6906d0c1214245ed8a371d8612a43ee87db2102415a6e6c6bf200a13045f3907b1ca5360e49f82650faa0c1c35f80710dba373437a8d83097e28dc4ee87d520e62adc65d8e5f04920f1c6d9864b0c16241c0c49021200602dc03e828b06da0a9476e8769176224a44f289bd164e1fbc5e94dcd8f9a1f5418387e50e01117665686d6860f1bdc25d86f319763a8a14acbb11379099649f8265060e0a5422e85ed0dba124c35f86f30dea12fc7f18dcd20861b7424986f30dea17b435f84bf1fc637347f487eb087a16b42548f851102401c3ef85e503c2192c34448818ed61a6454088510fb600ec1708565035e20444408429164e26a402a89be9f0b12a447e89db145e26c44fe89c719960ddc26a8e01176a139c29d8f849fd31bd437984930dba429c2f28fe89b9b278c51d8a3d1372273c1ea832506ee0d146e68ffc9fc716b47d48fe320d2429e8048a811c42428e26a909d93a6107c4f25081950221443b586991c4208d438b81af05c209ec0f781ff013602dc26a88ed1b5541a62f288e29fc7261448689e3147628c451e89b9140a27d426a83cf06fa407c3e0872f0e621f0c2748d3b04a23ec60be844a88bb24fc13286f30982153480286f5060e0a5435f807109261b7422e8fb10fd6312c325865d1fc63fd2821c9df136a3e4402a89ca9fc741a47f14fe5970e3eca7f1c01500263e827d8cff5200a1824325906688d30c9454f445d88ba03547eb860d0cba119423483871bae0c447d98e9518da42841b54dd798de2cbc1b544698c963f241aa838b0fb61dac8044465942636342dd445d96e617ac22e43d181aa0d6a132c307052a119482182651fca17242f28fe31eb1099649f80710d7e0a54183846508d2410c25f8dd707a228dc24986dd0bda37fc0158f59046a099478380411fae0a8c0ae85c900fa0a9416783c7146616b42f284a9146a27243e187c10a823ec48408379133542067fd8f849f6321444ed4dd7946e3b0c3ed864b1f62375c3045043a00a28dc235cec301221822234c70108cb0c1c14a893f0d7e13dc27a84bd09761dfc8408a371d861f6c32584f509de13dc038909d20ca1834343858120860614234846508d6004c068807d06d60bbc167509d89ea13dc5ed80a10aee419434381df03c211a4232846b00fa0b3c151801903fa04541b550818fda1a1483ec64b213d407e518869914a90c1e14a83069ea3070c0dd860c860f027c5ed8d6a852b24fc14a84bf060e1bd435f807120fa397c7a887eb1f52407c38f90872152182c8408b25057e0c5c3398472a1030a6c84083111fce172280fc7690efa3bd476a8f3b1a6e352402a87dc9ea3397c851871f210e429c854860b0cd6172484e8e911daa107c80f466b8cda19ac7a850a9a03a31ac1459020a14f397c843871f1e76233484e82e7051617247f38c6b214b057430550a38ed21df47488ed517623cea83ec93f052a12fc7fc83069ea33d4438f4ff98cbe182c83881b30f1a1e3c3454295927e0c1c37990051ff21c74391877b1ad60a5281ac0f90b91406607c8f249f631fb47d885e50d09397e2938e5e9e930a2c27cc309059d0c1e49f86bf00e213e46c18307097e1c046bc90731e924184783829503fd387e2938e1ea007090c1b580d1007e31b48434e5b939e0dcc4fa445f883e2772183c7ed09f2117c49f86bf00e21c046c184bf1af241cc2cc89871cb617042f28fb10cde0c1c74880151d36004c76a8d491e76107c051888511ae00cc800c3731ab50c1e84d8607033201f41458307059d3ec63f6860b0d1606148424e5b8b921a3c762813301de04ac1b58f07008113e622f893f0d7e124c27b84f5097a1bdc25d8fb11f52400c37b84bb0d7e3ea425e903509ea13e427b80710926396c800864b0cba166c5c585bb1a72187c01280d51a6237042ec85db020e40641b6811b027e0dac46082451c7d406680c89e3139e0f5485150198c961f6c3b4871d210e181c069801ea00313d427b8e5b097612f435f90650d0e077c235807d059e0a2c1478c4d20313ec63f6868f0d0a197c32e8fb1206a400c8008b8b0c3e31ec2cd864b15aa2e446e085d90b7634e408380b901aa41f44f1902d214541f632587db0ed21c74843860701a641f2851c98513c6273c4dc84d71a49403e16284169f0b357469d4d83a00a13047fc871d0e46426c03c8019201e027c3c1445fa14624fc35f845f0e023e147b38d7920e6360c7a4c38d0026090c6ff830d021e3d22839cd790cbe41cc3054f859e3a394c2a3907a88bf428c49f84bd0dee12ec78e9035092635e42cd85bb01aa117a6bcc5271f09117e2cd84f709ea396c37b86bf1b0600640098e3f2136117c0ae860b01a6192c6bc445f80e242943038e9f20ca117c1b550a58c16034c32581070bb5360e7e08295057e360a7e0c71f1d2a3f043c14e5b8cbe396a851c4111f921fb449f86bf214613043808e530b8241ec0c980fb0a4e166468250a388221afc03884f709ea4194347865f0cba063c20a8d05057e2dcc1c5871f02563a541b5428787660ebc16e8286a12716ec506507787be2742830c38d1285410e0b48079030a130427b84f50d0d407603b815d1b07026414d42119e6e084269cc5bb030216da49fcd83208624fc6b58d9709ee13d432f8d390c1524fe6c19043127e418483b87d50f9a))))) (q (q (q (ReplayFast.packedGroup 6 0xc7c1328071180a306a7f2d05b1ed5306e4ad831f04ca01c460d466b92b60c7c13280711cbe19ac37a8cd11f8331b42a38f9398da181c19083c505220a5c03e8193003e420c80a466b8d7e256c18f826500e219ac60d8299182207fa60dc64b1836355438e8f59970e2332668cfff1837181c1df466b92b60c7c132807118361bcc6368547200a31b430383c505221c6c03e83f3032619ac2e44c6d8c1e0ee43914c1b92b60c7c13280710e0213dc27a84bb1df6397c7ff8607078a0a4403e83f3031e1fb4347495b863e099403886090c1638f42a385270522256c82683bd0522059453782c91f81256e4ad8135063e099471e82910c160594304852700e2124c1de8a6f059222bc6198c6d002922be46288b5115e08346a1495b84ca0c7c71e829100e20ef418f82650c12149c30581651c7a0a4438f8e950d7e418c1528a6f07e2412448b8915013222140198135118a1c7c3b486a30e0623348258421167e29343ed81af0a821ce44598d15102d0c7e7ac831f03ca306c7be8265026a01c424986dd1f26192c66a860f1ad63f943dd90a904921be482684c50a5e1f5455c8cd7078e0ee43c687a3215a00542ac895b1efa1f7c2548f9b0d6a1ac415b87db05ca1dac49e89ed0e76108c668495b947627d472d895aa15b08fc17d495b940a2534486864b14aa2fbc6c38b411caa03144ad50a99f26306c09a86dd0c96124c8548f9ea157302451650a99efa1f6c7798eb90d6a0834840c76b13613f961328f9319aa35ac18f807121523d64840904d0a9a01ec60d813504ca3e4c66a860f02be192c24986dd08320c647f28f8ea103306c09a8f930dba3df47c1864b0926429a7c9cf5904ca0c7c60d8f7d026a01c424986dd20be420437c828d077a0ff416483f11f06429c7c982352091429e7be8ef31f2e3e8435a4f939efa3e0c7c987d90da93d6660d8265063e01c48538cd51ad642ac3ea807104ca306c18f90a719aa35ac307877f0dfa0ee432e8015047e3d645b250ab946a3f3c1e390a9877a0a4e149865d0029429e37e9081051a41b6120908c9837099460d8da920d93ff67fe909390a24022836c6bf063e306c37a86f304ca04d403886dd20da33546b5865d16c941b6840828d20920ef411a83f12126407c836885113fa13545a087b30dad424e5168851147541b663d901f10a2271c4ba893d11fa28bc4fe89ed09aa356c7e2c7d90db1306e132831f0d7e01c460d87d507fa420432e865f16c9306e35f8c1b0dee41b48408cd51ad63c1c32e8fc4a1031824305854720ef057c03e506d9e0e412260dc701097641f4380860b02be01f414683bd07e21fb4832431f84ca306c3258cd51aaa0c7c464506384ca38f482ac3fd0fa9412614681fe9f7f0f7c4f74fa1a0aa26da7acc26905f53d4656a88f0981b1fac625432185320f1209ac26500e204d419085510b863ba4591ce1d181a3e8a26ec3ef1ee50c8609a832109ee09942e084dd1b2e355403890691ea2418a279c9eb0e5227b226ec6bf097e3e8a190c13504ca01c42e484dd01ea238c27983211b2e1bfc029905f1ad6197459180990712375a591c219002a0a4c11f830f077a0d3c13743218b9203d407e84b9064113ce26e80f501fa1bec25c8e1d00fa41241de44dd81ea03f425f83219c3a01f41de8291051a232460d864b063f3024466413584ca01c409a855116062c8c70e86f3077e059c7df413580e209947ac8d55064213dc26284c100f21afc03d84f309261b7409a831f09ba38ae46388c91f32233226ed08109ba1822546ca3d145e3e6450144dd8cba19b4715431fa102355471b87231236026c836859b0c9616ec30680d507720d6a09ac5eb09ba35545468701072e2d1c09a831f003e42043bf8105002a08fc7e2431f9c6e426c020831f04dd3bce7c487da9c5700547e28c6d05d21eb2190cfa1098e14bc1328b0d098a01c47ac8d550662124c36e908106421be471590771efa355410086b51de541de36e849304ca0cc40388f59161a35547d084c70a5e420419084c50df238ac8408d550dba3bcc304865d16ca232462d89149de73df447c8971141226bc51488b514422b3c7c481e50fb6399432c80bd1ec236ac5404e2b873a38dc779891b116a028c44289150d222e2c2cd86b50c4216ec1058e2b16a50c8613280711eb242047d083211f9a355437e801f1c6e08643bf810520ed42060b2865f0c1941de7e2823f1e612b3e5678a089f8b3f1400a506d8e3a426c82dc769200f1f6c79d4fa184ca01c47ac90071aaa1afc37986090c96197432f8fa116cb0054149824503fd2a361f78a8d16c9401e1328b0d0d7e01c47ac8d5509263efc38084c1156601e42a69006a06738dc04d8ffea00f1fb46828b4701aa400e7d790929fff1c7484d87829f7f1afc25d8e1d1f460ef41df90490f013d662a384131c3a1afc1de83bf1f46059c3c08291051a3efa7a8cf51022924fe83d8f5917b6113604f8fd684cb09943168265127e1134379862916453fa656689f09bdb132c540444d84ca1544309893f0d7e37b459187010b863fa422690329fd328d45db89871f0937b62a886130d7e124c25e86f7206237b417a8acd1fc63ffc06a85bf14193f8e5c589e69f0b1f0c81689bb167e27426e6d02d20ee26ea6c1cb1320b50c1e4ed8f9913a509966c1893f04ca1f343ea83070d7e) (q (ReplayFast.packedGroup 6 0x1bd4315862f026a01f2133c2c9078104d630986c90452249c16483bd083633a420d8ad31c42273c59f89f4820b005c0b2861080e3099c31682670aa23f2c08284c706c218bc20986110036132427b8fcd0c26124c0388169013e06cc346813518a63ffa09ac6dd1efa3e343f5813480e3099c2a88fcb020a18bc03e84130c26124c36e90531efa3e3413385511f960414209862f00fa414c264861300e2124c36e86f908ca3c0418b87eb08de0e1c8188f9d1fa111967e582670aa2041426486f90826131c317807d20a6006c309807109261b742328e1d077a0af47c0446588ca40c2277c9f107be272a232cfe31f3a2cfc4e2410584ce18b408242f5905a01f2132c7c3206104160828265091a0d84308801b04ce062c0b4809d013e154403e8fcb0962007435f8613092611943808fff054640c417a8acd1fc60c4c7db4465820a099424683610c22006c133818b02d206cc7e5855100fa007435f861300e2124c2328c29148e296c3c882bf08e604d225acfe913bd1196308818b02d206cc04e855100fa184c24982a3026a1fac18b8475059e3c741c78bb7211d04d681882f5159a3f8a082c2670c5a099c2a88071020a01f40af8dc4820b04141b0826700e212d427784f51f2a1dfc09a8c670b0104d60388267020a12d42588f95026a01dc7e586bf06c21544309849316c240c463a84650cf605947cf80968cf7005481c44b59f96099c2a88077020a0d84309807109264014260870120a6006c3bf8d3d1efe059425a8c75206112d624580770aa23c0425a8313002e160433d8f1f8cfa11ca63ac7c31f7e2722082c6bf1f960d8413385510de64014260848b0c22062c0b2807d020a0ff463a87a10f1a3d6478f4f7f8d7e38747c04ad3938e2cfc4f641059f961bcc80282670aa20d842608611031601f482986bf0c26124c36e9031020a1da45698ba9171627da569cb8b14150c2e5698f7e820b099c2a883610c22062c03e81650916184c1858105002e0a247dbcbb7059d04162c7810486171e94185904e9f2b319c8294f598512413a117cf010522301411787a298cf181469e47a3862e3c0416746679e020f021b0c2671f963e54133836114ce3f2c7e086030c2601c432584931a7a2c4c833905086c33f2c13386130926319c13385510c5e01f433286671f6e3d647e084930dba0c2c3d6876906c2192c3ed8f8e86c33edc13385511f8219a47e5864b00e2124c36e84b10dea3fd41b087a29feb099c2a8862f00fa180c0388d3c9fbb2f444e34fcb8c52099a7e0cfb704ce180484d8f589f6f099c301855100e237141324f9f851a0f127acc65d0cbe005a782cf0518b2271a782cc5919b626c262fc3bd05ce11ba25ac6bf096a1196780846500f90c7e188847284cf0c7c24682670c11256e4d789fb19c2265a1b4cf050d0d099e18f848d00360da4133860f1ad63f72483c5410f811e8e8338a0509f336345a043618cbe10f432583611e3a3fd425487df110231b2150c30f2121099e18f848d0c1e0da4335907b1ad601c413384f90542124c3258a351f861b7451b87c10fbe2f8462c8f6c8543006c62f818500ee241c00e82a1045a28dc7f7838706b90a8632e8017061a0a8227cc071063e0da42468d6b0cd6183c00d890718be061413383610c96124c36e90671f1d0d863f5865d08e60c4400b42a1871a11b2133c01d003612343078c5f00ee0a840c28d6b120e12c41b0864b0efe1c0432e801704ce419c51b4267861a11b413382fa86c312dc35f801d003612343078c5f00ee0a840c28d6b120e41ec32e801706c2192c833835b1fe90d86188847308da1e341b082fa86d30da418f848d09f2183c0af87a3095a256c37d4ef9938208344d54ecf8faa12cc77c495b9b520da2457caad047913e618f848d0c1e057c27c83688f4712d427ccef90fa9119614484f886d30da418f848d0cd641f21b4c31f091a19ac6b5860f08ca1e8c3c6815f0c9601c424986dd115e0ee41b4895b1c3a12b4259865d002e31b417d8e5f046a316c7db495b8dba124c3d1878d00e23e3c32590a70cba424400b43698f461e3400d84930dba12c425b86f5096a197470e801702060bec11a836106d23b3c7fe48af80e2124c36e88af1f1e0ef4325895b095a12cc65e4e5f93f637765cc8a0892b7256c03e4cbd981231b64fe8b991415256e1449012915f1afc25a865d00fa005c1448f1e88cb0c7c246860f1ad619ac232815f00e2256c45784ad00fa38741de8289057615c400b48af8c9601c424986dd0dfe197400b830f115e0ef470e8f8f0a9a32f260dc2bb077915c62b8857f0f59256e18f848d0c1e35ac33584650c96124c36e865d002e256c37c90a71f3d256e18f848d0cd6183c0af807109261b7437f830f115e3e3c1878243170e0bea457c28905e63f2c03e446582be11e403884930dba1afc25884b70dea12d403e865d054a005c144830b059e38744578985121a25344e7901f147a119450989b9046e2e2c07180db1bb922be4a7864b0fb61da43d682fb1fce19cc11a836106d20504849466b9ad6397c84d8016863f0c7c132807112b619ac7e08c1a8cd701c4132831f12b631b43258c1b0cd641342a38d550c1e0ee47ac87208cd7306c0388265063e256c636866b026a22ba636ce370c0e0c82457c49318da181c1e282970e3622bc83a90149837) (ReplayFast.packedGroup 6 0x2fda5b2c76b1502214471087db0aca109c5d485d109ae23b44b28a9f065a32b2440c6bb00e1114e36e82930dea1bcc2f68453130a243451d89e3147a28c44dc89cf064a0f541bb8345153e2ed47008ccb0b623574235c5411a75114e229898113c222045174453a086114c4ac89bb138e3ae423544538bda0c1c5da8e010a82114c4aa89b111031dac235cbb11101114e1ea832500aa332c1bb8e210fba1f7c5718aa91aba25d449e8e16852704d4393829308d632940af84530f060f1c3e08a348f0730ec1e144538c26114a3b2c7830c1911ae1498135146e2d943b2854b0aaa11aa5b2c2c1059a40341de4aa788363eea3c1c7ed0d0a17a48424293826a1af435d873f0dea1bcc3aa87530ec2057c14984f79e022bea149c15f0dba1e0c27b8e1d06c230dc14983c289ef192c0af8aa7077e30dc71d841b16ca13dc7748cfa954f1c9c1e3806b0326173465e87c114791e0e0af8783173a182a3c1c15f0fc21b743c1841b09ed1f86774860a8f07057c1df806b0c150e8e26a8a02826b01c409a83a30d921e0c3f08aa71e9633445338d5f07fe01f42908d552065334616490471f2a357a553c6f50f1a249c38f47e19b6a1f321d1c3a319a228da1dbc4391e050e8e09a80710d9233447618aa7043608941358a670f9a1f541ff807d0746387c20d83b70c16192c3f04e1f9286024453743a38826147433883a2954f04d403886c90f063344761877f0e02249c70f821f03f2299c3e687d50fd20ffc191807d0b22155c28c8bb3154d387e364878304560b24674c62d0fa933466d48134954f0f1417d816500291e0e586822914cd099e7de81c51d4904d613381350f06387c7ff86010a522a9c7de81c5202a3cba553ce1f1ffe14a430085211f2633423c1c071026a099c3648f4b19d240cc73685210a4e0a6410f871f1c7a01f43c18fbd154d33a60b3846314de18448238fbd0a42149c03e8ce9002539b60388e6c9e9714a4248871d0afa3ffa736cf4b0a4e39b404d4f4b9ffe14a400f426784ce04d451b4267826a3d2c13380710d9204d47618bb31f393e7e77485cc9f3b088423182291852182c304815f00fa147400f4267826a3b0c7a58bb304cd3d2e32590988827182c304815f0a3a01f2133c267026a3e747a5821b1f3e0f141de816702be0f1c209807d20c23edc51a4f9f88c63e7c30586110a9237127dbc51d1c5e18227cfc15f00fa0a7404c851d1852182263acc7514693e7613380711eff089436446038c261424304446382ce29bc69e8c2884cf04d4380807108c61b244938267078a0ef40af86030c0e104c78085910aad118e09a826700e2118c0b286c9124e0f12133c2671465118e7a581351efe249c1de83c50312104c231807c9c57215c47b4463845607e449387010efe38ac00a82fb08c611847c6cc2909f538ae0388e2a9eff249c1648a3304ce0ef27a5c0710d9138ae2c385191852155a27dc68b09f61a22133c41b085a119209ac0710dea04d45b08c5304ce3cec32f8b6118a63cec7158b6118a63d2c79d426784ce04d462986f500e23dfc36482290442091c7c681c5038630dc1a6836a9f1b192c6298b61002e004c80b841b1fca057c1fc83be9f0f0e547904f7f92761c7c7acc769012138ae36482291c5533a60e08ce89e971b240b289271e9608ac21c83209e970b241e14ea5802634d2133c13500e2099c36482291bf138ae0b28e3d0c22148421c8dc49bf330a471e4ce9832a034a633c59b0e1d099e09a8c5316c21bd403882670d912efe3b48cf084cf249c38f87230ed21f7420d892704ce249c00a8bbe98a71df46fc4c298c5640f25dfcea504552d86293877b0e39099e0b282671c59226e6b283c4826b226c3798a050dea26e451d8a31121a261409a864b0dba13e480f84d517de08d40838da71b0e2d043b685a7195a067c08581ab1342294c4fa8f8706fa111c1c583c71b75294e2168f4a89f3192c27c431f885e0c7a44dc1350de61bd436e864b069d132631485c4869f1f6c3ef8b110ed625d447e89fd1362361c26a8bef069e2d02255c3e51b39120611486c8869f06ac3d985a708b904d609a85ad0de61bd403886dd0c522aec53786090b8a17340b285090bca035408a8d6509020d3c4c2894d146226e450289a10d3213541c0804709d613a43698f61024a157c29b810b14a61612240c6c9045208843c0851d11ad0d3e37986f50d461b7406a834f12ea24f447e89fd136240244cc8d1509aa011c6df84eb0a6e398c44d889d111212ac1c08125035a205c24087770da50d3e34c876b10a2388438b8235083609ec1b5834f07790bbe177836a88cb31ec23243619c760efa09ac1350de61bd403884c9181a1654780836120ee182a440c8811c4120b60f083688cf72c9403e44c9826a1bcc37a80710dba132227bcf9118f6119481d8985121a253451889b9203e281451e89cf1b1a27d47c38e350d322a8411c8a4d093a2d040d188171cfe2d4a264ca6f0d921824305815f099208a4110807d0a3a38aa264c201124e104c1de841b1f2231ec81d8465130a24344a68a311372281451e89cf1b1a27d47c38699154230bc2e98b41149a13546de81a30e622032232cfd50fba3ae47108975127a23f46ad8a2e88270b2420c43c182ce293a09ac62b0c5e01f437a8071026a3c041b0c6c9085a08a45df413580e2))) (q (ReplayFast.packedGroup 6 0x16d41a546bd8ed6214454087db05c2192c0d78f510ba21ee40f886bd0c2618242848a7f12e227141948daa8d7b1efc3e18bd10e5e25c443489c488133c647e4898685270df41bf898883fb1dac4ed40cd819a07f451b413581ea1732066c1fd1466220406682930e8e1b2410081fd026a1024113821b044a3b5c53385211f5627244f78b5513b9102644080cd05261d1c36481fd026a1d1c6748fef05921d1c1108cbb0a423b5a149c0cd11020a4c35e8409044e261c206875b0d911af61c3840506aa1af41148a670fa9102614981fd1d8604d406690671f76192c82b869908121c9c3ad86bd0c7210341ad81870c1a14243884409826a07f47dd905720ce1c041498ec3019a22046748cbb0c6e16442ab85090811250e4ea8bb113cd102636e86990e221c5c5408851055a0b740f785d10f720ea44ae8e2b05090a4e14981fd019a250c09a8af11d863eec84c841b0c96102439387c90c12142451586990e2110264408bf70faa102460082630d9130060158e9f0c152fde7bf8a669287250c1494295852a26ea4a1c13503fa3eec82b86990dee427476186dd164d0a4e0fe8fef026b033409a875b0c72057c0fe87472132192c30541fd819a03463a8862d16ed033606680d1146d06ee0848daa81a303440668a3281a3034406681bb044e261c1e38881160e28d20ddc1bb01a20a4c06681fc9243043c01f41fd97ee28d444081fd0ed2250c7a586c90e3e1c74114822111f6148403e8921013236cc078902692431da4325892092871c9c35e8749171e3ea44f749219e961b2438e8229044214846148943003d07f63ee8bb10fb6106c325888113de0e1c4908f4b03fa1b241b58229044230a4741801e97ef3eec84c8427084a3b0c36e8979120226cc5158d9b150217446d5832d153d250e852807c92431af43a48df08ff31a6c36940d18526033406886f71fdd07f671f81fd048a4112068c293019a03444ee89210ff228d2490cbf7064a27223fcc88105260334068870113ba1b7420d87f91b6627241c6832507aa38045da84530e4e184c1bc8f4b0d92080410d82630692250c1b580d5021e041c2e68b9113251fe620d82490c961f6467d87f91c022ed422987270c260db436486090c16086c11285211802250a3fcc95912421fe44df4cfb8fe23d2c3098baa8ff3195c3fc4c0182ba01f25fbc9c9146a29c61ea8e010e4e24ea0ddc293019a2772068c293019a1dfc7f789dd14e20db476187dd0836107c4e48a35213227bc19283d5176a380432586130e4e2204304860b028a0ecc13d86c90436098c134802b05f606ec0688dd70a46250a538c881139228d4229ce01152a1c9c53840cd8526220437980cd0e7e114c5028c010d9208a41108ed70a4214a403e88cd16ca05740788bf7142533460838c66980328f44f186f50e7e22044e7832507aa1b2451d89b9139e0ddc100834288a7220422980cd0e7e1b24114829304423b5c290807d16ca14a43798c0104521cfc1108ed70a4201f42948cd10fba1f7c3b4864b0e3e23ec80e80990c1603c40cb80d306c60d5a668c73f1dae148403e852916c2106c20f8c3b02ba03c40698cd106c640a484e4cd18e7e3b5c5b08cd09877025c61d4cd18a4201f42948c291c5a30ec0ae80f101a6182c0838cbd8c962fba61dc91701320e1c6eb4c0193a622944ea815d01e22fde26a8bf701a52d9607e8f9e88a70a4c066873f0dea114c5b28a38834b2c6445081a496cb272c4ef832507aa26d402a893b875a1f7413d8b9288a70a4c066873f0de61bd444086dd127617b4229891d12aa26dc4d489a307aa2ed41928d150ff21da438f827b173a0ecc3ec8d5102ee2fbc56f8d448ff313543ee8b270db21094213869d0ff1114e2298b6497ef041c65741fd83fa38fa5cec3d5064a0eb25b2c7dd0836109c20f805512b223844df89bd09aa2c9c68a8c010db21a6c0838235195a0dac084838f131524ee472892512ba27844e989a51376114c1bb8d1509aa2c9c60087dd0fb61b643da869b035a08e4656808f0172220c1a283df0851224e1bb838113151c1e11c8d8488a71da449d871e860f0e04023810b0bbe068c09341a589d213ac29b8584819b114c14986f30dea1b741838985121a253451d89e3147a28c44dc8a05203e08e45d4876d019a224c3e187c10a821cc438383ad07621edc0bb81a50e1d224e26a83c707ae0f3c1ec89f5070e0d541ab8201045203544498b65134236ec5098d8d195e06b45a04b6582163ca2449c9f5129a24344c28a49011e1fd4432852f060a3c8463889a0819b08e411a89e3129a24344c2841b019a1f0c3e085410e62224c08381ab06d629241b6838b0fea26840c0817d158d224e26a85dd11262fbc2d381af1959033620d8235121a26141e383cf073e27d454f83871b1a16942d3836b06ae36ec65680cd03360452183c6f30dba0c1c546434f8c5241a2183c45305261bcc36e900b0de61bd436e8307061726c47cc89a8860f1b7437986f5060e1a8c2f68b6512ea24f447e89fd09aa34541a78659173a1f0c3e0854106161ddc3ec8b19114222ac45d8e630e72139c0318d530c461ed4196849508b90c2e4fe8bb106160e1c4f64b9d93fa23f449e8975078e0f5c1e783d917c20e1c1aa820104520c2c3bb808f149221943fa83050a5e31c4790899886171f741858c010836) (q (ReplayFast.packedGroup 6 0x2f5c54dc07d14e314842ab488186022a6a232ca09127225c447c8e1f0c3e3f441f6c53f0f7d05463ec81af1b361b54369823911ee22246818dab09ae1ee405e8b8108ca16ea065ca2714121b744e283ed0dba2b5c34e869b0f6a1ecc1bb893912e223e432584e30bda29c43ec8055035e3454440823905ae1c1c36c82590412175c065880316a6012c30f8b4e819720cc52e815101952b5e1f38dde94e30ddc49c897111f2356c3ee8a7113d61da44ec87eb085a2c2c1488f8d03be3daa440c69d0d361ed402a81af011e206444187f71bfa10a21f6ca0906ee24e44b888f90e0617b41f687dd15c61ddc32c859b1cca206458c83270652226456b87f700ce0f9410488df11021f0a56bc6591c3e019430f8d0a87db1f6436a86d30472135c66143a5819a1bfc36e8f7d074a0fb45108e8315ae3cf65d184c98bc613225d1c6dd09262e8c0384ad7936228847be8f3d162627b465f89db0fbe0fec20d8e4f15ae057c0b38f8112ff0af44bf4f3d941628bc4ba893d11fa2c443ef87db0eee35346738e691e5f2e44732859b0356030c2ec8f03811e36ac441832b085139a671a8e689d070fb40668a21074a3df437f8acf1d053a7e73f89229d0728bc32589b10dba385c4898d4d11fa24f44ba8a0b19ce38ec47e893d12ea1f643698e6d8aca387a71dcae31c3f196452487f51a1f188470387c299cf128c39986b0959f18b43f28f0a90f7158470a43ed874a033436e876b159e0fb43ed887b1626269c3b58bb11b52269266fc76b1ec62a047108565084206bc0478853047a17440f887b890f7255446e89b710cf39d462d8bd116da2a044898e21056a14f40c18c8687db1dac7be83ed06fa21ec58987db12c20cc4433487b86da302443d80b1130121ee1988f7d10cf17b4558885110ce2a021f6c76b066217b47b187db15622a0466f87bb1626219c02c80570152016c05380ab12c233f42258bb104020f1c1f6895d1c9a0d5443d80d5071604a468748679c42159411b82390ed623dc67388571762174443387b899bf38845408ab10ed63d8c11b82390fb60cc466f843d1c76339e0d78565047200e404788830852174470f87b899bf192c2f68cdf0c06260266fc56511ee215c2e887b919ce219e4338067050a337a71dc9811c570e1c0584e1f865a0ea4656848314f5339e1ce839f16da4172433c86b10ae219a567c76b074a03347be86dd0bda25c44d78acf16263bcc5408f611c42159420d88f71eda21ac727827b0e2e339c2418510959f03344d7876b074a1bfc36e8acf0fb6192c70bc5e30c523cf42e24acf89c62b3a66ec7eb1693078453b4acf941224e44b888f90ed63df43ed8a811ec2366c71088f7035e222468187b91b5628245138007017a2e0456784658c3e129a1d2c0cd1efa1b741d287bb08ca25d449e88fd1442271c4d88df3041a0ddc39380710d6a337429f8a0b093635644f687e716920a946658a6713b636161fa87d696930ddc39d88b31172204c0718bbb16920d1a6acc20d06ee1ad424d8df30a7e174c6748775109e108c6ac484f86ee205c459873b00c63bb4194884e9ab339fc39d88b31172205c4098def07ba111a674c20d06ee1ad424d85d31987366c36986d50fb61f742b281af11ee32b46818cc299bb18cc2e687d501aa3562578c1b3030a078a232c3a5162611924a9ca810aca214440d8b6b1c4206bc1708c87011e33bc4a944658ed60e9406686ff0dba1f6c32584650c662fc4305879700e217142e685e71ac911964288e2105c21dac3ed8a810aca00e463d8f7d0bda11945588af112b2268c4de89c111ee366c20f8b6b10ae21ac68187b910cf219c00385110e221c5c39682da95e30b840d785650072206c57889551356205c0478b6b16a6214c071802d04792bc640d82e10aca372c02a8df3041a2bc25fbc2db0e2d11967be8bf6874b033436e8465087a0e944a48981144e28bc4db8fe1139a1f6c7b1823919d22a021d2c465087a03347be86ff09c61b741d285ad19ba25d451089c7136237cc10683770e4e1ccc0388f97126e174c4ed8cfb0ed236126dac88f094936163f585970bc618a483c8d611f6635fc2e381df03c20c4480a80fe9aab18a46bf4cfb8fb61b4c3ee88f708f622242524cdd8b5a3df427185ed0ed633ec7cb8e7515622f445b68a7f0a7a0ad40c18cdd110e223c44880690106385267dc76b12e224e44d789c50fb62a047b08ce99c4215940d7805510410e967be83a512ea24f447e8a21138e26c450583771be6083439a87331f2e126c7328327065230bc52b43a58ed63df45fb87291f2e39d45e88b6d1df20f1c38985af04f61ee419c83a51376300621683bc97ef1dac47c8971135e27145048e650b361f6c1948adb0cb2214454084d719591af61068e7488cb03347be86dd0bda119435e8981144e28bc82e89f3136e30247f089cd10a22a047d0839d0842206c6f9856515e323dc35a872b10ae21ac23d82db0a2229ea35ec6dd019a119463d86bd12ea24f447e8a2113da271c4d88ad31226108c6698e2907be08341a581810fea345452446bd8d7a1b7406686ff0ed62a043ed84cb0c962bc2301cbd10c0629fa578cabb0b2e178c3148d7f06d21e5c0d9818500e2078c27f81310b8d1af606686dd18f62bc42328f7d0d792bc67be8a2113da271c4d88a0b15a63e5c1ef820d1103) (ReplayFast.packedGroup 6 0x99e06680710dfe13241334f4b8eea136436942678196033451286ff1e96099a7c0c42f08623a927a5c5970fd63d2c32f865d1d4a1df481f4f4b8b2e099478e87eb1cda39ec18b877b0efa3e047524267936a27c47a58267197e277a69ac439086e3a92133c59704ca3e7469a865d04cd3d2e7a5859304c93d2e51c8a0f0c9635344be89051a6a277c7e386210c3e1fd420f897d128a2b8c3ee87771e953f1e56689de9a6b38747e38a6f0fe2182446b85270532314c1e181651a693f1e614829114b639dc1e188d70c0a38da7e0cee91c793dee1478fc6874b091c1b540cb819a1bfc1d280cb1ef61d143cb879917ae3ba47e04fcb82be0fcc57d4fb59dd22d9407e8fb49f83178c347818d1ba53dee7bd80ca9f7f3c042168a9a9f6f2d9403e4f9f9e022a6a7bdc071019a132437f4f718e8614842c984b90c62155a7a5c65914913cbe05480ab089134de30587f1026a17348388f7a993b106c54d40cb874a05440654a4f802634da48eca9b1e363dc2242ccbb0fa9032e06580cd074a1bfc2428a09144e26bc2cb8265123a24e44b888f90fb62c443ef87770b363274797491d927225c4381837d197e1f6c4ec87750eee38d43ef841b0846292440b886f10762a6c1e38e1d0f821f0c4e2861f0e720824331834b01c2073a242c0cb090a26dc4d586910dba3d2c4aa891d11ba293a7a5c9ab12aa247446e859b15b63e344898f970fbd3a7e5888c9b0fbd3916067835a9ab3326c661c6211b49293e3ed87770eea3e7a242c691019603341d286ff0b2e0994527836d06fa0ddc1c084851986197c32e8d591d3e2582661c59704ca39146618958890b279c4e08993090a1fac78e81e11ac211dc18b8c289ab3356474fc7eb0b2e1f6c3ef87690836392c31781df1ac211d42f48311118135664948e910b362b6c1688b910f721f7c0d58d589c8b165c13286910dba375c7bf87db1c8a1da473d89e69c8b2c443ef8b910b3606ac3dc8d599032030c417810c949f0e9406686ff0b2e099434880cb0dba2ac46eb8a4f1c8a35643ed8b110fbe3edc3b48a1113ce213c6a687eb1c9605c464d89d502be13da725cbd70cf5391605380ab12d209742cd8e450fb5356665f8f7f0d22375c5588d59142227544278d4d1a2a1f6c3ef87690836108c52487f502e22f5c03e82911c9634f26acc43d0d22375c55887030fbe3d2c6a68d58949f03341d286ff0b2e09940658a4f1d3e3efc4f38b871cf53efe36e8fb79efe1a446eb8ab116223e7e79787de9f3b387454dc3bf077a057c6fe4a4f8b2e099436e8a9b149d3a7e36e8cbf1efe1a446eb8ab10b2e099474f8a1113aa213c6a687db16221f7c3b4841b084629243fa817117ae01f46788d3d0522059c52d891a9d3f10f436e86911bae2ac42cb82650e063e746a68d591d3d3e7636e859704ca3d2e21e8f7f0d22375c558870316221f7c7cb8d599e9635644e64f97909e39a2065c3a502a2032a7cac541171509963a180711a15032e06580cd074a1bfc13289b71356165c4aa86910c961b745d18d0b1f2a1b74489884f12aa247446e8f8d1c753e564d387eb1cf639b43b482a519f61f727c9c913109e38d47c68cfb10261fd4571886514920c0c0d184489f1b1cd477cc3e10f8111961f187c284cb033437f859701961a4432583a50dba2e8c2328d0b198609947bf8f8d13e63d2c1be8ef89f1b1fac78e8e7b0f221dec3be8e9b1f0307644054f7f84721ddc0594f4b8836417470e83bd180a0efc148822d0f020d6a77cc6911bae2ac474f865714223be432c8e0910193be650884a320623a0e2a086b084cb1b7474182649987165c54d837d07022584661895095371b7467e820115363ea44b04a9b815602a454d84489d07213c36e89131a9a1a446eb8ab11c7733ec71d4e7b8b2e1fac7368745164939b603e81df1f19389e78e842d1cc20ef46fec29100f9377e39386b29a171d0c290862b0aad2a6e05580a90836107c225895d078e0ef460283bf0522059c61487f11109099642789131a9a2ac42cb86910c96138c1328a9b06fa0e044f38993090a3ada54dc7dd0ed22b8c4b48dd70b2e196452487f502e22f5c67489e70fd62c946148a9a99d30f8c05787c284cb25a43488dd715621f640d780b31b361b4c2b288f7011e222426b8dab0ba2220c25287b91a860cb412682650851213e3998e271dd509964b48d4d1562321c25283e31a8609941258fb088cb1b743488dd715621c0c5278465139a28447d0837719d237cc2e986b50eea14fc24d8659109d119636e86911bae342c2324dd7807600e436b4d0b9a9a33ec571869119ce244c5588e1e99f71a44673891315621f6405986d3007239b2527c95906ee372a232c6dd12262ac42cb86910c96138c4e089311df225a41bb8df3126e38a435a872713aa33ec3b487d91ab6279c3f58b251bf1032e06683a50dfe26bc06581518c5a39ea065ca2701960544527869d0d361ecc32c8d1508c9293e16887770fba106c212842113b227ac1f78a4f1cc20e1c0b28bd716c2375a232c597141224e44b888f90c96138c40c881108ca222c3fb884100c6019c25385bb01b2265c0e785e91d6e27ac1be8d0682a3192c2cb815106fa0e044f58997198717a475b41518dba138c47c8971127228240a887dd0eee2b8c2cb864b08ca0a94614888113d61fac7c6906503be)))) (q (q (ReplayFast.packedGroup 6 0x3df406586f90dba36544848949130228bc5018a110f3621445408e21170a12845b5872d118936566ca8e0f0e5234445a5896510cd383e6738975127a23f44fe8913170a2d2c15b8e3a9b2b282c4b488f110cd231617081e7190e23dc6818d38913b201444e80490ab501060208bd70e8a1e643cb864b019a032c37c88c51dd21f843048d79830e245e6cb85cc918b192c07fcc29122d010646280ff0082259c32580cd00e209b4614807d1712429445a48c5808201c432580cb0df231344628d789b070c9410384ed0f72331c2a088b30e7535e63cd8a1114061a445c282b713022424381826d1c8a01f42a08171196d313677487e10c1214843c085cc918b03fc02080cb0df223125dfccd316a523164b380710c9609b4614807d214a192c5c486dd11892e267668ac596c222de45b801494b734e44094967803a3cd248bc6850d1607742f548c5923600cc463888501461284348884f1226195c35a8eeb056e387a45bc77d210d225e3f58ac4808303fc32580cd0196010451389d912e223e4152870302c6282444b89c5176a380456b861f1a19225e0b189d9062a01dc11188970fe216844f5859f17622efc45a48978c262edc815829f87261fac5628e2b06ba3b1c080404181fe192c066816300810a2e294849117122faa0b1c07b0c522aec3f88ff91fae3b6a020c0ff0c96032c14f8041054a1c0c37c82490dba24244a48a03142227843488b850f36058c27689cd0a820c94103873b0f72331c459416393c21fc42d089f30b3e2ec45df891480830a7c07f80cb008201dc32588970c1635e40b190211dea0a2c38f48978c961fc418a80770dba22dc3f5889719e22d843c7877d0d16076400a4897812e225a45bc2490822360c10bc217051e0b3a020c64b00821686111831500ee01ec1c987eb1e3a3af47158f4906ba313408040418446192c3f883150dba167c020828f14b5167e111860b019e394a020c249007a245c48d8033110a028c0208e0f1f250a7e15280ff0e06032c37c82490dba184c6ca829f09db24244a48a031422273434884a1170a16dc10385a10b3e1fdc6638967116e200c2df873b01c213b214fc613062a192c7c287c30fd60f1c4628529053e2d8484d847303b2005a462c6131f0a0c547a181d90cfa3b1c7d988c50ef61df400a4f43862a184c7c287eb0f860f1c5e74ec783b219f477a8fb29c570e640f08476918b22945da88c49b2b1b7406586f901fe0a947228223062a2edc71582cf05162d846ca80169c8b280c50884a1171538ae1118315054a192c5db82cf051e0a2c7158e450c22149c0098d959b2a3af63f581d91589365675e8d9513a93af675e86911bae244c55887bf0e6612842548e3a9d7b274c56689e49c57229404b809b007a0104566826f07263a4207fc64b019a032c37c80ff0e4e1d147e08e2b0f36289a715c7270f7e184c71e479b94063b1c50840ff819a03fc065864b00e209a43cd89c48f47148471b479b944e09b46fc810505221e6c3098a6f0c1635e445a81651c551e6e59f87c313d60f1c3d18e77042e22d2134c64b04d109ae0ca807c81ff0334065879b0b5a192c08286f90dba17b43148abb1af229bc71e815f02ca0a941178e2b014623144638885122a03fc759891681ff18a41178315052201c413687eb07e21e8c135847703c203fc76d4eb38d2229341b98b3f0e6634ec67487d9164d3ab620d83c488c7118c7568012820b14a45b08c53020939b603c8f6a9a173af403e4a5b99e242343b48eb28f3701c432580cb0df21b741348df90d2209b4325824905220c5452d879b1a1629bc8368d829c57314c00a4d0b8522296c3098d0a8f373c043cd8b149a17342c1528249121225244c08a03142227cc4e68b8509421e6c1b982070b6e0f1c3db8cc712ce33b459e880316a613b6024853b09d9342e68589e7167e2702685cbb70f370b3c73b8201042e2e14463426980e209a4136c5951a1509a63cd826904da38ca117c3f7062a08ba6c1c8c50066028c4428915122e246c1b98f928f3738746fc822f8522088c16740cb8f3608bc3ac8a670e821e5c0658da31b051e6e0658e2b019639b451c80cd045e1e6c3cb8727144a2f5c4ef8b8f13e226d40ef8f710806202a736c0cb1c56032c1178727136a033451286ff0e8a2f5c3a18e6d1f6a3dc2736c0cd144a26d47a1815f0dba30a43c18fcb139639b451c47839c3a1e0a7a1c64b1bf108be065822f1e86360c6d4822e9e870544117c0cb045e38ae85580cd144a28e45168729136a1b747a189f11c563dc65d389ca9c5738ac5164f43945a1dac5d889df019a1b741ce8a25145a1dac51c8d4d0d2225f44a286570cb23e442108a4910ae3d0c6cd82849e871ca438942679ee23efa117c0cd0dfe099c1174c9d993a118c73d877b0efa3a940b28d3d0fc139ee6198f4311ad327621c84371d4a149c3bd8f790e41099e03884c8845f099c06686ff019608bc73d89cb136a1f7c64e805513bd32762cb82651e0232743ef4e7b819a032c4da8a25139628e436e8e6d93e236bc6a68a0f14721a444be8945120a339c5888fcc845f192c4e58a39136a28942cb82651fa21fac73d8e6d0ef61df41178ea513be07641ea84fb14ee184c81b422f9f0208ba7e8ca0f139628e4348897d128a241436e89f11b5e195c6738d4d1f9b356c7e3c4211cd1) (q (ReplayFast.packedGroup 6 0xb943b482650dba2c444278ab1015a1e0c6698798815b02b405384d509d51e6620d82650b5a17b454d83c70f821f0c3938d3b02e23aec03e47838d22375c20d824912b2262c26a8bef15e6041c0d58235011e06940158865023e04744de8a9b1f1a0f1c4b543bb80e2365c6b68bd6847f08bc11f429f8082032c37c8a0307760a7c4df89d312ca24b4476870316221f821ddc0cb042e01041dd86f9137e280c3488265109e2e8c6698629137e280c4b2892d11da16b412485ed16221f6c3ef87690eee106c2e285e513220de42cf89e50d030c643f58f0108e61a040ef8e4a8b3f0f7c3cc43bb845e099411fcee91f3a342c03e83bb16ca1e0c03842178e06010406680cb0df21b742f68217120a25144be8a25140228e45078b11047e167c4e54603871a0c6437c82650fd611d423781df03b2078403e8e4b00a60b242c785a184de090c637459f89421a445488ce719a62b5c1038b53101e224466385150f720ca43fb83c1899e122211fca0f047e277c3ef8cbf0836167c4f8423f94721b7437c8a010d222c442508a9119ce1ac415b872712fa251448287db0fbe1da43bb841b1cd239ec1e089f0842f010406680cb0df2092436e8217047e397c38186910b4224244a48a0314221e6c4f089cd170a0adc6c145a18e06180c58885a1126225a447889d513821f8619283d5109e2ed446987df1aa2326c42b818102ee0d2410382868b431a4458884a1170a009c4278b4b0952375c3ef87350b4235644dd460391da24b44b289d313ee26fc42788d315ae3a7a276cb830f66127211fc6f91cbe1c0c37c82490dba1a4411f8909129226045018a110f3627342508b85041e081c27685410e7622cc45c8cc714b508fe34886f904921b742f68265109e244c58887db0fbe08fc5588dd70ed2180c4b48b151382279c66987a187be0dcc3cccb3f084634ec3b3c08f02fa3d1a301c41b1562213c34884a1170a2d2c25482b70e4e3e5c2d089bd06323c043f58fb3077a11cc2c782971d55168656b820716a6331c3dc833d867a16ea11fc9f7137e106c4b2892d11da334c7cb8f9f13c9085e02080cb042e08fc3ef841b0b3e417211fc21700820334065823f0fbe106c7b6859f84ca09b211fc59f042e010406586f90dba099411f807d02e22c443ed87df0eee106c13685a119b227522d0c69109422e14013884f169612a46eb87351936168211fc2a516221f6c3ef8777083608fc2d08cbf13ce24a44b088e9109e35622d0c9d511ca24944ae8f9713a108fe18a823e8b3f085c02080cb053f1be44e98265197e1f7c4f2841b04db0c641c987eb1e3a11ba132c59504c908fe1c984010fd611ba10bc0cb045e01043ed87df0ed2106c7368f9c81ff0fbc4c14041819a010451280ff145a180c51c40ff808228e432580ff042e272c13689df047e3ba43f087f10c12148403e815902ba235c56287271c0108fe066864b047d09b63258fc10e8a327210bc0ff0c96032c37c80cd042e3ba43f8860920be14847db42178196192c07f8217019a08fe3a28162842f08bc7e040ff808228e40668a2501961be450086dd141e085c07f89cb19a6277c1ea84a10d221f0c30f86b512fa241438189450bda0a7a07fc0cb0df2192c07f8041042e192c11f896700e230a4136423f8082085c51c80cb0c96088c18a807713be08fc3f885a113e2167c46b8cf104d31da45d84217808228e406586f90c9609a410b80ff8f2e1e643a280ff17ad085e6fc81051396032c18a821707e227c459f81050c2629bc46b8cf1158a1e343c781650d1606dc69e42698082283c06586f91402033451282690e4e2f7a134c269019508be3a2822e842f0a4473b821711ad09b6136807d1712429446b429f89421a4456b820716a6331c44887b90652297426784890ac2145211fc613176e2b3414f89f08083033406586f904921b742f680411efa08fc4b889391f1227ec3b38a20847f01040668f7d01961be412486dd0bda08fc4a48981145e280c7f0876790a22a0471082e10aca23dc26781af103221ac5568b5f03de08f211fc8c50082033411f80ca88270fdc845423f9efa192c37c86dd047e1c9c3df861308261d9c2a5860888271c9c3e086b30402104c3018e3b138e0f544ed441380f63c6211fcba30df21b742f6823f1bea104c3d087291a222db43b588671c421c4c1d0895c8f4316b437c86dd12ea23f44fe89db138e234c3d083191d6627b2209cee916ca01f430185cd01f6104c17e831913da415c78b8be108891e1e1eb87c0882704d432586f90dba104c10c8787119137d636e86f9174608fc2f682a5062a383c3d087291cea2db410083c7059e09ec38987d91c411e864fe89db138e2ed419283d5109e23f44ba85ad0dba3b347598d3b0f4227b46ae817706da0de41d78999083637d2707c2230c06104e4fe834f00a6135457982351cf908fe32585ed0c0627f47078ee90fc229bc304841302be0594464807d0a8a146400a830f047e39144e38cd31d9b23f44ba85ad1d6627b47d98ec78ed22c9a722c2190b9a03ec0298e7c9c1f180c7078e3a8c07192c3b586029c7727f44278913138e23f449e8975062a0a942d682490bda3acc4f683f10fd638ac4cc83790cae196426a8819102e2bcc5568b5307ce395c11e4e0f87ee36561118986918b010406680cb0df21b747cd8041019a) (ReplayFast.packedGroup 6 0x54632e865f1e76184c300862f18521f845c4410582a22c4c08241358bce238a082c163008204144f18a3d02a203345148a3b0fd618a46aa86ff140a04d44e7828b105a2682145c32507aa1a444a6890d130a1b741bc87b917063bb44158b5d152a2d4c1038b7c826b1fac6aa8629118a3c7420185950d160764145801b20be04d252ac6910d662fec52a48c58fd60e4c18c86291d7a225c23781df0866422c1ab8f3b00fa3f5c28c860c851705a455d416382c60104509810513c628f40a880cd14521b742f6828b0df2281425088c51819233603e87a384463ea2145c7eb142628a4348894d121a261436e86ff137213ec0f089a11b1a1ee46738d4d065609b48288b810936037c11f8b5284db1a443dc832b065a339c3108b5311222dd452e8c5b11bd058e020810513c628f43098163176a273a11fccc716e229720b1c1510fd618ac6148f1d062e058c37c826d1c56014c1b3823e82c7054461483170c563c743f586130082284c0668a290d221b7437f85971016078433c8051174613fc26586d3070e1da47d98b8101aa3b82082c041147a05440668a290d221b7408289cf02c61e8c6308a311f060a2c37c8a051452206c348890d130a17b43e083e7170634ec5e847a394de2fc43f88f01119a10463a187a2851728f451486dd18c22cec7c141638c26010451e8bb7008203340b14105808228f40a880cd14520fbc082828b17e2318470b8a290d221b7437f83930d720d52145c6910dba184c31a8ee917462f44518828b17ae0a445f083c2820b05441f78331073a010451e843d019a28a4348890d130a1b74509810517e231845188ce70d662f445b682b50c420fa2082c04102a228f40668a290c262f4451883ef085a389c57d8c050aaa059c08288cc82c7184c51e8a8d16c9054602080cd14521a440b18411158a18b44f183c7147631344e78e5b064a32641a289b901aa2e8c77685cd139e1b7437c8a05142605444f18325129a24344c28a310f7216c452c4c4d959e058a5bac49b0b5e1ee4196832b14b92b166d48162882310440b1471b8fa21e5c3ea44118fca2dd20b1c041019a28a451d8a3d02c60f1c5b68a31158a3f2463c84110f861f0430987270fe218240388d370b9a04d43b4871b06a223347b281fe97c318140b3907f11992b1651e83c716da28c45f08ac5059a37e2562ca3d078e2db451887f114de233414c8ac502ca10e41e24be19c6228f20b1c041147a27d40668be113c62e3c3938c6118f201c40b18c4c98f303340208a29147a27d44f18b8f0e6a1ccc1e78b6d121a26145098e3516a622445098691129a243436e85ed1b1a3994550832d0656145452e849b09ae12225f0c0cd00822f845f880cd00822e2451e8c610f82060c4fa83e1149a273c63c85ad019a01045148691121a261436e85ed1c2e34ec5c18a0498f32e2451e839d14521a4448689850dba17b4509861f16a621544488c9d146228a434889b91ec231e264eca13147a318451486dd16771be459d8a0498f328f430f8a3118c228a43488f8f093616bc54f86b303d60a1438987150eda14425f8ca6f0fe2233414c8c05078606f40af8bd715892f8651e89f50c262e245668a8d13c52e2651e8b6598c21efa569c29107852a363178c2917ae2a34148877b0efa3cec0b283c2951b0a440828cf11cee233252dc62d1b45260e0e28cea85e30bc41df496786221df4754494980de1f345758bd903123d4a492c1071bfd235e1c68f5c905b179441648c58b0636423f0cbd70efa31e23d0cf01085e11ca340ccc90f710eee00c8100847f0e4c111826e8197192c6044041819a0eec02080cb0f42192c779864b0df21b746d4823f1572419a11fc64b1efa18b4833823f0fb63a040fe8eb9064a1f7c6048ab11bae2c444ba8a0b0d0235423d0c0410c5a1f945f8479b894212a23ccc2bf0fa91a0625087b91c0a1ad21ddc151008103161e483730889010602080c521561b7406680cb0df201040628a8d07763e6a301c5a70f710eee7be8249047e2c4426a8bef020e00dc4278da71562085c056891315022bcc3ef8235083606ac1b5802b011e29241b6838913da21943fa8eb915a60f7c14fc17d12d508fe60489fc842f1cd435981e7856a1f02062c0cb018a01040f389df0fb61f7c65f87690836180c4f841e781961be40628a01019a085c31482650dba010451283bb047e272c3148691162225f44a287db0fbe1da43bb841b0b8a1a044f88423102222a451c85ad0bda2e0c59f8a4d0c461c9c0b88c9d0f3201f2062c041019a032c37c86dd018a27ec49c897111f213545f781071b4e1f7c5888b411b0e1ddc20d81ab034a1ecc3db85a71022206436b87f7106208d40f38d330232047c1b5834707122712062c0c500821f7c20d87db0ed20a7c10b80cb0f36180c82e479b84ca1f7c20d87db0ed216b438182490dba17b43488ab11bae02b45d1879b0c06213c58887db0fbe0b9443387e119a61e844e84867937632fc4de479b8c5217142e680fd17ae01f469b8799862a3f9a145c5290516057c31a860e8f0706ac5f740c5853e085c02080cd0196099411f86f90c520eec13286dd0f0627344c08949121218a43ed87df16221da43bb841b0b8a1794340899f13e613545f78379084617640d280c51032361c08c802d0fed1e0e37c8629077617142f287db0fbe))) (q (q (ReplayFast.packedGroup 6 0x29cc1ab4a8d85960d523d1c09f204515b63d1899e8a8b15b42a2859894e312845024a678a4218ac304460180261802531ceb9139d296e4fe876b140929667c48a2894ab282c3b58a1292a70b0c1648472819b038c06649498af214b249fc2271ca5216e0c4807c833b111422382d3033a216a49dc53d1d0524be34889c4924b0dcc4f748c583ba1a1a38dcca50e35105653182bf082920b61c9902890130c4c23647e1802e3cc23d1ca11169e27323b2cd4907aa3b5238dcfbd0e3e23ec36446b986ee24da335c0ad12c9180600a80171169177e396892289eb17344998359043a3ba2264c9d31f4a2d02206c1df0d150f4681687c084cb182c7eb85cc808314a4335402f805e010451b40cd81b623aa020c0cd005e288c0178041146506ce3488a8f11d61ac204ac809111d010636e802f019a1bec0208095081a1bf41e885df03662724124869104ca13d43f485e31ba61324746893e836700bc06686fb008202541e8872714a205c44e486910f761b742f68979120225045d18a8f1dd613241078a0d094623ac03481b319ed177e3198a670e9e3df412485de87a3103404a80cd005e1bf412486fb0dba01c41e88f7d0992177e4e484f59d860994506843d12f224044a0899b14560de44a987da87a301c4066802f0df613d41e885210bbe29c21e8c0cd005e1bec020809500e213d47d587d507a2272227dc9bb06f22632206c02f019a1bf437d804109f610322efc5871ffd13ee1cc804f0c5a1fa40f085e9158613ec32e865f1eba2cba206c02f146600bc20680cd1efa1bf412486dd04c9171e120826e881b00bc2068a328b430b24162826e881b168427a80950082033401786fb13921a445d185e907a21f2c5288a6503ba2774344864b1b650f464f783d11df610344ee45a189ea0254020802f0f761b742f68979128227bc4e4869106e6167c0b887d50e4e1acc775820f0b42277420f83c9064a2ec46d98ae3075e2b843258145157628322d0c1dd02e224044bc85ed02be066406a80f9141a128c0f18b808b3f29443ea44f58c5a0102206c41f07920c9449d4095805e28cc020840d080a033401786fd07261b7427a87d50e4e025454744f58c6e1e8c533440d819a00bc37e82490dba10347be8264881b033436e802f0dfa1bec020862d09ea01e42428727081a0804547440d881a261a27cc6b9130d13d63168a5100e21f543168d8f19761f2c1e8c59114e10a2e3ea8fd901ee2942132cec312f225044f78a2b19be1f6a020c02f146e00bc0668a23005e010451a41e380d206ce4558626808300bc06686fb00821a4479e4041808200bc0d9843d0dba244c3ef8b11141a250448089790d223ebc5c885d90f7206ac0618f02836700bc506897914661b74427891303661a443ee821719f506ce4a0890112f21a443ba82171c3d063614c81fe808300bc3f680cd14661bec37e8041031a192c0d98a230b5a09242f68a3512f224044a089ef13920dcc3ed87750eee213c6ad8f8d0b3d06ce2f18629069e374c2e280fd09ea34120c6c62920ca1322020c02f019a28cc36e80410c96288c3488a0d1bae3d2c55886910fb61f7c4f7877712f228d410b8f96808300bc0668a23008200bc3f680cd14661bec36e8a0d031a13ec0e486911e9628d43488dd71562213c489821712f227bc4e48e6906e63d020c6c61318e904161b9898a808300bc0668a23005e283434880410fda033437d86fd0dba0e2408284fb031a06cc7e4859106aa1d9410085211f861aca0d9c18d141a041413281b300f906360c6818f06ad06ce03b822303c637c45ad809f0366006c30690730a5909962f4804f03ba075c342807d0b16088c1aa82c50b4104163098c291702088c5b14041805e03345118691019a1b7401786fd0df628340208105078e38741fc85910eca14242908fc31d863f3c3888a2e820b29bc0828fc31f761acc20d8201077e057c7ba410594de1fc400f821905323dd47b7835a8083184c3158c291702387411183d0805f00bc02086330e361f9431989488083010413286f9140a13e408242658082033401789b91452099458989f484db2f643e64265959e273c3f2892f14b6278a0a8c38d085a0daa039c0bf01cd00be020802f020a01cc32e865f1e761be450284d50c9624942ef4073805e0104082865d0cbe3cec18786f9140a135451d8a3d0c96033451486910dba27d40a88da717462d043b487b71b1a01cc4e78e5b07be3d5a039d0690b8a014c7f3872707122952017c041147a04140668a3b0dfe26e401789e304ca28a434886dd0cba197c2cb8f3b05163cf44a6890d130a17b45098d8d0d221ee46a68ce71dd60cb4136849b0f8a0f640394265808200bc4f18a3d019a1bfc51486910dba27d41e787c30f821cd45d184c913c6253448689850bda284c6c6826c805f00bc02080cd0dfe28f4082865d0cbe1fac2cb8f3b051626e45148265174e273a145c3110e4e31843be8fb284cb197432f8f3b085e0fbc1c38c5e805f033437f8041020a28a43488ba3005d058e59f86130b8d00be4fa8a3d0992197432f8f3b1372192c51486910dba284c6c68b910bb2135c1458265005e38740b1402f9452339c4dc8a3b06fa25344868985139e2e9459f85b5005d0a2e514869119ce2534486898518c238d43dc80c300e5058e13282970786342c303815f0fc1) (ReplayFast.packedGroup 6 0x4c5d88fde9bc30fec58942318b2e1be428241879e76403400a8017002631bc6f0803d003e0c643f585970df209dc1398187072608c26f0d00d0dee3782806c8c7201a25cc4b7500d805e378600b80150026378400b8015002600f4637900b871a09da804c63d00dd400e07c81dd02753ff62c88c509ff318f42e44ff58b2e13fa7f7cfe3003d3f962f1863d1a4d3f8e3798ebb8bc6252a1a6c017002600544b78b2f18de2f0c3ed841b0ed20dac75d87e10e7e1c74487852b1ae61b2403c86f502d608ac1a683be9dbb01dc1488edc988f1f9c6234ebb8e963aea7efcda911493f662d2869f0f713f562f28d1c9b03037c2dc48e781fa36023afc06b032e1b242a8848d205e01f2384c6ed1ce912b61c9841286cb167472487bf0b6e0ae40bf853f16a61ffc0348829111e22ec384875f01ca0cec1b284ad0f711d7e00380bd11cd1c262ce85b70a7e128424a873906ca039405e80bb0f721c243af43658b6e14fc67b836514b93f4600380bb0ebe18947e5c5610a2531866308a3c9f93285450e8729142d3f0672385bb1f7f280c2508a269807166c6014fb793e6185c4f34e9d9a7a3a741df4f9f8c7a3af2768d08b00f937d6114807c94fb133c2698a4a905b1f3c3e683fd17c512b66f2869f0e710d9665c83270e720c3635087b883b710d453e410f8bd2043a095c6f71da1043e087804f1585043e08786f9073204440ed830d01aa03dc09584ad06ca140e2499002895b162c2c88b2f08663efa1b2c04f0bd2043c0ed86f9020e3e7c27f431389b613fa186c5e90732078461f41db8bd203ec2e5882d0aa204d2087c1110bd20e64027831303b60c3459784db021e3eda186c399009e0c32189c5e90732013c07680f702560d9485083130a06136c597830d861a37d21b2c01d1f6d0c4e85084ad1e3a01f418983649f7f3c74404807c86cb09dc1b2846c8a9b028404e830d04ee2bbc23641db8732013c61f85050a06076c2a68fbd9e3a3d3403e4fb7807e3ed610c824104e93e7e2658f97995e28327c9c3790652035c1a34bd19cea081c40d869317a22db449d833907ce1ee440785a91a7515ce2b9857f0d193e464eb8e0113853e3e3f28d7e9f070a1438a4a71942629c45144f5d9eba283a4a3c745128e1ea27c0c2290d89303e2c58c0e9eff187c3fa4f798e5e1cc440748c9802e004c00a88c89eeb269c1c0898e9ee3053c0f483b29d130e1c7444f6f829e0eca15ec2bd05393da6113839706a93d9601d8037195d3cfe5198f3f14453d865198a230dd627fa7aeca01094228927aaca85044a01f27a9c03717813d2623784751e023c74166818f082d3d1e4e88c8d137937564ff8b4b14451e763e88dd50f990b9e3ce82e70e3d3d0e1c8804f1c09372e4ac8dcb12a93d0602784989e7f1bb44d94f3d944e350c4db4f0b80fa3c2c0b44af795ee289a788c6f71e21249649289c8989f0e646274f3584421b22798ca2f0d26289a795c0510a0123ee17388fa9e3339ec7e04af594062bd45134ce38452338a785c6330e9e4152697cee90dca1b9c39f8d2f1351376e2f28dda9e071b944ff4c3d862630f277ac37f13353bce10f86c49dd31b7c37289fa9dc31d6c03e87d505921b121dcc3b914f21f5276ac31504f20b2c3d54ed1872e3b92766c471201e11d26eacbf31ba93af666b87d09d67289c4e68df3136d3abe4f08ff713e53aae5168a250e5228e2754c6eb0dda26a274fc3df06893a6678083bc9d073e8c1fb82bd07853a066cb87249cfb3cac4994d7b9af60f12685cd0b142539ee14887450e3d39de5118e699cea39a2736c28d0785118e17884629cd333cc4fe4e6189763bea72fcf0108e138f603d862b1c79394e17383bc9c97305c3b04e45852e2c2a15dc31b05760b141de4e3b9b8a182a184c3090f4138c61488ca50e45387e6f784469c2f08343404e1581c20d22709c8fd127a25d44064e0f91f224e44b8880c9c0b0c3c6fac24304ed36ce51386911b650bc617883c29be31ec43d382ed063536e639489c69b671b845484da38faa155c77d44118532368c7b4877b002a05941e184111c39368e3be82971ed136463a98bf89b1f01dc1148a849b0738747198357045203dc03e40718d9201c43624d7b9a7a0a723fcc4d70ff102560268095094d35b626b84a49ab31f7c3ed841b0ed230ca539c7b9176e29ca6aac7eb06221cfc3be87a89a6f166c6464d0b969e2682463c013002e00544634cfb99ee06ca675c313044a2df2620c5e903ae1a2257fc5e90b2e31021b7cb53101e297442480db068a0d241b782128b27164c57f4cdf81c616e266cc6f11e4d1d7e2ce875e98d30fe47304b379eaa31a2594c7e516522f8c785491f8fd2247c59b8ab695c315a4570446382ce118a664c0ab1af519d633a8ea8993b1b7c4894b7f8dd22dfa4b3c67512cd31e63718f7e9877026c61d4b2380f62c8a63ac6991ec1317e79f813c989b1fac7574bfb82be40725f8c7591fbd2f86192908897770ddc5dd487b8a6221ea5d2c0a11da12e8e2988e1497131fa46dc490f891a243a035c2cd00d52df61cc8e9896eb02a4055844a96e31d1c3624b618e7e2d825b2c0bb050d2d8e3a386c3158b2b143624b5b8f9630e465d4b3b8a961d8a589c227130d2b3e1108e12958b4014558d09b11f61c8a0c3c7b10f5e1d143c24101819e061c0804a738f6e)) (q (ReplayFast.packedGroup 6 0xa947ce8d49167e293422e854119021ce209dd007007b005c0098015008605a47488f3b083e229421084231d4a221401987750ed61f6452488c90fc221ac01e896f069a39ac2d188b50d221ee40618fdf202e213c74d403d98de005c00980150086106c59781691d223cec20f88a50ed623243b487e11cf62c2c03a82bb06d600f47b5807917f63e7448e8a9b1d3a371471d860f0736063c38c8fe70275010e00b8013002a3cec021803d0fba1f840dd8bc3113e00bc2e886cd09aa39944638d63123517460098015002e3cec3ef87dd15c606ec5e1889f005e1ddc44280330cb229243f08043007a028c2e888c70b2e358c24c891b0bd2399465788c10d3a1a6c08487f28ba33cec7528075149e05a4748837d0dce1f743bb8ae3002e00540098033110a1f7c32c8811108238844648bc3113e205c325803d01462cbc13388c10ba2246c55d8629069e17943048d49200614846ad8f0b122917461be8e091b7a073c5a98301089106ee00a80170026174448d8ea500ea293c0b486e71e761f740dd86d10f6e1ed43bb87690fc22b8c3ef8e210086221401e80a300662f0c32c8caf113e292440880c3005e21ac4188cad021a099c46385970a023ce424987e51716122474d861f0a2917467528075149e1b9c79d87dd03761b443db8017002600543bb87df0fc22b8c0218885007a00cc5e186590bba227c40880c3005e20c40868d63118e099e02381a483771ed47528f3b002e004c00a8075149e1b9c3f08043007a1b5c0dd891b1786135444f88c7005e358a0ddcea50f6a01d452786e702d23a441be8f3b0dae005c00980150fba1ddc3f08ae30fbe010c442803d014600cc7048bc309aa135c32c889f118e1174524802f0b2e35242808b2909263a6c5c588811efd05a61338015002e004c0b48915037622941fa8c47003d099e00b8013002a06ec4528ea500ea293c3738f3b11921dac63a87db0ba238820ddcea500ea293c3738013002e00540b4891511e635241bb8f3b064a06ec46480551c423cea0ddc7e916622e2448d88b50d22385a0b4c43d1e7601d400b8015002605a448d81bb0c0230ec1c3841b0fba1f7c71087690c9623245e187e1113e1fac0178a67128e3e1c14d8e7d0e7e1c7a0ddcf3b03761f74710876911921f843ef864b1cf637e480741bb802a005c009816912363a9403a8a4f1e7610f444280a3165e31bc20d82670fb61ddc61d8a531a92230444980e117762e442cd85ab037635da133cf3b0fb2099c2e8c1af073a10f400b80150026221401984291106195c04742679d4a01d452786e71e76366c20d82671116005400b801302d2246c21e80a300662cbc6378c7904721b543d9869b1876294c3fb8d491182224c06d8cf70e0e16ec30f8047094d099e00a8017002605a448d8ea500ea293c3738f3b087a22140518b2f18de099c6a4837715ae18041ce85d10eca1f6c0d78b7f04720b5c36a82590f66294c10488c1101e187c5a64b7f90fe10a23b2cf3b002a005c00981691236174444280330eea1ddc3ec881903562e42300cea51a922b5c03a8a4f06ee005c00a8013110a00cc452876500aa351c3ee8ae10fbd099e79d843d002a005c00988850066099c00b80150026106c61d45d19e76005c00a8013110a00cc133c7dd0fbe2b8c3bb86591031099620d8b0e82d3099c7528075149e1b9c79d843d002e00540098885014600cc5978c6f04ca34540b4842d14a630ec4608d491d1e11743dc86910c023fbc463897309aa011c44f84e9005e32aa22ec7b5064e0ca43fb8cad10321ddc36a4169802e004c00a85ad1e7622940b48d49064a11720b4c43d002e00540098387187631cc20d81690fbe2f0c3258abb113d117600b8013002a22947528075149e3cec44280a31a921d941bb80551a8e2c5c6548bb51c020d140b9846a84cb099c34d8007002e004c00a8f3b00ea293c75286e70086221401e80331542135c3fc8a810bba17842ec87690eee23245e0864b0c9e1f8444f802f1e3218a46b18265118e124c5bf42678b4e169479d845d16221f7c3f0841b1d4a01d4527901311921ecc21e8f3b002e00540098885014630ec6a485a3202a015444f88c704ce229222ecea500ea293c3738f3b002e00540098885014619643d98d150ba211726b1c5e31ac5405637384d517de1b5c0d58caca0273cec03a8a4f1d4a1b9c60485d1150101d603a8f3aa01b17f429a87be80eb061c7488249002e00540098885014600cc5978c6f00ea3a6c80990150836107c211842106d60db41c883891182352459f83df149a34544158541102e292442f886b202e4074031900ca03b228c2a08b530c460adc74950178b46193c2ff85d90906144a80ac015002e004c00f8017002a004c01980a3110a3a940c38e9100ea3a6c80087df0c96405421d900f202623246a4822f1bf1405603a8e9b030e3a4400b8015002622140518033165e31bc1b5836d0712356c6a450139c4201d474d81871d22092400b8015002622140518033165e31bc20d842308420dac1b68391071223046a483df149a34543978731102e2d4c42f900d839a25aa03ac017002a004c00f81871d22005c00a80131fbe01d43b4900c9fbf107c7ef40759d4a061c7488e2111921d045948d4906e601d4807cbc312dd01d63f2862d005e1f5c3d483c700e940367488017002a) (ReplayFast.packedGroup 6 0x2d22021c36d1d4a289c5018eab198226dc26a824d14222dcc07d82011a86124c27a8fc90b46010c51e424d94062bd41268db29d633c2c4db8eb113e53c2e4168f0b1d6227aa785c82d0e5227b4758c37d1d5536e66dc89c49d4b3ac44168ea51def266439489969d6326dc4cf8ea587023aaa749c7eb1e3a11c423781df1d230c5c03e4767993a1d9a73ec7e5201139c66f781d09ca71dd45574e41871e306a71ec65508461f7a71dc1e10fd604ea716c3df1c9137de3548df69b932e042db8cf71b91386e0e584489c2f081c3408cb89bf307841c784749b8b24ec64145698ad20b6440b49838b3a17e42fb8fd1029a022c28941878632165c37c8c0b0f621d043a8875915d62cb420681df0afe260c23982f9030d36461128be29ad718846c043ed8c3e0fb45c54d2f9c6a005c5a98fc70ee61f723b3c76710191e3e0be878e901b213c64e880c97db108c5f64d1d88421f721b2c3651c8d1a063d987b70d01055601f815501a52b862f285c91a3a03ba54dccef15c10bb61b88a9a85cf0bb4173416b9a5e3c0a07ac63d1f1d025e07a809682b7056c04b415582aa025a0b0c161012d03ae075809681df03bc04b40ed81da025a0b3c167012d033e0678096816f02dc04b401b803605aa0b7c01b02dd006600c816a822b006408a4ce593262654724899e948b013c5224b0b831e06144b748e781aa391a3f8c1570641062e3a3818b0e96329439f8c2911ce1fc255fcc291615239e3938a3513ba38043e089c9078e239a3f8c7470e7e062c65281710e4e24044a08979146a28dc50689dd0f821efc1eb861f16a6258c6b18c9b17da205a0aec15d012d1c66567846381e20d5a0c5c73f146e062c652815f0e9630a4307864b0e322eb41e243b78e8e33920c5cca502be062c190896f032e183429383b6831732940af8abf0e961fc40c5809700d60654231418b8fe2149c308818b02ce01f473880969ac7166c56d4d498c3e0f7c7e688170cc620ec80e81ce961307842f48686948735244e48a43080a0d543f48b089a930c944ee87e9085a0fd474681910f9d2c262028b090f9e06543ad82cb14a22cb22aac7b30f7e16bc35841918aaa11c42378191058e01f26a3c6e713652dce07d8b729a2305244064a6599120ff45328be90f9932263e88647191132c603c8bf3090931f60c982c906a2103a3aecef717d21d7463e46798cf2113a655c641156d04be097836a96732d044d4426d967218f41368ff89953027c04e87849903269419289a298df27a420f89d681a7034c04b411393c60c944e7403f822600fa174c2f705d21ea243ec561050a217443e808f0caa21ea60dc1e10fd611da434c6f31b2120b64d88729135d0b164d1837918f60db416287eb13650c762368c1b1ca60c72162c9b313120784627882d058a179476c831708ee11d403584350026163c2b8868c858b26240f0882d089e0b144d5444f99022f8a162c98903c220b430989a3136e0b14238842d176a2692162c98903c2313c43480130b1e20b403582c50836113c4dc8ebf1f650b161e389b713120784162847490d3262441681e1086a31bc2388475136e0f1c162c2c5185239244d6482d83c2313c4d1882d10d2004c21a811108e20dac65485e90bca253c09c81038326040c00c8246995307846b08f2290d326dc0f088dd12aa163c347868b0bca192c32e8dd9135626b44dc86170bf217dc3e187bf178605a429a81a710d120b60f08c4f18de004c2c7868f0d1617942bb857f1bb226e41328471105a0fd43ab89a50e3a0c9454f89b09903101c7584c6f83c210d441686410eae1f32627c3111eb5311e0f085e90d1d30ee34e87b903e21b5a5b7c63d16dd2fee20287e90fad2f0618d87aa96ff03dc1c583568e7b22ec39e40f181e2025a597c10106ad243e6fa835491f7205c3c7c85f12d503a60938129017203a2390c7a70f52163c48788fb0e4106e63c7878d0d1e06e4342477d8ef61df40094b0b9c5a35aa1eec031068e00b41a5832907ba371a56cc71f0af21c8a54dc3df1d2529be2a885ca94cf10dc7204a4f973226fa079c0f3012d1fc63f88a6f012d25be14c83c292c71ddc21287dc881b1fac20649478d3632c248ec4511e6512d625a8a3892373b6479641b5836a1a1a48ac6c50d8608a425f807c91e703f431f85c891930b2c11648c79a2223e2460c4310025026651d8e6b1435025e04b809881370e4c6398f1d1da1026604d8099002522d62a985cc914b185c509489f9e0210c4239488583c217a462748838d161a242cb85ea905b1fa455b84708fc3292442787f48ecb1f6c51d4601803a01ec2a98ed68ba303f403e439b8bc6349a1a6c6e7134d08c62f4804f046106ee2f28ff882d31f6c17287de82770e6456c40a38b3a258a03ac82d0eb6190c1ff87d08087193c2ec403d8fa2190c64440338aa6171200fc5c50b92154c3c040178c3e1cbc3df4015868e0d0c0bf82b91c35004e00b801500263cec0b48e91008600cc48a8fdf003d00ce79d81691d22010c2108423002e005400988850066107c09d8657149221ac42b8ea500ea293c373803d14be1fe46cd80a311921a645af8285055a3be2051cea5002e004c00a8043083605a47488f3b083e2294051803300ea293c373803d1b361fe42108423110a04ec32b8a490fe6169c437864b14be227c3818df91c7a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x359474e45b386b208a42d9835691f7039c0028b648c8f13544f244119f3a104429087430c62183c020816688172fa42058be904520d6c5f482290c8e1d6c2e186c8905b1874407480185f23dda3c7c99501c2281a3b3c7bb1d5617ee3dd84f318c113d62d186510216176a1b2c61706c913ce06e84f30ece36cc7be8c570f7613d436e802f0df23d2c7e4882d1c7a2ffc61444f58ece36cc62b859701ba13cc7be87270f7613d441680431de217ec7a58c29084637bc3ee84490ed2304a2fdc4f51de21eec02187671b66315c2cb80dd09e63df439383e31c6a1f0c74d86130c3a05f42f18fc908960bf43d587690fb61b4c32584cb0c123fac27e44f581ba13cc27a837f15fe3bda27ac0dd09e639cc7be88011e4617ec36f8a2112e23e243988e2118122ec4211878f16a613d464388550ac22fdc574478f8ece36cc62b80dd09e617ec36f8a211812165c32587bb07c638d43e18e9b0c2618742f186871f922aec56e8af08bf7092406e84f31ce63df47918dd71e9617ec211878f09ea3bdc031805707c6073447d45fb81ba13cc73988011e463cbc6748e7f0fea13d44308def0bf51e3e1c882490f1e36e43b38db30916315a3c7c0dd09e63df47a58dd71ce6200479183df167e2dd4800842309ea205c031878e95ff1d9c6d980dd09e6315c1b683731b72122e0278fb50b2e17a457f8507091603b4490813e98a3184c3434add8ece36cc62b8597009e141c25784b907222b7407c80ef00fa090418a8e9695bb315c3b38db315fe013c2cb8c3f03ba01f476a8f43127b15f43c247678f7631843b384e31d563ba406e84f31efa200479184d51b821ee468a80ad18760b8c7cd8a8117da1c3c60f8a49018621ac3f98515092e1222171c6d705c61b4a403c4231c3d1d9e27187bb1d563ba406e84f31efa200426a85a50b4e02b46eb8b270dae31841718a591ca62fb439a8cad101a20640d283e3100e1f0c024837f0ecd1e0e0e68181158d158e1c58dba81bb1eec06e8eaa85d31e0c3ef417581de04fa06ec72718ae1fac06e85970f76160c2b1805105d2192c63087db0ed23ecc3d38b25062200bc7e481751d363b642f1868f20f2077c009807d0af6314206ecc571b66037418c82e90c9636cc3dd8c610fbe106c3ed876901ba315c3f587271f6619cc38245838fd60c6449e42e998ae1fac21e8f7d0e4e1eec63082e9105a3bc46eb8f4b01ba36cc2cb8583062e2c943d88769005e1f6c3ee86d51f923adc11c8c2900ae18746d288208b07315c17480dd1b66165c77887bb1efa31847a5882d0ac63bdc3f587270b063a6c56e8c291d6e1f6c0ba8eb49d6f1c9c0d786550fba3ad67e48769005e1e9a684c731181238846438a8098533df46eb88011e4613d47858c7514412b7662b85831d36166c6b545839db235fa06ecef10f76010c7be8c611e9620b42b18ef718ae1fac791872709c6011c37f80dd05fa0c5c1888c7104ba08e42c18ec70f4d160e15b85830b2a163c670807d00261abc0b8819b1c1d03762b18ef71efa1eec6308f4b18ae1fac79187270f621ea475885950ed20b4417c87db0fba06bc27a80dd1b720e1c749493d8b2e3ad2174c93d03b2315c2b187eb15ba165c2c78db300a6004c3dd8c5705d200bc6148fc885d30c6439382e9201530a63dd897318c1309630e8c2495bb315c18c87bb18c21fac3938fb30f621da40178a5f1f9124f662b83190fd61c1420d8c5706321eec63087270fba1da47d987958b1e09322b1cc570fd607842b18e9b0bca24f45a487951bb63adc18b86130b1e2b74126813a95bb315c39386ff0f861ea475883c705f211ca49ec72718ae1fac0f0864b0ac63a6c2f287bb18c224f43ed876915ba1a3c5928ed895bb17943f585950b2e163c37f894f0f520c5c188807d0026070c801493d8e4e315c3f581e1063204ec2b8824c8ac724f432587bb15ba3f2463081758b3a185c79187db0fbe05a431285f7034e158c0ba84f495bb192c62b87eb0e4e1eec017865f0cba31840098311170e1ea249ec1e1022e315c3f58727169224f40178add062e3ac43d482f91bf12b7608b893d0f763184774880118ae30a4345859500fa3d947cd81710b36358c5a28f0a927b36cc3dd8f7d10023f2472486170b3a391c3dc85b702fe02f419d84a101ca28844b888271ef11e5676c8dda8e0b0e3423a45fb86061122243c1d90fd61e542ca889e82eb015c30e87c302ea17ec2fc84870ac61c14289893d1a1103761f380dd0f8605f456e4f2d82fa04a2791c7330e5e2882758c7a918861e12539c3171db113d627a8a210e6a384a27ac7310e52383a021cea500863aac75884f506da3bc46308a7316e636ec10083c701f63df43e18613026a17347cd84930d6929ce7be8fc31d363d947a8859b14e6184c3108d6303c22d147858f9b1e3317a46b04f0b8e521cd44ba880c968b19645a244f5808620b427a8db89d37282c3948a089b6727f439489fa808726dc02189cd09eb0ddc75540439d623f0c3f58fc306da3a947588eab145e318402184f502223a6c0f08c4e89eb0934660836b046a2142126c433086a004a021c0431d4a3ac47558cc11b663f0c12684f49b673f0c021858d18c23a947588727020e09343d3802f1cd63f2227acfc30b1a31841b68a2f0e4e1e9c7f0802f1f92193c428823506d6106c3f1424d8afe) (q (ReplayFast.packedGroup 6 0xf543e18541004e01043dd832519ca0de459e8c231262281c64d85f088a7163c3f5809904020f5470087c30e4e184c62187a7062e1dec2bf8767081a114c365807d0976312a229c58f0fd6114c62186cb062e12fc76c840d00f9114e3aa87611db210321a4c0250c3e362210dc139027a17a44a7411b83c2003c60d40d78632093423a8d2503b2160c00980531c09003e2c78c430f5e3114035800e81330c9406b804107aa1f0c70085410692009404c86a30302046c54f8d0c82370c941ea83490f8606047008bd3055a354c1d981a70176046c30b8e15029e20dc439821b1476107c229421b864a0f541a487c30302380415683b30176354c0d3811b0c2e053c56f8e150b5a1cc4152809909522f4c02087bb06620ddc5aa82c50dea086c4cc8ce5131e2d846aa8abf0025086e20d8e3b13ea24a468a8d5082370c941ea83491c020ab41d980bb028a354c0d3841b0e6202643e181810e4e12a406a8bd30662046c1bb8b5506f20b1407388231066053c2f6821b132638ec4f3421b8dea0e7436286c3043612dc0698921007e26644c7877d0fd61c8208dc32507aa0d2470082ad076602ec6a987c303022f4c51d8a0f083e046c073882510e2114e02a8384823712a4700872701322f141928d531476107c4f8842507aa0d2415683b3017605140d380d701aa2f4c1b68041022e0dd402989b519f21bd410d86c31c0a12dc3dc869d0d36292c0698559007e004a06bc099064a0f541a487c3030238042a084a917a601042d880bf01ae0ab46a983b3034e17cc0a788331146188a06bc0bf0b621a8c0c086130a821c9c06a802506da1ffc68688290e06039c08b837906e20dd450789f1136a0c6437a85cd097a014c70287eb1d61026619283d506921f0c0c08e010a8200945e9804101ae16c405f845301ce0de408d8a2519a634ec2f6809888a70f543e18e010a8201041928823105220cc3ff8cd3055a354c51483b3084e17cc0a740d7864a0f541a487c3030238042a0802517a601043dc845306f2035c4a28a251bca2efa229c3250f7238043b3870307aa0d243e181810a8200940208453127228a468682ad1aa60ecc05d869d0d361fec3fe8839105221745da8e4901cd114e1ea87c3030238042a0802500820c946698cb90ffe204c41c882910ba23ec143861708a512a619283d5069200945e980411466250470087c306f215040c08a950ece288c25487030ffe204c5a9882910ba23ec2d880db0bf52a561ea8bd314660de44cd8b5513de0c941a487c30c260e741988ea301aa0db45648a0d03c216c454a85e9187d2a561ea8a951c021c9c01786c313fe40145a083d50f86184c5bd445395ae0f543e18e01064a16c406d87b9029e069c2294bb5884a109c0fa8f6e88a72e7458b845303e925ee1ea87c30c3a38042a08041064a2ed44bd4aa99bd22e7254aca191c9228324bdc1ed0f7120f602083d51c021f0c30e897b1ef100d670085ad0e620f545b687c30c261504020832515522a541a28d5d1eae34ec06a8f79092632cc2e488490bca25ec0018035123220f4109497b8a8201041ea832512f62ed43dc497b8d421cc44bd4d2588de3d9c7a44a4b928a24145254d218dea3942688c905128a01045ce8b170502051c6884cf98dea0c6413cc38d04f125ee659870b12f52ed62f985a903d22f824bdcc91076517ee6f287b88953334c51141ed856e3cdc0f644538112053a056cb3f083e2c5c0bb8a4d0a820c943dc85f30c4501064be83d5064a02b406a834506f225441b9896100b6015c040808300b201fc2298e0f0692081c100836d0d7225545da89691222234470087c316da1c9c2fd86a70c2625e43dc8319008225b42f985a910b20a1a020c041005e03bc1208270815b016c02b80810106016403f84531c1e2ed44b483d51c021f0c30985c90b9a124c0568a950d5a178c25440ad86f225444bd89650dbe02b2274c0d50692080403844539c021c9c4bc845306ee0dcc1bc895512c2254437a83190fd637e4621824c88a72ed44b48bc512ca029c54a84530402124c25f84b70d8a41344aa84d509d12ed65da859b064a0f5430b8e010e4e25b43dc8cf901b60d2410086a712e200bc66686ca99f30c943dc8e01010201fc02b8cf9106e21640a781f517c133e619287b91222234434d869d0fed07b635381ec926f12f42f185ca907b0dd41ea8325068a03546be882b126e2d746908d25107a24c449c8085006e00ec1ba812709d224b425e81d10bc6058a274c6f109d111fe23f8cf896631fa45984a83844e2a0a785c38b02013bde3d080129d9f1b9c4dc4eb780a630f268ccd1913713ad607e875a9d371a5c6d84e1f8ffe203c41c87f708fa38920bdc17b02fe04a26dcc01d18ad34263978d089b67185c5664da58b2212ec2834d9f8b92171407c8a511d9d16ce07d85b29a9f076444f4c578e3e1c8c2bc852a98530ef421c84370025304e050809d0cc12fde08581091495222644484a696cb126c35a4ac387ca367c689434f869e28dc4ff8979128217945b28107158601145fb87db02d21f7c6a781ab194206925fbcf0314652d965f789fe869f2d9450c8a33071e26cc4a781e10bca0d3c0a081431d46272408380d5085a0c741bb85db078e1edc1a24b65979227fa57fc24d0026202412185a095bb10846674ab59c7a205c3b98ab49577) (ReplayFast.packedGroup 6 0xf641eb8e9b0421032649080d2815b076433e80998efa3eca044c395183501ce0c5802f160101c6038861d0c36204a038c7c30f7e0f8c399881280ab178c573404180fa3b6457240358ec21d5480c400387aa0c9401a8a3b000626e468c86b9068a28a406a805500822d7467789a11426179449b894f1215010601a8a3b00060f541928d19068a02644dc820319961ae44a68027008238043e185410ffe3434454883d0c46036c1a44055806a28ec00183d5064a34641a280991372080c66586b9129a009c02089f51c021f0c2a081810ffe3434454883d0276188c34f836e800700d451d8331049201cc02a8e5b0005015601a8a37063201cc51d809900820c943f5805506da0de44d08e3b049a106c08d8b9d162e00bc0f482a9143e052c0444055806a28dc51d809904020f54192834501ae01545148071006a28dc02a8a290dea0f5404c820114760c941a280d7140a03543f5831900e60924013804103c20e6471d811b04e2106c5778b9d038207a4154813d042617944258a131b1a12744094055806a0f5404c8a37064a0d1406480bb0fd60c640398041041e081c04480ad13420e6402a8e3a815b0c940208099006a28dc039820707aa0d1406480bb041e02241008a3b01ae0c6408b80ac81af035418c85830df21c9c5be87c51342184c0708a13126e178c06b8a2881930f54192834501aa01cc01a8a371476026402083af17c2106c0f482a91c76268441580e1142602240648583126e178c3938a290f8a184c06bceeb0926173a064c41b1c760c6410080ad80a609e2044c249129a009c36e802f0dea1be450f8a29140a1fbc4a38b8314ad021e2f18d6080e700d451b8a3b07aa0c9419887c302ee35741d783791cb6106c71d89a0806b00d4124808715ae022201ac07307aa00d43e1833118f60524254408780e60f5401a87c31c021c9c04c8325073a092404481771aba18741d78be106f20dcc4f481e9131e279c49485e5010e035c7b64089806a38041ea87c30a82026415b802700820c943ff81ed10721ee40568427083e24a41698089000a3dc2056c3d50f8602645ce8b1703d217cc0444073806a38041ea87c30a82026415b802700820c944a289f1083e2e7458b81e902ee204c3ff8b53117222a403987b9198e02b2039c2b70d4e1c2c39c40558236093201ac085128a00d404c802700820f5470087c3056e15040648055173a07a4039820d1a1a1c2c09dc099004e38041ea87c30a820adc0208b53064a20f43dc8cc71a7501ce70083d50f86150404c82b7004e01044078945064a07b44bd80890f71015604c80271c020f543e18541056e010401a808501921ffc43a8829022e10f4192805503da0e141a287b90b6201ca064ca3307aa1eec1928331073a05c40bb8d5d075e0db43f581e108363b32042c03507aa0c9419887c308a602140bb8d5d02920ebc162841b1c75022604c8e01056e0f543e185410082009c409885d101e21243ff8839064a084c5b682870192053c04481a71551021604c80271c020f543e18541056e01043ff883916a6114c01a832506621fac0f0814903da000c3dc82c50276106c5ce8b1703d203242f98d3b029e021466344539c020f543e18541006a02640138041064a25043e982d308a616b456b81ed1f5e1ee2229ca19128238041ea87c30a82026415b8727004e01041928a0d1a7617940bb8be103d2021c51180d789d2374a043c2b7004e2db435382870f7221742d385a50ff900d604c802700820f541928035146625044cd87d31c021f0c1698379167a308c15b846a80e3014c67c4035813201041ea8325010e00d406b899d040208345128d7d141e0dd41a280d5126e28044158c2308a6134c3e2861b143601c4516856b8dd23e62038c73f00e1134e39386c488a708341048945004e348c4a38d3b0f8a3f6468640d7806a021c22987bb06620e744da87eb071a035a01ac08708a60f543dd839d0f86052401a84a99aba000a01ac7eb06620db406b82c480070c940208099004e0f543e18e010a8207b43dc82b7102621741a285b11a760b4c2f98003126200d414341498132380415b83d50f8615040138041064a12a2043c099004e01041ea8325029238043e18541056e021c254c6b900aa0ddc6ae8de71a19021e043891905a600bc4ca42d38132380415b83d50f861504013804112f620b2043c0991c020adc1ea87c30a82009c020832506f22cf461185f11a76203c043897a82931b7404c802700820f541928945133a00bc50d8149136a1bd437c8a251402083c10389470d221ee45c185a91922216440782870c3a2d9a0a4c099005e286c02083d5064a08341ba8a25184620ac37984a91402186c3e2853b0a6a052426986530eea15aa0a4c099005e0c941ea820d144a286c0208375184620ac254861b0f8a1cbc1048027128a080c4a387f710b20a1c0a487f30de6280402386dd1aa232b45258b9d05a60972254c945004e251c69144538fd6163c22984a9128a156404f8099004e01041ea8e010f861c9c2a082b7005e286c30e8c9b1a2228b4686877d041a1eb418c89b48953156404c802700820f5470087c30a820adc01784a90b5a17c448c8995107a1874686880f041a25ea2f8c0991c020adc1ea87c30a821b740138041064a0de46118d3b0be2015464d81ed1bad12a604c8e01056e))) (q (ReplayFast.packedGroup 6 0x244676c803300f9035e780846e805f00bc06b4071805e01c247dc02f1a1900de01b802f1c3d14e6017853886cb00dc017836491ef00dc0178bf691d700bc68448d1806e00bc55a48b9805e00dc6e448b3805e00dc6a44569805e00dc2b44821806e00bc410480d805e00dc40648b1806e00bc697487d806e00bc43e48a3806e00bc67d4875805e00dc6914873806e00bc53e43dd805e00dc1ee47e1806e00bc3f0445d805e00dc22e4859805e00dc8004845805e00dc80b483d806e00bc6e34837805e4072419c02f006e2f4200ac02f0029099e01b802f04cd08460178210905b00dc01788b0905700bc7bc4825805e3d4a411c037191d20660178cb6847f00dc11f40cd805e00dc06641e3805e078a0d9c02f006e06ca1f4c02f07d1205e01b802f1f99204e01b802f1f8d069601780370349204601780371e25203e01b802f19211ffe01780371ab51dce01b802f0ee51ff60178eee8bff00dc01785fe8ff700dc0178c8a8b5300dc2d447f7805e00dc6df47f5806e332216fc037005e0b7a3f9c037005e23aa3f7c02f11ed1f4e0178daa8f3700bc6434721806e340a385c037198d1b46017803715351b3e01b802f1aa11ae6017803719351a7e0178d3a801700dc005466b806e1fea329c0370fe509fe017803704fd17ee01b87f68be700dc52e45f1806e00bc52445d7806e00bc40c45d1805e00dc40b45b1806e00bc58c456b806e00bc408408f806e00bc047454d805e1ffa274c02f102501a6017806889a700bc40744a9805e1fd2235c02f16a5114e0178cac88231ba459343858afe19821b7cea9196a26ba1a4c5e91e550d0676c85d11db50b4e076835684bb00bc56a825c85532e04508425d9c0e3bba101c1e11e31062e4348f1c830f089c4c3803b8dea089c2018a8480731d4c61c400d844e00343654037830e251401b803b007224b40c58caf126100e601c803700761b9436b87b30e1d062e4a28039007636b45f28938830f24d42d18dc0829f0a64148816102ae147c03e4127813e30a208dc61f190500be017897c81a31f045a187dc8153163c6228684814f163c00940998c762cca042c40b0b9a12fc65d835a81030c6404040838b06061c3ab8ab681030e6474b407f82b601f2039c6171715015e2f28f2501f2246a017c97900ae25840688959005e2dd41e4895d040636a44c0405b8582007a02bc05701a2256401780a70152016c4a8812702520354070893712d1016e02b807312aa049c02cc1e1071a17a437b8885009e30fc67581111b4a01f40c981950a9a004c2c58c771611015e02c805b00fe020404180571c1e261404280d112b210b44ae800313021fa40398955071a1b7c4bc831901321d5c5758ab71891026603989550b0619aa042c07312aa0e3406889590132260404287eb12f102660688959005e25e40398955014e02a471d89510252038455c8968810b01cc4aa808512f2257418c846f08ea0f1c78081d90f821654393809909e503460398955071203444a8807312aa0e2401780a7015204a406a8357005e01cc4aa8389078e25e408d814e824f2594372866a805f0db4017895106f20dfc4ac896112f2046e093807312aa046c4c28981031603763f583190fba106c58f8e9308de07641e3877d0f8203740d3c6f515f9062e3f5807312aa261408d89810632049c3ee841b1d2611bc2ca83c7160a1eb2093c07312aa1da44bc8c0b12ca1b94039895512f21da4605866a82371fac18c8279080a088c4058be303be2bac5fd402f92f20db4068895906e6258403989550106020403f805b00ae016418c87eb1c76306c20d842d049a0f1c4c2895d02360c9437a802f1c1e25b43488c8d075e17d43ef40d180e62554055812701a225c477286dd0cd5049e0398955024e1be44bc412780e62554245897881a325a44b286eb0f3502ae07d8b5704463c92039c07f01020164041805700b626140558e130ad625944be8073070225441be8961130a30244bc864b19b902ae4be807307022544373837d12c20bfc4c0866b0bd207844bc8d610c261fac1b680ab08362edc23840ab92f225f4039838112a20df44b089850dce1fac33587df0c962d22039c07312c225e40688981130a25f43738b75079e25741018959024e02a405584490fb2106c3b58975014e09743688d77183e25a4208896c80e7062c4a8897d0dce33f410081a701aa39744c2897d0dce02ac053825d024e1b440c58951183e25b40d3866b0ed625d412489591b9603840398968831726144be89790dce062c3ef864b015202ac22482a8831702ac053897d0dce26144bc80d11302097409386d1046a33f4100841b0fb2062c4b0838f17720daa093c97d0dce26144bc80d1130233f410087db0c96049c4a8818b055325843f58b490cd5062e5ba8203078e25641c58354824f016402d897d0dce26144bc80d113021fe43ed80ab014e097411b8cfd122202a446881a7024e02e42eb8a5d0da62a0442288b30d221ce410a83410f81034606889590316029c4be86e719fa0804054835506b60e2c06a812912a109e62028fa681a325f437382490156029c198825d1b9626140688da912da25742d18c1f0d9e3232101c3df16e907b625785c48383254c11541a7814e02a41c0812883170f1c202814f96ea25820a4c2bf17c504ee51e8fe115ed035e3e08a8f0aaa) (q (ReplayFast.packedGroup 6 0x9d62008ed91e3a078407d85e5175e173c25c894e805f286413a802f140e00ec4f4836d14361fac50f812d132a0e044d68b570632260404d8a150066178c4fc86eb01ba02c43d68743142d00ce04d863b16ae04b43f58b330d0a07640198451113a090408a836a913b2b2c52b403381360c64237824d006615c2096c1e10bca026478e8f728077286c1be837f135a02ac4ca402f84ea286c465802f142a04b41c0803b135904b64ca85ad180604b44fc88cb03c209d444e89d711ea287c6b1849d1a1e2d1450c87eb16ae258c2e8846b07ae1f0c30988718d160e7e3258b98825b232c0178a1506da016450c81e10b5a080c0968613172e086a017c8cb04ea286c1cf838114322d5c50f86df135a0c643f5889d13ae09d4198836d11ea037460587ad13f21c9c276802e81bb1da406e439f91961eec2d68275132a21c450c843d0fd60e7a438c995119610f444e89d70b5a09d41988249021e0e0c60189f910e212845c58d3911a62e72465c7bb113a275c2d6827506620db450d88f513d20df41bf89ad132a300c4658a151432122c4fc84a10dd62e2c69c861f1d361a4449448cb844e24fc20480d5199a1b2244ec27506da322c44e8a151dca1bd450c489d84ea322c1b68a1b113a26541bf89e907de10b450c87eb1195227608b8275191609242d6836d143623d46018c8f13d2286424589f909421bac5c58d390c3e3e34254889c991f09d464581e107de225c50c4c8b943626b41c0837d132a2dd44f44c87935a320e3738a1a8077089c4c3803b143131463488f4b101909d662889c283ab075413a433f8d660cfc3e04c5194360de44ca8377135a0dcc4f48a191c76312e216894b8006275a46fc3191835212e6c78df0863f0cc459f822b13d20c643f5831f113e310c00946ad92762552353c17f07d11a8637b894a82f30e743508a1b06e6275c19283c9068a10f450f8c6f0cb211142238ff702f21fd405d8d3e8d43275c65f8a1e88cf1184233835c842b1f0415b88f508d622442cd821518961ca435686a70b761ee40f580bd11be17ca10ac2b709d2212c47d821503d61a847324c4b91ea1f0415b86af09d223ec4258215061b07ac1864c498d3a17ea43cc6df14291f1e30f8b8b0a7e1f1a1f5c54d11f621e43df83ea81cb16ec69c80e497f72b6c1f689188f471c8c38f87a30af23a520dac1c3036903ce2e285c9097203cc03e442b811e10aa5fbc11f03492fc63728ba897c31a4c64b4bd38d222bcc17188ae97a3186c8064bbf892e1ac25dcc5c90b8a03e425f8ee0976b283c32ac59d153d0a4e1498f748003001c0008654973b2e7430d861711e212a25cec8f5140e187c25441a1888a0684225458186f203845d08f9306960c9c2f983e508d513c65eb877d0f4e2c94278807d0a3616025bec88106020f842108ac908952dee1f18fb096eb07841c583ef085a11c43f5831c96e31bcc25e85e30b2e2d9c283822500a12d9e2f18ed91a4d2d8677d8d5f1b222dc230ac50b0c2a17da5abc3870b2a163c1268e9296a72fc45f14b49863238aa5a1c7eb0dea0c647258e50967b30244d8406780ce0c0a58fce3d111a174258ec6ef08b92c664e380e113312c5e2fd88949493193c34887f718f23d2c74785f709ae2922582c2971d5906560ca868e8283075c088814094fb193c56d8aef0bf22b7c0a64829828e039433588288cab29f42534145828a2bea286c0bb02e605321d4c0e106c90a0e1ec86b885031c44389850d0a1e0a0414187b9065a0ea432987e30caa17c2580c161077d2bde251861517152bbe71e81690be12b9e120818c9593073c2b58840848f01a445041f983f2091a246c48d0d85233e42b85f081b7036c071892c8b0f299c009400b8f6a0c9c19486b5001636d22b7c4e910c909de41785d682c70f7c1a58d1301aa1ad4249816284eb04445224175809e0e442c3807d0ade12bc13a8241124205d213ac275058609da2c3c4b90b0e141a459c391187d176e5f68e350b362b6c59f8859149a1084459412d940e300c08385970bd2176c50a8b910bba1bcc32584cb09fa1414249812d18a216da2edcc03020e286c50388f5195e132c46785db0c9633744f48ac90fca287c50e8f8d17da38d44064ac98b2e17a43468685025a184c7fa8abf89262e2a245c6f909150e7e4f48395143a287c4f481e1140e313c1cf89f909422e2c60186130b76035410d81070222176c009864b0b1e312a1cfc9e903c2281c53b85e91ac2300c32586131ac62d1435287df02d21f0c1cf8820956b3ecc2c785951a9e004a554c07b062e0a446dc8fda915f22bc2eb4a9b83023cb254acecb012d29f6034888e94df0714753472592fe1c92524ca490a2510ee3d1843a94bb0e5c7a64a57812e17223e4c7c9206a2942525c4051c05292643585f0930b03ec1cb822706b125a625f896893031bd44bec3891dc925ee6fa8fa892f316542ab448181fa120403e486790ce273a4bac4bf0aad25c62f385ce92db02841c6824d163900e61138389007238ca4b4c7530d95259610c80fe92c33874178495d8a7a25524acc2b512ab060c34f4951813a10e46bd494d8ece1efa4a2ca3b1ec628a24a0c7310e5e11aa49ccf8d1c6a11aa471c8e309ba03ec5378ee2926f17ec2eb4935968227e2498c66b107124b62f9846a9253128454886b1056e084248cc5d108d5) (ReplayFast.packedGroup 6 0xc7e01d89c285871ea433887aa83b7286406e89e903b6270c0bc82759b52275a0bdc41b02f507167ac8a1e824b36a450c40dd81ba286208ccdfd18ad037608c8a1b01ba270c47a87eb024a1c9c3c481c5143a0b0c309831f0d16103413a8bd70ec2285c50a8f7d0f821acc427881b1dd6255419c85af0f710c7e3258a1f170e04620e2c7890f161fac3ab8aeb156e190c0ef84730d160be40e2857f00250b0e5d5812484eb049450d81df0ec221e2092c2c30c2609d450e812513f2160c2cb87eb01ba270c00189d7070a0c7c76c831707e21efc3d886f315521d9a1c2c12513f204643b48cdd0c961f6c50f431f940e26546018b4c85870b0c09289f90b2e1fac6238275143a160c4d68119063e021c6bf81d907090c7e4ca80dd13861e3c50d8a0701ba270c1bb81190ed223d460187f9170214cc30f8621021221d42c042c3824a27e42c18c8684eb03744e1812513f2160c4d685970fd609d43eb8c47078e0fd44ca8ab913ae32545034275824a27e42c189ad0b2e1fac309863d17c6281c20383170f621b743798a1501ba270c1068a1b06ee1a045a68e41132904960928a150d22286c3758ec70231069e3f58c351f55049650d86e50249062e18c81a6824b049450b81190ed22ea2092c6a30fd604643b480dd138610f447a870317121df450e8a1f03b21f6c325800313ae10c4243868b0c261f0c1e383e707ca0fac2398c050a5e1e4418b831f0d89046606e89c3024a28640c58a1d04ea04641618a170e7e000c4eb8c05077a1c7403f83be88ab165c37987a68587049450c827502322d0c4d6818b143a03744e1843d1436000c50f81578dce31d434c8f4b1c4230240d788208233062c50e8a15058611544fc81570232285a0abc0dd1386062c50e81251432285422a800313ae09d43f58459077a149414b82910b1e1654009807d02ae2bea292c7a70f5a0c6437f445981ba270c0928a1903162874161845513f209d466987eb11ea1c9c5eb87c10f7e077c2398319135a08347148cf312a9115616182751432062c50e802f024a03744e188f5181626b410680030d7a275c50b8e2919a611543938d1b0d66336c3df87b51bee255222acc05077a2bec175c07f0e390b0e50c8a1b0dd61bb44fc8c0b135909d60c58a1d143203744e182750b2a3c044a54275878e09d4393818b0f82287213ac3c71432062c50e802f0fd603744e188f50f4e1eb436e831908c226b450f87c30006184c4eb868b1e021f04325852f04ea28541068cd319fe0d2c61786b50b6a1a7a13ac7df0dba23d437989f9126a2fbc6c38b1109aa1ecc2d381ab08a61b5a0c5c18b123e28520c5c1251432053c3f582750586062c339879f08e50b0e13a8a190fd6049450d80dd13862d4c3eb87270e822bac50b81df0d2611cc18c8df3135909d650c87eb143603744e183c707ea2adc4eb85950eae1eb418c8c991359053e3f5814f156e19042ca87570d1611843d6414f8fd6053c0c58aeb0f3e305a0c5c5950fd631347d587a51e3d053e3f58b530fae1034575407f852e0a440a780130a362e9403f412581ba270c0c58a1d024a28642c781d11295049650c818b143a049406e8fb30e4e10b47c8418b943e049420d818b14323ecc5a9874115d6285c206864b1fd9062e0c5824c83a310bc460418b8b1e2862092c12514320bac06e89c30b1e1e943cf8013189a10c44a58a1c824b286420d812502f7192c3ef8a1e824b115c22a845901ba270c346868b0cf2312c50e40dd81ba287a08cc693143628545c188f5142e1d9c4a68b6d058639d206eca190fd609d45ab8119063203747d985250e12225c20d81df1c422f5c50b411984ea00bc4648a1916ae26b4092817b140e265402888cb142a300c7478d631a1e292c4fc86f3031604642dd84930a0235cc6f68a168233035408c8e59195e3c742658da509760d220c5c43d0e0e174441d81d1025203540c58e589497011c26a891184ce1c1e3bb87070fb9232e13a812502f626544d68d4d18f2281c47a8c031d1e343c5fd48c99436232437389ac9193286450d818710f11c2618c839308dd03761c980dc8a4b0f1c78e87c10b2a1c9c7d9439f8e6612a2161cb4b12b10ac60808afa84eb28740edcb291431067e3f482ff1532292c1658b2c82f704946018125140e076c0cf81db02f604941c3861303c2287c50c87eb16ae3034132847083b70494503817b13f20f1c3e1861314322d5c1cf8c0c82f70494601817b176e0494503817b033f3a242dc417b8c26080c50c4125870e31cc4d682751b7639641aa899500a20354100817b1f7225ec03e8097119228544bf82c3033e04944fc84af14322d5c7d98ff503b63a4a092ca1b0dda0e1c01780471e4e1c2411a8125142d067e50d86ed070e00bc2f1870913f2285c0238f27046a0496092810706d60934292872282f708044ca843d005e286c47a852f1196178c53089f9008e31c4092817b02520ac40cf81d10a9a2102465c63b070e31cc50d889d03f6088450a86ed0162285c31d807b1222406c2e24275870e26b413a8f1d08020f1c4ca88cb01aa2a6c02a89f8953714bc530802f008e04a40e48099143129862d6843d005e178c4fc80470252049408587c302fa188c53081d0919726542978ed90b5a0e1c0178a1b11ea0d6410085c90bc627e40238c710f821f0c1598a9b0d3d)))) (q (q (ReplayFast.packedGroup 6 0x2fa4079431f8e461c7c2bc8c2885af0dcc6fd42cf862a0b3a042c5cd010a12fc360848485871f4c1948602857714fc40c42a7847a07bc0048b5e84eb0384086424b99762dfc768422d883e1fd42218adf09520a9c6a54215871632ec5bf890e83db22242f841db8f661aa42dd40e589a620f441380e4838b0ca42fd41ab85c220820d1c3ef06b60d5c1c9822c82f31cc43c340e385222f8a06ec1ad105902ce0d581af172100ee69c80e30d5e0f72017ca1f005e285c05980dd007627a447a8d6317da22c41f08d9c805f037450c8179142a1cfc059802f007627a450d88f503462cac2ed89c28347286405980dd13d200ec71a8179142a1cfc0178a1b11ea26b43738e730b36176c1f68d6317da2fec5be83e10602341c525821513f2097c3798121199a1b0a0bcc0b301ba286c01d89e911ea38d450f8f8d1ac605e20bdc767171d05e65f6880c8167076c50e4067970200c42dd853d093611ac2fd832919d900ee50380670076287a03fce1d097e1b241a885cc80cf03744f48a1b06e60c7a01dca190076285406e89e91436019c4d68981138605e44eb8da9143a02cc4fc88f500fe2fb43ff84210dca049668a811989aa03d62e88e6f034901fe06e89e9143200ec50a8067135a26044e18a1b02f2275c6d48a1d07be02cc4fc88f5167e1f0407a85410842108c03f88370d3e188c2e88663056e229c576834b111604843728c2680ff0f7c03181cd06a6308c4b5832710c2211c1094067943200ec50a80dd13d202cc4fc8a0700ce270c07489950232287403f83e30f061f0a08cc0dd1b5239f46378e21142d03a62f2838b0b6501fe50d80b313f21bc450c8067138600ec06e89e9140e23d403f87c30f7e0f1c1f08563132a011c07484d300d2222c4508e63184d03a6378853b0a7e338203fca1b016627e437880dd13d2281c47a807f0f820f1c1f089550ac614e429e8ce1132901fe3de854101ea1a7c31184230cc60c0415b807e80cf286c05989f901ba27a447a817913ae36a450e8b3f149a1ffc2a084210846019c34f86230412198c180807f915631c442181ce80cf0f7c50d86f111ea2dec0c08e9f06962eec3da8329049621cc36b403b80ce03744f48a1b005e02cc4fc86eb1f1a00ec4eb88f50d22213c7298c9d00fe0f1c3e180f50d3e108c0c085f10ba221b442f8385172a270c1fb8a07143603744f48067005e02cc4fc86eb193a1a4472988f500fe0f1c3e180f50846174442f85f110da0e147c6884f0d3e05c430987bb083241a4525899480ff019c50c8a1b005e02cc4fc86eb193a1a44729884f01ba27a47c6803b13ae1a8c0e28a0711ea03a43e187c10c2603d434f87270836108c0b88b7b180a0efc1de85f10ba20bf4148807f10da217c03e83850b2a09242ab86ff09661eac0b0877c81d3286c01786eb193a1a44729884f1f1a281c47a83e307be203426984e91386108c6f7882710ca158c22489950606011c07440678076275c0928a1c807702cc4fc8a1b0dd603744f48a0711ea05e44e1803b0232019c1e383cf079628740d1817b08d6127c50c8b6f1cfa1c9c62c8a16834703745f689e882f703744f48bb10ee6285c73e8a1880cf107c3758ae3197e2ec4223844503460b642e8883b10be073c0bd806708d60abc73f82a71e121aca033c2d900cd05ee3758ae31495046606e89e902f2270c503803b083e02cc1e68447039207344ca85e5071602ac4a78bae81eb03d473f87c081eb33a4483869e816702cc50c40f383da03ca059ca070bc6165c0598a150de612f428380f5190626b4693804f1db22dc43aa8d2a81eb1bcc25e8d73142e165c2f184fd09962a0450f40b382f6281c07a8a1d005e286c06e85e309c627a447a86df0d2209d408c87c10f861cd439986130d3e33a40be8b7b05ae287c7a5842318de107c2eb808f111621944b582bb041a092c4e180b307d61f646ac42bb82c61ad425280070012205423f411981ba05ec50380f5143a286c36f869104ea138c4f488f5078e0f3c1f183e107be275c4e186ad0f7e1c9c399846b00d2223c08c86b5094a001c004881f08fd04662b18995143605ec07a8a1d01ba00bc36f86910bc627a447a8201130e0d6c4d6805101fa04647fa84cb143e1b5c1718f4b04961f842118e1a823312bc25c811884eb1a8c47a8a17129a39d45b6893b12b1071650a80dd13d23e3450d8a1511ea285c279894d16da257462c417b8672286406e89e9143e304c0bd81c50c9632fc5f68c091622275c0b48a1707ca092415d8275142a1bcc39f82c284eb286c325827501ba27a450f8b1117da05a41f286e7197e275c0e2817b1812285c61985d1067200bc47a884f1f1a24e43f08a0707c6178c3e1861307d6270c106816287d707b452b43e58b6222ac047886507ca270c19c8a19135a1be413a802f01ba27a450d8a1f0c9623d41c4848b132a32fc4eb8039142a3e341818d2910190f964d6833904ea00bc06e89e91436287c47a83df0bb6281c2f183850d4228521c2c7c3109e3e34311830316f50ce613a802f143603744f48a1f0c9623d44fc8bed02d2361c19c89c307be24d437284d516221ecc2d386d708a6395c4574339943e192c06e89e917da05ec4fc8a1b1b0e23d449a8bef0dca135458887b30b4e041c36b823508a60dac1c489ac84eb287406e89e9143e28643258cbf04e9) (q (ReplayFast.packedGroup 6 0x277c4e588e30c7a1992471c9cb141e20d44ef872711c63eac33248e392063d9a41acf010c760a72332c003147115fe2d683630e4e15fc4e5840516ae3c7475586650cd31fac3458c0d08c220d2332ca3b0fd618ac32782f515fa1e9c18887848aff28ec1b18c8d13be3c042bf899d053a184c5a7457f8b2a1fac0f08a770d162804051862a86c71fac39383631d56238c3f587d717c619a43328b53062e15fc4a4c24d08e5238e55b86410f990d8e48f83630de61bd44da8a3b1f1628044718a2c86c71c9c3f5894914720d8c00983110f622d5c33289cb053a260e00189de9293163c2bf87a686c71fac32f8ca91476115446742f58de625720b6c7eb0fae28e44ef816d06c609320b6c9df02da0bd249ac7eb0b1e15e4206867a85eb1fac3eb8a3905ea004c1b1c58f081a25ec49a42f58fd607642388363038d05b64ef82f51292004c0b6858f081925263f587d7147207642388387126b000c4e542f58fd624d40ec815905e924d63f580130b1e103403e8b69164a2524301429d8fd61c9c21688971d5628ec7c5829d135a24d457d83bd02be260c03e831705122ad4009857f0af2180a4c1c983145926b65168f011307062c4c189b4932b1464009498390d2249e4718a0083171fac0c5429d8e4e225c51d8eab053a3c0443488ce85ef0c4417b87ac85e70c4417987ac853b1c9c44b8eab053a28ec21683bd13060c644934983885a1fac237838d124f249c36286f3119d25765a08a00853b10b43f5838707de2c6c237822904420c4414e8e1092b318ac3178e910fd6310c3d881d11e3d252e0b2865f0c1524e62c7865d0d1524d60b283be925b1974343489f8c5a2c3239ec59710691c362dc8a0e8bfb1bd43f5831903b22bf444f40bb817616f2247c48f1ae90ed6325860a828f167439e8619028e0ed438685fc923b18b43e6490f965228ca139c7eb16921bd418c8d2100a63ac417b8272920f21a46c78f2091ef1bd45ee42f98dea3ac43d482f905e60ef211dc69910a23d2c11d82a684670b7411946c3896e1b0a47ac3710689238e3748ba88c73204c71046378c7218da39ec0690e79233e4b98a009197142430146378c6e01f2464c3c305e207ea460c09d03f6049a453c5f110d61a4c53d8b5f0012120c5408ae90dc622ba44bc7e71b091f3e3e787cd0c6e2ada444c60320d600ba226ccd517b6113430548798bce2b9243acf8b147521ce407850f0bed218626b8d76901f1ee4312832b101d211e6bb8a10907b1a6472a8f5e859f1a643b68aae85471bd418a8ef30f520a8c11282ce85470bcc15148378dee1b2a411c3e10951207e36186c90dee249a40ac33106f213ec001899e8c8f31ec4de8379131e27bc323836d102a279437c804f046217a42cb84990afa136c6318ed513ea207c41181751db22312411cd7713cd207e4c782310aea15f42cb85e9009e1be4283864f1046279c413859b00fa207c25d86df13d5209e0ee862f0d0d208e2f481750c52231240fc98f0bd2191c54085dd13da041c52281dd17d5205663d89bd06f2263c4f786471b5e2052136c5e504d9205637289f5102a1ecc7a582e301ea0ba632c82e8902b1b945a0870f09a206b45cd80f4800b1b5c17188af000a2092323c4cb0462191a3ffc29718511f8673289e6818f1edc063431d885a0c72330c59d1f810bae4bb82ea8c9301dc71845ed8bda1982307c5ed0c9100662f68018803717b400d416f8bda05ba295c5ed0a5505b62f6816c805f183c017460b8c1600ba3d2cfd3005d059e0b3802e82bb057401745238a4600ba318c631005d18d631a802e8c7318e401746058c0a00ba303c607005d05660ac802e82bf057c017416582ca00ba319c633005d147628e802e8c6f18dc017465f8cbe00ba32ec65d005d18be317802e8c5b18b4017462b8c5600ba314c629005d149e293802e8a33146401745298a5200ba290c521005d00de01280368f3f185c4c14791879620da3c7c7bb20210c761c7831c8b0316044ef428387ae0a0a019c393006505d62f3817488770be421d4789871a2bfa136c7e504d91e1e1668a8c8f07375451947579d6628e2020c5e30081102e37a8f54810b102c04246158b3a18523aac381158d1c1e36f8a8e8d830e5447140db804a036a01cc6f300710d261a484fc80bb017447b448b8716122a227c7e9089d1af6014883c8423009c10846ad8bd2303a354c07b1d051a36014882284970e2c125468187123ed20c8c06b0321020e3f480828c03151c300467987263ef2339c5e31ff90c2603d830882d71b740b546718e963e02335c4e31dd1190e36f8a3a89f713ec4ef46119cb628ea306cf17145918266608a38836f06dc48e42c5858a26d2301c609005d17ee306802e8bb7184401742778dca13546d38d330eea1ddc13b45b384820daa2d7c9cd14720dcc4f9458197ca276229cc029171623c2063c5f70bfa06a406345258b46347c2fc44f389ae13cc3fc450b8cd620c2279c2e30ef113c637c8f40890b1be402785e9093111fe2c78685081a13c222ccf7d0e2626c45108df3138d110e51c8a2d16da289220cc5910a010bae175871e880f0dfc4d042a1852e10dc15043e58b6e16e406f883c857b27444dd8b3f13c107ee0fd82bc8467233c142418d846606321eecc2d00f90f364468aee87970094013834a870b143c285892c8673) (ReplayFast.packedGroup 6 0x18f43e8801e921f2c2c614858b18ee1a1a00fc563003d0a3636f8a28803f007c487828c925b00bc66a860a851b18f42f185c880330a3473681270031243e00f863d0bc6243c2268b290a591136444844d0b89243e00f863d0bc60fac07e8041051a39b40938c2915e200642c5892c803f18f400f87d19abe1f543a087270b3e03f4487835b04021c1c511452d946e0ee629689ee803f2ca451b83b9003d14b6327909487732ca4042cec314bd007e3ea8085165232c439387d1003e0ee453485cd1e8a222404b860b0a9602d404f852c87730ee4301802f037e2da21dcc5091efa3b0c7dd871120ad007e3ea8085165232c43e8801f14d23d143018a79154e393a00fc7d5010a2ca465887d1003a30ac2918c2907720b04301866d003d148e2918614810b3ad40424a859dd628a24b8c0fb12e129ce44e807c94c326441bf89e48043263401089a094af27d41be89b892e312e44b84a4b9dea27ba522c51d012d287e7c58ea0813307842f28098921710b40f08df90bca242c04c83170f0213da50ec20314e637e250dcc61149a28f24abc1af12ad151e50c8d65005e182c2a38f44943317242e6866d0a8e180a3b1c76300fa2fa42e481930fa90eae3db83ab0bf1216e5a288208c6718cc2cf8d5f1af11dc63e687d1059a180c3058a7510b51c562938602832b01f47c383570bd60652389c62b13f23c7418b8745015a11da138c7150e261dc4288426f84de09c437c8052942f3c3404b4a158a421c8a503c15f138631540b349e98fd618ac7b3893903a1270e294871c8ccf14847ff46058522414c0e886050ccd25d629381d09013078447181d112920fc4404494983c227e449385211e0203ac03e4927a136004c32f860291c7149c324867c90eb3c0458048738e3a39ec290807c90971b0c5ee84569017185c49c47b1962e2e8a075c15f12de06640758529005d05660ac860a8e1b013c37b858b0bd230fc63b8c188cfb27e4332c5270c2b1974301457f87e20fcc48d45798ed21c722b0c15f005d1566314839a891b0cc41bb82c4878b1bdc75d4147828e28ca191c4d70be5091625d85910aae147440f83c502ca059c0098f11048a0c8c17d437b8c5a180a187c6131c1a18b2129c08d0d3215942b08a8115d21c5c16d81ef079e107c11e837b04a6111217ac6f5061e1ea20a3ca3b028e192c8554147945a1c9c0a7814705ea2ddc4f88a3b1f1612344da85790ab2283a2bccfe3124d156651d8e211476108c2108a39120a15644a08d150ba1156671a8a38891b28ec39389f11762277c37a8bdd0ab2123452f86028ab3297c22bc1670c15114659585970de6212a17aceab028e2de209bc727120504be34586851e6604dc0974147828e18b451d814f13e23e2c32782f5080b36a44ef42f5883e1f8a0a3ca2d029e051c51d8f8b05e90d8e1c58d8285eb28e43978731147615644f8890505ea18e450742f594be18a20a3c1471475069e6d8823e82db01ec03b860e828f05b40d381471472184c0a789f1145a0bd431589f9167e1f0c56689cb078e277c1148d351f460d547858d3c85eb241432787c307c6250414ec16911a1051e3518a0f029e27c451689050f761f943168be300ea28ec15289df0c9e107c59489cb064a18540a341a782da283c2cd8613145a24147558a251ade18b4395872d1476193c6d4887313bd05b6314887514be28ea0a7c14f141e05b476c83170c7a3aac31f86290e4e168c51d864f05ea19f41648a8482db053c50783630e4e0a740d384050866093422884570b1e2dbc7d98eab0af225d40b64405829e283c3938903080a069c0ec87eb053a277c2bf8013062211bc3328387139515fe2028eab034e07640a78a0f06c61fac6ed829d13be028433289cb070e3e9c3848e5903f2088454a836a880b28b439381a70d32053c50783630fd635fc50084610afe3ecc2028579147625cc301457f945a1a642c78404834f0d8c3f5829d145a1c9c34581a70b1e3aac2bf87eb0d16163c126859508e60c440b6414f86c61fac2d6814f0e1a1ec4345858f049a11c41c788828f63053c39387eb0e1a1f5c7558363053a277c0ef85ad0f62272c5ab897b10d230323d8c7eb0fae1992386c14f0b5a1fac516861311c618b45f1859d062e1ec40f0899d101611bc1c389cb01c21c32405c699085a277c4058b291395202e2ce8c8c8f63238c5f183170c5a16740a787eb145a11cc405842d139611a44ef467d8fd61ec4621867d1291238e755814f0e4e238c5008a2d0d3227a44e186f5136a281c3b48410940f1fac5928a3b12e627e6315862f00f927a63f585950b1e19f41268473062e01f431789731475270e3f587b10f4e0c443c28a3b13d225cc31748e39d561fac39385970de611543d883110f0a1c9c2c185970c2615f441acabf0691164e282857d093106de0298c3d00f9065e2c180531c0a3ac20a7c5ad06c61fac39388350b1e065c3348c0d0d163aac66e81b708c22adc2c9814f20ca15e42ab41978e4e20d44718a3b032e3e2c4f489c319563aaa4f4c58f0fd6310c3d38319062e15f403e862b0aa2193c1a489d7973228024e1c6f50de626d44d6c4111401238e34c8a2c906b28b42bfc699080b10142cd857e880b0d8c3f58a0f147620d4471840516ae3c742008eab16ce18ec25f8a010d1607642e689731fae182a471ca0f106a))) (q (q (ReplayFast.packedGroup 6 0x297c136429d80323ebc5118a0d007628fc14e426d87f618b444f859f0e9e057c13682f1186e1974009429d9a2e0fec480870317da1ddc34885f110d60a743938a510d6213e40b884a31366248c254429d873a2c3444f86130c9e191457b85251089083e3688bb0807728dc01d829a825f126c49b403b946e04bc3dd8019041e051c4e484cd141a27bc56a859b1456288c396872b197222e401d81e388d6078c119c64f0539083e1ce8a33146e3b0c7be8a2b141a288c4e48d151cca1c1c3ed8327041e196474382331c410ce624d8329038a1af42eb80b31c1104be5198339025e227a19cc01917e61c9c1fd8a230e0e0804726833906a914163258bc68497092c51940e387f62c34071831e889b1ee419e8a90849728dc12589ee86f7197c009437382ba182a136c62d06f614842948efb00fa115c0af896e8497113400c826d13ba092c3a38b6317621da438e90051aae08045aa89c90517089c380424b84da117c4ee844d17621da4145837d06fe0dcc4d9899b1392092c322874d0a421c72145c019089a09b422f850484db0064226828b0836108c2108f1b0a8609b452f850e84db27fc5068a23094228343dd8faf09a22e2c52f8d390ad622a4313852f1df609b403e4543941a1f645cc89fe85170064226828b0c8a143a145c28b0a0b1414506428b86fa0dfc1b989b3133627241fd824b0c820a2a282c9ff1446128438187bb1c122e2c34885048a1f1d1c471862d0986249c2908efa8a0b288c7b089ff12022e143c1893b055e2062261c62d0fa9123e30c8d80889b28cc207ca3707833c0c7618ec887771d6c3e5826c8773125428783c0824f049c44f433987160eec0808c2a85972f244fe41c5864e0712163c2070d690b062658bd2857f32e4161428f800e120c2ff426d82be0efa0ddc2e1128904de3358bbe80b71484017801f940e05943be4019803209b400c805b003e1d4448141318c9e419a082c973137d016e3f2863d0bc62aba00fc01f003236a431e810513e228ec4e589df064a0f2420f805b178617346cb8130820b007c00c8da91cfa04142498d97026204dc514811317c228c209bc0191b5239f432787df213a3db482b86eb026e31620b7cc81192d04ce3278866826336a431e801f005e1cdc48181890eb2103a082c0190c7a173431e873717b2240a050c64706fe0412010c021131d016e4e580d511ea267200cc01f0142006431e85e30b8a12bc7fc8a3700b603e407780410262167c528828f18fa1e8c0ff4131814218f42f1801f003228dc1dc844c80b70ee47fc801f1aca18f4305864b212d006631e85e30b8a12bc25c8ff91fca3bec3ea816f10f203e40778aa90ec6016c00c82cb058e162c32e86030d0e123c09981310a0a171c37e416f8b8a12e419c8d6515510286050863d02de17947ea81bb1772171407780f90d761afc783891b0f3207fa0b7c16f0a5a28dc05082c10c7a05bc59b801f0a8e357c3a390970c96182c0c4807d057e1c7c3b483ff8fa21f72160c16f146e0a6e3e88fba82df028431e816f0bca2afa0b7c0a10c7a007c0b7812f0e8e357c1fe8efb07fe12fc48d85430b9905be3ae863d14ea357c3ea8a8d024f057c3ad40a18142179431e81bb0b8a365c093852d1111049e31e80a10bca17146cb81bb1f3e049c09787c91b3e2b1a097c085146d049e31e80a10bca17147cf8d97159600bc325865d00b63bec3e584b31432427a02dc7d500b630a2050c2c1024e007c31e85c102de2f9c26185cd1db61e7400e8d971d02291c4958d011da60a6c3e580a1013a16642f6812e8987007c160816f17ce064c33b84c30c6505be09382c10b8218f4644859f00f201dc33f80d50b9a172476d8683003a06640b7809d05363a043cec76914be28da33fc1270582170400f83b9139e27d43088113153518ce160863d003e19fc4e789f50c22044c31989e28cff0b0409385c11786428c60f463387923d5a2e0c63d003e1704319840f14a20afc3e68ae50b9a3d1453c4633832606242e68d97005d170631e8c890ac2365c3198a988ac32224301866d0b910b0600f81270582153e51b8ca1183d150e532863d0d0619fc33687d507fe3bec6b285c10a86299c6d1851b0026071e21c81c68583299431e8a750ac2167a093c01f024e0b045534127824e14b431e801f0f3a19b448b8a8c824f007c31e81270faa29d4160c2c1139113361b98646858328dc3278a5f1cd6307c2d18169144627fc68b84cd197201744cd412797e618f400f812714ea1f2c77d8ebd0a9e17346b28b9f12a23b1434585ed014235ec20d8644824f049c03d85530b9a35945cf8360824f01f416083c31852049c6b28edb0036148a43cca6510f21f2477e4ae59b2e1c8a565cd990c0528662908a19158f38dc0774abf8b8a2ee425f86bb1df92abe2cb8d050d1e063c39b4aa99df61d8c6a087d486733594554819307fa2e7c19c4aa98b3e25bc03b8338954f18f42e28ff91aca24b254dc9e307920d1248bc6031aca245a2b0c56102be365c54ccf450c152a560c98189125a1732546c60b125a3d1253ac63d1df6151c53a8cd71b2600ba53ccd650c1529a6196865288b707ac108401f9652116c00f83fb0fa327bc22fc45f146d116e00f845b0c8b2f0c51b445b88b632ec32283fb0a4222243e8444d889a17223e8c6450b9a28642a98f14803f) (ReplayFast.packedGroup 6 0x113c101810483b71a4c376800d03c21fa4105820d052a1ad435989d5071e0c9422781da84171a4c376800d03c227044dd838f0b3a2dac2278c9304060cb44df84a1198a16dc1dc861905bd05260418149135e26c44d586930b3a1ee46d48c808293020c0dd8da90292288450589c713b626641068325174105260a4899313160fd44cb41499b5205244e28a09096e27620a4c0830376052427186930dda00343f4806d0032082c4e089bb0b3a324c74d832d087632141f2420b8dda01b4349820d052a1ad435989d50e560c945ae8cb31a5a134a0a4c6ed010606ec0368019041627044df859d16d61284023855b029216ea105c6ed00da1a4c006843d041a0a5416a86b513ee2d7424f820a85ab1bb40368693001a10f43dd8295041a1ad44fb86b319b231c424f849705aa0c1400a81c510c50fd63768294841713a402388651b6d020e006891f033e020c105830f1652168c0cf8a3107ea1222041c4c30416067c0068083061e0b4c1fa80a313a62ca41698105096f0c9425b43f5801a0e341fa842d1c31130e0cf8ab9001912de2ce84499efa1ee2157c2af138d0eb60ec843508e90c3e00687e70f9e1d64575863715f10b960e8847280030004346415d896e0572166c6050a4e1922157c379133109e64c983791381083e27a882082cb1c543058165002506ee44982c4833f003448f820b0376067c5118faf001a28344e48a2b041e184c6498a43071e2d344cd42158b362702107c00d0fd21a4c6498a43064a0e344ee8f3f13660fd41068ddf0fad082e17f800c83b71c9c3578b8d0fad067e006819f04f106ee00681bb0fd2153c02a8ab71b8506ee00687e90c7a3a3459887cf123e370c1668b3b156e222445a407580ea33dc4984173928e31243dc411381b6076c1a340e38a160432066c3c9041d01d62ce807480db1a4c396806c80eb16e4286862480df0e2c1b5406d84161aca01ec7ef011e229c42b886b10a60b6c2ef82a6803300a4012802700da2382006c019001a01bc5078075007a28940718b29139605cc4ef407580de003400c8a0f01c6277c5168b291fe6272a037c07500de003401e8a290c862ca44e786110032284c4fa890d0e821c0c3f287bb01c6278c0898cef05ae033413a8818819b1a4435986b10366228c06683290c26328a0cec95708560b940dd40bf96ca1172037c00d00ea02fc01e8b291b5201bc4f589d1137a05ce3488d3680df003403a8da9017e00f45948703042a38f4739888d0be2215c037841f02660c941e48deb16a901be2ce8b290fca27644dd806f19722bdc18741318186211205fc03d16521c0c00c89e7138213345048c151b52275420f832507922d546468cbf1fee0abc05f403d8e821f9401e40bf875a0d1410380bf0bea05cc0ce4075803204c4509800d0fca11243a8891d0b3a36a451880750913044c54f445f835a03d2224c0190262284c0068a311452038c59489e30dbe1a4c48686110226273c3dc8e1716d6206c677870b08d50cf619486bd067a1ad221dc72715d61ac40b886bc852b08342ce869319260c9c194881b0d6a10ec35e4131801a1f9414a8751123a36a409842bf9716184c63f87d6852b003400c8f7d057e038c14a89e70b3a2ca47a3429581c60afc00c807509120a5412584cd0b3a3df46468a9d13b611244ec42958b3a3df43dc843f052a271c19289da852b1dac710829508be3db2244ca55128511263b586df0b3a1ee470b881b087611241948851070a215416d8a7a88bf38f4224845f0ee6347222fc8d1089310ec57b881b08d510ee2ce861919bd0ff65318a5e87f7193c636430f8c262f8c18785b7054a126c06d43bb8e4e2bac35986b102e21fca169c97313ed0afe071800d0fca18b4833864b0ee109165318b27137d052606f8246807b1f343168b290e821f946d48aa30f9a00f45f3824517c500f63f2806f029200f214dc76908aa296a125c6df138909161648ad90e461d7c29542158fca18b4037412794161a4c50440e39b52003203acb29001900ee5a689a0801b28cc125803b01c601d409389250e8e0db40068293042a01e4320859109763cd42ab8e3f0a3e24841b5843b0e35049e5198925001a0a6c52b400d8dee24fc1138b1303262d6c3ad800c81c701d401d824b024e1d1c12280e3058a31ec6d789ca824f28cc03a803b124a0db41fd8de106ae0d5414980f71192088446082d30036049a03ac075146d09163a386f717f22d8203ac2450a5a091401d80750e8e092c00c862d09860ffc1e38cbb13de28344ee845f1392083e10787de848b00ec03a87470496143c07182bf010b1da452f407593de01d422f8fba80eb021401d8075049618b43bf8fbb08360eec58684c307fa3bec2c884bb048a14642ab43ff8b2212ec13642bf8e8e3b7438f8be3103e39846af41ab835e06aa0a9c1cf0cc5019e2248153088d00ee51b8a3300ce0ffc51189ef00ce00ec00c8a0d1ea21c0c5f690970c9e195c2cd89dd1d361ddc34885f10f7221ac19687d30ca6126c24482bf1dd5019e0338a32857f14d428a406780ce27ba14ec59b0fba2d140d542758a7e3e52136c5210aad07c60f8823c80cf00644808a0d14463ebc13689c9099a019c4778a3f0d221b4c73982be80cf288c68b890119722fb43bb8691058617442b585d70f7232bc4188067065209d2136c03b053a)) (q (ReplayFast.packedGroup 6 0x1fac1c781e10bca313c49c8141002505ce0c186b312760ad434f40198622004a000c001003228ca040c59d02e500660008a0d0002288c0008019147e2724266843f017e334c4f78a37109e1a447a5881680330004511801903ce020200cc0010102064c00c8a2283270004040848d06f2266c2f481e103aa221402788b3020e03542cd8f970b76132c24984ff0b161644009878900fa064c4b64019947e0062089c00313b9006600c80bf801a28d2040c00113910066669808100320bfa040c7b50101022e00189d481031ecc34b86950236044a000c001144a283c4e5808114023d742cd86e1017d02060008a0f139628940408e67001a28ec2cb8691141e28e448287b7064a0c9c1948335066e0ccc0d986dd0dc626d418287350d6e126c0e2887f112a391c249808b13e20dc44ce85e90d5a13c2045c00d054a27e44da89df1472302c4a5877d145a1da421e873514fe3a1c5d1887b04fa022c21487e2860b00343488a39060a1aac2dd43058f8a188435e86b68367003419a8329064e1a445078a390d6a0c1435e873503650c160068ad7147102060408001144a399c5074081801a000451289cb1472334c00089cb144a283c04086e3001a28e45078ad706520c9c3db89b5144a283c35e85bb0f6e283c06a80e1133a17a40278231072204fc26581070bb902064e58a25001a166c348808114710b5654088511c420b843e940819c2e1ee46698ad7067900060008a09182a0204509800d11e22704508804913ed09e636f87b919720ca4034846b114217cc2c28497099e139a024c6df193a3d2c66984d502de16942d38af30f6e0ba440685d1034a114c160880306f20122040c001141230544e0808104f2284a163ccb9193a334c42780030c9e30945e1846b101a17fc2f984830bc109e60068a1109c61b7c478884f19a609e43db82c103a716942d381d284f3003450888f102dd02064e0808104f10b061f38c210f85074e034846b111e17cc25282c682df1b7c64e8f4b19a61ee465c8b4506521f4c40685dd17a62094106837706a5013630b853906c900060e9804d145200040b7418d82be2f5c00f416f801a3ba451389fb11f23e6c2cd84d51a2a2d14381849d1876020c06d816f13d61334561881682df003447c8a270b36345426a8c3b0106265c051800313b21fac0f0816f1c762d244f48f0082df003447c8a270b36345426a8c3b0106265c0f087eb168a036c24e800313b22b5c2468ac311f60afc3df87c105a20e3c16a83c702dd036e17182c08107166c24e8c6709aa2b5c1bc8d69021212542f9805d08d62b0c1714001801a074c0268a2901b63bc436e859709c6289c47c8001022e17a4027823109e2164c283857518ee136c6058b03098e000c1b281db0bf6154c00f89d8800300342cd8a27132e0de46b583ed16b2020c34d869d0001020e0068a27000627644cb8b590b3603842dc86170c260fb43dc832706521a3423c847b15261774325810708ae09040a8808313d62b9c10082ec81b700342718a2711f2166c56b818d0d361a74182899701020fb4561806901b6223c25385ba860b2b5c2cd83791ad20fb4000cac300010636006859b144e2d140018d1511f206341608e730eee0a7436a42c18b361ee4194832705862094657418d801a166c51387b906520c9c5a2800313b22b5c68a80e1169a35a41f68e470c261a3423c847b15261fe417186d70c963e247078235115e115c1528249031901360e9804d03cf3ba416086911dd210fc0f3859b19710b06006902514063efc05fc691089901360e9804d010202fc36f82c0810313342468cdd046202045378e3a85ff385c0f342c19c2e10fc17f40bf801a01340e980bf06da16bc24688df040601ac2c140bf801a1a4436f9025147a01340e98e170f723d2c5a280bf04920b0411840bf801a1a4448489b71f4202fa026c4e303a600340268a3d121a268436f83790609013602686df15ae10fc669859b1a2a2d1440643059c2e0bfe34881e799a62b5c673846b0e160cf43dc404d801a24244cf902506f2038436f86910f722e041938329211e3d2c747849b08ba0714329883f0bae2014739804d1ba204a20e9c9c503ce273a053c7eb06320e341d6826f0efa090c0538fb281a31fac2c1831918161c9c5eb87690efa074c06842e58d6a3bac15b845a83cf00344e688e1042a34546878b45101a1cd40f3870685ab184c40542bf968a2fea14ac6030a52115a105c3f305c9020e0ed820b19a61d9c526898f13da2d642cd86930105082e00680a103b63fec5178f31133e40944f9856d211e358c3dc80e1197200c4251833903c6108470441db801a27ac51387671499020e3dc8d6b064e0ca435e400d801a247c041419f8b2a17ac3348b3303b211842b885ec8107020c594819e810700340418ab9033d020e0cf800d05fe020a0a4c0ad08e5020e0418d6f061e283c4e5859d191a1012041c30f0106052410581db1371082e0a48a2883b705245098a310dda0a544e7416f83a2004c0ec84708293020c006814903c2076c4d789b1134626ac349838f089e080c1b78a8b02de0ca41dd889683b700340a481e103b60e3c227820313f6193c6ee41db9b521bb4006814903c21fa404181db1416271c4ed848d041a0e3c227820313fa128415f87271e09076e006814903c2020c0ed836d091a) (ReplayFast.packedGroup 6 0x1744435886d10de20ec39c80630cc60adc31181cf1f262112057c5831e1e02ba103c00d0016289c4e28003040e168c514864f0fb61dd43bb8bc3087a216a127c7db0f7e17bc388423b8fd608ea103c7eb001628a44e280010c52081c7788ee9015e35fc0658a20840f003431487eb144e28a400189d901ce29647cd816f860a1f6a073c18d01ce25d401740e7805a063478083be80931ee455084f3038900b6318874300b5005629385da8017000400a800b139228dc2d68a3f087e1a4401682c10f6e05ba016c84f19a6012200fca3f0d223d2c21f824e8017003400a800b0002007c36f843f005a273c4fa800314362cfc4f1861301ce06344a5860b0efa1974150801281cf1b7c52687330d22085c1248c2500e2134c42980e682c71df415040e78dbe1a442d18cb90f72071426b8be505c608f2016c6df049216b4016862900ce26f4001883313a227b44a5818d0c16192c32e87df160a004a033c6df1226213c348821701a237bc2118ce90ade019a068c6df0d223d2c4898c51011e0f8c432829f0f8500b636f86911e96244c427821704ca093c4de401f802a002c00087eb0632007c06889cf005a18a40578a050006278c750894b031a1da4073402d81a2273c00f800b002a000400189e3005a268434886df06321fac12485a319722a8427a8bd3071a13541d68a050efa302a068c6df003e002c18c87eb002a0004068843f040e18a413c800302c60cca13cc6df0d22085c7a5891301a20c643f589bf09aa3a845f282e90ed208d462881a502e201145eb8fb30b2a163c03e838d049a168423742078dbe1a447a5824f040d08ee7d98ab50b2a083e14b8e98840f034408241e783a60f6447f41d391a61b7c3488f4b109e203435c84e482c7252c0c6877d01cf182c01786750cba148477b402d8fd62d2404c8f00803f00543b38f7d000216b436f87bf087e2a3c49d87c1056a255400f89cf106628c200fc6df1e96093c1fe4015801a1a4436f8a3d139a002c12480011226005400f800d13e61c0c4e68909005a1a4436f8f4b12262fb4073402d801a1a4436f8909064e081c01682d706862a3c35a817f0575039e36f869105862f4a00fc00d04921b7c3488a3d1226005451a800d0e061a4436f8f4b1226092400f8629015e2bd450182e90b62175c45d8aad115e07c4103895f0d6a14fc776873a815f178c60590790ef9007e006864f14be168c3b48c0b20dd00560068a3d12123f84517813b0fb61f740d787ef10d63d2c2eb8aad14be08ec161400b815e039c00a8ef1000216b421f8cd3003e26e4348820d1c52002c4fa83df167e058c1a181e70bc61edc34f8a050c9a09e2005c9b9146e2e9c3938ef10006278c21f87030b5a002c314820f12961bfc163400b841a1a442e98e2919a6168c61287b908d6002c45e864d0ef1007e0008ef1002a039c057801f136608344278cd3087e16b40e9401f9de210fc000801f109e1a447a5891319a616b419a820d03a730bc024c6910092074c0b7433599a6269c5f68b3f101a174471c8b7a858f1fac3be87a70f52163c00c401f9de210fc00186911e96007c4d2824f041e01244d4401f9de21a447a5820d1a86124c5d387270fd63bc421f8003049e18a416386ff0666252c00f877d0c161ea432e801886671a4402489d2858f18a42f185c4849f1a442d187b906520b1a057c0e7002a3bc400089c9125e02bc1274265963e2ffc235424f9376273c7a58c9d13463534470824f137a2fb4406817107c633a45eb87c30836184c30e801f00b634f403e424f93763d2c4d187eb049e253c4df84d505d2242c133898a849f26ec1078bc308361fac21e8a1d104213d44c5420f8fd618a44a58d7f010e19744b380128267083c5e140af873a00544d18ef1139e3534427892f11c227240738703000216b412789bd1f0a3734099841f015e1a7a127c9a31e9632741278d43092609944a789bf09aa25cc1748629061f099c0c9898a84cb1fac4d188e10bc609944c580511fea132c60f87f70c520c163258d7e849f3d2c64e8d4d040a0c144df84d517ca0ba412781a4860b1fac64e884f11c20c143dc826513163a3c16c880d0d5e0f643e042658fd633741328a1c860b168c2d285a70c52194c6bf86cf161d0b663db832d168a1f4c2d885f1183e226446a865281cf005400085ad05b2039a181c46b070a21547c142d98ece3df47788df311ba20cc4d840e78ece273c4e389a31d723d8c3ed8459047208dc77589230f8229fc3ee83a110f900c666e8203143a3b641268745062e15c2005c69108221fe40054015801a1a4451e89b7139a3bc40008757060628d40068703136e3e846a1853f0d223d2c48989cd0b5a00544f98bed0b6222ec39d83db0602198c01880e70242097a00ac00d139a26dc7d08d430a7e1c0c16c89e1121210f400a842d001a1edc3488f4b136e350c48483050746280c2f08b1c860b00343f58493121216b427185e3143a002c028847908f63fd460f84e118c618a438a42d9801a242416c8ccb10310c0e0068691147a244c4848fe102761f6c3ee8d9b035e0b0a17fc32515810b661e98c9884fb00344f989e120ba0c941e48bb1197e031440382d90ad2217c721830284132c0400940e780c608241808ca70696112c19481cf1dbe039a0f3c18103060d2a0acc65f02b106ce0ef820a8327))))) (q (q (q (ReplayFast.packedGroup 6 0x26ec10a8d0f168a258c5fd82a502f227e44e3843b03b2197c345427d80061fac21e824703fa064c3ee818b0632160c1c6841b0829091e3f586f30b2e1cfc21d86c503b2197c21a895313f21a2a116ce7f1c4223ea0c9c003134a055c4ed41598e7e1fac37a83191ca210ec3b481d90fba106c38240e78e7e2b146b9403581ce00d41a584ef041e131c25b403581ce034c7f185ad006a0ccc48689cf13ea28141ef86e50f86000c52689e30a82131c518883d059e1cc434f82c119d21edc4ab842a806b039c0698fe302b2131c02b8035137e3ae45f889c680af0c141e98bf106a500d62638fe3032618a41ce85ad0d4600d47fd8057043f1b9c0dbc6e51351015e185822d047208dc0db86990ed6055c54088ef058500d62d686a3006a2b8402b8ef3043e1b74824823506ce30441e383cb045b21440dbc06313d9064e314894b098e064c3b0815f152a182c32e82f10025064e37a86291296212c47b86c30c9619740b387db00262a343b482f482b3039c0698fe30b5a1a8c0ac88e1067226f44dd8dcd1f0a1f045f6841f088e1504674822d0889056606284830e060562062c33d060a09e41d0827d0746258c5f680c50dca34545aa825703490566555800300c62742073c0d301ce083c06980e70c523f8c0db838506660ce4182827907461b94540835302b20a844a78ccb03260cdc02387f716ba2f3427586570a6e091c2c2420d8006278a073c62901ce082c14441b78c52034c7f181b7129e0a2410689cf137626fc4d189631a2a135437282e9061d08367f1800313c6083424142899fc6253c3f584c30c52252c00983110366064c21687eb0ec20a242ca84bf05e6226c2e642899e0201f41448c28898718a42c7865d081a180c3b08519126908363f586291fc6083439f866505f217946ed8fd50b92197c45b80ee85f3000c4e989a5131a1b9468a84d505d2011c48841b7836e034a105c31903161fac78082f90ec2077c49c820a8907000c4e981fd17e2276a0acc6f5031618a421d8159081506de18c86f5031618a47f1838d088607840ef81b688871fac49c824d08e910ee39f82c6868725041a1846a87bb038458c81571311022e0458334879b185c5a7836484130634190871f0e3a21cc4e182970a4e0fcc10441ab8e7e1f6c0d587de836b18d403e41ab9ab2106c3b48e7b05d608ac63583f3077d05b637a873f1ae62f7436184bf0816056c27b41619c4230240d58850828b3a5408a40d38002002c0a28a250dc2280437189b513960d2c0b689df00aa13bc221834b09de27c44e589b50bc605b44ef80f3031e034c52640558fd6160c18c838d085a015420a4145801628cc0058a3b028a24141a58a25139627c427780030986277c00084c70c9e29343e1861d03b60f32079ce2f0695034e2cb84c70e4e03cc04f8439036a120c2e784af097214ac71b816101a503ce37c85970e4e1df44bb87ab062a03ca0b1c00102c610e408881d718be10ec0df82eb0f261a1a0b1c77d02c6004c38e83dd1b2e327a1eece7b07b9063e2cb86f9009e13c40ba8c771189061626385a31476193c0c781850bc625720c7ced90eca1d141488b92830b131c2d1864f099e25742cb8d050d1e06140c78bad077d133e26784ff02c613e227fc4390222075c62f8689037e10ea27cc77d0026163c347868503ba15dc5f544cf8b2e08c46bf857b09e1131e31484b48987002c1a584ef096f051c3e044b5929606343328586894310b40f08099071e397a043c5e30b2e021c83c82031afe077c02885ed0af62f5c59a84c6822b0c641c6824d1bf209bc1b5846f075a04547734145828a00042d6800b13962414512834b106628b20a2c00b1476051451943438c361efa0a2c00b144a272c0a28343174e26d21a1c00b0002272c3f5816d13be08343278319096e2f5c0ef83f3179d083631480e6828b002c51289cb0696000439387350e66128432785a3096a130c25b89b5041a133c1a183c7028a17e2267c9b5041a0d2c482842d0292133c0e28c2509a505263f58ed9062e0fc40a444b78016168c25b44c386961ccc39a8727120a184c3de861d09a6130c4da820d099e07141a144cf88f2131c3778a00898f1fac2f18d7f0b2e021c83c820318c6077c3be80510ce619ea261c5a30c9e12de2c1895c896b168c34889cb191a277a250c00b0696272c000862901ce260a0b6c00306950036006816c893f00343074497801a211a244c00d1029110e0068442857b003415e4483801a2aea23dc00d0d810e8e00683a28277003409d42a9801a0aa2021c00d0085116e0068ea488b3003425a444f801a3eda226c00d0cc110ee0068e9c885300347df4417801a409220ac00d1e9110260068f30880b003479e43f5801a3aba1f3c00d08290f6e006840887a700347f043c9801a41ba1ddc00d1f850ee6006908e8743003482e439f801a18221c2c00d12110dde00687ec86a70034517434b801a28e219ec00d13e50ce600689cc866f00344cf4335801a2842199c00d14790c160068a0285af003420b42bb801a289a150c00d136d09e600689e0841f00344e589831471076e39a839e8017002c0ed8a22840f18a414f81650a42083a0edc00b138a081c13c81da853f18a43014279801a1c0c005820713d6289c51489c511f200042d68063967e29342a0800310b234545f68e730be2) (q (ReplayFast.packedGroup 6 0xd4069820d00060be412980030385084e1c7821a8387076419a82130c262e045a780d5066e17a466e81c3071e04f2109c6f3066a080c10982c3066d094e7f1800305f1083613c88e5053a034c7f182ec8117083c01a8253011602b617c83328117094c01a8309041a022c3098035015a3e120c9c6e513a502b600187eb087a184c06982dd0c7e3b643e18761062e0f1c0c9877d015a3ecc3ca847283270a8c0c94253806a034c3798fe305120ccc19c825308760af2129c279064a094a144c03501a63f8c271808b0c261a8c14489cf1376270432783ed17862e2c6bb8425084e07b668a84d703d90a2615680d31fc6022c30982890de610ec17a432383be2f3a187c7bf0f860f644b188ea85eb10f40c98bab0b05022e01a808b05ea0c2608289ce85eb0ab417a82f992e60c1217ac00305db25cc4e942dd91ca0a761e689d48117034c3518fe3053a0b744e78339137626f46e6808a85bb0a740698fe3006a0ab414482bd87422f0a156c20d06650a760698fe30de600d421d820304260ff44e7421384260ccc4f189a115a2284a109c213064a000c129c3351fe20d4a109c1fd14bd075e13c89d50c2e0af2086c7eb03163c045a4408b883e0ce447089c107da1f04674808b1cfe23ea045c33902f223844e0821507da358c6878b4517f61ae4667403581a6022c086834b139600d44f880db029f051c52640db8e7e06344718c531a6a004c69e89f9129500d601a810d1476272c04580d3041228b47c580db0d3226d44d68a0f041228b40a786a309c609f44ce859b0d322a7c5ac8b4f0e220c9c194853d08fa1a320e4c7bf0e22184c465410d811600d406986a30392284c199890d139e075c4fa83df1b1a1f1c59f87c10c2618841298a310d321cc44158941153e20bc42488ad064e0ca40e284d71aee17740d6810d0cb60bb455086e70425094e39386a30e06238c4938c5311f614842948013054a39fc32f807d08361fc422b41d794261a8c1048a3101b61a644dc86e71b1a2a7c193832918ea2a840eb8a05173220b40d6870e83af36341998a1309c609f44d08d0b01c22d6430f85ab0d1a20b454941c9811600d406981c911c2270419c82151a1e2d140e789bd1ce62fec15283e113f21f0439884b5138d073e1ce843d0412271c06d815713450726045839d006a034c15681c9039e0e1419e833506a6345434c8e65064e0ca47398bed05aa1f4c04786e715d2214c0f841cf8d460b7414e83df15aa2b5c5268b3f1ce6201c2a081d70ed612ac60488eb1056250431c84e90a9a1b9c556885510ca210412981cf12d5075e47d81d71ac6341c08b8ac8853b23a44f683ed0d321dac68a8e65064e0ca456b84ab053a11ac1918ae885bb23c44f38a0b059b0f7c5268b3f095634547398bed0a82023c34f8865030205f41a2896b064e0ca437382d483af266447d82b705d905664f2815913d90726069873f0116238c629801303360ab40c6803503920cf419a84171a2a39cc2d888a103ae0c141d186e518ce30ec6de858509ce125402e81c7066d075e069873f11c6063437981c7154a0ee20e4c73f11c6314c009865f031a1c0c35182dd05f22b5456b82f5038e17ac0eb82cd0dce0c2459f8a4d0c26187c47d83690392341a184cad513ca263c26a859b1ac6020e61d808285eb1cfc4718c53031a1bd417a42f98d461c0c39f88e305ba314c0c686f305eb071c16642dd91e2018c4f342cd91c6004c32f82cc83af2b5c4d389891ac62fb41ef8a4d167e39cc2e88790838f299c009865f03ae04440e342cd859a2cfc3098164859b263c161ce8516b10b062cb8484855b034c045820901b600d415680570273253c1ce843d04162b540db86e702ae27f42cd84d518ce358c61d81070206020c4cc4103885a1fac0f0838f14a6313c09c810308e106de0db830a855b00d4045839d087a034c10480db04161a8c271827d055a0cdc20b82a107a60d4c07086e70d320aa43dc83b917760ca43fc853d0d190ab6069808b0412036c13e8051006a1bcc2cb84e3073a10f410587eb0d460f7415686e71776055c4cc859b07da2e045ac8613092614cc280810909961a346bb87f90c960a6c2068760855b082c59e90811bb226c432c86570fba16ec34c8821150e0b7438b427d8fd633740f082030cba197c4fc83090025082e4d581571415082639f88e303a208243be894b0c560b344fc41598dca039e34c8f4b02c1036e0c586f504163c04317876112b1022e04580cd866608344e7408b8116083a062c7eb0dea0c641d6843a811700d4066808b0512031419c408b81a6022c19c8335060a105c13c83a30dca36f467780571732134432c8279070a258c0ac85f10542332c254408b81a6022c47089c1137608544df8d0f12c60fb426a8d15168a1c3c372856b0be216c415f8c3b107222841eb8d450b0a1f0427382ad092a29a41d9408b8906000c0458aab0e7e3e9426489d301ce134438786590dca135437a810718760be41c7808303c2086c06d80d50f6a0d1c67a85ba819b00d413e828906720cf419a827907420332144cdcd051223844e089bd1376085420f8ce90f82258c73f82be8513000c6e689d111ca27541f682bd1a2a06863e08621102e0adc1598d0705da06847398ac884fb034c13e8339082e09e4123846906a509f63f580d30de6165c13e88e11382) (ReplayFast.packedGroup 6 0x4512816d1402287c01880231396013c6d789b5000205b42f2834b09de27c400189df030a03cc0b187271499013e018802306da013c09c80a1129e02641628a010dd2135451d80a7150228b2053ca0f139624141a58003079a08244ef40998fd6078462785e5013205040a1801301f2163c2b987610cf50286011836d009e00c44e58fe3141e166c05089df014e11a451640a78de617a41018fe303c210ec1238111001a04f4434826a8143013c7f18031020a09f2027c7eb0062272c1a580010942260a018c02306da054c4e780310376028418c87eb009e03140c586f5055e035c710841b08ea11bc20a81df05ae160c75b404f80460db401880a10fd606ec18c83ad02a6262c4e7833911c200044e2892f0496085c64e8f4b009e192c32786590c5220346bf8171048a2f5c33282c7014e098c08a404f804630244e380af137e13541748bf717dd00c60a989cf0046045c018864718f60df40ba804f137e135437282e9021a195c73980f482eb008c018864706fa31ec08b8153139e00044e2824b02da26fc26a82e9021a195c64e80f482db179416086f902ea18fc0c74031822e054c4e7833911c2008c09c82c50dce00c40b6821513820d9468a8d0f039e2d144dd89630be22b7c0cd864b19ba26fc26a849d18ce069425488251a8a09541eb832d1f8a0eba0cdc153139e1f6c52782471d7105b63f581171fc626fc0b6810c80631fac0a989cf000200c40b6c64b0c9e18a46ed403182a627140008117139e0ce408689bf040600c43098fdc80631fac01841538046123426681390fd60c641b681530316122406bc42d01ad054e0118379091a133409c8001132e16b434886df06f2236419b836d0fd6123418c83ad091220cc19f842d13321c9c3be823a82731fac18c8e3b16920784126800f0b1e1bd400085e50ae61a3c0358fb2821b0ba413b40d38e7e1df43d540758ec230e403e403589aa0332011c03501a6008c1a589cb00ea27c40248e2d141d01260248a3a8117053c1a54075804628ec045803501a6193c03a8a0f13ae04161a58a0f0c2e272c82086f30b2e1fac4e5820319ba07840868105086206fc0a98ca902721e9a0a9c4310de61cfc19081c10d9612ec2588874820b33742f486f30b2e168c21d85ed145a051c2bd84fd0926041209cc38f032104161a58a0f0c2e2ed42de833b0f8901d601a80231476034c024cfe3119d00ee34c824e804700d406986a3007601d405683090092041459f86170046284a024c6a3027224344fa8a0507be168c37284d50f861f0430d861d0c9a2d0432881530bae17c404785d10952230c4a08ac30091054e1ef883d05c62b0c47d4139829216b4351802382a6008c09c415387be309459f8a4d079638f47398b1f0c3620ec0a9846a829325cc4f24075807600d406986a309c63f8c03a89cf067226f44e086170c9e0fb45e18b8b1aee108421181ec80eb3f8c0a4833300ea27d20a4cfe302920e1419e83350c9e2f0c68a84970fb6108421184d70d9a175c0e28e6482933f8c0828e2d1fc61a8c478813994be1dac031404f8de6165c2f482c10462013c1c8857d1b4a3b5403e81dd0e19041647483cd13cd040e29f83e111f501d67168a128077022c01a80d30fd601d44e785a30076066c2fe89b90dce0414502894f09aa19343878107019a26842508102820b168c19985970de63f8c509861717162d3424989a10692141466e403b8b460ccc01d8a050dca19343878b41020e19440828a130c2e2e0468580d503c204341094105940a1354107816d134226e4066c267008e08e46d086d88077168c1998fe31426185c01d83331fc6284c30b86f30b2e337408685ed0af620d203ac08b006a034c03a833912e603344df4075811600d403a82f9020a04e44b988ed079a27da09cc0d30bfa10f41ce822b086217f40ec87eb0e7e06ac0a481d716a1041601a8075011606cc17c80d3020a070c09c41b3806a01d404580d302da034c21e839d036608ae0db81570c9e0b2a0d9c73f0efa06ac0d98e7b0e3a192c76c851b126905b63f5818b02da0c64780822d0c7e077c3d0822a845b062c3b0807d044a09ca115c3190dea062c3f580130816163c622840c841f1fac25041d78b2a121c17584f683871df40d9873f0e3a0bac28d84f683671df43f5801303a20c440d987610475041658a86170b3a16e401283a880eb1fac045839d006a034c2cb86f31fc604141c283350c9e070c39f843b0b0611540cd82a10ed21b9c6d38d9b0ff2132c03a83490c26124c10183b88387034c3278fe3066a16741c283d306a6070c15086e7153e307c26c84d708ba02cc3f141c38fd6062c2c183191e020c8c3b0410581a6022c01a80cd819a10c406985fd03b21bcc3f5839d020a392476083c70e4e11cc22a831719523014580822b09621b2a082cfe30fd610f4105864f0e7e2e1c22a40cd8de610ec7f184e30fd6033476087270536297a066c43d073a2c54105408b841e0334082808b033600d40e181d7070a0ce419e83a1064a251c5aa82ff07ea258c44681e9029624da0ebc1c3020a00d406986a303ae23844de841f159a33a430d822d07a1075e00181c3820a00d417680d31fc6075a082c0cd006a070c47083391376041410689c084a70f5c1ec88fa841b185c1f68bc31a2a0a0c3e1410581a63f8c08241c38116))) (q (ReplayFast.packedGroup 6 0x327410b843f109e003c0f380a10e5200c42f88c5110ae0f643e18613030205dc0be9069006a263c0918109018a1edc2ea8287076607bc57940c58d221ee474d81f30fa60ec436987d90bb100d620f8ce8801f00042d6801f0dbe1a447a58c9d042e10fc42789d1001e2fb42eb8c5111160f8c3e1861303022dec0be9069131a04a43aa825704a21ad46b68580803f007c15d8691066609e41c28035014f0cd420b80878f723a6c36f86911e960cb45a28dc512c60b5409782d8806b000400f82bb0d220ccc13c803505f2168c3278bc314be178c3dc83d3017e00cc1d587eb0c26021a01ac01f066602fc31487eb01c20f4c0b78056804700042f183ea803f00041c3801f1452276447c8023141208342cd8cc312c60afc15283d702f2288c4fc87c114422d5c39380351d2601f4126865d081900d63f589f90a421c742ab877d0c02131432f81d91882220a011c01f13b200d40008a2912e627ec2f1864f070e31cc47c87db00461da47c48a2317ae1fac5ab8b251db2021a01ac01f13b228a431489631a2a00c42d888ab014e00d451140af8bc600ca053c41b01de031201ac0010b5a0e1c0798e930f7e1f0429783d90c45007e005801f0d221b7c21f821701d600d46c68a131d361ee46738cc3065a11ac35e8aa101ca22440d38c5b015e236a01ac00101d61b7c1c380b1146203d451b8001070e31cc3f58b57025a2f5c4d084f50c9a00d41d680a6806b000409689a10fd60c6418b89b91db2021c01a8a0481eb00041c380b1146228dc070c0010c521994126838718e62f5c74980010c620382075c6df0d22085c21f801f193a03ac07a8a0d1f5e330c15f40f580021b7c3488217109e079c0508767070e02a43f58b5706320c5c38980f501f3330c0188c5081eb079c36f884f0d22085c05087290e4e3d2c64e89ab006220342f8817107b2215c03e87c30a4205dc2ab871d09261da46cd82d9050d03ae00086df087e079c4278691042e02843b387271e9632741c3862920d2199407780f3133600c440683d90f8606040be8123020e04241b580eb1ffe148404d40f380021d9c3148665070e02a474983110a42004c32f829e81df106c12687df0c961c52075c2351c7e2f940f287d2803f00041c389dd11ca278c34886df0162085c4ed8c9d1e9603ac7d2801f13a903ae0008387087a31cc5eb812d131a04cc3148665049a3a4c070c52111122ac41ac40db8f0e27e206bc00b1c921a9c72340c59c422882057c59d0c2e391c74d80d907c902a60008b570fd60e1c1d687270ece029e3be87ac81431b7c34882170f7e1f0477583d912aa126c2358555034d018e000822304323b64539402380460f3c5668b8f083e1114223861d0c3639fc25487f4804700040f389eb0066288a007c8e513c6019c4ec400b866200060078a33001e28dc00780bf001e0004492800b0046003c000890113de28341ef8d1507da068459f400b801e02fc00789c90b5a028400084cd00161a8c007890100c61dac3ed864f05990286007800113dd02661f88c30812b18ac3a4852111c6249a045c62b0e920ffa041c64b0391000600780011465016621384e480ab266c32285a30c9e13d456d81691041007e68782be80073f2c3cf4001801e02fc21e800f1392000424689b30226002c1ce8003133628dc0ab8d151456029c0078a371a2a10b41ce89c9087a02845068faf169e3a3c309801f009f252c3328012803f0e741688e4510423afa001c00f139200042468113073a002c4d98901087a07840018a0d079a28dc0ab8a2b063a0fcc1f88ca511c62522001c00f1392123400585e503c215fc18e4001801e272421e808306f2266c00080591e0627fc00189dd146e34544b98161013228aa000c00f1392020c1bc899b1202000451f8a230b5a17944198003145627742168a37003e01540ea82070c96013a041c249001e24044e4843d00161a8c00189dd0116266c0548b1501c20f3456b8a371f5e2d3c68a83ed16b2184c05780950dca13540414095894e02544478129108639c2057c47909ae2a4c2ee864b020e115c12081508153003c51b800f0116266c4e48003001610f468a80a1014f04cc3bb8a5e8143003c4ee843d0c520e6c4a58f0313fe32841748a81145619940e88013040e0b4432588210fbd022e007808b146d02661cc81e110121d2c65289f907e603aa045c08b022e003c4e4800313ba002c12480591f5e3c0c4ff8d1519420ba42ee80f5020e1ddc22081508117003c4e48003001617943508f0300ab27fc4ee843d085a0d3c325865712e605841038a2a809f18a484c87db0cca1da472280128063196421387de80472724007c02306da00c44e5804f133a0dd41b889b513e20c643f58055018a062c37a81970fd61d8420a81df049a003c23b40558062272c011804f133a0dc44f88375136a28ec51280551402287c011836d0fd60c641d689cb06961df400189df085a035c3a1823a80ab00044e58023133a0dc44f887eb06ea26d418c890506960db40578c0b0b06178c37c8055145a13ec19283d5011602a430986290322168c327841b04fd022e011836d0fd60c641d68144809f00c44e5834b0046013c6d789f1136a0264045814f141e24141a58003079a036c4ef408b81161bd439f86c311ee1b1407782251e49026601889cb0046013c6d789b51476) (q (ReplayFast.packedGroup 6 0x22340468e3d1ce616c445d80e301722e3c02f80610e71038e39f8bc505d9023600b801f0291005e00b8a37002e007c00786a3011a3d444ee80b913dd0236000800f003e005c1bb90970c96156431480e9053e182c2a2806f95e21a2a00bc01f001e038c00b89e313ea0f3c509890d00de28c434c8d8d1cca1f041958cc31282213445681a709ae35dc2ee81ad0cb6023468b8aa10db61b9c11e40c1883a39e2037c00113ea0f3c509890d0d461c0c590808b1b1a26e410f8a050f822b3438785410c42041c47d8e7f06020adc20d825917aa08d403789a0816b27e41b9807c802f000400f80170dca02d40c9816b025102d600b86e70dba038c00f800f011602d44d389a521022ec205ac0010116089c2458b13127e0f6c36583c702021f0c309892c802f0004071801f001e1a8c7a880171642022c05a811701d602e44b189e513ce345401884d518ce36f46878825011e174423580c3018221741eb87e101e30ecc0fa87c081d7007c4e884c91f4a27545f68e731c6a195c5fd80d38ad63bfc683401781c6007c00786a301d6419c68a876b0d322144710865912861fe417085b1002e343c44c88eb0a221c42045c0010b2e1bcc39f808b1ae619c422886c5096201f411080f10cfa055400982e701a504a652d8bb113c903ae82b89db13da23f4075412395061f0a071c001001e1564314906901c628144d086e509aa26044dc8047060e13ac066855f0aba369a071c0010c5241a400785591302007c00786a3043e02d67fd80b512c602e44d3898f13ca345401884d504cd02e620f80ea816b27444d2898d13a62fb4739804709aa029e68a81a4803f007c05f801f014e003c199812f05f1029e00f80bf0002003c00f810516ae04bc089830512f6105c01f401f803e28dc00080a7003e04a4509859d0c2e003c0c389b90dce24340978a0517162e0426a84951876193460e8c670ca202e406680e2814f007c51b8001003e003c08280f516ae044c6c68a0512f600fe3158bca803f02d401f801f001e029c7a8820d1419029e000838718e625ec03d80410a9d01e63158079014d02d6000803f003e003c1c38123016a01e403b84030c5e2dfc72c8e230f0203c409e8529111104f61da9098816b0004007801f007e25ec315813d0782029e0538521016a32947ff40b5813e197405a85fa827b18ac091808b0b223b0c09e87270a96024400085fb161204046038e58827b00042c884bb011618ac0918f350aae146428e84e102720d2436e80b71d863eec2138f51136628ac6cd82d4827300041138836824700042d6855901d2048c4bd852f097e3fec08a87270f7e1f041eb8954822b000448a828b0d9100fe00f800f022a04a400087eb030e0e1c5ab812f013a087c01f409d800201e403b81df0806065201fc001025e2d5c1c387eb0ec225ec01f8551181a192c3ed87690f4e1afc1ac835501aa067c7238117021a27da01fc00112f61d847a8812f16ae061c3518f35007e0fec04e8613061d02762d18c0d0aae192c28487db0bee185c52a403f8a5e1c0c01f86130f86094c3df403f80022d5c1c38c0d0aae147c2bb824d0bda027401f83a4825f00045ab8387030e1bcc0798051025e01e420187191d2612c412684db0a0104be000818701e601443798b570fd61d844bd84550e7a12ec18885011ae624f2094c00f003300043f5838716ae31cc3b0897b097e18ec79a85cd0aae025c28b86c9049a0d44238846f03b2006207ac11301e9048e000862903be100c07e81990b9a06c40ae41158002003c3f58b57020a044c3b0897b01ea18ac606864b0cba197c3ed824d00261da418882f705e60bea089c0010fd60e1c03c81df0c5e3a4c49c824c81eb00040c380f300a203d43798b570fd61d844bd873d08aa18ac25d83110832155c2ba8784820b00045ab838718e618a43b0897b097e3cd42ab8a450b9903d600083870de62b3c3388d7310d201f42588f1d08c503ce00083870de6241a062ce49078e0312053c07b194a148476b401f801610f4007801f13aa0fb40538ec104ba3922053c01f13aa0fb44ee800113aa343c21e8187014e2694152815713f2276c12384c90c962d5c606401f9a2a03cc00f82ec81e7000407985590c52274c83484d505d226344ee8001030e03344d240f380021b9c4d2818713b903be00080c591ce3962053c00b0002239421e83e90f821a8c0c388fb02ae269200fcfe313b9003e00f800f070a09e419982bb067a1a4405f8cbf17620af4325876907a6029c022c0010c520a7c294852106823b6c3a28cf1012d003e00f800f121a278c51489f50d221b7c1e78acd12762e3c5b68217008a36345098e9b0c422a840ed846b117e13cc11f4045801e28a400f86df0d22085c4f189f5079e2db40bd8acd1276243402280710b46193430e88c30f723a6c279846b065a17ca022c0010b5a278c4fa8b8f0e4e28dc34882171276184c486869f20d219940b88ce9030205f45bd89a1083604a409182fd008a041c0628a0509aa011c57989b9046a2af2062c00120d2008c2cb85e300823dec68284990f1a0f9a007c01f001e3db447c89d913d600d4062902a81d72b3401a80c5971e3884050ce7f0a8223ea007c01f0d221b7c21f8217193a003c050803118a2330c01a89e6814327447d289d51c6a2fb45fd400f8002007c36f86911e96) (ReplayFast.packedGroup 6 0x10418a826e809b0cf41be82a08067003c1b680330666013419b8381054202bc182897300020c643f583ad16ae044c02b80db8efa2f5c3d640af800200cc007804d066e0e04150818705761a4436f8319066609e41c2836d0fd60eb42c18c0b0e4e1da43be8353011a0cd420b82810d220276057865714da0272057c6910bb2136426b809d8f721ac4388832d06561ec2046c0af00010136019800f06da09e40268305066625cc044404d8002045c1c280f305761a440968cdd0406022419a84170c96184c430800b0f722e04312832d065620a2021c0010bce11ea019c08d0066003c0218153009a02742d181550702193c59c409d808600cc026800f02a6023400c80db0285013600780330086054c028808d06da04bc778801d087e005c1c089af03ce269200ec00116ae178c00e8ed90c7610047498fa91cb2093410e85c30626025a00ec0010fd635fc011801d18c619cc78e8fb91cb1010e0008b57011a00cc3f5800f06da045c09681e10086013404e876112f605545028a1310e2154436480ef06a2334410d41559ea20d94169404d80e601344fb864f0219010e000808d025a168c0f080330fd6003c1b68a7701e6080c3258613008624344f18a2914261a44430815502ae14bc3e283d7101d055e00081e1093e03dc10d810717790556101861303c21fac53b864b0e6a1ccc407414b840607843f58a77189e0eb460d801300d615c2021c001025a080c0798ef103c21fac53b864b001e052c1b68727008605442a485790fb50546000812d1e3a3a4c24f824d01ee2b644bf835c811b0004019800f06da2d5c089808902a6023410f815501ca05443b0897b1f6618ac3b48091181905460008b570fd61bfc054815082ab003c1b680890032050c00c843f0b5a0db404480e108b63df44a681730f810236007803306da02240a9812f028203940468143935e0e044cb40e58002022408987eb06220c5c09b89f900fa220c05084610026146459785fa811b002c7788141087e1fac007836d01520eb43df87c10c26060c1e3814f08de155430f841b086609343ee813708fe3df40469081042e1ee474d8381065a03920a0c0010c52178c01185c50b9212e47dc408980022d5c3f581e1189e04dc345862b13f23c7418b8088826f19741bd40db8dbe0bb421f81e6806700040c38319001e02a406d81410286278c0198ec1142500ce000818714522d5c1b6803318e6178c5028ea1000226840c38a290b460c643b48fb317ae28c43b6876f09aa1a443dc8137065601742ee41438002061c18c80a90fd61f041e3870908362f0a0a0c00101b6061c18c80a9021e04b4774814b145228145ef8a1281b700040c383190152050c514815501b629c454240db8002003c1b6858301b600040a18319030e02a40898b57029a003c1b6814082ab0004007836d02aa0c643f583ad0c5200cc04d84430cde003c1b686df1dd62a3c24982010b9a09bc7eb8243132a17ea0a0c00114521b7c5428493028202c451841438002003c1b68187063202a45ab87eb028605743df87c10c260f1c60681570e1105763f58c0b0b061da40ae8bb30321057600085830fd605342a58c070e12185412641518f820f1c0a8414d822605320abc65d0499050e000800f06da05540c38319015216b40a1809b1dd214bc21f87bf0f8225541eb82b50e0e27620aac0010632078446f84430c563c720a9c9b9070226820a8c7af1d1611ba0a7c43f182a05ca0a6c8cd0001052e21f87bf1d8218744ea81d3141105164698c508287000404d8631063212e42e6814506a209bc1208143012d0516000809b0c6212e42e68a1702871474444414197ae09b209ec6f317f904a62c6877b0f55048e2cd82be818b00040628a0c81d700046718481036a1732071c9b90de22812060ca7118b901ce5098a7100e502ee08086788173000476c897100f902863f581d90cbe220a046c00113b626944ec86ed0161020608b806192020d94506405f8caa0cd200fc4d50c9a007a01acf4f0001007e27a80cc802f0d944c9400f802e02fc00780170666007c15e400f802e0ccc00f83a104f2003c01a8001066a0cf4199805f05421b9c710896317622b8c1a98769076e270c38e85210062022c18283a30982319c1338f35016e209202fc001067a2c841e98bb0806b005c199801f074209e400780010666260415086e71c42258c5718353076e2f1418283a3006203a41338336802f005c51b8017003e003c35189ef13ba240405c4017802e007c007803513c627d41e7805f1c92284a02fc001079e2434351898113721b9c566861b0c3a2e3c0748fe31342281402380c100b223ec254883d059e17c202cc301056e097a01ac017003e003c02f805900c200d4007801f002e017c02c808100c300044e888e913da113c18786e70246269a02cc00100be005c007898100c2023401ac41f006a2e3c566888d1c4201644b18e7f0a82384a046c01711ca07f44ed89a500761b9c398872f18ea0992030c00f1fc6023202fc017003e003c351870300be0184040841f079e00d47248b8f159a23c40504081802e23944ea86170b3a1f0c3df83e107c6223471e8e7304ca15ac5e8853f107202ec0a6406193a223a44f3844f0b3a1f0c3df83d707b223ec5e8888d00b2258c0a583a70102175a02fc00f0e7e1c0c00b86a3178a)))) (q (q (ReplayFast.packedGroup 6 0xe7420b8e730d222b6c5a285d10bae37143dc8803009602f40608e6b0186209205ec00b066a0e141548b8b017a126c229881d03d6096a060ce730be221b442b800f073a184c31384b5030605f41a983d30896366c54488a6810f000400a8093066603ec043894f0bca01cc000838b027e041c73540878156003a039c0010c5241a200ac0150126021c05d8073023602ee000800f01f617945b9856312fe0b241e38e1d1db2173c6cb85530e46043a043c0010716024c00a836f0086003c04380bb14e2284c6c680c10b6e184c25a40bb9ea2003c07c8613096a1d9c3e081830176187c062800100160f1c007839d0aaa39a410082b506ba0fa406a8de313fa358c5a288b081f304640074015802a024c08b800f015603e408dcef10086045c05c853906ca1f0c5e189e714120f8421183e318a102e630b844f0c3623c44d58a091a9a31e413240ab80022dcc2b182c907f202e200ac00f0156024c0218ef1087e045451489b913ea284c6c68e3502361a446a6806909d22a8444c885d023e06340e3865d0029047e5148d4d0d22003c1ce8767146231743598c75174608147c14115801e045408cc7c3129a0f1c0c68a6700c10456778843f001e184c25a87670f82060c05d861f022a01ee7be89eb14420f8403d411580163bc43b387c11efa10fc007839d042e04941f44087800203ec007838b0ac624cc1e38087021f1d9c3e040ab800203ec2f381350b9618d431884af00fa3e8c10e81670d51024e049810f066603c400080ab066a167432783c8821f00040498117015603c407c80010156045c0aa40f9921a0d94509409381260ccc078800f014a015a078c48b000103164f58a2113f62fb41f0859b09a222c205dc8c71412049c0b940a5800208bc0c689f9005e013c29089608127000400780ab0492122c77480930182002c3b387c1129a060c7be8f9b029e339c359821716961554108830d13f9024e000822f031a19f40e34087800206340434091800208645734087853225bc70e8743142901ee7a5863880c3003c0c683bf083610e43ef80130c96005202dc61300b5010e000800f07de010c7b48b748087000403d8061008602fa030c0010086003c26e811700c200040058043021e3d8400784dd162a10f41ce80870ece25347e788c70c42187c1f482b51ced021e00781e10002389c315800107de25b4027407b96ea003a021c001001e2dd4000800f07de0e5446f40318dbe2822010c001014a1f02007c00f0042010c01889ef06fa26ca018c00f008600c40108a4a80630004021802100ee00c4113893f07b601e606a85030d9100c6018807781560002021c021001e01ec0438021017e008451b809300ee010c05d8591022e00844808a0d06ca01e43158ec301222c2203bc00112f601dc7c34093808600c601089dd141a3d44018404380f6003c0218021010f266c1c089b2808701ec007836d0086253c00081e1012501ee01080bf0002021c03d893f01aa2c4c78e8021017612ec09c854b00d622247238a0c817700840628079081d021e000807b16263c7420183c700420f1425f81150e4e1f0405f407b8042277451f807b141a10fc018c59b00620ccc15d8691010d00c66878a37147e10fc0188145144502c600086650a4e18bc31580bb0bb501ee01080bf004228dc0008021147e026c31d800f06da31cc03d80410df6277405880530d02227421f85ad13fe03c47618f7d07763e6c3c78fcf14be05ca078c9730002026c31d8521053e158409b866f11ad02c6000800b049210f408b80ab0706283443b8a371ac600c44b1808e806700040f08e9300fa200407b821a804300cc00780210526295c058804d0002003c149836d01f203c436e821f0dce2b3c6c78869134e269403e80f703ba086c490813d0e4e2e3a078c00f052603e408b8f511a2a03c41be8e73135604641b2811f135103c60078d151ea20a4c07c811713a2279c4d3896300620d942cd8d0f011e15ac2f8885d1072047c4f284d518ce12740d288251a8a12a412a832d07ae03c436b411f80021bcc2cb85e910d2022c6c7906700fa192c41340f99ea2003c68a80f906fa2fb473989a5135626bc2f88b8f1a1e076a07ccd1513a227ac4f388d312c600c44278d0f123102c600080fb0ac62dcc1648f2480430004019800f06da09240108333067a0dfc19b80ab091600d419a830507460aec7748d1505d232bc3488004804300cc007836d0042047c07780f90dbe00d405840f9801e0db401a8f51001e050c1bf89d113d6279c46980f882873d444c6898f132e264c4698142823f000401082490066003c1b68117091600d4774811f145228146c68a1309aa319c3488b4115420b8c22f411f9ea2047c7398157141227ec6b1811882af39cc3488f4b02ae04665f6811882af3e347a889f70287343c092cbed18a1047e4f2800b13a227ac4f38691152213b44698cc31ca6314449486b9001207a43ef81a9102100860008033001e02ac4c0802101e71b7c058c99706fe27aa010c001001e00cc05580ef130202c421f802106fe27440f389ea81630004007836d130202ac1248629015e02c453040ef880e27d2058c00f01620dfc739898d00620492058c001001e0db44e889eb131e258c01880b11a2a135475081a50c1a1da408f8cbd008902be00080ab0bc60fac47982410432) (q (ReplayFast.packedGroup 6 0x58c1e183bf12fe0d7c09c4017801e0024005c119180225fc0cb40038b3a185c007839d00421f0c2db83e307c200a472387bf0a7e01a42a688991072389423e8002801300247be87670132002c12480150f8210fc4a680710306026c30b861f07c201a444c801700f6019c358849b0d66183413881e90309005e6c680171451019e04c80090ece002c3e08249087e01c404d894d0c3e019c03d40178d6602ec3dc40098016002450680370c2e005a01bca0d1a1e166c21f800f073a1efc3e18a3704ea05a45f68adb0349005e007809100fe184c14a864b009e2e4421b824317e9002604c800b087e1c0c12480710086005421f800f073a02042d186171c8e392400b8e3507c216dc3df80d90a7e00dc47d80690a9a002461d86a5113220e43cf8565013d01c600a899313ce284c0388a08813f144c06340998016003c21e8b150132026e7be8767001e0e743e0843f129a188430f80768133003c031801500162c5421e8021009e04dc4fc80b103a20262010c61700421efa03bc17b042e0aac5148a211f123a1a031c42f052e0682010c59d0c2e003c1ce87c30b6e0ae4014853f01ad002e00580631efa01fc03b8021144501de0318f7d0016003c03f8177010e00847cd8a2880c700ac005806306ee1efc3e08613078e0054007807f0122067c092802301fa071c03e84b30a3e124426f809f18ca1624762868a80c7003c0bc800b00fe3b643e083c7024a03f40e38bd700fa12cc28f897880ab10b40dd402b801e03040ab80ff023200542168afb002200ac130846f08da1a0c031404d9efa28a45108f89049d002e1248015001e0e74026800b133624045118a3700aa01c61bf8066801701343b38015001e05e4005836d00ee03bc040837f0c9e04340438a608017013403b8081087e1d9c00781790e0616b41248015073a026c51489a10b461cd4399869100e2193427a87b9118606742798ce903b6134c00585f11116129426a82e2813701fc124806712e627ec043ced9015d020600a800f073a27d44c789eb111a01e6489813280ef0c64054404d8ece1c9c1248015001e010c5118a37009a292c480806713dd013608c80c1035a026c0c581a30c62071c3338dcf02ca12cc6324043814a003a00ac015017e01dc040800f009a07143158095008600541bb80ab00f228dc0438ec30fb617a42c881f6809b01e40268043002a01dc50687c11c0e166c7a88a3713de288c6b18b4507c2203203bc0e9015601da05dc1eb030902ae03c804d0086005451b89ef12021f041e383e107c607045f68c51144501e600a812b147d01360558081001e01340e280790e4e0054021862b06ee28dc04385e90976164400085570d0a147430380ed019102ae074804c80f3013439380150356038c03c816e80ef003c05580ba809b075c03b801507761c9c0078a370102193c07d87db0ed225dc026815483af010c00a8073141a28dc7a889ef1ac638d45f681a594461cd44064077802a01dc50683bb0e4e020400781d70c2618ac4fc8b8102c603540d241d78122013c14a8a67052e181c391412b9e0604ac6a34081802a02020eac6310c6a05ac083807c8017002c17240019e6a00020e9c7130001073e5898000838f285c00041c586c600020e1cb21000107067b48000837f119c00041bb8e120002095c12b000106de1f580008347068c00041b5948200020d9cb57000106c65ba800081d303a4000412d825a00020d6c965000106ae4c280008353338c00041a792f600020d2ca5d000106867088000833f3654000419b9cb200020ccc1b1000100e601c800081ff03fc00041979f4e00020cac6710001025e04b800081db03b4000419392fa00020c7c9150001026e04d8000831712b400041878f0e00020c2c00b042105f649f800082f7002c1f44179845e00020bbc413000105d6591800082df2d1c000416d930e00020b5cfa3000105a600587fc82c73874000416198d200020aece3300010566005832e82af31cc0004155926600020a7cab30001051658d800082872cac000413f870e000207ec0fd000103ee07d800081ef03dc000413986aa000209ac35b0001049e1ae8000824b0d5c000411f87ee000208dc3f9000104661f78000821f0d4400041078452000207cc2210001038e113800081bb086400040c18726000203fc389000101361c58000802b005403f8333009a0be200ac00100fe0ccc00780150096015c04a836280ff000400a811700fe2434060836501d2284a060c0150182013403f80e3140a26e400080731426003c1b1809514622e646338c75059e037203fc04d002a030410f80f9009a0054000800f022e0d8c3a981550ac60f1c717807e81f3013400a80c1010f000403980431ea2045c0078363012a031404387dd2076420471a837d11021ddc0914087836e0df421184211ea2034c71a808681a727dc52a8fad164d0316007839d02b103060008397006902f6000873f18a619c45e040938dce26aa043cd6301a6048a026c015001e012e000886906c50056049801505420e7c199808700960cd418284290576010c19e8117009a38f42268d631786193c73584211a622092026c33500860cf420b8a6b1a7202f2025c015010e010c15d8093009a0a84199839f009502f61c2800f0c2612d41a98b6b00da078a025c4e3066a010c19e8117001e) (ReplayFast.packedGroup 6 0x69c57d80f9019e18c428e86028013006451b8019141a0064001802313de1c0c0078009002a00dc4cd4009812a18a40b180088033007c01d801515aa16b400c8003005626845188d8d13ea38d454b8059008e159c021405998ea20f44dc83c7039d010e00780151342000c0e5810b016616ac2238caf18ce03541e384cb140a05f40cc81350de6165c46483490962059a015cad5001e0e740158043009b2b7471a86991c423d2c2118046808738d400a8ad500061a8c4cc8e731a2a166c1f68b45057e17441f08d07110e1f0439381431362019c02c8121023a16ec65784d7094d00ae07389ec803f00ac00181c30076003c034801f0c2e1bcc7428d8a805700ec56a802b1c6a010c30b8e491d82223471e8d8b057239cc2e8853f08d5010e001873f001e314c03083c702c6016c3e1402b8076006400180430056022a023c5d10be225043df87c10c3e208a01dc01900060054007804d0076284c47889e714aa3eb450580d31ce621445408d1517da297c3fc86f3007208d426585970b6201444d585011132114c2588b5f016e09ec07c81fe8077003c001804f009a006400a806500c63f8c062805f1ff62ffc739830b008e1dac01d4065801e000c027804d002a26844dc8a31152e3f8c50284d5060e0332031c00f0006013c0268019002a3f8c062805f001e0e74739830b008e302434c8851150238843b5864b1e9608dc3f781c910ae21ac39884d7050a2d7a023c9fd008e135417480a680bf26647cc8990809f038c37a814312d21d8407e816a807739cc475803a809b0064001804d0e7e00540078a131326279c7398d15009e01a2026c0030e7e070c00c800f178a010c034801f111a39cc026804f801e0e7452f8bc31cd6168c32787690212359c2ff404d802a25cc4c84043801e27d40a48068803300642d68041801e046400a82b1033500ae00a8ffb001e0e7430b859d1c920d943df8d8b1ad614fc0b44019801e000c21e814f00560064032403d83aa1732015c0030047003c0a78017801e018c08c8015032e04fc2168afb03f200441b540078b3a123a001c0030666005c19e8007066a005419b802306a62b7415d8b6b08120e14007839d02760f4c4288f4b181238843f781af10ae00ac0368d9b0f360b6c39080df114e29ec2f785b88057000c0038017067a008c20483331e960d4c56e8c091c4206bc047885302761fbc435885107a607c402f82a68047000c05f8003000e0cd400b833d0576003c0348af70b3a0ccc71e87030d22244c7a585b10f722264007839d178604c47354017802e000c05f4017800e1fac007811900aa005a003c003017e001c011800306660f4c52f40238006001c20483530576003c1ce833307a61f6c7b1891302763d2c71081af0079002e00581190c5200b40d681bb02ce148c0e84007800e000c19987030576003c1ce869100560cf44898f4b1c7a17c42b5886b00460a842d1864f178639ac3dc80c302b221142ff82050a621012011c0070666003c0bc8ed9015a193c6ac80228057003c015800a805b0bc409b860a804f0ddc0374017802a003c57d8c01027e04044bf8126801319943ff804e800f003c02180208007003c1ce80030ece3df40038a231f9e1efc0c1843f042e1ac449d817b08d6224451b8ec3213200b443d8a7f1455001e0018767001201040038017087a01c43df401780ee0102003c04100063df43b38009002a003c1ce85ad00f2013400b87bf0f821acc30d861d078e0f84100802709a604d4358888b01aa00b44dc89a11462081463a85a90606112400380c31e52129203cc041087a01de0018f7d0ece003c1ce87c1087e253430d861d00ed01060018f7d0ece002400a804100f20a4c00b87bf0f820f840c1843f0102284c4dc89a1150a28c46c6861f18ea16d455084a90b5617c2040c0790012010408a40798012000c020843d01360196007839d0416284a020c0031efa1d9c2d687bf0f8210fc0b980299efa1d9c5148a211f12020c604401793d610fc7be8767001e0e743df87c1042e24ec0c1817a800700a400a800313361c0c00b89ef146e00de27a85a3001e0e743228e6b0c9e307c56d842102122bbc14785ff10d6144c032861b14f900a60018029141a00dc4f78a37087e343c7398a231f1a048a01bc0030052003c03180370c26013a014c003146e000c0048015001e002c4f78bed087e0a4c314804f052e0b4468a85d11446213c7c6802908ca11aa014c5ad002a266c007884f1f1a1a7c0688171039a33a40c0841b0eaa0ef44ff811f0081000e3818009002a00a403d85a30102000c03c88f1132628244d5843d109e01c45244081802a002450989b9145224344d081530c2e2e2c5c086910946126c06f80d905be1acc2e985670c9a076c2f84079802a003c1ce80031326284c5048c151e9601e203dc00f00d3063425a806913f101c605c88a480d3047c5694029801e005c0048021002a0a4c040843f00a201c43df87c30e4e0ae41e383e300d200a476c8291063d01a600a801f00d200b429f853b12b501c600780170012008400a8293010210fc02886130c3601a42f18597036e00a414c874317ae058c585890f0f2e1a3a034c01f1ce609947c6897313f5019e15982b717a9007e00a89b91342007c502402d9c7a3142014c5e30b2e06dc4bb877d0372164a010c02d031a))) (q (q (ReplayFast.packedGroup 6 0x12f4004803c801b01a4005c0031476277c00589f104d2000c4ef800b13e2004400680050e7e28ec38e89c30a42022c8028cbf0352000432580b48023000c51d89df001627c45d8800f800628ec00287691f161cfc0e1871d178a26d42908a0101d61ba426a849300e62f344ce400b8016000c507859b000a044c07a81b3034e00fc500400b820a0016002800b000628ec52f8003144a28ec4f880071f1a1dd43bb800f0f7e1f0c1f18012801f001c007861d0c3612a40084013800e003c0ed801197da17c2002c0031476002c00889f1000a01a45168bed1a2a004c56e85f08027000c0038a0f00262534003800f0c3e18842544013800e000c4f88f8d144900460018005144a28ec0088021145a032c00380031f16051c5168691039100460018005144a28ec03486291f16000c03f80af1d422802002c003001627c451d89df083e2f0c0018005136a002c4f889df001a289451d8011002a283a008c00313e2277c22c8003000e003c37186911476339c63c8d4d0c4212a400d86590cae17c2002c003000e002c00b8005003227c44ef800d0036192c00f80530bd600443098acc802301fc33286030c1614a4578801106d200747028012803f000c00f861308b1007e37c859700fe1994301860b0a520404008801d0026382c5eb81890249007603f81bd0b661e9200dc003197e28ea00cc0070006283c4f88db313bd00160018017141e28ec00589f113be000c2cd8117049228940788a010dc2135468a8cbf0cb2000c5128691000a177200bc003001627c44ef8a3b083e2f0c001800b13e2277c0068a3b002b32fc32582690089003600190591475002e3f5800b001a005408c813f085a06c46008afb08de11c44bf8101037d003608c87eb00a9002e001800b1476277c00a8a0f002e26d43278b991402006c00680031476193c51286e3141e16744ce88610032176426c8c791cd6366c02e4019800628ec3278a2510c2167434887750eee1ee4195805d1cd5003609f85970fd6311c0a58cdd001a006200dc003001e001c5128a0f0b3a185c3488a3b145a051c7c587fa803304fc00c877d0ef61e2c088843500660dac2a48d010e45006609f87eb00322f5c0c8806b01ee093409385770e49006609f81510a921c7200bc003001e001c0058015141e167430b89df0fd628943488a3b01820c643278b99140202a41d68c0b0ed21df43fd8a2c802b000c0058a3b0b46193c00a8003025a014409f801d12b90056001800b1476000c04688ce8017002c00a8119027e2bec044810102490056007800313be002c5078a250d2228ec00a8a2d028e3e2c00b89b50dc6166c04e4017800604fc0448a251d4228042c18017029a152c00c8dff002200ba00cc1370c05005e2c1813f030e27e200ac13f011206cc08987eb03a6028407280da80171fac00580031476000c51281411402038450f400f80062412003c34b0007001c001800f002a1b9c37280bf054200e41824015802a001c0018d471e06003c00b8163039d005e00186dd097606d200ac01f002e001c35180030046087c049834d002a167430b801b004e16e43e1802507c60062013cecf0005006e00186dd001e065439f8869027a314c362831b02c601f407c812902b6004c21c83be802b007c0118017004e01ec00780030126087c00387c30f7e0f1c393813d0036000c36e8015001e035408085bf1192124c3634027801e000c10f80070c2601a40148027026a0664464815f02ce1d8409e40278b2e005402880030dba003c0b1811f004e1d4c6d280f9027a37c43368456805300540078101005a043c01340238046001a013c0030dba003c08f811b00e9008e00186dd0325007e00b80408037066409a8167020e0d8200bc0070006005c78183c51a8d005e0038003001e013c7f1821e801303f43b0818e800f007c00b8003003600240188a3f002a008c7fd80070ece1f042cd8d63168a1b7c51089eb07c222c2003c0151ff6000c007870300d2185c1b28d8b1c923b04003853f0d560ae447d4023851a000a00fc01b0012010200dc0030dbe0aea004c003001e3bc403f80090ece1f041e3812501fa05b406e80971192230400d86df0051005e001801501e500260018a3f1de23ba4007817900fe021a001c009017e00241998003002e007c1e98a5f00120ccc001801700820cf419a8015066e007c1a98e21084639cc34c8f4b011e214c6048a810fde21ac265885107a60e14153841700ae09246cd86f30b2e0b541a480d91999007e1998041001e070c0348a5f05f21da437985970179005e00480bf002e002419980031fc60be200bc00f0006002419980691fc6015a004c017001200540208a4b00060db400a80350525005e0048003002e0db40018015001e0a4c07181cf02ba0f1c25f8b06802f003c1b680150232053c0a2842d15f6300400b801105de07ea00cc01f0032282a00fc2330686250477c40198c2e392476081031b15002600c8009003e28dc56a85ad008227bc0268a2a803f006451b80030046002456a8019001e0e7400f888d0c2e39247608e470c8a362c15c817f0a7e204c0bd401f93de39cc71a800f15aa000c0918095054a0f840b1807d0f82057c6b88e7e8013006451b8019001228340018015001e4264761864b14be007c31485590c16180c2a28026803f04640b0819b032e) (ReplayFast.packedGroup 2 0x2802004c0030002012400240018006001451d800b00d228b47c586990002280400484111369002637a81928003000c002800b001201a451d8f8b0072012c0008bb302c60efc0af810102ea01f2000c5970de61d4c31584bb027a00041a48c6308ad0026001800b000a013c4da800f001a28b434c89ad0de6)) (q (ReplayFast.packedGroup 1 0x40038009141e003432790ab0006002c0e186f30b2e021405e40078006001c00089df0012283c30b8fe9001b000c0008005147604bc467400b8146) (ReplayFast.packedGroup 0 0x8003146500060018a3b000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2458786 : (runProg 6 (evenMask 217) (s2458786,get4 s2458786 0) p2458786).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1.H2 := by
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
  have Z292 := (m.upC 6 0 [2, 14] (by decide))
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
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z535 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z572 := (m.upC 11 1 [15, 27, 43] (by decide))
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
  have Z605 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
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
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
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
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z959 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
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
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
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
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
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
  have Z1355 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1357 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1358 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1366 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1368 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1396 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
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
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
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
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1717 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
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
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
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
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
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
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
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
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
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
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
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
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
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
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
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
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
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
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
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
  intro h43 h44 h51 h56 h58 h59 h61 h64 h91 h112 h122 h123 h125 h188
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u27 := (R u91 Z1322 91)
  have u107 := (R u43 Z2170 43)
  have u48 := (R u112 Z2435 112)
  have u115 := (R u51 Z2594 51)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u124 := (R u123 (R u121 (R u91 Z3029 91) 121) 123)
  have u127 := (R u123 (R u121 (R u91 Z3038 91) 121) 123)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u161 := (R Z3621 u205 205)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2458786 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3328,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z845,(R Z4110 u124 124),Z845,Z845⟩,Z1518,Z2304⟩,⟨⟨(R u7 Z286 7),Z3610,(R u7 Z286 7),(R u7 Z286 7)⟩,Z1019,(R u1 Z1650 1),(R u112 Z2479 112)⟩,⟨⟨Z469,(R Z3931 u56 56),Z469,Z469⟩,Z1174,Z1848,(R (R Z2698 u115 115) u124 124)⟩,⟨⟨(R u6 Z651 6),Z4011,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1395,Z2005,(R (R Z2854 u115 115) u127 127)⟩⟩,⟨⟨⟨Z35,Z3390,Z35,Z35⟩,⟨Z880,Z4148,Z880,Z880⟩,Z1543,Z2348⟩,⟨⟨(R u71 Z313 71),Z3696,(R u71 Z313 71),(R u71 Z313 71)⟩,(R Z1055 u69 69),Z1707,(R u57 Z2506 57)⟩,⟨⟨Z538,Z3947,Z538,Z538⟩,Z1214,Z1886,(R Z2750 u125 125)⟩,⟨⟨(R u7 Z694 7),(R Z4031 u127 127),(R u7 Z694 7),(R u7 Z694 7)⟩,Z1430,(R u57 Z2074 57),Z2902⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3472,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u91 Z926 91),Z1595,(R u112 Z2369 112)⟩,⟨⟨(R u1 Z379 1),Z3823,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u70 Z1093 70),Z1741,Z2586⟩,⟨⟨Z578,(R Z3971 u56 56),Z578,Z578⟩,Z1286,(R u6 Z1925 6),Z2781⟩,⟨⟨(R u71 Z729 71),Z4052,(R u71 Z729 71),(R u71 Z729 71)⟩,(R Z1478 u125 125),Z2158,(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190)⟩⟩,⟨⟨⟨(R u6 Z260 6),Z3546,(R u6 Z260 6),(R u6 Z260 6)⟩,Z978,Z1627,(R (R Z2434 u107 107) u127 127)⟩,⟨⟨Z437,Z3907,Z437,Z437⟩,(R u7 Z1127 7),(R (R Z1798 u107 107) u115 115),(R u51 Z2650 51)⟩,⟨⟨Z618,Z3989,Z618,Z618⟩,(R u123 (R u91 Z1357 91) 123),(R u7 Z1973 7),Z2801⟩,⟨⟨(R u112 Z784 112),Z4088,(R u112 Z784 112),(R u112 Z784 112)⟩,Z1496,(R (R (R u43 Z2196 43) u59 59) u171 171),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3359,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z856,Z4116,Z856,Z856⟩,Z1523,(R (R Z2323 u105 105) u125 125)⟩,⟨⟨(R u7 Z295 7),Z3633,(R u7 Z295 7),(R u7 Z295 7)⟩,Z1032,(R Z1661 u161 161),(R u112 Z2484 112)⟩,⟨⟨(R u43 Z478 43),Z3935,(R u43 Z478 43),(R u43 Z478 43)⟩,Z1191,Z1852,Z2706⟩,⟨⟨(R u70 Z667 70),Z4015,(R u70 Z667 70),(R u70 Z667 70)⟩,(R u91 Z1403 91),(R u112 Z2039 112),Z2888⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3417,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z889,(R Z4152 u127 127),Z889,Z889⟩,(R Z1555 u27 27),(R u112 Z2356 112)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3746,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u6 Z1063 6),Z1717,Z2551⟩,⟨⟨(R (R Z553 u44 44) u140 140),Z3953,(R (R Z553 u44 44) u140 140),(R (R Z553 u44 44) u140 140)⟩,(R u57 Z1226 57),Z1895,Z2758⟩,⟨⟨(R u7 Z701 7),Z4036,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1439,(R u57 Z2081 57),Z2907⟩⟩,⟨⟨⟨Z162,Z3491,Z162,Z162⟩,Z951,(R (R Z1612 u64 64) u160 160),Z2380⟩,⟨⟨(R u1 Z386 1),Z3868,(R u1 Z386 1),(R u1 Z386 1)⟩,(R u70 Z1100 70),Z1745,(R (R Z2592 u113 113) u122 122)⟩,⟨⟨Z596,Z3975,Z596,Z596⟩,(R (R Z1294 u58 58) u154 154),(R u70 Z1940 70),Z2785⟩,⟨⟨Z739,(R Z4059 u56 56),Z739,Z739⟩,Z1482,(R (R Z2166 u105 105) u122 122),Z3198⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3555,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,Z990,Z1632,(R u112 Z2465 112)⟩,⟨⟨Z446,Z3913,Z446,Z446⟩,(R u71 Z1142 71),(R (R Z1823 u44 44) u164 164),(R u51 Z2657 51)⟩,⟨⟨(R Z627 u69 69),Z3993,(R Z627 u69 69),(R Z627 u69 69)⟩,(R u123 (R u91 Z1368 91) 123),(R u7 Z1978 7),Z2806⟩,⟨⟨(R u1 Z798 1),Z4093,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1502,(R u112 Z2267 112),(R u112 Z3306 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3376,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z866,Z4121,Z866,Z866⟩,Z1529,(R (R Z2328 u105 105) u125 125)⟩,⟨⟨(R u71 Z301 71),Z3661,(R u71 Z301 71),(R u71 Z301 71)⟩,Z1039,(R (R Z1687 u105 105) u113 113),(R u57 (R u51 Z2490 51) 57)⟩,⟨⟨(R u91 Z506 91),Z3939,(R u91 Z506 91),(R u91 Z506 91)⟩,Z1198,(R Z1874 u5 5),(R (R Z2721 u61 61) u181 181)⟩,⟨⟨(R u70 Z674 70),Z4020,(R u70 Z674 70),(R u70 Z674 70)⟩,(R u91 Z1409 91),(R u112 Z2048 112),Z2892⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3427,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z896,(R Z4161 u127 127),Z896,Z896⟩,Z1563,Z2360⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3757,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u6 Z1071 6),Z1722,(R (R Z2562 u58 58) u178 178)⟩,⟨⟨Z564,Z3957,Z564,Z564⟩,Z1269,(R u6 Z1912 6),Z2762⟩,⟨⟨(R Z709 u143 143),Z4043,(R Z709 u143 143),(R Z709 u143 143)⟩,(R (R Z1452 u61 61) u157 157),Z2124,Z2911⟩⟩,⟨⟨⟨Z188,Z3501,Z188,Z188⟩,Z957,Z1616,(R u43 Z2395 43)⟩,⟨⟨(R u65 Z405 65),Z3899,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1110,(R u43 Z1751 43),(R u51 Z2613 51)⟩,⟨⟨(R Z604 u5 5),Z3979,(R Z604 u5 5),(R Z604 u5 5)⟩,Z1312,(R u70 Z1949 70),Z2790⟩,⟨⟨(R Z763 u48 48),Z4077,(R Z763 u48 48),(R Z763 u48 48)⟩,Z1486,(R u43 Z2181 43),(R (R Z3207 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3582,(R u70 Z274 70),(R u70 Z274 70)⟩,Z999,Z1636,(R u112 Z2469 112)⟩,⟨⟨Z453,Z3917,Z453,Z453⟩,(R u71 Z1150 71),Z1833,Z2667⟩,⟨⟨Z633,Z4001,Z633,Z633⟩,Z1387,(R u71 Z1993 71),Z2820⟩,⟨⟨(R u1 Z806 1),(R Z4099 u124 124),(R u1 Z806 1),(R u1 Z806 1)⟩,Z1509,Z2280,Z3318⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3384,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z873,(R Z4136 u56 56),Z873,Z873⟩,Z1533,Z2336⟩,⟨⟨(R u71 Z309 71),Z3670,(R u71 Z309 71),(R u71 Z309 71)⟩,Z1048,Z1698,(R u57 (R u51 Z2499 51) 57)⟩,⟨⟨Z529,Z3943,Z529,Z529⟩,Z1207,Z1880,Z2736⟩,⟨⟨Z682,Z4027,Z682,Z682⟩,Z1418,Z2060,Z2897⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3446,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u51 Z905 51),(R Z4165 u124 124),(R u51 Z905 51),(R u51 Z905 51)⟩,(R u91 Z1572 91),Z2365⟩,⟨⟨(R u1 Z370 1),Z3816,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u6 Z1077 6),Z1730,(R (R Z2567 u58 58) u178 178)⟩,⟨⟨Z574,Z3965,Z574,Z574⟩,Z1274,(R u6 Z1920 6),(R Z2776 u56 56)⟩,⟨⟨(R u71 Z721 71),(R Z4047 u127 127),(R u71 Z721 71),(R u71 Z721 71)⟩,Z1462,(R (R (R Z2140 u44 44) u58 58) u170 170),(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3521,(R u6 Z256 6),(R u6 Z256 6)⟩,(R Z973 u148 148),Z1622,(R u43 Z2401 43)⟩,⟨⟨Z425,Z3903,Z425,Z425⟩,(R u7 Z1120 7),(R u51 (R u43 Z1763 43) 51),(R (R (R u51 Z2619 51) u59 59) u179 179)⟩,⟨⟨Z610,Z3983,Z610,Z610⟩,(R (R Z1319 u89 89) u122 122),Z1958,Z2794⟩,⟨⟨(R u112 Z775 112),Z4083,(R u112 Z775 112),(R u112 Z775 112)⟩,Z1491,(R (R (R (R u43 Z2191 43) u44 44) u59 59) u171 171),Z3231⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3602,(R u70 Z278 70),(R u70 Z278 70)⟩,Z1003,Z1640,(R u112 Z2474 112)⟩,⟨⟨Z460,Z3925,Z460,Z460⟩,(R u71 Z1156 71),Z1841,Z2692⟩,⟨⟨(R u6 Z644 6),(R Z4007 u56 56),(R u6 Z644 6),(R u6 Z644 6)⟩,Z1391,(R u71 Z2000 71),(R Z2830 u56 56)⟩,⟨⟨(R u65 Z821 65),Z4104,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1513,(R (R Z2299 u61 61) u173 173),Z3322⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3351,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z847,Z4111,Z847,Z847⟩,Z1519,Z2306⟩,⟨⟨(R u7 Z287 7),Z3611,(R u7 Z287 7),(R u7 Z287 7)⟩,Z1022,(R u1 Z1653 1),(R u112 Z2480 112)⟩,⟨⟨Z472,(R Z3932 u56 56),Z472,Z472⟩,(R Z1186 u56 56),Z1849,Z2700⟩,⟨⟨(R u6 Z653 6),Z4012,(R u6 Z653 6),(R u6 Z653 6)⟩,(R Z1396 u27 27),Z2011,(R (R Z2857 u115 115) u127 127)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3412,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z882,(R Z4149 u56 56),Z882,Z882⟩,Z1544,(R Z2351 u48 48)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3742,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R Z1056 u69 69),Z1710,Z2541⟩,⟨⟨(R (R Z550 u44 44) u140 140),Z3948,(R (R Z550 u44 44) u140 140),(R (R Z550 u44 44) u140 140)⟩,Z1215,Z1889,(R (R Z2751 u113 113) u125 125)⟩,⟨⟨(R u7 Z695 7),Z4032,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1431,(R u57 (R u43 Z2076 43) 57),Z2903⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3475,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u91 Z929 91),Z1601,(R u112 Z2371 112)⟩,⟨⟨(R u1 Z382 1),Z3824,(R u1 Z382 1),(R u1 Z382 1)⟩,(R u70 Z1095 70),Z1742,(R (R Z2588 u113 113) u122 122)⟩,⟨⟨Z579,(R Z3972 u56 56),Z579,Z579⟩,(R (R Z1291 u58 58) u154 154),(R Z1926 u166 166),Z2782⟩,⟨⟨(R u71 Z730 71),Z4054,(R u71 Z730 71),(R u71 Z730 71)⟩,(R (R Z1479 u89 89) u125 125),Z2161,(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3547,(R u6 Z261 6),(R u6 Z261 6)⟩,Z981,Z1628,(R u112 Z2462 112)⟩,⟨⟨Z440,Z3908,Z440,Z440⟩,(R u7 Z1129 7),Z1799,(R u51 Z2651 51)⟩,⟨⟨Z619,Z3990,Z619,Z619⟩,(R u123 (R u91 Z1358 91) 123),(R u7 Z1974 7),Z2802⟩,⟨⟨Z786,(R Z4089 u127 127),Z786,Z786⟩,Z1497,(R u112 Z2260 112),(R (R (R Z3237 u59 59) u61 61) u191 191)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3372,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z858,Z4118,Z858,Z858⟩,Z1525,(R (R Z2325 u105 105) u125 125)⟩,⟨⟨(R u7 Z296 7),Z3635,(R u7 Z296 7),(R u7 Z296 7)⟩,Z1034,(R u65 Z1670 65),(R u112 Z2485 112)⟩,⟨⟨(R u43 Z481 43),Z3936,(R u43 Z481 43),(R u43 Z481 43)⟩,Z1193,Z1860,Z2707⟩,⟨⟨(R u70 Z668 70),Z4016,(R u70 Z668 70),(R u70 Z668 70)⟩,(R u91 Z1404 91),(R u112 Z2042 112),Z2889⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3422,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z892,(R Z4158 u56 56),Z892,Z892⟩,(R Z1560 u27 27),(R u112 Z2357 112)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3749,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u6 Z1065 6),Z1718,Z2553⟩,⟨⟨Z554,Z3954,Z554,Z554⟩,(R u57 Z1234 57),(R Z1900 u69 69),Z2759⟩,⟨⟨(R u7 Z703 7),Z4037,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1440,(R u57 Z2083 57),Z2908⟩⟩,⟨⟨⟨Z163,Z3495,Z163,Z163⟩,Z952,(R (R Z1613 u64 64) u160 160),Z2382⟩,⟨⟨(R Z391 u137 137),Z3895,(R Z391 u137 137),(R Z391 u137 137)⟩,(R u70 Z1102 70),Z1746,(R Z2593 u122 122)⟩,⟨⟨Z599,Z3976,Z599,Z599⟩,(R (R Z1295 u58 58) u154 154),(R u70 Z1941 70),Z2786⟩,⟨⟨Z745,(R Z4060 u124 124),Z745,Z745⟩,Z1483,(R (R Z2167 u105 105) u122 122),Z3199⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3557,(R u70 Z271 70),(R u70 Z271 70)⟩,Z992,Z1633,(R u112 Z2466 112)⟩,⟨⟨Z448,Z3914,Z448,Z448⟩,(R u71 Z1144 71),(R (R Z1824 u44 44) u164 164),Z2661⟩,⟨⟨(R Z628 u69 69),Z3994,(R Z628 u69 69),(R Z628 u69 69)⟩,(R u91 (R Z1369 u89 89) 91),(R Z1979 u167 167),(R u51 Z2817 51)⟩,⟨⟨(R u1 Z800 1),Z4095,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1505,(R (R Z2273 u107 107) u124 124),(R u112 Z3310 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3378,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z868,(R Z4122 u127 127),Z868,Z868⟩,Z1530,Z2329⟩,⟨⟨(R u71 Z302 71),Z3663,(R u71 Z302 71),(R u71 Z302 71)⟩,Z1041,Z1693,(R u57 Z2493 57)⟩,⟨⟨(R u91 Z512 91),Z3940,(R u91 Z512 91),(R u91 Z512 91)⟩,Z1200,(R Z1875 u5 5),(R (R Z2722 u61 61) u181 181)⟩,⟨⟨(R u70 Z676 70),Z4021,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1412,Z2049,Z2893⟩⟩,⟨⟨⟨Z88,Z3441,Z88,Z88⟩,⟨Z897,(R (R Z4162 u56 56) u124 124),Z897,Z897⟩,(R u91 Z1565 91),Z2361⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3810,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u6 Z1073 6),Z1724,(R (R Z2563 u58 58) u178 178)⟩,⟨⟨Z565,Z3958,Z565,Z565⟩,Z1270,(R u6 Z1914 6),Z2770⟩,⟨⟨(R u71 Z714 71),(R Z4044 u56 56),(R u71 Z714 71),(R u71 Z714 71)⟩,(R (R Z1453 u61 61) u157 157),Z2126,(R u57 Z2926 57)⟩⟩,⟨⟨⟨Z189,Z3505,Z189,Z189⟩,Z958,Z1617,Z2396⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3900,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,(R u7 Z1113 7),(R u51 Z1752 51),(R (R (R u51 Z2615 51) u59 59) u179 179)⟩,⟨⟨(R Z605 u5 5),Z3980,(R Z605 u5 5),(R Z605 u5 5)⟩,(R Z1316 u89 89),(R u70 Z1950 70),Z2791⟩,⟨⟨Z768,Z4078,Z768,Z768⟩,Z1487,(R u43 Z2183 43),(R Z3208 u125 125)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3583,(R u70 Z275 70),(R u70 Z275 70)⟩,Z1000,Z1637,(R u112 Z2470 112)⟩,⟨⟨Z454,Z3918,Z454,Z454⟩,(R u71 Z1152 71),Z1836,Z2685⟩,⟨⟨(R u6 Z638 6),Z4002,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1388,(R u71 Z1994 71),Z2821⟩,⟨⟨(R u1 Z809 1),Z4100,(R u1 Z809 1),(R u1 Z809 1)⟩,Z1510,Z2283,Z3319⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3385,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z875,(R Z4137 u124 124),Z875,Z875⟩,Z1534,Z2337⟩,⟨⟨(R u71 Z310 71),Z3689,(R u71 Z310 71),(R u71 Z310 71)⟩,(R Z1051 u69 69),Z1701,(R u57 (R u51 Z2502 51) 57)⟩,⟨⟨Z530,Z3944,Z530,Z530⟩,Z1210,Z1881,Z2742⟩,⟨⟨Z686,(R Z4028 u56 56),Z686,Z686⟩,(R Z1427 u124 124),(R u57 (R u43 Z2067 43) 57),Z2898⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3469,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u51 Z911 51),(R (R Z4166 u124 124) u127 127),(R u51 Z911 51),(R u51 Z911 51)⟩,(R Z1584 u127 127),(R u112 Z2366 112)⟩,⟨⟨(R u1 Z373 1),Z3817,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u70 Z1086 70),Z1731,Z2579⟩,⟨⟨Z575,Z3966,Z575,Z575⟩,Z1275,(R u6 Z1921 6),(R Z2777 u56 56)⟩,⟨⟨(R u71 Z723 71),Z4049,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1468,(R (R (R Z2141 u44 44) u58 58) u170 170),Z3158⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3522,(R u6 Z257 6),(R u6 Z257 6)⟩,(R Z975 u148 148),Z1623,(R Z2406 u48 48)⟩,⟨⟨Z431,Z3904,Z431,Z431⟩,(R u7 Z1122 7),Z1773,(R (R (R u51 Z2620 51) u59 59) u179 179)⟩,⟨⟨Z612,Z3984,Z612,Z612⟩,(R (R Z1320 u89 89) u122 122),(R u7 Z1965 7),Z2796⟩,⟨⟨Z777,Z4085,Z777,Z777⟩,Z1492,(R (R (R (R u43 Z2193 43) u44 44) u59 59) u171 171),(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3603,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1004,(R u1 Z1644 1),(R u112 Z2475 112)⟩,⟨⟨Z463,Z3926,Z463,Z463⟩,Z1158,Z1842,(R (R Z2694 u115 115) u124 124)⟩,⟨⟨(R u6 Z647 6),(R Z4008 u56 56),(R u6 Z647 6),(R u6 Z647 6)⟩,Z1392,(R u71 Z2002 71),Z2835⟩,⟨⟨(R u65 Z824 65),Z4106,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1514,(R (R Z2300 u61 61) u173 173),Z3323⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3352,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z849,(R Z4112 u127 127),Z849,Z849⟩,Z1520,Z2311⟩,⟨⟨(R u7 Z292 7),Z3613,(R u7 Z292 7),(R u7 Z292 7)⟩,(R Z1025 u5 5),(R u1 Z1656 1),(R u112 Z2482 112)⟩,⟨⟨Z473,(R Z3933 u124 124),Z473,Z473⟩,(R Z1187 u56 56),Z1850,Z2703⟩,⟨⟨(R u70 Z661 70),(R Z4013 u127 127),(R u70 Z661 70),(R u70 Z661 70)⟩,(R Z1400 u27 27),(R (R Z2035 u48 48) u56 56),(R (R Z2858 u115 115) u127 127)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3413,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z884,(R Z4150 u124 124),Z884,Z884⟩,Z1549,(R Z2352 u48 48)⟩,⟨⟨Z315,Z3743,Z315,Z315⟩,Z1057,Z1715,Z2547⟩,⟨⟨(R (R Z551 u44 44) u140 140),Z3951,(R (R Z551 u44 44) u140 140),(R (R Z551 u44 44) u140 140)⟩,(R u57 Z1223 57),Z1890,(R (R Z2752 u113 113) u125 125)⟩,⟨⟨(R u7 Z697 7),Z4034,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1433,(R u57 (R u43 Z2078 43) 57),Z2904⟩⟩,⟨⟨⟨Z141,Z3488,Z141,Z141⟩,(R u91 Z935 91),(R (R Z1609 u64 64) u160 160),Z2372⟩,⟨⟨(R u1 Z383 1),Z3854,(R u1 Z383 1),(R u1 Z383 1)⟩,(R u70 Z1097 70),Z1743,(R (R Z2589 u113 113) u122 122)⟩,⟨⟨Z580,(R Z3973 u124 124),Z580,Z580⟩,(R (R Z1292 u58 58) u154 154),(R u70 Z1935 70),Z2783⟩,⟨⟨(R u71 Z732 71),Z4056,(R u71 Z732 71),(R u71 Z732 71)⟩,(R (R Z1480 u89 89) u125 125),(R (R Z2164 u105 105) u122 122),(R (R (R Z3183 u58 58) u61 61) u190 190)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3550,(R u6 Z262 6),(R u6 Z262 6)⟩,Z984,Z1629,(R u112 Z2463 112)⟩,⟨⟨Z442,Z3911,Z442,Z442⟩,(R u7 Z1130 7),Z1803,(R u51 Z2655 51)⟩,⟨⟨Z622,Z3991,Z622,Z622⟩,(R u91 Z1365 91),(R u7 Z1976 7),Z2803⟩,⟨⟨Z792,Z4090,Z792,Z792⟩,Z1499,(R u112 Z2262 112),(R u112 Z3304 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3373,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z860,(R Z4119 u56 56),Z860,Z860⟩,Z1526,(R Z2326 u125 125)⟩,⟨⟨(R u7 Z297 7),Z3639,(R u7 Z297 7),(R u7 Z297 7)⟩,Z1035,(R u65 Z1673 65),(R u112 Z2486 112)⟩,⟨⟨(R Z495 u27 27),(R Z3937 u127 127),(R Z495 u27 27),(R Z495 u27 27)⟩,Z1194,Z1866,Z2710⟩,⟨⟨(R u70 Z670 70),Z4018,(R u70 Z670 70),(R u70 Z670 70)⟩,(R u91 Z1406 91),Z2043,Z2890⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3424,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z894,(R Z4159 u124 124),Z894,Z894⟩,(R u91 Z1561 91),(R u112 Z2358 112)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3750,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u6 Z1067 6),Z1720,Z2554⟩,⟨⟨Z558,Z3955,Z558,Z558⟩,(R u57 Z1235 57),(R Z1901 u69 69),Z2760⟩,⟨⟨(R u7 Z704 7),Z4039,(R u7 Z704 7),(R u7 Z704 7)⟩,(R (R Z1450 u61 61) u157 157),Z2117,Z2909⟩⟩,⟨⟨⟨Z164,Z3498,Z164,Z164⟩,Z953,Z1614,(R u43 Z2393 43)⟩,⟨⟨(R u65 Z396 65),Z3896,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u70 Z1103 70),(R u43 Z1748 43),(R u51 Z2606 51)⟩,⟨⟨(R Z601 u5 5),(R Z3977 u127 127),(R Z601 u5 5),(R Z601 u5 5)⟩,Z1306,(R u70 Z1944 70),Z2787⟩,⟨⟨Z751,Z4061,Z751,Z751⟩,Z1484,(R (R Z2168 u105 105) u122 122),(R (R Z3205 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3559,(R u70 Z272 70),(R u70 Z272 70)⟩,Z995,Z1634,(R u112 Z2467 112)⟩,⟨⟨Z450,Z3915,Z450,Z450⟩,(R u71 Z1146 71),(R (R Z1825 u44 44) u164 164),Z2662⟩,⟨⟨(R Z630 u69 69),Z3997,(R Z630 u69 69),(R Z630 u69 69)⟩,Z1375,(R u71 Z1988 71),(R u51 Z2818 51)⟩,⟨⟨(R u1 Z802 1),Z4097,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1506,Z2276,(R (R Z3312 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3380,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z870,Z4133,Z870,Z870⟩,Z1531,Z2334⟩,⟨⟨(R u71 Z303 71),Z3665,(R u71 Z303 71),(R u71 Z303 71)⟩,Z1043,Z1695,(R u57 Z2496 57)⟩,⟨⟨(R Z522 u107 107),Z3941,(R Z522 u107 107),(R Z522 u107 107)⟩,Z1202,(R Z1876 u5 5),(R (R Z2725 u61 61) u181 181)⟩,⟨⟨(R u70 Z677 70),Z4023,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1413,(R u112 Z2051 112),Z2895⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3443,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z898,(R Z4163 u56 56),Z898,Z898⟩,(R u91 Z1566 91),Z2362⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3811,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u6 Z1074 6),Z1725,(R (R Z2565 u58 58) u178 178)⟩,⟨⟨Z568,Z3961,Z568,Z568⟩,Z1271,(R u6 Z1915 6),Z2771⟩,⟨⟨(R u71 Z717 71),(R Z4045 u124 124),(R u71 Z717 71),(R u71 Z717 71)⟩,(R (R Z1454 u61 61) u157 157),Z2135,(R u57 Z2927 57)⟩⟩,⟨⟨⟨Z190,Z3517,Z190,Z190⟩,Z959,Z1618,Z2398⟩,⟨⟨Z421,Z3901,Z421,Z421⟩,(R u7 Z1116 7),(R u51 (R u43 Z1754 43) 51),(R (R (R u51 Z2616 51) u59 59) u179 179)⟩,⟨⟨Z607,Z3981,Z607,Z607⟩,(R (R Z1317 u89 89) u122 122),(R u70 Z1951 70),Z2792⟩,⟨⟨Z771,Z4079,Z771,Z771⟩,Z1488,(R u43 Z2185 43),(R (R Z3209 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3585,(R u70 Z276 70),(R u70 Z276 70)⟩,Z1001,Z1638,(R u112 Z2471 112)⟩,⟨⟨Z457,Z3921,Z457,Z457⟩,(R u71 Z1153 71),Z1837,Z2686⟩,⟨⟨(R u6 Z641 6),Z4005,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1389,(R u71 Z1997 71),(R u51 Z2823 51)⟩,⟨⟨(R u1 Z811 1),(R Z4101 u127 127),(R u1 Z811 1),(R u1 Z811 1)⟩,Z1511,Z2289,Z3320⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3386,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z876,Z4138,Z876,Z876⟩,Z1537,Z2339⟩,⟨⟨(R u71 Z311 71),Z3690,(R u71 Z311 71),(R u71 Z311 71)⟩,(R Z1053 u69 69),Z1704,(R u57 (R u51 Z2503 51) 57)⟩,⟨⟨Z532,Z3945,Z532,Z532⟩,Z1212,Z1883,(R (R Z2747 u113 113) u125 125)⟩,⟨⟨(R u7 Z688 7),(R Z4029 u124 124),(R u7 Z688 7),(R u7 Z688 7)⟩,Z1428,(R u57 Z2070 57),Z2900⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3470,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z919 u27 27),(R Z4167 u127 127),(R Z919 u27 27),(R Z919 u27 27)⟩,Z1587,(R u112 Z2367 112)⟩,⟨⟨(R u1 Z376 1),Z3818,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u70 Z1089 70),Z1733,Z2580⟩,⟨⟨Z576,Z3969,Z576,Z576⟩,Z1277,(R u6 Z1923 6),(R Z2779 u56 56)⟩,⟨⟨(R u71 Z726 71),Z4050,(R u71 Z726 71),(R u71 Z726 71)⟩,(R (R Z1476 u89 89) u125 125),(R (R Z2142 u58 58) u170 170),Z3178⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3524,(R u6 Z258 6),(R u6 Z258 6)⟩,(R Z976 u148 148),Z1625,(R u112 Z2410 112)⟩,⟨⟨Z433,Z3905,Z433,Z433⟩,(R u7 Z1124 7),(R (R Z1796 u107 107) u115 115),Z2647⟩,⟨⟨Z613,Z3987,Z613,Z613⟩,(R Z1321 u122 122),(R u7 Z1967 7),Z2797⟩,⟨⟨(R u112 Z778 112),(R Z4086 u56 56),(R u112 Z778 112),(R u112 Z778 112)⟩,Z1493,(R (R (R (R u43 Z2194 43) u44 44) u59 59) u171 171),(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3606,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,Z1008,(R u1 Z1647 1),(R u112 Z2476 112)⟩,⟨⟨Z466,Z3929,Z466,Z466⟩,Z1163,Z1846,(R (R Z2695 u115 115) u124 124)⟩,⟨⟨(R u6 Z648 6),(R Z4009 u124 124),(R u6 Z648 6),(R u6 Z648 6)⟩,Z1393,(R u71 Z2003 71),Z2836⟩,⟨⟨(R u65 Z830 65),Z4108,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1516,(R (R Z2301 u61 61) u173 173),Z3325⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3353,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z854,Z4114,Z854,Z854⟩,Z1522,Z2317⟩,⟨⟨(R u7 Z294 7),Z3632,(R u7 Z294 7),(R u7 Z294 7)⟩,(R Z1027 u5 5),(R u1 Z1658 1),(R u112 Z2483 112)⟩,⟨⟨Z474,(R Z3934 u124 124),Z474,Z474⟩,Z1190,Z1851,Z2704⟩,⟨⟨(R u70 Z664 70),(R Z4014 u127 127),(R u70 Z664 70),(R u70 Z664 70)⟩,(R u91 Z1402 91),Z2038,Z2887⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3415,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z886,Z4151,Z886,Z886⟩,Z1550,(R Z2353 u48 48)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3745,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u6 Z1060 6),Z1716,Z2548⟩,⟨⟨(R (R Z552 u44 44) u140 140),Z3952,(R (R Z552 u44 44) u140 140),(R (R Z552 u44 44) u140 140)⟩,(R u57 Z1225 57),Z1892,Z2753⟩,⟨⟨(R u7 Z700 7),Z4035,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1434,(R u57 (R u43 Z2080 43) 57),Z2906⟩⟩,⟨⟨⟨Z161,Z3489,Z161,Z161⟩,(R Z947 u115 115),(R (R Z1610 u64 64) u160 160),Z2374⟩,⟨⟨(R u1 Z385 1),Z3866,(R u1 Z385 1),(R u1 Z385 1)⟩,(R u70 Z1099 70),Z1744,(R (R Z2591 u113 113) u122 122)⟩,⟨⟨Z590,(R Z3974 u124 124),Z590,Z590⟩,(R (R Z1293 u58 58) u154 154),(R u70 Z1938 70),Z2784⟩,⟨⟨Z735,Z4058,Z735,Z735⟩,Z1481,(R Z2165 u105 105),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3553,(R u6 Z263 6),(R u6 Z263 6)⟩,Z986,Z1630,(R u112 Z2464 112)⟩,⟨⟨Z443,Z3912,Z443,Z443⟩,(R u71 Z1139 71),(R (R Z1820 u44 44) u164 164),(R u51 Z2656 51)⟩,⟨⟨Z625,Z3992,Z625,Z625⟩,(R u123 (R u91 Z1366 91) 123),(R u7 Z1977 7),Z2804⟩,⟨⟨(R u1 Z795 1),Z4091,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1500,Z2264,Z3305⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3375,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z863,(R Z4120 u124 124),Z863,Z863⟩,Z1528,(R (R Z2327 u105 105) u125 125)⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3641,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,Z1037,(R u65 Z1679 65),(R u112 Z2487 112)⟩,⟨⟨(R u91 Z503 91),(R Z3938 u127 127),(R u91 Z503 91),(R u91 Z503 91)⟩,Z1196,Z1869,Z2712⟩,⟨⟨(R u70 Z673 70),Z4019,(R u70 Z673 70),(R u70 Z673 70)⟩,(R u91 Z1407 91),(R u112 Z2045 112),Z2891⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3425,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z895,Z4160,Z895,Z895⟩,Z1562,(R u112 Z2359 112)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3756,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u6 Z1069 6),Z1721,Z2560⟩,⟨⟨Z560,Z3956,Z560,Z560⟩,(R Z1237 u27 27),Z1905,Z2761⟩,⟨⟨(R u7 Z706 7),Z4041,(R u7 Z706 7),(R u7 Z706 7)⟩,(R (R Z1451 u61 61) u157 157),Z2122,Z2910⟩⟩,⟨⟨⟨Z187,Z3500,Z187,Z187⟩,Z954,Z1615,(R u43 Z2394 43)⟩,⟨⟨(R u65 Z399 65),Z3897,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1105,(R u51 Z1749 51),(R u51 Z2610 51)⟩,⟨⟨(R Z602 u5 5),(R Z3978 u127 127),(R Z602 u5 5),(R Z602 u5 5)⟩,Z1307,(R u70 Z1947 70),Z2788⟩,⟨⟨(R Z761 u48 48),(R Z4062 u127 127),(R Z761 u48 48),(R Z761 u48 48)⟩,Z1485,(R Z2169 u122 122),(R (R Z3206 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3560,(R u70 Z273 70),(R u70 Z273 70)⟩,Z998,Z1635,(R u112 Z2468 112)⟩,⟨⟨Z451,Z3916,Z451,Z451⟩,(R u71 Z1148 71),Z1828,Z2663⟩,⟨⟨(R Z632 u69 69),Z3998,(R Z632 u69 69),(R Z632 u69 69)⟩,Z1386,(R u71 Z1991 71),(R u51 Z2819 51)⟩,⟨⟨(R u1 Z804 1),(R Z4098 u56 56),(R u1 Z804 1),(R u1 Z804 1)⟩,Z1508,Z2278,Z3317⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3382,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z872,Z4135,Z872,Z872⟩,Z1532,Z2335⟩,⟨⟨(R u71 Z308 71),Z3668,(R u71 Z308 71),(R u71 Z308 71)⟩,Z1045,Z1696,(R u57 Z2497 57)⟩,⟨⟨Z527,Z3942,Z527,Z527⟩,Z1204,Z1879,(R (R Z2726 u61 61) u181 181)⟩,⟨⟨(R u70 Z679 70),Z4025,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1415,(R u112 Z2054 112),Z2896⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3445,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u51 Z902 51),(R (R Z4164 u56 56) u127 127),(R u51 Z902 51),(R u51 Z902 51)⟩,(R u91 Z1571 91),Z2363⟩,⟨⟨Z368,Z3813,Z368,Z368⟩,(R u6 Z1076 6),Z1727,(R (R Z2566 u58 58) u178 178)⟩,⟨⟨Z572,Z3962,Z572,Z572⟩,Z1272,(R u6 Z1918 6),(R Z2775 u56 56)⟩,⟨⟨(R u71 Z720 71),Z4046,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1457,(R (R (R Z2138 u44 44) u58 58) u170 170),(R u57 Z2928 57)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3519,(R u6 Z255 6),(R u6 Z255 6)⟩,Z963,Z1621,(R u43 Z2399 43)⟩,⟨⟨Z424,Z3902,Z424,Z424⟩,(R u7 Z1118 7),(R u51 (R u43 Z1760 43) 51),(R (R (R u51 Z2618 51) u59 59) u179 179)⟩,⟨⟨Z609,Z3982,Z609,Z609⟩,(R (R Z1318 u89 89) u122 122),Z1952,Z2793⟩,⟨⟨(R u112 Z772 112),Z4081,(R u112 Z772 112),(R u112 Z772 112)⟩,Z1490,(R u43 Z2188 43),(R Z3210 u122 122)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3586,(R u70 Z277 70),(R u70 Z277 70)⟩,Z1002,Z1639,(R u112 Z2473 112)⟩,⟨⟨Z459,Z3922,Z459,Z459⟩,(R u71 Z1155 71),Z1839,Z2689⟩,⟨⟨(R u6 Z642 6),Z4006,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1390,(R u71 Z1999 71),(R u51 Z2824 51)⟩,⟨⟨(R Z814 u145 145),Z4102,(R Z814 u145 145),(R Z814 u145 145)⟩,Z1512,(R (R Z2297 u61 61) u173 173),Z3321⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3388,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z878,(R Z4139 u127 127),Z878,Z878⟩,Z1538,Z2346⟩,⟨⟨(R u71 Z312 71),Z3694,(R u71 Z312 71),(R u71 Z312 71)⟩,(R Z1054 u69 69),Z1705,(R u57 Z2505 57)⟩,⟨⟨Z535,Z3946,Z535,Z535⟩,Z1213,Z1884,(R (R Z2748 u113 113) u125 125)⟩,⟨⟨(R u7 Z691 7),Z4030,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1429,(R u57 Z2072 57),Z2901⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3471,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z925,Z1590,(R u112 Z2368 112)⟩,⟨⟨(R u1 Z377 1),Z3820,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u70 Z1091 70),Z1736,Z2583⟩,⟨⟨Z577,Z3970,Z577,Z577⟩,Z1280,(R u6 Z1924 6),Z2780⟩,⟨⟨(R u71 Z727 71),Z4051,(R u71 Z727 71),(R u71 Z727 71)⟩,(R (R Z1477 u89 89) u125 125),(R (R (R Z2143 u44 44) u58 58) u170 170),(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190)⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3545,(R u6 Z259 6),(R u6 Z259 6)⟩,(R Z977 u148 148),Z1626,(R u112 Z2412 112)⟩,⟨⟨Z434,Z3906,Z434,Z434⟩,(R u7 Z1126 7),(R (R Z1797 u107 107) u115 115),(R u51 Z2649 51)⟩,⟨⟨Z616,Z3988,Z616,Z616⟩,(R u123 (R u91 Z1355 91) 123),(R u7 Z1968 7),Z2800⟩,⟨⟨(R u112 Z781 112),(R Z4087 u124 124),(R u112 Z781 112),(R u112 Z781 112)⟩,Z1494,(R (R (R (R u43 Z2195 43) u44 44) u59 59) u171 171),(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3609,(R u7 Z285 7),(R u7 Z285 7)⟩,Z1013,(R u1 Z1649 1),(R u112 Z2478 112)⟩,⟨⟨Z468,Z3930,Z468,Z468⟩,Z1168,Z1847,(R (R Z2697 u115 115) u124 124)⟩,⟨⟨(R u6 Z650 6),(R Z4010 u124 124),(R u6 Z650 6),(R u6 Z650 6)⟩,Z1394,(R u71 Z2004 71),(R (R Z2853 u115 115) u127 127)⟩,⟨⟨(R (R Z840 u89 89) u113 113),(R Z4109 u56 56),(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1517,(R (R Z2302 u61 61) u173 173),Z3327⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2458786 ok2458786)
