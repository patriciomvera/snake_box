import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1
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
private def s2471401 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1720444884832075838) (lf 155653) (lf 155653)) (node (lf 12013854883) (lf 12080701492) (lf 12013854883) (lf 12013854883)) (lf 17114325179) (lf 68725987057755)) (node (node (lf 9961593105864873607174) (lf 3424537) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 102816082649251) (lf 15704719384) (lf 102816082649251) (lf 102816082649251)) (lf 127008023044291) (lf 140202833862815)) (node (node (lf 47830433718291) (lf 3162443) (lf 47830433718291) (lf 47830433718291)) (node (lf 1482931) (lf 14630649946) (lf 1482931) (lf 1482931)) (lf 7449731143) (lf 61029808365639)) (node (node (lf 6241361941) (lf 3473785) (lf 6241361941) (lf 6241361941)) (lf 33539064487963) (lf 972894631594852500) (lf 140203773452495))) (node (node (node (lf 1597603) (lf 1157564759124410592) (lf 1597603) (lf 1597603)) (node (lf 125906229436579) (lf 1917063) (lf 125906229436579) (lf 125906229436579)) (lf 1441185969645944864) (lf 123709890977997)) (node (node (lf 1187977) (lf 3211559) (lf 1187977) (lf 1187977)) (node (lf 7315365933) (lf 138549740404776) (lf 7315365933) (lf 7315365933)) (lf 1663051) (lf 53332690051105)) (node (node (lf 31338296188951) (lf 3408215) (lf 31338296188951) (lf 31338296188951)) (node (lf 11363464594523139899412) (lf 139653278580836) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 62128917192781) (lf 8120999977)) (node (node (lf 2214846487) (lf 3473791) (lf 2214846487) (lf 2214846487)) (lf 105015911276699) (lf 999917878962077846) (lf 7583965233))) (node (node (node (lf 1122439) (lf 3416479) (lf 1122439) (lf 1122439)) (node (lf 127005338443943) (lf 12483436602) (lf 127005338443943) (lf 127005338443943)) (lf 14161633475) (lf 8265136760400524181660)) (node (node (lf 14161191059) (lf 3408175) (lf 14161191059) (lf 14161191059)) (node (lf 3154468903) (lf 119859250413626) (lf 3154468903) (lf 3154468903)) (lf 1053962173398212802) (lf 141302345441489)) (node (node (lf 7969822190145161576596) (lf 3440993) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 12416508055) (lf 6107586627) (lf 68727060930637)) (node (node (lf 12819095703) (lf 12482723845) (lf 12819095703) (lf 12819095703)) (lf 68723570860077) (lf 14564368537) (lf 140754200232120))) (node (node (node (lf 9887797121271134814212) (lf 3244303) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 828759099802173604) (lf 1187952) (lf 828759099802173604) (lf 828759099802173604)) (lf 15369674949) (lf 69825364451415)) (node (node (lf 83418980732527781374738436) (lf 3375425) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 16040583343) (lf 136353669906516) (lf 16040583343) (lf 16040583343)) (lf 14027432133) (lf 7315693667)) (node (node (lf 120407194820755) (lf 3408241) (lf 120407194820755) (lf 120407194820755)) (lf 8120639529) (lf 1531274456545771540) (lf 1135037413930401964)) (node (node (lf 725166411895472272) (lf 917509) (lf 725166411895472272) (lf 725166411895472272)) (lf 139100905971869) (lf 122610379350219) (lf 1711436586065559612)))) (node (node (node (node (lf 286739) (lf 141304358887647) (lf 286739) (lf 286739)) (node (lf 29139809902627) (lf 14228185172) (lf 29139809902627) (lf 29139809902627)) (lf 17114325151) (lf 51133398294557)) (node (node (lf 1302663) (lf 3162395) (lf 1302663) (lf 1302663)) (node (lf 837765199746654370) (lf 139648178307096) (lf 837765199746654370) (lf 837765199746654370)) (lf 14564253893) (lf 140202699612367)) (node (node (lf 10268893331) (lf 3342667) (lf 10268893331) (lf 10268893331)) (node (lf 1532083) (lf 125359358771296) (lf 1532083) (lf 1532083)) (lf 14027448519) (lf 15973802150)) (node (node (lf 10537361557) (lf 3219847) (lf 10537361557) (lf 10537361557)) (lf 32439015923739) (lf 52232641470487) (lf 1076488969238724782))) (node (node (node (lf 172037) (lf 141304157634784) (lf 172037) (lf 172037)) (node (lf 125906229502117) (lf 16644104312) (lf 125906229502117) (lf 125906229502117)) (lf 4765294659) (lf 139103053766869)) (node (node (lf 1204243) (lf 3408169) (lf 1204243) (lf 1204243)) (node (lf 12684992683) (lf 117659824472116) (lf 12684992683) (lf 12684992683)) (lf 113813212455107) (lf 1585320401457348640)) (node (node (lf 10330428900450345582600) (lf 3539287) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 103916265447589) (lf 138553901154406) (lf 103916265447589) (lf 103916265447589)) (lf 123709085573325) (lf 131407546245291)) (node (node (lf 4228112411) (lf 1105925) (lf 4228112411) (lf 4228112411)) (lf 855787295844221082) (lf 136903762043093) (lf 1007667))) (node (node (node (lf 9740061023700435124228) (lf 3547567) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 15503515811) (lf 14362484822) (lf 15503515811) (lf 15503515811)) (lf 55531042021443) (lf 9298167940976408625308)) (node (node (lf 12013756563) (lf 3375413) (lf 12013756563) (lf 12013756563)) (node (lf 7449468967) (lf 15704997946) (lf 7449468967) (lf 7449468967)) (lf 7315497035) (lf 8302034753247350751392)) (node (node (lf 1269787) (lf 3195235) (lf 1269787) (lf 1269787)) (lf 104465954128022) (lf 14295916739) (lf 13429734148748914294828)) (node (node (lf 1318945) (lf 14362001413) (lf 1318945) (lf 1318945)) (lf 8389107765) (lf 136904298930329) (lf 8523849851))) (node (node (node (lf 1417349) (lf 3490067) (lf 1417349) (lf 1417349)) (node (lf 828759099802157192) (lf 16912621692) (lf 828759099802157192) (lf 828759099802157192)) (lf 47834057990211) (lf 69825364418639)) (node (node (lf 99516339626131) (lf 3522881) (lf 99516339626131) (lf 99516339626131)) (node (lf 3288703017) (lf 123159664394326) (lf 3288703017) (lf 3288703017)) (lf 15906480325) (lf 7315693605)) (node (node (lf 981871590655615122) (lf 3539313) (lf 981871590655615122) (lf 981871590655615122)) (lf 12416622745) (lf 121510599237843) (lf 62129856897103)) (node (node (lf 1335331) (lf 16912449541) (lf 1335331) (lf 1335331)) (lf 1135011022429847708) (lf 121510733373595) (lf 141304224653533)))) (node (node (node (node (lf 1204357) (lf 140754603065566) (lf 1204357) (lf 1204357)) (node (lf 55528357437477) (lf 14630838362) (lf 55528357437477) (lf 55528357437477)) (lf 4228358177) (lf 68725987057749)) (node (node (lf 1695903) (lf 3440925) (lf 1695903) (lf 1695903)) (node (lf 3288703019) (lf 117659019165736) (lf 3288703019) (lf 3288703019)) (lf 14564237449) (lf 9371954918371161194702)) (node (node (lf 14429659287) (lf 3342673) (lf 14429659287) (lf 14429659287)) (node (lf 12550824083) (lf 136354475212896) (lf 12550824083) (lf 12550824083)) (lf 14966972619) (lf 7584145509)) (node (node (lf 12684894365) (lf 3441021) (lf 12684894365) (lf 12684894365)) (lf 94905178115550791936065562) (lf 1540282755446259734) (lf 62129856946257))) (node (node (node (lf 1220741) (lf 3219847) (lf 1220741) (lf 1220741)) (node (lf 8412526040113757855876) (lf 17046757502) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 6644359235) (lf 123709890928845)) (node (node (lf 1812127763) (lf 3195179) (lf 1812127763) (lf 1812127763)) (node (lf 15906250925) (lf 126455917625396) (lf 15906250925) (lf 15906250925)) (lf 129206375243971) (lf 123710025212121)) (node (node (lf 119307280507029) (lf 3490139) (lf 119307280507029) (lf 119307280507029)) (node (lf 846777897163571364) (lf 16913350780) (lf 846777897163571364) (lf 846777897163571364)) (lf 1728595) (lf 130857723322538)) (node (node (lf 6375858207) (lf 1089553) (lf 6375858207) (lf 6375858207)) (lf 1548349) (lf 123709622509721) (lf 1666398938913718322))) (node (node (node (lf 368657) (lf 3178765) (lf 368657) (lf 368657)) (node (lf 3288670247) (lf 15033573472) (lf 3288670247) (lf 3288670247)) (lf 13758931139) (lf 69825498701915)) (node (node (lf 29138736029715) (lf 3506485) (lf 29138736029715) (lf 29138736029715)) (node (lf 11879702695) (lf 139650460008506) (lf 11879702695) (lf 11879702695)) (lf 6241755205) (lf 9445746396616225063072)) (node (node (lf 10404224882845128286226) (lf 3457381) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 1515577) (lf 14430134419) (lf 130307900350637)) (node (node (lf 2214830105) (lf 15033171973) (lf 2214830105) (lf 2214830105)) (lf 68723570810909) (lf 52233044189211) (lf 8523833403))) (node (node (node (lf 918828892453732484) (lf 3277077) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 1342097980676988962) (lf 98966247473176) (lf 1342097980676988962) (lf 1342097980676988962)) (lf 13893165251) (lf 123710025195735)) (node (node (lf 117108525703317) (lf 3195205) (lf 117108525703317) (lf 117108525703317)) (node (lf 91882494582086001678942224) (lf 14362214486) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 5436465227) (lf 15839568068)) (node (node (lf 2214830107) (lf 3473779) (lf 2214830107) (lf 2214830107)) (lf 16711622809) (lf 121510330785941) (lf 69826438291535)) (node (node (lf 2886000675) (lf 1187847) (lf 2886000675) (lf 2886000675)) (lf 4228341791) (lf 120410684874907) (lf 140754468831452)))) (node (node (node (node (lf 1335431) (lf 141304359002361) (lf 1335431) (lf 1335431)) (node (lf 99517145063587) (lf 15301927012) (lf 99517145063587) (lf 99517145063587)) (lf 4094107681) (lf 68725718556749)) (node (node (lf 139273) (lf 3178789) (lf 139273) (lf 139273)) (node (lf 3288703013) (lf 126455112319016) (lf 3288703013) (lf 3288703013)) (lf 114362498449544) (lf 9371954918370892693662)) (node (node (lf 7895918115861830975622) (lf 3473749) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 33538661720085) (lf 15705342052) (lf 33538661720085) (lf 33538661720085)) (lf 16040845519) (lf 7584145449)) (node (node (lf 14832607389) (lf 3359103) (lf 14832607389) (lf 14832607389)) (lf 103916399648939) (lf 122609976533143) (lf 62129856716849))) (node (node (node (lf 73735) (lf 3285391) (lf 73735) (lf 73735)) (node (lf 96218610196643) (lf 11275477032) (lf 96218610196643) (lf 96218610196643)) (lf 13624713411) (lf 139103322218653)) (node (node (lf 82814444134824463330082835) (lf 3391789) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 1433647) (lf 138550545711156) (lf 1433647) (lf 1433647)) (lf 129207314800843) (lf 141302345490641)) (node (node (lf 101715094446217) (lf 3318163) (lf 101715094446217) (lf 101715094446217)) (node (lf 846777897163456660) (lf 17046683760) (lf 846777897163456660) (lf 846777897163456660)) (lf 5704933395) (lf 1941613)) (node (node (lf 14966595743) (lf 11274616837) (lf 14966595743) (lf 14966595743)) (lf 8389107771) (lf 15101272277) (lf 25233924152))) (node (node (node (lf 630789) (lf 3293453) (lf 630789) (lf 630789)) (node (lf 101716168335525) (lf 15436226662) (lf 101716168335525) (lf 101716168335525)) (lf 125907840311491) (lf 53332690001951)) (node (node (lf 46731190542357) (lf 3440955) (lf 46731190542357) (lf 46731190542357)) (node (lf 12819226795) (lf 125358553464916) (lf 12819226795) (lf 12819226795)) (lf 14027432139) (lf 6913024067)) (node (node (lf 102814874558611) (lf 3342701) (lf 102814874558611) (lf 102814874558611)) (lf 31339638497305) (lf 1744981) (lf 139104127590573)) (node (node (lf 87046200935750735069642768) (lf 15435874309) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 139100906021045) (lf 104576584825608357357961242) (lf 68727731888189))) (node (node (node (lf 385031) (lf 3277079) (lf 385031) (lf 385031)) (node (lf 129204361732267) (lf 119856968712216) (lf 129204361732267) (lf 129204361732267)) (lf 15503843527) (lf 123710025162959)) (node (node (lf 7822122132367603810436) (lf 3162439) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 3557187619) (lf 123159932829786) (lf 3557187619) (lf 3557187619)) (lf 5302214727) (lf 129757741613220)) (node (node (lf 2214830101) (lf 3375481) (lf 2214830101) (lf 2214830101)) (lf 136901614182553) (lf 119311307415701) (lf 131407411994831)) (node (node (lf 11208532131) (lf 10201653272) (lf 11208532131) (lf 11208532131)) (lf 69823216705583) (lf 990912328639266970) (lf 139104060407996))))) (node (node (node (node (node (lf 286725) (lf 1720444884831944766) (lf 286725) (lf 286725)) (node (lf 12013887651) (lf 12482723847) (lf 12013887651) (lf 12013887651)) (lf 140200551866543) (lf 53332555816989)) (node (node (lf 1302673) (lf 3473689) (lf 1302673) (lf 1302673)) (node (lf 129204361715875) (lf 10201464856) (lf 129204361715875) (lf 129204361715875)) (lf 127008023109831) (lf 122610245099727)) (node (node (lf 47830836387863) (lf 3195211) (lf 47830836387863) (lf 47830836387863)) (node (lf 12550840499) (lf 136354072559706) (lf 12550840499) (lf 12550840499)) (lf 7449862223) (lf 13208364209366475784230)) (node (node (lf 6241624093) (lf 3506553) (lf 6241624093) (lf 6241624093)) (lf 67624059232283) (lf 990909030104334484) (lf 140203773452463))) (node (node (node (lf 873787397950718084) (lf 141304291885304) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 99517413531813) (lf 917511) (lf 99517413531813) (lf 99517413531813)) (lf 1441185969377509408) (lf 139103322218715)) (node (node (lf 1319057) (lf 3227943) (lf 1319057) (lf 1319057)) (node (lf 90673421238059478307651620) (lf 139649252048936) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 43435877294147) (lf 53332689952801)) (node (node (lf 10330428900450345598996) (lf 3424599) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 11363464596172608667668) (lf 15705358438) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 12396644407632502292496) (lf 8121098281)) (node (node (lf 4228128799) (lf 3506559) (lf 4228128799) (lf 4228128799)) (lf 105015911211163) (lf 999917328870719638) (lf 13577312605488510795824))) (node (node (node (lf 1237127) (lf 3449251) (lf 1237127) (lf 1237127)) (node (lf 15503532199) (lf 14227767313) (lf 15503532199) (lf 15503532199)) (lf 945866985711370435) (lf 9298167940976811344028)) (node (node (lf 10403111059) (lf 3457327) (lf 10403111059) (lf 10403111059)) (node (lf 4228243499) (lf 123157785346106) (lf 4228243499) (lf 4228243499)) (lf 1679437) (lf 141302345441441)) (node (node (lf 7969822186296669536392) (lf 3490145) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 12013854871) (lf 6107586579) (lf 68727060930605)) (node (node (lf 14966579351) (lf 12483338298) (lf 14966579351) (lf 14966579351)) (lf 68723570860061) (lf 136903762026649) (lf 16711876792))) (node (node (node (lf 1286289) (lf 3260687) (lf 1286289) (lf 1286289)) (node (lf 792726454291169416) (lf 16643981329) (lf 792726454291169416) (lf 792726454291169416)) (lf 125908377247941) (lf 52232909938719)) (node (node (lf 86321931657363) (lf 3408193) (lf 86321931657363) (lf 86321931657363)) (node (lf 1450033) (lf 138552693194836) (lf 1450033) (lf 1450033)) (lf 14832771277) (lf 59930162520133)) (node (node (lf 120409073901723) (lf 3457393) (lf 120409073901723) (lf 120409073901723)) (lf 8120639513) (lf 1531270608053633044) (lf 1135037413527748780)) (node (node (lf 1008894837821505680) (lf 1089648) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 851282596235411612) (lf 122610379350171) (lf 14020088513050138345532)))) (node (node (node (node (lf 548883) (lf 141304358887615) (lf 548883) (lf 548883)) (node (lf 29140078338083) (lf 14362001415) (lf 29140078338083) (lf 29140078338083)) (lf 1144019321196232862) (lf 68725718605901)) (node (node (lf 1433735) (lf 3195163) (lf 1433735) (lf 1433735)) (node (lf 1053937981860438178) (lf 98967321215016) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 13356277897) (lf 140202699612319)) (node (node (lf 118207768879251) (lf 3391821) (lf 118207768879251) (lf 118207768879251)) (node (lf 1466531) (lf 126458870415456) (lf 1466531) (lf 1466531)) (lf 14966989007) (lf 15503769766)) (node (node (lf 12684861595) (lf 3375485) (lf 12684861595) (lf 12684861595)) (lf 94905178124558541550665770) (lf 1540282755446358086) (lf 1144045712696787118))) (node (node (node (lf 303109) (lf 3162371) (lf 303109) (lf 303109)) (node (lf 6641602578041397330052) (lf 16912449543) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 5033730115) (lf 121510733455517)) (node (node (lf 1543675923) (lf 3424553) (lf 1543675923) (lf 1543675923)) (node (lf 15906218155) (lf 119858847760436) (lf 15906218155) (lf 15906218155)) (lf 120410416455883) (lf 12986944728738600452128)) (node (node (lf 88520954929301) (lf 3359067) (lf 88520954929301) (lf 88520954929301)) (node (lf 103916265447573) (lf 139653412798566) (lf 103916265447573) (lf 103916265447573)) (lf 15101206735) (lf 130307900137643)) (node (node (lf 6375596059) (lf 1089543) (lf 6375596059) (lf 6375596059)) (lf 855787295844155546) (lf 119311441764505) (lf 811091))) (node (node (node (lf 11342651529) (lf 3383707) (lf 11342651529) (lf 11342651529)) (node (lf 15503581351) (lf 14630469649) (lf 15503581351) (lf 15503581351)) (lf 55531042086981) (lf 1826911)) (node (node (lf 14161240211) (lf 3391797) (lf 14161240211) (lf 14161240211)) (node (lf 7449600047) (lf 12483166266) (lf 7449600047) (lf 7449600047)) (lf 5436448837) (lf 9445746397716005191840)) (node (node (lf 50031738724379) (lf 3309923) (lf 50031738724379) (lf 50031738724379)) (lf 101167016493206) (lf 14295916691) (lf 13429788191944442740780)) (node (node (lf 2214846489) (lf 14362386518) (lf 2214846489) (lf 2214846489)) (lf 8389107757) (lf 16711884953) (lf 8389615707))) (node (node (node (lf 1417373) (lf 3178773) (lf 1417373) (lf 1417373)) (node (lf 1400875) (lf 17046683665) (lf 1400875) (lf 1400875)) (lf 56630687883331) (lf 69825364418591)) (node (node (lf 117108525670547) (lf 3547567) (lf 117108525670547) (lf 117108525670547)) (node (lf 62125695672361) (lf 125358687682646) (lf 62125695672361) (lf 62125695672361)) (lf 15906611405) (lf 6778560549)) (node (node (lf 981886983818403986) (lf 3359091) (lf 981886983818403986) (lf 981886983818403986)) (lf 16711622837) (lf 119311307530437) (lf 62129856897071)) (node (node (lf 2885984291) (lf 16912523388) (lf 2885984291) (lf 2885984291)) (lf 1135011022027194524) (lf 122610245066955) (lf 141304224653501)))) (node (node (node (node (lf 1335429) (lf 140754603065534) (lf 1335429) (lf 1335429)) (node (lf 55528894308389) (lf 15033171975) (lf 55528894308389) (lf 55528894308389)) (lf 4228325409) (lf 53332555767837)) (node (node (lf 1695919) (lf 3178785) (lf 1695919) (lf 1695919)) (node (lf 3020251173) (lf 119858042454056) (lf 3020251173) (lf 3020251173)) (lf 14564335753) (lf 8265145767599913156766)) (node (node (lf 10671546515) (lf 3375445) (lf 10671546515) (lf 10671546515)) (node (lf 1482805) (lf 138553498501216) (lf 1482805) (lf 1482805)) (lf 16040714443) (lf 8121016421)) (node (node (lf 14832378013) (lf 3473789) (lf 14832378013) (lf 14832378013)) (lf 94905178124557991190806554) (lf 12617996332616565440534) (lf 62129856946225))) (node (node (node (lf 1351813) (lf 3227907) (lf 1351813) (lf 1351813)) (node (lf 1368103) (lf 10200743953) (lf 1368103) (lf 1368103)) (lf 6644392003) (lf 139103322218709)) (node (node (lf 3422740499) (lf 3244331) (lf 3422740499) (lf 3422740499)) (node (lf 12684992677) (lf 15704948788) (lf 12684992677) (lf 12684992677)) (lf 129207314784459) (lf 141302345490653)) (node (node (lf 101715631349911) (lf 3178845) (lf 101715631349911) (lf 101715631349911)) (node (lf 846777897163571348) (lf 17047568510) (lf 846777897163571348) (lf 846777897163571348)) (lf 5839167571) (lf 1071986469458493610)) (node (node (lf 10805829787) (lf 1187973) (lf 10805829787) (lf 10805829787)) (lf 4094124085) (lf 16711885015) (lf 1728691))) (node (node (node (lf 630801) (lf 3195149) (lf 630801) (lf 630801)) (node (lf 3288670245) (lf 15301640209) (lf 3288670245) (lf 3288670245)) (lf 14295802051) (lf 53332690034719)) (node (node (lf 46730922074131) (lf 3522869) (lf 46730922074131) (lf 46730922074131)) (node (lf 12819243183) (lf 117661971955796) (lf 12819243183) (lf 12819243183)) (lf 7315497029) (lf 6913040483)) (node (node (lf 10404368998033204142098) (lf 3457383) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 3825639465) (lf 14698569923) (lf 139104127639757)) (node (node (lf 53328528777241) (lf 15033475168) (lf 53328528777241) (lf 53328528777241)) (lf 95509714816837451367415836) (lf 51133398278171) (lf 8255135803))) (node (node (node (lf 253969) (lf 3162391) (lf 253969) (lf 253969)) (node (lf 1342104577746755618) (lf 102264782405656) (lf 1342104577746755618) (lf 1342104577746755618)) (lf 14430036163) (lf 123710025195727)) (node (node (lf 117110136316053) (lf 3227973) (lf 117110136316053) (lf 117110136316053)) (node (lf 97318457409680) (lf 136353804124246) (lf 97318457409680) (lf 97318457409680)) (lf 5436465223) (lf 15839568036)) (node (node (lf 1946378261) (lf 3506547) (lf 1946378261) (lf 1946378261)) (lf 101716973658265) (lf 117112149942421) (lf 69826438291503)) (node (node (lf 3422871587) (lf 1105937) (lf 3422871587) (lf 3422871587)) (lf 8523341883) (lf 999920078253867210) (lf 140754468831420)))) (node (node (node (node (lf 1597575) (lf 141304359002337) (lf 1597575) (lf 1597575)) (node (lf 125905424130211) (lf 15435874311) (lf 125905424130211) (lf 125905424130211)) (lf 4094042145) (lf 68725718556701)) (node (node (lf 270353) (lf 3195173) (lf 270353) (lf 270353)) (node (lf 4094042157) (lf 15704850472) (lf 4094042157) (lf 4094042157)) (lf 118760544960648) (lf 9371950412022486253726)) (node (node (lf 1253401) (lf 3490133) (lf 1253401) (lf 1253401)) (node (lf 11363464596172608782372) (lf 15301738596) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 8781650092566125297862) (lf 8121016361)) (node (node (lf 8117414157133615939732) (lf 3383707) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 103916399648923) (lf 999917878962176198) (lf 7584194641))) (node (node (node (lf 188423) (lf 3293443) (lf 188423) (lf 188423)) (node (lf 11342766243) (lf 12080021521) (lf 11342766243) (lf 11342766243)) (lf 14161584323) (lf 139103053717709)) (node (node (lf 10134659219) (lf 3440941) (lf 10134659219) (lf 10134659219)) (node (lf 3288719403) (lf 139650057355316) (lf 3288719403) (lf 3288719403)) (lf 129207314768067) (lf 141302345490593)) (node (node (lf 119309428007061) (lf 3342687) (lf 119309428007061) (lf 119309428007061)) (node (lf 12416606375) (lf 138555109113976) (lf 12416606375) (lf 12416606375)) (lf 6107619411) (lf 68727060930661)) (node (node (lf 10671579287) (lf 11275378728) (lf 10671579287) (lf 10671579287)) (lf 33539064504365) (lf 136904298930389) (lf 141303956054201))) (node (node (node (lf 368669) (lf 3326221) (lf 368669) (lf 368669)) (node (lf 92919941079177) (lf 1916945) (lf 92919941079177) (lf 92919941079177)) (lf 125908377182403) (lf 69825498701903)) (node (node (lf 46732801155093) (lf 3522875) (lf 46732801155093) (lf 46732801155093)) (node (lf 16040452267) (lf 126458065109076) (lf 16040452267) (lf 16040452267)) (lf 13758980293) (lf 6913024035)) (node (node (lf 120407060603027) (lf 3285391) (lf 120407060603027) (lf 120407060603027)) (lf 66524279119913) (lf 51132995624981) (lf 1135037413930598604)) (node (node (lf 123705863954589) (lf 15436128358) (lf 123705863954589) (lf 123705863954589)) (lf 139100906021037) (lf 104576584816600607743361050) (lf 68726792364093))) (node (node (node (lf 385055) (lf 3326231) (lf 385055) (lf 385055)) (node (lf 102815948431523) (lf 123155503644696) (lf 102815948431523) (lf 102815948431523)) (lf 15503909063) (lf 140202833862871)) (node (node (lf 7822230218758660702340) (lf 3211591) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 3557187603) (lf 125358956118106) (lf 3557187603) (lf 3557187603)) (lf 6375989323) (lf 1892455)) (node (node (lf 4093911069) (lf 3408249) (lf 4093911069) (lf 4093911069)) (lf 1116994424494424216) (lf 121510330671253) (lf 131407411994799)) (node (node (lf 11476967587) (lf 11274616839) (lf 11476967587) (lf 11476967587)) (lf 69823216705567) (lf 999919527894007962) (lf 2089087))))) (node (node (node (node (node (lf 155655) (lf 14093884496544365527102) (lf 155655) (lf 155655)) (node (lf 801734203301724323) (lf 12483354682) (lf 801734203301724323) (lf 801734203301724323)) (lf 140200551866527) (lf 51133398294605)) (node (node (lf 1433745) (lf 3490073) (lf 1433745) (lf 1433745)) (node (lf 129205167055019) (lf 136349643374616) (lf 129205167055019) (lf 129205167055019)) (lf 8486466157489704943750) (lf 140202699612375)) (node (node (lf 10256524826167014998022) (lf 3244363) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 12148170915) (lf 138553095848026) (lf 12148170915) (lf 12148170915)) (lf 100949364644900102929465414) (lf 131407143297191)) (node (node (lf 85837127663781805736280084) (lf 3539321) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 34638576115739) (lf 990910679573102740) (lf 1144045712696983758))) (node (node (node (lf 1089541) (lf 141304291885280) (lf 1089541) (lf 1089541)) (node (lf 125905692598437) (lf 1106032) (lf 125905692598437) (lf 125905692598437)) (lf 1441184869865881632) (lf 123709890977949)) (node (node (lf 1450129) (lf 3260711) (lf 1450129) (lf 1450129)) (node (lf 11879686315) (lf 102266661453876) (lf 11879686315) (lf 11879686315)) (lf 50033081278531) (lf 53332555735073)) (node (node (lf 10330428896601853558792) (lf 3473751) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 101716973740197) (lf 15435956326) (lf 101716973740197) (lf 101716973740197)) (lf 12396716465226540220432) (lf 1621361844068057128)) (node (node (lf 6375612447) (lf 3539327) (lf 6375612447) (lf 6375612447)) (lf 102816351084699) (lf 123709622509781) (lf 1007715))) (node (node (node (lf 1368199) (lf 3482023) (lf 1368199) (lf 1368199)) (node (lf 11745419427) (lf 14228267092) (lf 11745419427) (lf 11745419427)) (lf 1613893) (lf 9298167940976811278492)) (node (node (lf 12013723795) (lf 3178801) (lf 12013723795) (lf 12013723795)) (node (lf 7449468971) (lf 125356808634426) (lf 7449468971) (lf 7449468971)) (lf 5436448843) (lf 141302345375905)) (node (node (lf 7969822190145161576584) (lf 3514795) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 12819161239) (lf 14430150867) (lf 68726792429645)) (node (node (lf 14966841503) (lf 14227767301) (lf 14966841503) (lf 14966841503)) (lf 4094074925) (lf 16711950553) (lf 140754200232120))) (node (node (node (lf 1417361) (lf 3293455) (lf 1417361) (lf 1417361)) (node (lf 828755251310133384) (lf 16644186232) (lf 828755251310133384) (lf 828755251310133384)) (lf 8412670172895966150788) (lf 69825364451407)) (node (node (lf 99516071190675) (lf 3440961) (lf 99516071190675) (lf 99516071190675)) (node (lf 3288719401) (lf 139652204838996) (lf 3288719401) (lf 3288719401)) (lf 15906513101) (lf 59930162520101)) (node (node (lf 120409073868947) (lf 3482023) (lf 120409073868947) (lf 120409073868947)) (lf 66524279021593) (lf 12544200348022960848916) (lf 1957999)) (node (node (lf 1008894837821472912) (lf 16643981317) (lf 1008894837821472912) (lf 1008894837821472912)) (lf 1135011022429913260) (lf 121510733439179) (lf 14020088513050138345532)))) (node (node (node (node (lf 548899) (lf 141304358756543) (lf 548899) (lf 548899)) (node (lf 55528894275619) (lf 14362402902) (lf 55528894275619) (lf 55528894275619)) (lf 4228358201) (lf 68725718605853)) (node (node (lf 1695879) (lf 3244315) (lf 1695879) (lf 1695879)) (node (lf 1053944579064430763) (lf 102265856147496) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 14027382921) (lf 140202699579599)) (node (node (lf 10671562903) (lf 3490127) (lf 10671562903) (lf 10671562903)) (node (lf 1466515) (lf 15705309280) (lf 1466515) (lf 1466515)) (lf 16040730831) (lf 130857387475110)) (node (node (lf 14832345243) (lf 3391869) (lf 14832345243) (lf 14832345243)) (lf 94905178124558541550665754) (lf 1540282755446358038) (lf 1144045712428351662))) (node (node (node (lf 565253) (lf 3187075) (lf 565253) (lf 565253)) (node (lf 8412490009117514285188) (lf 16912539772) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 6644342851) (lf 139103053766861)) (node (node (lf 1812111379) (lf 3457321) (lf 1812111379) (lf 1812111379)) (node (lf 11879686309) (lf 123157382692916) (lf 11879686309) (lf 11879686309)) (lf 129206509478091) (lf 1585320401457250336)) (node (node (lf 84122774184073) (lf 3391835) (lf 84122774184073) (lf 84122774184073)) (node (lf 101716973625493) (lf 1917040) (lf 101716973625493) (lf 101716973625493)) (lf 15101206733) (lf 131407411765419)) (node (node (lf 4228112407) (lf 139269) (lf 4228112407) (lf 4228112407)) (lf 846779546229620890) (lf 15101272279) (lf 811059))) (node (node (node (lf 6198790635083801870468) (lf 3211529) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 8486285992611741450374) (lf 14630920282) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 11953940561512599404548) (lf 53332690034775)) (node (node (lf 7748434236364146507923) (lf 3424565) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 91277957943850287122169894) (lf 136351925076026) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 6241787981) (lf 9445746397716005126304)) (node (node (lf 50031738740763) (lf 3375461) (lf 50031738740763) (lf 50031738740763)) (lf 104465954029718) (lf 14698602707) (lf 139104127639781)) (node (node (lf 53328528793625) (lf 14630469637) (lf 53328528793625) (lf 53328528793625)) (lf 8389107741) (lf 9150593986187843240088) (lf 8389615675))) (node (node (node (lf 1679517) (lf 3195157) (lf 1679517) (lf 1679517)) (node (lf 32438747504683) (lf 17046839422) (lf 32438747504683) (lf 32438747504683)) (lf 56630687948871) (lf 105784551419033653416149022)) (node (node (lf 117110136283283) (lf 3424579) (lf 117110136283283) (lf 117110136283283)) (node (lf 7583703085) (lf 126458199326806) (lf 7583703085) (lf 7583703085)) (lf 8707854109071898132676) (lf 13134568224772871192612)) (node (node (lf 981886983952621714) (lf 3391859) (lf 981886983952621714) (lf 981886983952621714)) (lf 12416524441) (lf 119311307530389) (lf 69826572574799)) (node (node (lf 3422855203) (lf 17046683653) (lf 3422855203) (lf 3422855203)) (lf 1564735) (lf 122610245066907) (lf 141304224522429)))) (node (node (node (node (lf 1597573) (lf 140754602934462) (lf 1597573) (lf 1597573)) (node (lf 55528894341157) (lf 15033491552) (lf 55528894341157) (lf 55528894341157)) (lf 4228259873) (lf 68725987057741)) (node (node (lf 927837191354318982) (lf 3211553) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 4094009387) (lf 123156577386536) (lf 4094009387) (lf 4094009387)) (lf 118761216065732) (lf 9371954918371161194654)) (node (node (lf 14429642899) (lf 3391829) (lf 14429642899) (lf 14429642899)) (node (lf 33538661834789) (lf 139653010145376) (lf 33538661834789) (lf 33538661834789)) (lf 14966972615) (lf 6913040425)) (node (node (lf 12684861589) (lf 3506557) (lf 12684861589) (lf 12684861589)) (lf 105016045559979) (lf 119311441748119) (lf 7584211025))) (node (node (node (lf 1613957) (lf 3252619) (lf 1613957) (lf 1613957)) (node (lf 10846892702916925472774) (lf 10201735192) (lf 10846892702916925472774) (lf 10846892702916925472774)) (lf 97322144410151951708749891) (lf 123709890928797)) (node (node (lf 3422773267) (lf 3260715) (lf 3422773267) (lf 3422773267)) (node (lf 15906218149) (lf 12080513076) (lf 15906218149) (lf 15906218149)) (lf 120410416439491) (lf 123710025179345)) (node (node (lf 119309428007063) (lf 3277149) (lf 119309428007063) (lf 119309428007063)) (node (lf 828761849185206420) (lf 16643981424) (lf 828761849185206420) (lf 828761849185206420)) (lf 6107603027) (lf 129758144315562)) (node (node (lf 10805829783) (lf 10200743941) (lf 10805829783) (lf 10805829783)) (lf 4094124077) (lf 14564384921) (lf 1720498))) (node (node (node (lf 237573) (lf 3244301) (lf 237573) (lf 237573)) (node (lf 2751766537) (lf 15302008932) (lf 2751766537) (lf 2751766537)) (lf 15369543875) (lf 53332690001999)) (node (node (lf 46732801122323) (lf 3359035) (lf 46732801122323) (lf 46732801122323)) (node (lf 16040468655) (lf 119860995244116) (lf 16040468655) (lf 16040468655)) (lf 7315628109) (lf 6778806339)) (node (node (lf 102815008792731) (lf 3309929) (lf 102815008792731) (lf 102815008792731)) (lf 3825639449) (lf 14698569875) (lf 139104127639725)) (node (node (lf 6509830173) (lf 15301640197) (lf 6509830173) (lf 6509830173)) (lf 103916399665325) (lf 104576584825608357357961290) (lf 2072701))) (node (node (node (lf 385041) (lf 3211543) (lf 385041) (lf 385041)) (node (lf 1342104577880973346) (lf 116558433779736) (lf 1342104577880973346) (lf 1342104577880973346)) (lf 15503777987) (lf 140202833862875)) (node (node (lf 117110136348821) (lf 3293509) (lf 117110136348821) (lf 117110136348821)) (node (lf 1466419) (lf 138552827412566) (lf 1466419) (lf 1466419)) (lf 6376005711) (lf 15369535652)) (node (node (lf 4093878299) (lf 3539315) (lf 4093878299) (lf 4093878299)) (lf 136901614280873) (lf 121510599237829) (lf 13503521126143398363182)) (node (node (lf 3422904355) (lf 1187975) (lf 3422904355) (lf 3422904355)) (lf 8523341871) (lf 999920078253867162) (lf 140754468700348)))) (node (node (node (node (lf 1335443) (lf 141304358969569) (lf 1335443) (lf 1335443)) (node (lf 99517413499043) (lf 15436144742) (lf 99517413499043) (lf 99517413499043)) (lf 1441185969646010416) (lf 105180088500219139439820828)) (node (node (lf 401425) (lf 3227941) (lf 401425) (lf 401425)) (node (lf 7315267629) (lf 11275206696) (lf 7315267629) (lf 7315267629)) (lf 118761216065672) (lf 1843297)) (node (node (lf 18143619768341) (lf 3539285) (lf 18143619768341) (lf 18143619768341)) (node (lf 11363464596172608782356) (lf 136354743648356) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 1712209) (lf 8121098341)) (node (node (lf 1302559) (lf 3408255) (lf 1302559) (lf 1302559)) (lf 103916399583387) (lf 999917878962176150) (lf 7584194609))) (node (node (node (lf 319495) (lf 3326211) (lf 319495) (lf 319495)) (node (lf 127004935774371) (lf 12080783412) (lf 127004935774371) (lf 127004935774371)) (lf 13624729795) (lf 139103053717661)) (node (node (lf 10403094675) (lf 3457325) (lf 10403094675) (lf 10403094675)) (node (lf 4228259887) (lf 116560715481146) (lf 4228259887) (lf 4228259887)) (lf 981897982156300482) (lf 141302345474265)) (node (node (lf 6789122479188201341064) (lf 3375457) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 12416606359) (lf 139654620758136) (lf 12416606359) (lf 12416606359)) (lf 5839151171) (lf 62129722662989)) (node (node (lf 12819095707) (lf 12080021509) (lf 12819095707) (lf 12819095707)) (lf 33539064504349) (lf 123709622493337) (lf 17181909208))) (node (node (node (lf 630813) (lf 3162383) (lf 630813) (lf 630813)) (node (lf 101716168319113) (lf 1917073) (lf 101716168319113) (lf 101716168319113)) (lf 14295867589) (lf 69825498701855)) (node (node (lf 46732801187861) (lf 3178813) (lf 46732801187861) (lf 46732801187861)) (node (lf 12819226791) (lf 15705210964) (lf 12819226791) (lf 12819226791)) (lf 14832738507) (lf 13060754226330580041762)) (node (node (lf 120409073885339) (lf 3309935) (lf 120409073885339) (lf 120409073885339)) (lf 66524279119897) (lf 51132995510293) (lf 1135037413930598572)) (node (node (lf 123705863954585) (lf 1916933) (lf 123705863954585) (lf 123705863954585)) (lf 139100906021021) (lf 104576584825607806998102042) (lf 1711436586065690716))) (node (node (node (lf 647199) (lf 3375385) (lf 647199) (lf 647199)) (node (lf 129204227498147) (lf 125354526933016) (lf 129204227498147) (lf 129204227498147)) (lf 118211393151171) (lf 123710025162911)) (node (node (lf 7822230220957683957892) (lf 3227975) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 3959840803) (lf 126458467762266) (lf 3959840803) (lf 3959840803)) (lf 7449731147) (lf 6913024071)) (node (node (lf 6241394717) (lf 3424633) (lf 6241394717) (lf 6241394717)) (lf 1531963) (lf 990910679573217476) (lf 140203773485263)) (node (node (lf 12013838499) (lf 11275395112) (lf 12013838499) (lf 12013838499)) (lf 12819325103) (lf 1810525) (lf 69826438225983))))) (node (node (node (node (node (lf 286727) (lf 1720444884026638398) (lf 286727) (lf 286727)) (node (lf 1351717) (lf 14227767303) (lf 1351717) (lf 1351717)) (lf 17114325167) (lf 68725718605909)) (node (node (lf 1695889) (lf 3522841) (lf 1695889) (lf 1695889)) (node (lf 129205167022243) (lf 138548666662936) (lf 129205167022243) (lf 129205167022243)) (lf 14027382981) (lf 122610245099679)) (node (node (lf 10256777031044682629126) (lf 3260747) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 12148170899) (lf 139652607492186) (lf 12148170899) (lf 12148170899)) (lf 14027448523) (lf 15973802182)) (node (node (lf 10805813403) (lf 3187075) (lf 10805813403) (lf 10805813403)) (lf 34638576050203) (lf 1761367) (lf 1144045712696983726))) (node (node (node (lf 73733) (lf 141304291852512) (lf 73733) (lf 73733)) (node (lf 125906229469349) (lf 16643981319) (lf 125906229469349) (lf 125906229469349)) (lf 1597507) (lf 121510733455565)) (node (node (lf 1712273) (lf 3375401) (lf 1712273) (lf 1712273)) (node (lf 11611234469) (lf 116560312827956) (lf 11611234469) (lf 11611234469)) (lf 1486230763086635074) (lf 1585320401457348688)) (node (node (lf 10330428900450345598984) (lf 3490135) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 103915996995733) (lf 136354877866086) (lf 103915996995733) (lf 103915996995733)) (lf 14027448525) (lf 131407546245323)) (node (node (lf 2080595991) (lf 57349) (lf 2080595991) (lf 2080595991)) (lf 855787295844221098) (lf 14564384981) (lf 1007699))) (node (node (node (lf 1630343) (lf 3514795) (lf 1630343) (lf 1630343)) (node (lf 127005338427555) (lf 14362001425) (lf 127005338427555) (lf 127005338427555)) (lf 46734412128323) (lf 9298154428528259072156)) (node (node (lf 14161207443) (lf 3260721) (lf 14161207443) (lf 14161207443)) (node (lf 4228243495) (lf 126456320278586) (lf 4228243495) (lf 4228243495)) (lf 5167996997) (lf 9445746397716005191888)) (node (node (lf 7969822190145161560200) (lf 3539297) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 104465954128038) (lf 14698586323) (lf 68726792429613)) (node (node (lf 8191210140627843104918) (lf 14228168788) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 4094074909) (lf 15101272217) (lf 140754200232120))) (node (node (node (lf 1679505) (lf 3326223) (lf 1679505) (lf 1679505)) (node (lf 828759099802173576) (lf 16912449553) (lf 828759099802173576) (lf 828759099802173576)) (lf 1630279) (lf 69825364451359)) (node (node (lf 117108257235091) (lf 3506497) (lf 117108257235091) (lf 117108257235091)) (node (lf 7583703087) (lf 119861129461846) (lf 7583703087) (lf 7583703087)) (lf 14832738501) (lf 55531981545509)) (node (node (lf 837756402579759250) (lf 3506545) (lf 837756402579759250) (lf 837756402579759250)) (lf 12416622761) (lf 1531274456545656852) (lf 69826572574823)) (node (node (lf 1008894837687255184) (lf 16644087928) (lf 1008894837687255184) (lf 1008894837687255184)) (lf 1135011022429913244) (lf 121510733439131) (lf 1711436585126035516)))) (node (node (node (node (lf 9518817198302440767492) (lf 140203773386943) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 29140078370853) (lf 14630469639) (lf 29140078370853) (lf 29140078370853)) (lf 4228358193) (lf 53332555767885)) (node (node (lf 1433759) (lf 3277083) (lf 1433759) (lf 1433759)) (node (lf 1417261) (lf 116559507521576) (lf 1417261) (lf 1417261)) (lf 14564253833) (lf 140202699579551)) (node (node (lf 118208171548823) (lf 3178833) (lf 118208171548823) (lf 118208171548823)) (node (lf 12550824099) (lf 15033303136) (lf 12550824099) (lf 12550824099)) (lf 13893198023) (lf 130857387475110)) (node (node (lf 10805813397) (lf 3416479) (lf 10805813397) (lf 10805813397)) (lf 94905178124558541550600218) (lf 1540278906820018198) (lf 7584211053))) (node (node (node (lf 1122437) (lf 3195139) (lf 1122437) (lf 1122437)) (node (lf 8412526040113556504708) (lf 17046683655) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 5033746499) (lf 139103053766813)) (node (node (lf 3422724115) (lf 3162411) (lf 3422724115) (lf 3422724115)) (node (lf 12685025453) (lf 125356405981236) (lf 12685025453) (lf 12685025453)) (lf 120410282221763) (lf 1585320401323032608)) (node (node (lf 101715094462613) (lf 3440987) (lf 101715094462613) (lf 101715094462613)) (node (lf 103915996881045) (lf 16644915320) (lf 103915996881045) (lf 103915996881045)) (lf 1008921229322190992) (lf 130857723322570)) (node (node (lf 6375596055) (lf 1187845) (lf 6375596055) (lf 6375596055)) (lf 855786745484361882) (lf 136904298930391) (lf 679987))) (node (node (node (lf 237585) (lf 3326217) (lf 237585) (lf 237585)) (node (lf 1384489) (lf 15033171985) (lf 1384489) (lf 1384489)) (lf 11953940565911115702276) (lf 53332690034767)) (node (node (lf 1220629) (lf 3473717) (lf 1220629) (lf 1220629)) (node (lf 11879702699) (lf 138550948364346) (lf 11879702699) (lf 11879702699)) (lf 7315529805) (lf 9445746397715736690848)) (node (node (lf 50031738707987) (lf 3391845) (lf 50031738707987) (lf 50031738707987)) (lf 104465551376534) (lf 14430134467) (lf 130307900350669)) (node (node (lf 6509830175) (lf 14630821978) (lf 6509830175) (lf 6509830175)) (lf 68723570810925) (lf 1794139) (lf 8523833435))) (node (node (node (lf 1679533) (lf 3227925) (lf 1679533) (lf 1679533)) (node (lf 32438613270563) (lf 92369177608216) (lf 32438613270563) (lf 32438613270563)) (lf 12027736546106338197510) (lf 105785658228184424664121374)) (node (node (lf 99516339658901) (lf 3178821) (lf 99516339658901) (lf 99516339658901)) (node (lf 7583703081) (lf 15705227350) (lf 7583703081) (lf 7583703081)) (lf 1695823) (lf 130307497435301)) (node (node (lf 1286173) (lf 3424627) (lf 1286173) (lf 1286173)) (lf 16711622825) (lf 121510330785989) (lf 69826572574767)) (node (node (lf 6644080675) (lf 17046741118) (lf 6644080675) (lf 6644080675)) (lf 4228341807) (lf 122610245001371) (lf 139104127525053)))) (node (node (node (node (lf 1204359) (lf 140203706269886) (lf 1204359) (lf 1204359)) (node (lf 88255274378863047984037892) (lf 15301640199) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 4094107697) (lf 68725987057693)) (node (node (lf 1187857) (lf 3277089) (lf 1187857) (lf 1187857)) (node (lf 7315234859) (lf 125355600674856) (lf 7315234859) (lf 7315234859)) (lf 972891882010476680) (lf 9371954918371161129118)) (node (node (lf 14429708439) (lf 3424597) (lf 14429708439) (lf 14429708439)) (node (lf 33538661834773) (lf 126459138850916) (lf 33538661834773) (lf 33538661834773)) (lf 16040714439) (lf 8121098343)) (node (node (lf 14832345237) (lf 3539325) (lf 14832345237) (lf 14832345237)) (lf 105016045559963) (lf 122609976631447) (lf 7584210993))) (node (node (node (lf 1105927) (lf 3260675) (lf 1105927) (lf 1105927)) (node (lf 10847144907794593103878) (lf 11274616849) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 13356277955) (lf 139103322218701)) (node (node (lf 5570256915) (lf 3309867) (lf 5570256915) (lf 5570256915)) (node (lf 15906349229) (lf 136351522422836) (lf 15906349229) (lf 15906349229)) (lf 129206509461699) (lf 141302345490649)) (node (node (lf 88520954912905) (lf 3211615) (lf 88520954912905) (lf 88520954912905)) (node (lf 846776247694688404) (lf 16912449648) (lf 846776247694688404) (lf 846776247694688404)) (lf 5704933443) (lf 130857655943338)) (node (node (lf 12819112095) (lf 10201636888) (lf 12819112095) (lf 12819112095)) (lf 4094124061) (lf 136903762043033) (lf 2039929))) (node (node (node (lf 368645) (lf 3260685) (lf 368645) (lf 368645)) (node (lf 89462576903014139050622984) (lf 15435874321) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 117111747289283) (lf 69825498701911)) (node (node (lf 29139004497941) (lf 3391803) (lf 29139004497941) (lf 29139004497941)) (node (lf 11745452199) (lf 123159530176596) (lf 11745452199) (lf 11745452199)) (lf 100344827939109294114947140) (lf 6778806307)) (node (node (lf 120407194837147) (lf 3309933) (lf 120407194837147) (lf 120407194837147)) (lf 8120639541) (lf 8043744303020015894674) (lf 139104127590605)) (node (node (lf 6509830169) (lf 15301910628) (lf 6509830169) (lf 6509830169)) (lf 103916399665309) (lf 104575551798932480008470554) (lf 68727732019293))) (node (node (node (lf 647185) (lf 3227927) (lf 647185) (lf 647185)) (node (lf 102816082665643) (lf 117657945423896) (lf 102816082665643) (lf 102816082665643)) (lf 14430101703) (lf 123710025195679)) (node (node (lf 6641530511650192507012) (lf 3342661) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 3959857203) (lf 139652339056726) (lf 3959857203) (lf 3959857203)) (lf 7449747535) (lf 129757741613220)) (node (node (lf 6241361947) (lf 3252619) (lf 6241361947) (lf 6241361947)) (lf 136901614280857) (lf 121510599237781) (lf 140203773485287)) (node (node (lf 6644129827) (lf 10200743943) (lf 6644129827) (lf 6644129827)) (lf 8523341855) (lf 999920078253801626) (lf 1153060608667254972)))) (node (node (node (node (lf 1597587) (lf 141304224751841) (lf 1597587) (lf 1597587)) (node (lf 125905692565667) (lf 1916935) (lf 125905692565667) (lf 125905692565667)) (lf 1441185969646010400) (lf 123709890978005)) (node (node (lf 663569) (lf 3309861) (lf 663569) (lf 663569)) (node (lf 7315234853) (lf 136350717116456) (lf 7315234853) (lf 7315234853)) (lf 118761216049288) (lf 53332690051153)) (node (node (lf 31337759301653) (lf 3359063) (lf 31337759301653) (lf 31337759301653)) (node (lf 11363446580124630417428) (lf 138553766936676) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 62128917192783) (lf 7584129065)) (node (node (lf 2214846491) (lf 3441023) (lf 2214846491) (lf 2214846491)) (lf 105015911276715) (lf 972895731106496662) (lf 62129722499121))) (node (node (node (lf 581639) (lf 3350935) (lf 581639) (lf 581639)) (node (lf 11745435815) (lf 12482723857) (lf 11745435815) (lf 11745435815)) (lf 14161600707) (lf 9298167940976811344076)) (node (node (lf 12013707411) (lf 3522861) (lf 12013707411) (lf 12013707411)) (node (lf 7449485359) (lf 117660227125306) (lf 7449485359) (lf 7449485359)) (lf 1053955576194228418) (lf 141302345474257)) (node (node (lf 7969714099905612644488) (lf 3408225) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 12819308711) (lf 139654889193596) (lf 12819308711) (lf 12819308711)) (lf 5839151123) (lf 62129722662957)) (node (node (lf 14966579355) (lf 12080685108) (lf 14966579355) (lf 14966579355)) (lf 68723570860085) (lf 16711885013) (lf 17181909176))) (node (node (node (lf 630829) (lf 3211535) (lf 630829) (lf 630829)) (node (lf 6789194545579406164104) (lf 917521) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 15369609413) (lf 52232909938767)) (node (node (lf 83417800140907063963435012) (lf 3350935) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 16040452263) (lf 14227996756) (lf 16040452263) (lf 16040452263)) (lf 15906480331) (lf 1876069)) (node (node (lf 102815008776339) (lf 3342703) (lf 102815008776339) (lf 102815008776339)) (lf 3825541145) (lf 1531274456545771588) (lf 1067481769849749676)) (node (node (lf 123705863938201) (lf 1917061) (lf 123705863938201) (lf 123705863938201)) (lf 139100905971885) (lf 122610379350227) (lf 1711436586065690684))) (node (node (node (lf 647215) (lf 3408153) (lf 647215) (lf 647215)) (node (lf 129205167038635) (lf 126454038577176) (lf 129205167038635) (lf 129205167038635)) (lf 127007486173379) (lf 140202833862863)) (node (node (lf 1237015) (lf 3342663) (lf 1237015) (lf 1237015)) (node (lf 3959840787) (lf 15705260122) (lf 3959840787) (lf 3959840787)) (lf 6375989319) (lf 6912794663)) (node (node (lf 4093878293) (lf 3449251) (lf 4093878293) (lf 4093878293)) (lf 34638710399003) (lf 990910679573217428) (lf 140203773485231)) (node (node (lf 11476983971) (lf 12080021511) (lf 11476983971) (lf 11476983971)) (lf 12819325087) (lf 53332555817045) (lf 1720444884832075870))))))
set_option maxRecDepth 524288 in
private def p2471401 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x294450a8b79050a2eac04a840517162c4c5ae8ad7073e2e0457487f716121cb439587a9102e204c5d081c310322c445878b5112f621044658baf0ff20ec45c3839907b212f455684db173a0c6c10386f6975f21cc58a8a51142a2de41428bab012a10141cf872d102e2e2c5898813037e1fb45d14bab97162c4c4398b1516f20e7c143827f14a228544e984ad096e01c401183dd02b20c445d44b818e5a0a141438a51142a274c5ad8b81012a143c25b85110b46008c06287b497031014347881696bb2e2c589839f16f209fc52889d316ba137431e807096bb2e2c5898b79073e1cac1438a1513a61fe45c38399004622e62a587b490e72e2c589839f16f20a14143827f14a228544e987cf17022be425d84b909662e24011809500e20594188862f17591fde5288a1516f20a141cf827f13a62e2c58988b907ba01c42568095033a13742618287170e008c05483d9155a0e541cc83b10e5a1ea43d38a4f142627443fb88171032192c0e18b11161e2e745a8897912f6212c420891f1196163418e831b01ba036c10a806110a220b4439810491732e2c5898b79073e1cac3fc840116f20e7c5c58b1304fe29444e984dd00e206343178af902de2d742fe872d09420a1413587a706fa285452789d110260ea440b88190606192c2888b11161e2ab404a85610abe2d440ce80d5089625e44bd884b108224ac45c85d702a22224416885100c21cfc1e2821505da0a8a5c5c39f16f20a14143827f14a228544e987c90f962c5457c84bb097212cc5c48023012a01c45d58165062210140cc83a896bb2de41cf872d050a09fc5288a1513a61374038862f15f21f3c58a8b5d102620442028b8a96bb2454420897b16ba20645884bad875207142fa4bab873e2de4142828714a228544e987c90f962c5457c84bb1742008c5c9c1650be91fde5bc839f0e5a1cac1428b9316261fdc1ca8b8110262c525c9ca51142a1f243e58b1515f22e844084b8b8a2202521cfcb79050e28544e98b93073e1ecc5c48af90f9e2c545c58ba988020ea25d3c5cb14f52e962c68561172b2e6c48f4b8b93a628545bc8287073e2e2457c87cb16262e543978b0f0e9a2c245288b711726032c0aa8b8b0e3a2c425cac9d3142a2de4143839f17122be43e58b130f9e2c545c987290eee1fcc5878b9516150e7e5bc839f074a1ed25c8c71116150e7e5c8839f0bf62be43e78b151733100440b4b91942a29445c9839f0bf62be43e78b1516fa10145d1439f97262de4142828704fe2e4457c87cf0f962c545898b99073e2e9440687f4974b2e4c5d1c30907512e6639488090fe50e7e39787e910260e7c3da4b9194a228544e985f917422c543e48b13172218bc0384b9396f20a141438a51142a274c1ce8b93162a2e6458987cb15f22e242fd8ba18d161a2404a4b9997262c545bc827f14a2274c1ee8b8d00e21cbc3bb8b0f16162e543f884e717312e7e06a8560973b0d441a44b9b9096244a5ccc7110de22c225cbc84b123e162a5cac8190e2e2c425c9cb79073a0a1c13f8a51142a274c3e487cf16262be41ee8071172318b42fc8b898aaa154c0114b7f8c5a01c25bccb7914a228544e98b7f162a2e445be873717260eb41d5830f06222e240114b93942a29445bf8b1517222df439b873116f2274c5c68b8716261f2c57c84b9012a100c5c283ae97232dfc58a8b7914a228544e9840507560ebc3d9830f0622008c5c38735171a2c4c3e58af90d1617ea5c6c3dd16e12e1e52889d3097612c457c87cb16260f741ed807096ff2de45288a1513a61f243e78b1315f22dfc25d8b81075a2e16187831100452e063e48b1307ba2e025bfc73516e20f7431783ad0f6617e25bcca51142a274c5bf818b16f2058c5c18b7d162a1f245c08b1316e21cd25c1c7310e6e0adc26f807096f32dfc0c58a5113a62be45c187cb16f12dfe5bf816506222be41d387cf08022c525bfca51142a274c5c6816302ba2dfc011830f074e2e14398873716e212e458980950f922e1a5c6c9d3142a2be43e78b15171a008c1878b8f88020e9a5c6cb8d06120e9c5c28b890e6d2e3657c87cf162a101418483a696ff294450a89d302c605745ba84bb16e21cdc58987c916fd2e2e57c81690f9e1f2c0c68b15162620643fa4b8994a2285425d84b715f202543e78b8788062c525c2c1bd14a228544e982e1012a1df42898b150e6a1f243e78b1315f205745b84b8395f21f2c58987cf162a1cd452889d3072e062c1ed8071095a2e0c0df87310eee2c3c58587171622206440a4b8395f21f3c58a8a51142a02543bf8730970329444e987c90f9e2c4c57c83db096601c25bfcb1516fb1dfc3be809496f7217c429c0611062214a5bccb7116252dde415800e96eb12ec39a4b73801e0184415898710a12dc63aa875300e12dbe25c86890be52db639d8b6b87921f7a5b4c47b0b352d9e23884b508852d960078081105e262442f4b6390be02025b0c84313212d7e1b6814496bb206c5a88b0e96b7153c2a8802296b308f43854b578222167a5aac47b16a7090c3854b518f720d441b0836306ae2a5453d8aad0e2e1c745858b090486089c0258264969f03cc2c04b4d844e1bd25a5cab10e2e2ad25a4cadb0e2e2b7a5a3cb43168b2c74593871116692d0e5a18b170e2e2c6a5a1c7130e3a2c925a0c031017a06240b3808300e1) (q (ReplayFast.packedGroup 6 0x2fdc4e0830906920ea41d88323083a26f4177836713712fde01583b9176e10744de82ef17ed0b0616081c9186a30ba621c683097217ea61ac9c9034e052407f80550002269c62189ed186a041c2008875138220c43e9888b02a5310e3e487cf13d227342a686230ce217d261acc430cf6273440a87cb103627a222bc4570af92fe63ac807085830b045fc8c34988f18442b34bf99392075c4e88c4717f227b2623c1a700aa00044d383f302a2041c445898910e930d616089e5046a048407f8c34988b12042d14c43935e26a42a686850bea17ec2d181c7102e10f426e850f16fa12fa620c97b187f263c4c64c3587da00ac0148027082a10443dc8c3392f626044208845119622b41918257137a2fde4dc830106ce0d225decc0311910b064e482c113ca08d409081a701fe015400089a7020e21d4418888b177a05425f7c5a90f852ef65fb89b917de27641be802b0052009c0eb89d117f230cc4de82f7063e232c42088a9177a095a619c5af135200941808bbf06d60d24125824918692fbe61989ed17de30ba61ec5a90f812fbe01580290b5e2fbc61dc36b0f852fde1b78c3b13b2090c1a58bf709022d4a5e2c02d00522f1261dcc3313da0df4015802903ae274461b8bef937a2fbc464884b133230e6400876713c130de2d7836f135200941808bbf069208fc11d8c3588162d6c33e859c98672fe4617c1d713a130b63258802985715142cf4c178b661ef25fcc5af17eb20743de42c18242069c07f80550002269c08388751062222c0a88c23058227625f3c65110050b0616088a597f226e2160c243182a26f417b82c0914315142d2867b0b390b060158029048630aa128c02d005225e44bd884b1082266448a8563138a15142d2859d0c9619ec60b42358242069c07f823304a226e411a82c1114227941b7834b06121efc4e087cd0fa2075c4f489ed10362742450c7a9137208cc61642c78a8e2fd211ac9b9046601540018001134e0fb41638235114220c44458151070a0dfc1a6836f13ca00ac60a89bd0593307c18d42c181fe069c0908251114a26e4119802b00520b244f2836f177e0d341a589bd05ea0c243df89c107660c8c16088c913b2212c38489990eca202c40089ec859303fc0d3812104a226e461782f5046601544d68001134e30541a789bd05ee27040a88be70802222c27789ed1062217c3dc808112f20b246124c2f824209446174c3192f21ee2617c9b9046603fc616c02b005230ae60a8c20914712ec2fd42c180aa26b40158029000600044d383231192212c46a891f07160b0411a88a1114620c441a888b10c2054c5e780809853075c4e888030c9619844e68bf58c3e17d2469c84911a5229612889b9046604840d380ff00aa000c00089a7020e21d443c8c15106220e44de888b114a05440a9823505ee1f4c16382c117c6232442588d517e9309e60e8914984b212c4cc880098471c5c4f04c21937a0c7c60fc8cb183b210460dc97b0f71306660287b8982f200c4f64c1586020d9c1a54c13908e246a608c31f181f246c606c94511a1302e4c7891498130dd43e14c078a8a16942ce867b0ce227b43e789cc980b25e4601c99b133130064d48025044e0cc418383050dea11540114bfd8d0a168a5f8cbc102a52f6630087e0979b20b4457827084a308cc09081a701fe00b40158029179a09445ec8bf913ca2efc4de8bfd17e21e9c3d4831f11a2211c48d8563138a075c4e885bb0f7a2ffe40e881f13da1f244f44bfb93821f344f44bf189de08cc5df89bd029226bc02a89ad005600a40128001134e2fc44e081510612222c1a7883107da100442f89ed0102075c16489d11002266442588c906460ec41e489e9103e2e2e3fa83ad0fe618e42758b8a97e32efc4de8bf105ee2324468884b108e235448d81d7076627445fd838a97fb2efc4de8be71382075c1d98bf113a2232c4688841108e238c48d841d17f700b401483ed07e627b440e88150f7a19d42dd89cd138a14ec2b14bf98e4627825fbc9a9004a2fce186830b004508de4d68003134e020411b886112ee228a5eccbcd046604840d380ff00aa26b400089a713922fcc4f28107177e21d443b8879137a20c441a883911162184452815102a60bdc5f187d31192212c46a8bd901020b1c5fac3b307152f6600189a700fe2f6411b4bf38e362eec4ec4bf1977e2f8c4de4bef85ee0c7a5f6c1510fa6054a5f5c38b17d3212c46a4be786120d3c5f2c9af13520ffc1fe809497c70bdc5f0c02b00520c7a5efc47b17852f76230849e97b71d343f94bcd979a2f6638c89e097af16fc3de4bd5924625fc4cf48fd92ee23f25e9c081178e217a5e8c4610ded2f3e29d865f08da162a5e6c2c100ae000c4d38237178e22825e5c58b1793119c3854bc7906222c41384bc58a6a158a5e1c5450b4e167a5a8cb5111952f064478839116a09c25dfc30106d60d2a5dec2ef13c12eee23d870a9773256c45a4bb785ee0efc18d4bb589ce01c25d9c1990c8a13742758734976303b42bf4b8189ba2e025d7c5450b5216725cec51717392eae3c1851701292e861438736973b0b8404a4b8b855601c21cfc39f16192e1e1a7834706e204625c0c4df0fe10e6e3d9839b0be92de613b83aa96bb157c233844508852d464c7897a92a729ec06d8aac90e725944a947f7819e15821cfc873162a) (ReplayFast.packedGroup 6 0x222c41888750002269c0834c6b8a9a2732139c05901fe09cc63589e4990311843784c6b994e30de1b2835d137226f4611cc1516c3090c611437f86c6321a139c05901fe09cc1f68c4b06fe26f241ccb6111990dfe1f6814906aa327c1d8837f17462702139cc3700b2069c07f8c6b04e627b464d8c6b06a220644f0835506be26f44dc8301177e312c121840113b220e46044c018c22320462d4be596c2245a41cc71113aa089c6008335032a0fa415782b704d2124437c427381fe069c02c8c3718d6326c635835506be26f44dc8bbf0486276461c824313b226f418083511332212c470893d04e6108441c89e9103e27444f086570f421ab241cc9991096244c41c8c09116b16ec42fcc5b138920e64cc884b127a274432b86a91812184420bc5bf138909ce1d88331044e275438889e08007266442588e100aa26b400089a7138205445f2888b111e13bc418883910be22d404087730006108417389e08007268442288c300ae000c20b8273059931ae0148027025221f4440884b108626644728c6b18aa26f464f8caf196627b265ac2430e1132ce0a483b1175227041d98c5513792ea61848ba8995f009c014812910fa212c4cc88811086239465784229963195c4014c6b8292107c2118caf13da20644f48c6b077210044e04caf80aa26b400089a7100620043348661057e319a61bc059186e0d8c6534cad8d1a32ae3c08810995311ec3834ca78052009c6434ca58e4626e4651c243182930de02a81a70002269c08388751062222c0a8805901fe279461b83ed06fe312c4de8355193d3286601893c993f00ac014802702520c8c64bcc8d10fd30de4f28055034e00044d3810710ea20c4445815302a2272402c80ff192e0d4461b87be993b0b7404a4c9b86a21efa64cc843128130de64b837d005a00a41aa835f137a26e46258c3713da206440e880d13d227445d783b90c0227142b38c8192361f844238994986f00b401487fb186e32044e889c50ca217fc401856717372e6c4cc4c97805a00a4013812910fe2204420884311962454472894117c626f45df8c4b05ba325c64a85af0b5227444e285ff0acd325e1be841f077227a440c881f13da102c4e881c50ca22ebc35485ff138932561b587c0992732344714c91910a211c4c187b8991f196c35684f789ee1ffa646c98f1195322e2b18bc50a622734644c6710b39321e3dc8129190b260c641c945110932062d48c0898ff118437a4c7d9872200c4ec864b18f711ec2d04c7988ba15f263bc99b11c131d6421897c98e72314638c987111131be4be897f11c931b64018503100131ae1d883c9077226f44e08c6986060ea2633c08102a6217c631c98911152fb602a800117d931862df87c298bf090c11389d90e222752160c2c1119130a63dc8c0510052fde2c585010ffd2df63b687fe8583212c4cc880280b30b04090814901fe075c4e8805916fa27946318c2896fb2fdc6338b7d18c227b25fbc7a9005600a45fb8c4b13da26f43e4831f13d2207c62f4c6398c6319e4f48c658f9a1f244e0840113d9318e4d789a918c227b4203840918a3314404a4c618fa21f3c4e089cd13ba2f943118673097217da614c7a9005600a4610823586020d241b388a480b3075c1608235024203fc02c8415082230a262ec36f189b095c4dc4c3387b20ea2614c3ed13a200ac014802718521ee44f28c4b137a0c8c4658c5f1082207445489ed04ae0fcc4dc89c106de0c241a44c2987da00ac01480271865016602c81d713a20b0411a8121034e052401580291852279462689e918ba31544de8c5f07920c8a62fc8d1108e246c62d89c50b761ef262ec9d1103a27844f68c5718ba26f262bc02b00520f2419188c91196315c4664c5d903a27b44f0814900aa26b400089a706020dac62c83b10772106c4e0815117ca0eb444584ef04d620c442f80810ede200416689a112ca230a62cc81d13da278462c8c5b138a16ec3e14c5b805a00a46274c599226245448b8c5790962104421899911c62644400841d0f261f7a626c02b0052207c5be89ed189a315c4de831f06460bd417b83b113822e2e4d780251715315e40f8c5586d61efa5bec81f135e26a42038409012a19fc5be4c2980b2075c4e88121135e26a461489ed0802101c20489c1012a31444f483b90f7225ec4be88411086263447287df083a1e744f04c53844e1bca628c67f10362df6408877d13b91626231807080b30b0407f81490242075c4e88b7d13da069c02c8055135a00b40158029134e30a44f28c4b137a31444f483c90646232446588cd11a2212c4208843108e2664471899112362004401841d0fc216243348661057e158c040861d10ba261c4994c5181fe312c4de8b7d13da00ac0148c4d06460c7c1d883b305ea0ea44e04c4f8a66158a626c8d1108e246c464884b1332207c016802910061ef42c485bb0ac62712625c30106d60d22614c2c10242052401680290f7225e44bd884b1082266448a88030b1219842b189cd138a151c6144c4987721f825fbc81d135e26a440a88130cfe1a0404a878305be27641a689e106de1c644dc4b7d97ee279440e89af13522054409868116fa277261ac7b11192266c4b54bf797ee26bc4d48815102619fc34080950f06308e61189d897ef00ac014881b0f7227844f4897b12fa210442188cb11ca))) (q (q (ReplayFast.packedGroup 6 0xdc43df48a98e721e8a442c9e5000226d42e588849117212c4cc8cb0910b1f0c00083711369220e5ea858a90ff25fc491483f972a162a376c99b123d09461bb82358b961f0a001c5b70f85000607f800113ca30dc128800113ca03fc015802900061ea461087b90dda27b44d789a90052009c4c18847110a04a40eb89d1046a3194204840718a227a2376c7a90f4a00ac01487d10f921f3c4e089e9139a2774610802d00560f643dc897b108224544a78c5b138a18a43fc87390e9a1bb44ea400384a200044f2800301fe20fc4f6802b0052009c3dc897912f6260c4258841108e23544658915129e26344428c5b025227140e481d713a221fc11a89bd063e0c8c5f182f50f5a0ec41e489c113d2206c454487f935e26a42048401080e270404a867f10fe204428686cd0bfa18cc62489e890ff0fb440d880b13d20ee43ef838f0e7209ac441483f80022794128802b0052009c3dc897912f6260c4258841108e26644658915110a316c09489c510fe0c7c19182f5082220fa43fc00113ca09443dc897b1082245462d89c512f2212c4cc80ff137a0c0411a83ed107f200c330888a84a300044f283631392094407f8001107e2792433c3030f6920fe3dc87a7005a00a4013897b130621044238915110a158c09489c503ae301c4e8425181fe00044f289c9107e0d740158029004e1ee44bd89831082211c465888506460c7c09484110f5e075c12889d0907f00044f289bd01fe278438b8ca513b113de27a84f6882f00b40148c468243020441f8866800303fc0008121082e326c45589bd082e1ea40158029004e0c7c3de88cb11a22104423887f123604a462d89c50b7630ba455cc55082f1ea40158029004e105c4de8355063e232c420887f0252075c4a64417935200946258bbf06020dac63289e9103227b43e887cf138227341ec833103f208de5c487b4824303fc00082370242105c64d485f877e0e3220bc41706aa26f220bc05918962efc1f6835f1372090c4ec841713a220742dd89ed138a30e45cd8c5a882f0fb420b89e9103227b46588999109616fc489885e882f0c0445589c10772300420b48ab87da10044f68657196226644258913127a316c35489c50c02222e4e688458a8e1ed211bc00101fe000c08182370f7a00ac014888b03ae27442dd89c518aa26f462d891912362114423895111a20c8c18f83b107920ecc17a87ad13d22704454c9af005a00ac0128b8b0fe61fd40c6873909d601c4376875913a9222e0168029004e04a443e887f10962104495891518aa26f464f888b076227a43fa85fd0ace27142dd862913a2273429d864d0bb108de0158027046e274440f881d13d227844f688ab115a26f46258bbf06020dac61d83ed046616ec4e28c5918b60ec420d891506622104454825718be26e2456c02b0052009c1e4832318ae232c1f683f3082a21044e088a906120d241a7836f04663132455c81f13d200a4013812910fe210448a888b137a22d461d488b8792327a11bc2370f76075c01380290252220442188e510fa212c4cc888b18960d244de8309193e0ecc4e0488b87da107c65889ed103210044f483b9138108de0eb823691071cc44ee4237804e00a40948883108a22b44408843128221f44258999005630ec4de8c9f07920ecc4f489c110320c244f089ed0cae200c35687ff07da0fd4207851f0ece0d2411b8c5c800303fc4e48001115626a4012835506be26f44dc8bbf060208ec44548ab9156269c4e88b5b8b5e1ef24d6c54d1911269e3d3802d0052009c4d385a9138a158c48a884110fe075c09449a78f7a22ae3d487a7115625365ff89d0915726a4016802b0052009c01281d7025221fc44088411086232c48a8941063e158c4de89c50a8a16a45d7859f0c961aa42fe857d0afe10dc076802311130c143da40019392222400048a786a21f02444c5b300b120d648a898f127d01661a887c2800327242d9800080af23341c6884311b100063de89c90b66272407f802d0052009c00089ed103a20644e889e903ae04a443f88811082210c48a894100ae2ebc62389c480af192c34286a90c022732000c889035a0fb44e480ff135226b40128001134e0fcc1fa89c1020e0c24625834910ee0d3c4de836f106a08cc4dc886100ae0204425805913320dfc4ec824911172d6c3da4889939216cc0148027111227b440e881913a227a44f081d70252220442188e50846107c17783c9137230244de4889939203fc44489c51116274445389131096266463e48a7805a00a4645488b805a00a401381d7025221f443f884b1082266448a85670bfe27342a68c2d0b3922264e480ff0a8a2ebc2cf864b0a8a00b40158029004e11ec4ec88031332212c43e894d0252075c4e8881f0d6627a44f0857d08c22754369873b0dd920c61ec87f8870705941d7437f8ee21ffa139c97f11550166325866518d6167202bc02b0052009c45388c904ae103c191405590721f82001c0ff0052009c0d3805904e620c4001837f13c9000e5f68889105a237402a835506be326c4de89b9177e312c121823313b2000c4f6840110322fea001c3ed0fa21f2400189e9103e27844e887670cae201a02ac1490f52015c02a802b0052009c094887f1102210442188cb11ca0c7c4de8c4b07da107c1d8838313820f4c5d487c913d920c60d3827317da) (ReplayFast.packedGroup 6 0x34fe11382689a7b1ffc40387d107da332e5d18a4096bb019c0318ccb0c8217842ef854d16ba34fc2ef8b5d1996019c03186410a9a178469e8a650e3a295269ecd3714b2297469e8d418e22295269fca5d1a7b0214032874d0e6a1ed41848d3b86160a2269cc47b14b134de05380a11a6b11ec2d9849c9a6716cc3e14d3186ee33d451a4d2181b60c7a665c6b10d66332c3de8a64999729b46658d21147934be06d8d27984e1582690c5df0ce229343e78a450a6a2d7432585fd06ae30c4425892b133217642ea87ff10060524250876507da0fcc520830907521fbc679c72f14b9332e2ef8671149a29143588b5d0bfa29b4325853501460284679884b12f2332c6868a351a1f04440a24d0d86c61ee2679c7cf125626642ec880302920fb4180880307e630cc5204b5d8bbe019c03186490ce2191a2efc64b0bfa021c04185df14da1a6434d86b10c46178c6798d0d14d229943e48d1d0f7225e44bd884b108226644c68803194a1f841f683f3147a0ec46348a408bbf019c03185df0c9219d432345df8106021c69086930bc229145248d0f0bbe349c697830b0602299432585fd13ea26cc51e830d00463004299897912f6212c420891f122a2d742c54d2f8bfa211c696c8190f7d211e1b888469a57119c5cb4d2980ca26cc0fe822a908f291451a8847060228f2423c35105ea32dc06d891b108e2344688c31d06123442693c5df0f693496490898f12d922964528914972b162c5ca855e9a471c445304d218bbe291452485fd014602843588cf31a1a299468e87b912f6210448a8ce1019e04fc51a80db147a347e18087b49a3b028c050835106c6051451a4d0f948a29246868a6519e6192c2fe8a510146028468d8a35028a04fc1a880cf1a1d346e1b181d70f721aa464ccc9912f93436043808300ce018c68686b30d3220643244d0d8f82343468cc6b30f79345e423891b19c1345641f8ce09a1b292432585fd010e020c033806314a21a6432488191a1a325451e4d13927a1aa2686ca451a0e0dc451a4d0781b6338467ec915108233e649f8cf583ae1aa2679ca450bfa192c07f8a490a66163448f884b1226157c22280a70142127a644c0a30142020c4fa8cf902312e962998ba48bbf29242fe80a70142021c04189f500ce018c4d985df0c8e1a6c3208cf310361ac46448cfd19e933ee376897899eb029c05180a113ea26cc67a8a35027e030467d4cf5948a1ecc67a8d0719c2036c6868a3c9a0f244c425891f0c96341a688c3b31481341e6838a4499eb028c05087c1028a299451a836319ea343e6138ce099eb033c06d8333147932262ef806700c6190435886470106021c34d881b19e61ecc5228a490c9617f43f78cf5146a021c6448d07123e212c4898d0f196628f2687c08500ca0f64144873514b9343664a836714ca342e51c8d098e462982683c5331a01341604180631a07032c0b44d01814e028467fc58b08ce127267bc08313ea031c08c4cf5948a029c05180a113ea26cc67a8cf7027e33f60638cfb804610fc21d849699eb292405180a119ea33e61b4814699eb14cc05180a1019e33841958913028a212c07f8cf499ef018c4d980c101f933d648f858c99e7008400e85df00ce018c320867b0aad33c6644872e99df03fc6254ced8a66157a675c0a501420dbc62e4ce98aaa059a673c467093133961b7834a99c70dd43df4ce18a66158266fc1cd0d59337605280a106a2317266dc2490e1d3366124870a99af188c3fa4cd5897e17ea474c3f317cd212642488e899a7195c3ff4cd18a6618442b08ccf97ca1f92666c36b06020cc2665c3510f71332629e882c998f14dc29c8b72998b0c141838022905f26244174cc383ae10925bdcb7b010133061ba8268997f035c18e4c4f81b6313a65ec35719770bdc1d9831a997321440304cb78b66172c5248a35196714cc5bbc0db0ac120b64168b76995f1c745304ca7932a304c2b04ca587921f82645c0db0639310e2a68c4299131ed42208c510bca1fc263ec3f3100931ae4c3890087cf10e426d846487cb0f9c03583e498cb07e41a0833498bf151c2fa4c5d8486099a62cc4e509c21bc262bc2470e1131465c084bc989b1c6423d8b26988f16cc2e28ae89873139c2324c378146029c5248a510b5e1b3a617caeb0e222bb2616c6f513ad30ae2a685fb0be6168c061862f02cd2dfe3178b7e984b11e43834c238b5630aa610c4550de930061ab87b897ff0fb41a448a5908224fc3544843910a2294442884318022ffa603c23b06952f2e1218bca9803221407f8c2297ff0d5c4de4b6186020cd2465c67908ee1682421c885114a2ffc4428843137a03fc01580290f7225ec42088cb063e0bd45b0834a97ff221400089b506da22925fdc7390de12fb632686a8934f18cc4a8c4610b09210e4218885000226d44a887b912f6210448a8c5b0b8227124a8c001136a16d44e4484392a2221400089b501fe0c041a483ed134e27243dc897b12fa2104421891511ca316c4e280f302820ccc0e483b1083d269e07f830106960d2416e8885134e271461389af135200b40148563178a14c44e6859f0b3a1a1c28a809497170acc03849a7800226d407f80f30a8a050c2c0848b0b3d254600083691369253e3fa87f30c5e2dc24a6c3710f8124661bb87be91ab1f7445acc03131522b63b38c249157)) (q (ReplayFast.packedGroup 6 0x368c6d2cc3b1479368e3e483c901b636861aa8ca5132225fc48b88cd063a1ebc2b048619492331453281750a9a15a403180670c9216a45d7859b022a16a443087c314b20dbc51c8bdd0e2a2952407c5a7101d367e0bd86a89a771ed43978731097634ea662ccc5149121862a68860998b33145304d838e2629542d38bdc998b360c2d38cc49b3b020c0318d949b371d341d24d839b062d0a6ccc7b517e726cc4fa8bf29b2f020c03183091b2b0c340b34d939b2629726c1c56902ea15346c1847b010626cc4fa8a5d0f6a364e2a685a3022a0c241858c2b0976008a6c1ccc500c6019c2d686489a8b1ddc4084cc5998a2d0a679c7650e6133162b481750a9a167408a859b10c326cc4fa84811a89191e4d989f5198a1ed20bac569014e028c031806702ea218452a8cf30c82191c6c18d5c99e7218452a8cf31abb32bc5324d05814e02844fa8087093a127c229848499e733cc0ba87bc9a030d4420f841d03ae0bbc51a8379147133ce4308a5514c23574679863314a2293440c8a6d0ca21fb40ba853b1a0a267c4bf89231a01341652687cf1a0a32c26c8c0a701421272679c569014e05d4051806300ce19143678861149a17f46798d9114c933ce52a8cf314c2357652487111ab936464308d8f995e29526c5cd8b132133ce29d8a690f9629540328067103a29843b18a6d0e7619843ee898b133624ac4cc85d50ffe12843b28cf29b1b08f43844d8b92fe248c2c54d8988ce1c1c52c486182ea018c033886117ba191a665c3ed07e6332a682c3ed07e629041848d05075134e605380a10e2e34e424e4d87822228d26bec22714792f7605380a117b921864308d7d14b9258e4b289629b07207c3674d7d810e019c3a6872f097a10e4378486182ea02140328063136627d4043806710c229946c18d870de21bcc3de8d7d103e190422d856f097a1ed439a8b850511361e04280870f16361640c87bc9b071fa43de486182ea15a405380a30142018c03388610fd21b3c5ee86409b03051c51a486182ea293405380a10bfa218452c8d8114da320452285350de2111424e846708f629243308b949b031bc40ba806700c6028c05385691b0211843204d8190361b3a6bfc3070f6935f60438067004207ec25e87349af728e41b98a3c9ad715142cd41759ad605d4606c5ad1491246e48d8c0d063935e61f988009a47348c52c4cdd8e9a29720bac17514ca17146b54557803a00842ab491586aa0ecc17b831c82eb29346b586bd0ad205d43308a6d1022337452c88618e2e2982428c861010105d66b5817506c6171c51a41759ad6293429d85fd0f7225ec4c7891502ea18cc522855f088a25e44cd891f0b16119c05380a1093105d6526853b12f2266c48f858b12f6263c496898d012e26bc2fe8a690f961f743f085d50bb213240ba82a109f210bc03088511203261c48084a69ad7293403180670c8217046b54d778102218c4ad8879020934ee5c28d3a9ad728d42ba8a510bfa169c524853b0c9a35ac4bf894119e935c63268cf49ad7029c0508d639246339c2c54d6199421aa26adc35d0f7133763bb8a5c92870d9466e8a38909725144a148418c9a346a407c54516d1177e2f387b4874b1ecc25d8b75074a17ea2b4c5fd010627d403280630c96177c4258d611ac6203c5328d7706d60c046ad85690d6620345288c4b1ae2046449f80ed10820ccc4c68d6b07d115a66bb8301101e29942ef8c950ad21ed26bbcd611ac6019403183eb1aee29045d483090bc6341668287b49aef358c534880f14ca177c32585fd18922634420893f1aee29442dd8d189aef1aa40eb8a351aeb16fc6b9c3710f85356e05180a11ab535c605180a10d52075c51a8d5b8b7e0ddc6ad4d6f8a621ed26b6c7390de535ae1d885df1ac629a42fe87e10fce1f2c39c8a5d149a178442283990e69359e08e831c99131f341df87e0901f203c4c6884112f632246008a3c9913203c4c6884112f6212c6b085df0c9617f46b3867514a2346c3dc8a350b8232226b3c80f131a21044bd8d631096177c03380630c8a1ac43dc8c8986c6347451a810901e63222407cd6314d235842ef85fd010e019c6248a411ace1f7465287e10e7228f41d88a5d06062114407872f097a35a62a487b4901f0c0c40787b51a0a31a26b3cd610bfa358c5348c49148229842ef864b0146028403289b30f96293433a85470bc6294468d8a350b82359c3f383b1079228f40798303028e160419b83ad06e611840fd822c9acf170405380a10e762f7452a4c498f9a31226b2c4011025307660e898c9ac7212c2ef8087010618a431986929ac3212c2ef808701061a6430f869a9abf1d9c3ff4d5d9a6e29626adc0f3028d212e4258a609ab322d43f04d578f7229926a4c8b50ffd351e3918a389097212c53285df1a8e2d0e38b8a589097177c2d487c30bbe2d0c5368d4914d21f242a2864b0bfa0dac51e83c90fc2262c425899910060fcc6aaca411aa70c243da4d518792353e35487e11a9b30fc49f4d4b814602840888371028935262ef8087010618a431986969a8f169c2a280a7014227d44d9847b17be125c08a84531a8b008c6a1c30b0f692d0e33d85df00c6019c34286451a86299405380a10b4e127c24e846108f62d0a6a1c81916bb16a43de441188221aa22efc06700c6177c5ae867b0d0a19025aecb5d14c1) (ReplayFast.packedGroup 6 0x11be01f846e889b00b42264523813e148a292c09f0a4901260138048889f00b422740df8052037a6ffc7c916d5352e1538dfe854b02941524c398b6e352a297c03518711216023848481ef029c2974031806203da07dc03101f503e601880f881fb00c407e41e1814607820f2c0a303c90136020804c83cf028c0f34b9d808e2e7208cc04302310bce05282f2846300cc11841e38146078a126c0450499119601a8464845f00cc117422d806608b2115c033045534060188e009133136c68043e7806a0f9a415c6d30db21b6c00782171056261c44c42a5854a0bca722c3091ba1390e0eb8355083d39060cc86491c7f01bc1f54e3d897217ca71dc4830e1d38e625c872e929f253c56e4e3789721de43974e3599421ab24c6c98d0f7138ce3a68adc9c63012c0a34e2f8e521bca716cc1919a523364bf88cc92fb25fc4be87b89c5708943794e2988be1be2713c74f0e5e136c378498d931a25ea712c18d0751388e0df83a89c4314ec5694e1f81a2048a70ecb710fe5386e13f83a690bb21740404e1985560a2a70bc67b1029385630b8e1387a21f82708c65d1005035e06b83d10639383e0c0831c90b3018449c88589c1b1984705c53b0b1538263008ad49c0f1f243ef482f905e003a47ac93911e923ce4bb88f29c0b1d943b38ca915b537be1038dee91e326244784e0381821ed23e2c5cb0f89380605e818901f937fe0fd822e9bfb012c09e4dfb840207fc1d34df985160e9a6fbc4670e0d37d602585cb028937ce3e586010fb926364c7898d0fbd37c63bb88169bdf1ce437c4ded8a5a1b226f5c287074d37a618183a69bcf0ec4103831a9bcb11543784de38d0a205a6f0c54d0f69377e29d8ad49bbb1d9c56f4ddb88be1bc26ecc3af074e062c5c1475d8e9a1cc23adc75b00de1d726ebc0cb0f6923e64c388f89bab2b6c6e9c77715b9374612183469b9f09241a74dcd80da01ac3af4dcb8a8e18a43fa8c5f1b9317cc15b818b170201c263bc4790e15247e63b891e9b3f26444a086171b3e1f826e3c66b1005371654a8b0f162a2b0c17783f30839340e18487b5074e0eb41ff8d029b870ffc5ce4dc18f520b226dfc63d0c7601c26dec6370c7201c26ddc6550d5a13cc2c54db980da01bc1f14db7838a102a6dac3350662065407c4db387722b224b6c96d0f6136c610d86f2993b011464e4daf88020c926d6c36f0f7d36ae20388129b53102440a4d9d992e0c726a0c5450b5215fa69ec4090d1e205269dca29012934c62fa85f7088212fa692c6d3164521764c3885c9a0310e425f4cf18b7e2c0a65bc7b11a4a162a5c2c031006a160a491c237122f363c53245df827e119c2ef484785ee0c6a2efc0ff0b1d08de530823714b235042ef8861046e161c05380a113ea021c42345df94c205d45c2862314a2177c40c8569102a0fb411b8a5914ba32dc48b897f1a82239440c874d0fe60ec44914cb782ea2e1443085fd0c522914299855f046e29645c28a6114ba11143888a5513331d3437849239a021efa2efc5fd10c208dc5c281750c4629443148a4514ba14cc042808714da1e3432b85df0fda1fa465b899f133234ec4bf899b088a245c491893d0ace172c2c686a9023a28d265bc23714b229843b38175170a188c52888610cae34f42f4872e8bbf218411b8a59170a05d43148a450bfa188c5288a6d0cae29843b38d31147a32dc3ff85df0fa2290265bc99f12fe245c65b45df846e2e1452e8087010a1e341848cf114da08dc52c8a610ece05d45c2862314a2218432b87ef0bbe34f2698c861046e29645c281750c522914536862314a2195c53087670bfa34c43ff88070fa20fb452083d90612177c1d44d318a66028c050899f133225fc4cd8917124624f42b0858d0d5234c4067811d01fe04f451a4d9390322042669c7c919a5345e3e487dc970b2e1443082370b0e345c6824d63865a1bd268bc5bf17092e261808332970b15a405380a300c6019c3248b850b8a1b3a5c3c0db1a2e26525c2c861046e29642c380a7014227d404386bd14c23504423c49f093a1154242432586120d3a11bca5d0ad22e146c98a5d02ea2e1442387b3136627d45c485e50bce331452082370c52019c2a984650aaa0c945288861148a14cc2c3808314da195c3e88d3b10060fb41248b869a77029c050899f12fe358a662c2870e6a1fbc1d6484782ea2e143148a5d0ad217f43da8bf3097617ec6ce83a50fd21ef442387be970b08dc1928a5d02ea15a403180670c92151c3da8bf300ca019c25d85fb1b3a1d8c1d2423794ba0c94528817510c2021403289b313ea17f46d48a690c521d3452286f10de614cc222855f1226266c48f8999198a1d943bb8a6d0cae162c3ff845508ce1f443858a4103f22e1411b4cc58e12331469d4da9864a018c03387d50c92365e2df8bdc864b29740ba88610ad2029c05089b300ce17f4311861f14d229142998d9714da1f242e2849d093e11d422284650f86369c4d989f50fba329439c8a3d064a1bca6d3cbe50abd368e4bf89169b2f20746a24d9390323512662c1f917110c961928221046d21860ba8861149215343da89f50ad2331404189b31b2533162b481751492153466287b4910325fc4404cc59b2e2fcc21e85fa986f0bbc21148619492331453281750ad217f4430869d0c3e16bc61b8a451a96207451a8a6d14d2)))) (q (q (ReplayFast.packedGroup 6 0x3a4c22587670a493ab60d080b102e20542749cabd158214d456185ff0abe112423743859d2a398c7498abb154e2ab455789bd13fe28ec5558aa90bfe14d47528c0b11da157c2ec85d5089611240a6814f1d56162c46089a310061ffc1fc838509fa2d8c48586d7105d3aae27c8ea712163aa617e89049d4f1b4c36b8e9c9d2b1f443e98b069d27398c7498ae515b20b045474e9385ee398c74989d5142e2c245908aeb15f617fc29d8ea5181623b4485855f19c2175421680d5098e3a542c58e9989f223e622688ef11f220b436d846e9d2b23044d18e689d270bdc7318e930a6a3a6454a8aa3146e26e44fd85ff1d4a302c485855f0dce3a52752c99d1cd13a8e485899c9d33398c3db8e991cfe0b0458a4e9f949e274450982f71816323448586d50dae326c17b831f108e037406a83b1077620cc3fa88550bfa3a3273fc5350bfe3a7c490893f0b161634353888506a6027c279803f042614d475186d50dae3a6c489891d11d6234c2ec85d5108e052c0a784c51cfd3a6e36b86d50da600fc67080d51d353a8e29a82f71d431ec446989889d3f32344c44e9d807e13e474dc46f001e23fa74cc2c115ed3a5e5058a4713923a5664d8e909d27398c58382c115253a4617b8c0b191a242c18f88470daa1b5c06e80d5077620b465c8e8f8c1e3a36225855e920b129c41989049cdb20547364e8b955a3a26555864d15513a1e56b8ad50c9a2b4a742c6d31cfa1934741cb0b0eee2c3273ecaef0eee2bb2736ce631d02399c7368a9f163a2b341608ab69cdb39f47408e671cc639b2740ce55167939fe1dd8b7285830fcc16089889cfb2a343908ac49cf7318c5b14e798e3a2a7273bc35b0e422aba73acb6310da037a739c903094d39c629d858c9cdb39b4737c36106ae2a2a736c7b91cd725e46018e6987e6200a4c4c3b31311399e3e887cf1581398e7318e6515f219845744e658ca2195c5734e63962a2bdc3268b069cc32c443008b029cbf1a34347801a8a17142c28a849c9cbb0a1c6ec4e5b93ca2c445138a63166a2a1435486a703a6073472cc5210a3e2dea72bcb150c022c1a72acb210e422a8a729c4630ded394616d82df0409393e123870e9c9b024c2888e4b8e6e25fc1444d4b8f9a2b22662c0470086167a518c515090928b63e58afe94532c343008afe944b2a6c5868a8103ae0d7c20f4a21837e059a50ec08701061a62504ca091659286628c878d0d2b023c34c46918d2a02443484a158f9a1f245684a1183860462506c71f0e462c72504c73b163128165618cf514e527e6584860115f525ce4fa897313f21f72500c581032e15f245cc3071171266e2b48627133527f608a834893f31f7c1df8aad0c022aaa4fac7cb0f9a2b024f9c7cd19121f7439d8aae93d70efc3e6873b135620e43ef49db808601141a649cb808e011438749c38e5e25fc3b149b792b607fc1a3497583f625d24d9c37114e126c639886f3040625d24d5c213176d26a61b88a7c93371784315897f00e1263e19a8333056608b24b9c97315821f2c3ee498985ee0d4c109831a930f12ec221497f8e5e0aac39b497783ae0d7c2124975854e08aa4b9cac30c022b024b8c30f1989008e4f1802292df272c4b9496d938e25c24b5c9eb12dd25964e9896c92b7279c4b5494b93de25924a4c9df12b525164df894a927326dc4a4493193b62512496c9d7127124ae4dd8930924f270c496490d939e24aa46fc9b3124d0b3e4d8890c808300bc0204037935600da012c02511bd0a960198d4a812b0b3c152404d805e0132024c0990072012200dc01b0129006600c8094802f005c04a4023944a008a4b9ca0d004525c6504802292df28b4011496d942a008a4b5ca2900452596518802292b72884011494b9402008a4a4c9f90045251650e802292732864011493193fa008a496ca05004524ae5088022924f27d4011490d93e6008a045c08b004502260448022808f011c0114045808a008a020c041004500de01b802291bf26a4011408d811a008a021c0430045018646f8060801f237c007487b91be21ea427c8df109d020649c8080907724e441d485792b6215a41ec95b107920de4ad8836920f256c48348c792b6231a419c977106522764bb889c90ef25dc43b486f92ee21ba36ec9890db9240e4c4890291632624458489b9312226a436c98910d922be4c388ae917b25fc45e443592fe10d2485c98f12d9135e4c784d691db263c49648d7931e235a45dc99b117523ae4cd892a854723ac15148db91d6236a443c8eb110d14164a285048173251405c48c3928a24c2460c945124d0b364b282cc90c7259443147b192ea1ec245fc9730f6122f64b787b0917725ac3d8489192e21ec236ec9490db921a64a586dc8a0b243428244d79216135a21ac8ed08690b3646182cc90cb230416642a3917e0a8a431c8bd0545216e45d82a2830b22440c240b990d202e2040c8650101215e431808080c3216c030485590aa018241ec85700c1003e41e800e907720ec0074837906e003a419c833001d392638b871b153a089c63f4e478f722c426ebc0c91bad20ae015882a98cb0c2c6324c7d8fa231f2700c3790f89370e0238dc29b9f0c2c6e74df586f237d2619c303186531363918c4c9757011c5d542f1813a0bc20ecc09b03b1038601480e0842f00ac10b41078076041a082c03b0209) (q (ReplayFast.packedGroup 6 0x3b4e3de85c307e60ecc5438ed19962390c767c84913493b36177835308393b2e4cf899d134a233446b88491d930c741c68e43083e05c4056819f02a60384763c86f11193b164858eb7933a1ffa4ccc46113313a961c28e631d2a3a9455c8b3b154239ac59f4ea59d2a3a9455d8aad156e3adc5544ea59d4a2cf4551835b0f7225ec6468cbd040e2ccc3a68bd09d871c8c59c4ea59cc63a547528a9f1cd2267c760cc7518013afe2e084949d4b398c74a8e81133e31d475f8ea51d722c0a75fceb916213a964d288491d4a235c64682f70ab20fcc1a983b31c860c741c6838b108e10740a5814f03d6083c1728eab81c22f344354e9381e21612740ce951cd10e1673186911d2a0df41c28e8116122abc5908e93163a39a44d2884907e60ecc7218a7d0b8626a43e04e93952e39ae7358eb89d031a441be838517ae398c74a8e811d262bda740ce811d553af61fd83f916f53ae61ad87b89d033a047318e951d722cf455189891d772d446004eb985822a7c75bce6f0f723ad61f9888b911625e2740ce631d2a3a02749ca9105822aa2745c11d0d513a0658a82c11529131626284a69cff170c4a64e7d81fe0d22736c71f156928161778b38920f21bc42a44f9813e026c3564385870a0fb473684f9151a2b1455289070e422b32483cac3157a2b0429a85ff120e302c2b080db115629ca483cac115862afc3268abd0bfe24fc4558a049187223c48384a689f313e47438e8b1d0a3a0446187d315262c0c1098eb691873a2c4618af915ce14cc73f48c38a6a230c3268af3152227245238a0b1cf93a0674087d3160a3ad457f4e8596122bac3268afa9d033a2c17b8e8115ea2b9c5748d930a6a17fc74288bb12263a62740c2f70a663a043268a931d262c12740c2f716262a547408d9289f313e43e98afb15262aac5828aff04263ad45818eb786b60ecc6e04eb59b263ace170877d0812344e526801b002e006448644f989f2344c56c8b1d13aa2a5c50b8b09155e2bac57d8eaf86b60bdc29985ff0f7225ec4bc89831816242c3768e779096162c6eac8f90d4d344e6898a8f15aa2b4c5538ae10a760bdc1ad87b912f6242c6ea88109a27344c5798a911392291c5058ae715522ba41ad82130a6a39da689c5331186344c755ca8b1d2f1c8455b4d138a66344c73fc9cd141e292c5498b031cfb084c1ad8e778f723a444bd4d1385ee14cc6898a9f1cee22ec4bc8c009cef344c74b88109a271c8473f48c3952a2c44556835b05ee1ee44bd890b1cee204227ccd1315b22c7c4ea8a1716122abc5758afb1b2617fc17b85331186302c476890b0ac2157c2ea843301aa131c27c858b0dda24f435384f11cf93a86226800f11ed13e62ff855f098e158406a8433142e275427c8e7c918714cc17b85ff124224fc2c586a709e63a8445d88bf1226230c2af85d50852132c754c44d120223ba750c5ff0d4e13cc50b89d5086223e448988eb0bb217540a784c51cfb39f436d89049cfb2c5c3bb8b1891f310c427985610abe035426588f89a27344c5478ad515a62a9c571853b05ee364c7508dd58da63752689cd1315ea2b9c5548ae91b2614d417b85ff1d32244c45d86d31cf93a662b080db115629da689c5331a262a4c5558b0505ee3a4e6c98ea10da62bf4741c77715fd344e2998e830bfe3a4c4de89ff1572364c7578e99181623b448585610abe17642ea82fd05fe112c224814b105a3aac435858b01be1bb40eb8d129d3327fc4de85ff0a66248449f858b0b1a1a9c35484f31d32244c60988eb0bb217540a7842f098a3aa445f4eaf8da62ac43bb8ab29d33158408e8a710b9626cc3e04e938bfe14cc3db82f71cfe2a846c98e97117e304c7494e978da62a643bb8a9a9d2714cc2b080db115629ba741c53316262a545568d9305ee3a067508e778da63a0a736ce631d263a547368e811006267c4ce8da310fe31d474b8e991d663ad429d858b0b1a3abc5478e7715c13abe4768bc50bfe15842ea855f015610bc2638eae9d6b2bcc73b8a909d672c7473b8a969d5f00fc7554e9f85ee242a74cca93160639de73b87b89d2f2a545888e771c8d3a4e7318ac3157a2b444e08a03158a2a945608abf0bfe399c4018e930a6a267c60588ed10fe33b467085d90baa112406e80d51d5d39b67318e951cda2b9456c8a8f05822a9a736ce951cc639b45758af715222b9c5548ae91006084c29a8e97133939b674a85331cda2c1c57c8afb139a283c5258a931556200c109899d1d220d441ac87c514f139b62998e6d13aa285c5848aaf164217fc17b8803133e26746d1887f117a23b42af8ce10b1610c42ea84c701aa3a62736c5331cda2aec55689bd13fe200c2ff899f133a368c43f88ed0abe33842c5858d0baa112c22480ab1d5539b63db8e6d10062c5473f8aa29cdb0bdc299899f133a368c43f88bd11da2f142c58e6d0bfe175427c8e9a9cdb2c4c54a82131d3d0e1673688151cc60e145618abd15a227045018a3f158a2a945608abf0bfe399c29a8e93181623b42af8ce10bb2175422480dd01aa3abc46086ed134624f440187ff0d52068c27e82cb1d6339ec0a84eaf8b16163475381a71216054417c8ead90662232749cabd15862b0429a8e670bfe28fc5018921127e26742c5858d0d4e1aa440187ff09e60684165812110ae23fc488888f1d5a17644978da30abe) (ReplayFast.packedGroup 6 0x25f654f89c7133e39bc4be49c78c52151c5c28a391b92192c734494f8422253c4e38b3e9d030dc454349c795c62d744e349cf934a21244ce88d7133e233417b83f307663b224e3ced315e9253e1be894f14da1cfc572494f85ee173c4e78a45138e2a3c5218a071cf2192c32e865b0cae2b4c2a68dc916fe3a044a78ad90eb20fcc1d98ee31d1a200447288e3119a235c18e838d071602b40b98f09858a319a771c3b305ee267c4ce89a5119a235c4248ecb863a0e3420e8e43083e02b40b882e501c221bc4284e8186a20d643e085b714e9253e52289c71cf2192c32b8ad30a9a3724317894f11ca3a04746c7f307620fcc20e82ef15bd37263fa87f11b9217d24a7c213138e291446688470762253a740cb7115b939e617b85cf07e60ecc1a98ecb1005273e1be89cf0e7d379e0c581950bf2160c510c5111131273e31487f50fe20adc1be806307c52416790838c8e7f18a43fa87f1056e151c5c28dcb070a06540388b810bf202f451043858a8e18a42df857e84233a544e7838515762a2c55c8211156e0e263918ab484232a9c5568aab0bfe19441088aaf0712268c42586a91e121efa1c4caad1556194477187fe8423194451d89ff137a241473482ff05fa17fc29a899f133a26844d18da311da212c2af85d90baa1a9c224844b0712052c1c084f1105a243c65c852504221cfc1758862920b19444ff89bd1cd217fc29a899f133a268c6d188bd11da212c2af86d50dae17642ea86a70896053c2788904870b273c73c8b13152a0e14588835b183e3a0457c8ad7152a1c84584835b0a6a0bdc3dc897b1816157c2228b0d0e9a2f6c6f386f69d032a541ad85fd1d720df44c288491e3518163028e8c870b273c73c8ad715f214d454a8b13070a0df478c8f1f16123a5c53d80db1d0223446468c1311c615842fe8f1a9d030bdc7404f2191b6269278fca951e320df44c488d1191a304c4718f1b0bfa2ddc78ece9714f53c6e3fa83b11b893c661a883590f8216dc53d4f0b96163b763b38b0e9d030c741d88bdb161939e64e783851d2a39e44f68a2f14d62a8c59f8ae5160e14d42ff8c17167a0d6c3dc897b181632342af8e8116423b7442383b117b62cca76ec445040e1bdc748c74d16653a061098e909cf3273c1c28e951cf23a0476e8651160a1c847854f178c26183c4294f1586b63ba617b8ee89dbb39ac73c4e819d2a3a045718b051676194473485ff0a6a267c6d18b771d2e2a1a740ce951dba3a043288c171605331e104820f198d3c4e5b180b1105d3c463888b009e1f303c2b34f0d86b2304606d8c1116ed3b764ce88ed06fa305c5708b030a6a17fc32885d509420b0458e8b2f1dba1d343f987f10e6a066415482db0c820a2427381fb0ded3c2e57d8edf15fd3bee29b8539105939e65508a8f152614d42ff86511df62a7c78387ff0eca39e454b8edd15353c1e4cf89a31b4631d442585610f72356c35480cf06a229bc0e485b50222050277dca930ca20fcc1d98803134a21247218ea594de3a5e2db894c939f0e144e78e97152a2c245568ea50e422c42752ca9506fa16a43e0835113120ecc64688e31b893a5e4e783851d2a3a9477d8a8b155e2aac32883f3100626944248e970b521f047838f0983ae26ca783c5a90f820d4421182ef1569150e2a188329df73a944e783851d2a0bdc7838f0906b61c8457d865107e60ecc401899f134a23344248efb06353c2674a8f0915f62c7432885a91cd21f044d2884907e60ecc72189a89e131c7c5ae8b349e0f3a944e783851d2a2a5c549865107e60ecc40189a51092390c53785ab1e0e2a7c3898ef915313c1e4a68a6e9dcb295c50d8b7a9d4b273c1c28e5516ba2cf273bc97706e22a224e7c9cf1ced31462a285ab149b04442ce49cf9dca3a9432889cf149a31445824ef78a82242a772cee51d4b27bc5368ea5167d39de58989d31ced3b9677283851dee2a84781cb3b0e462cda77bcef7137e28f45128ab29def3bdc7818f058e361c5c54e4f0393ce29945128b2e9e030ecc7774eff840e1bca77eccbd1df7094c20e4ef79d02267c63a8ef71df3203c5ef8ca90a32070c34b4ef7964e3ae454c4ef5888a3bce37a86f11de30ad41154eef953e3b3459a4eed85de1072775c11106913ba61dd8ee7841e0c6a772cb5d07093abe17789769d4b28945994e7794a228945864c5195fe28963a68a251b7e1fc2512c7590fe60acc15486f70e621cd422d851318a10e1674a8e63070a1b7c7528a2515c62c145898ab9145627a457a8b3f0bfe0bdc7348d2b8a66267c4d18da310fe39dc45e4a258dbe398c74a8a251a562cf458a89ed145e2a8c57b8ae5160e3abc55d4d2b944a398c74a8d2b15e62a447358aa89a573b7c5598e63144a3b7c57f8b0d05ee1b7c74a8dd51a562a6c38d8b2e9bab14ec4cf89a31b4621fc63a88bd1096162c01f8ee50f720d6c54789b91ba93b9601f8ae113ca3752695c53b1d2a34aa5cbcb9712f134ae3ff876515362cbc591835b0f721c1c69589789dc72acc3b28edc9bab17fc6ea4edd8e9a1cbc3f887f317023b72512ca251dbe2cca512ca251dbe2bba512cedf15663b7c5128b0c9dc3111410386f4944b3b7c74a87bd0b960fcc1d98cb11d9e289276fc74d0fe21fcc37884e71dbb06643204edb906e21e276ccbd50ffd3b5e06d8ed58bfe1582752cbd71d49))) (q (q (ReplayFast.packedGroup 6 0x32f45908f2b840e11a63a686f280d301a4551835305ee11a47958a891e6b0ecc7694f338a662bda234caa308d22cf45358a2f13da0bdc60b8af70a663cac54480db07660fbc1f881d7063a23244688c8d0dda304c42588e319c236ec4bb86130c1e21741748cb89e572a8c2348edb91562cf226bc91b19c111a65358a2f13da0bdc2e7835b0f7225ec4c28c0b191a235c4248ec91dd20ecc65e831d0412035479484690e7a054c1c6446986b61ee44bd8c8d05ee29ac51789ed07660c7406d80d5197a08247748ec912f21bb41f783f109ae277c57b86550a6616342c5810508d23b6a794c88d111e20cc41e860f088d135e2a6835b0f7225ec64682f707660c7406d8a8902223ca438d8b2a80d301a426b8f2b1cde2a7a798c1111e513cbe5378f2d8c96195c78c8a909e570d4c26b4f298b6a11ec2cf4f278492120c7464f2584de0e42791c1490be93c7e1628b7a93bf1ee44bd8c0b13bd0c663dc89791806200c32d865d100225ec6468ec911ae302c104802b05ee3c7c46b8c0b041e0824109802b05ee183c78b8cc710b22d8c4858773058a21a4216838b0632158a78fc97d1e3e14dc2af842d12153c7e41b8833111e21440a982c507253bbe42e8b6319723c5c225856693bf21744288b6319723c5c223883312fb14e406a8d26888f14dc223855e89af0fcc1d9806909ae25f442388d3191a2614471841d05de1ee459a497d8b9e01a426b89df0cba196c32b83f312fa2004107864b05ee0fcc1d98ed31e3e234c4c287b91dde2a1278fc2f707e60ecc76985cf1d920c7406a8eef150a28cc4fb87b912f6235c1c68f0907153bbe1d983f31e3e234c646898511c61ee47774f1f84120ecc1f982f70b9e3b2418e80d51e3e23641c6838b02a60b145e04f1f98ea1ee478dcaf31e331534789c1111d3316d42ce4cbb8abe27be22286f693bf173c4be8e6889ef13dc353497d933e23347748ec905ee2694424899d11ae0fcc1d9873d083a0e341c58847063a0b944f744d785ee173c51b89fb153e0fcc1d984d70f722004401897b0cba196c64688d71d920c741c6838b01aa3c22034cc9b00d1042e51a8c39149101fe4638a4880d301fc4be810b05ee0df478989df0c96195c3fe8cbb11b2239403487f50762211c1c688d10292304c2fa85310a9a107c3508e9880d31d941be862d0c5e0ecc20e82ef13c601a45bf49df80fe042c65d899f1cd1042e3e2821306fa39a432586571e2619744ef810a9e27018c032823707c61fd24efc9df1e261d343ac8b7f1e313c4e4ef8aeb0a9a37243178f1a82170df43f987f11b7218bc1f187f30fe218bc11b83b10ffa195c325876506fa042c64688e300d3390c20e82ef00d1042e3f987f10c5e08dc1d8820f04121d9417b85cf06fa3b2418e80d501b601a4177876f083a238c46b838d17e20e2a034c0691506042c57847c59e260fec3e24f138b9e3c4a78ccdc90a9a2bba65dc8cd197525f66bc807f1e32196c32e83f3133e233476485cf134a21241d9841f083a026c1778a2312f93c663ff89a510923c641fd873c979b183c5e68cb89e372dc458c49df93ae1d344ef4f198b9e01fc3ff8f13933e267446b89a51092128a778c5b3093d128e4668ec905ee0fcc1d9841d108e0c741c6838b05ca0ba410480d517e101fe2518657152201fc1a887c10b6e3b8e1aa8a6e80ff28e44dd84a30c96195c548854d1b922dfc317862d05ee0df403f87650ffa0ecc0858a6f1da7036c7218c930639042e2a685b70b3a166c087810b02ce17ec287843d097e33145b8827d0e6101fe4dd8a390b9e28dc4dc89fb094619743258657152215346e48b7f051e0fcc03f8800894727ec4dc8a3705ee128c1f983b31006267c4ce89a510fe235c424838d0716390c1628a6f09ae0d4476987c10b6e2a4429988bd0b1616340fb850108623c4a26bc9a51092267446b899f119a0ecc1f989fb137228dc2e788470e7a135c03f44a39936128a769c35105ee0ecc1aa838d14de069c3e085b71522231e299858c8947128c1fd87ff0f8b2694424873d8766073c20f44a38ffe267446b899f119a0bdc25183bb09ae211c190835101b61f1453744d787760bdc14983f30715128e3ff8c9b13f626e451b85cf00ff267c4668ec9134a21244ce88d705ee0fcc1d9897d083a0e341c58847063a01fc05681eb02a62234447889d1066231c41e821708920bc430784a30e7a148426b4ecb8a6622f2764c2f7077a39ee06e831c93df03540f58bf092fb2694424899d11ae267c46682f707e60ecc1c6838b063a10740568153057639ea4a7c21106fa253c3e88a6d15462cfc5728b330c521cfc3f88b3d0e9a1c84590494f8422253c4be89ef167d3a3600d8017008927be59d8aa115c627bc3258657138f271c57a4e79863a05cc1c649ef95c62a8459d835b0f7225e460187ff0eca27bc58f871b1652118438486f50de207e47784de798c622c413883911b9702b40a94b418ea21bda4f7c7211675271e38d880f165125f61be897d13de29b45518ae5167a151c31487f50fe2372415b872116421d346f383e292fb25f45708a8f06b6281c5218e790cba196c3dc897b130a323446b884905ee0fcc1d98eca92fb25f41a9897d0c521fd43f882b70a8e2e141be89c71cd2192c6e58c5f0be6019c0438a6516821c842c18a550e9a22624e3c5cf139d) (ReplayFast.packedGroup 6 0xe341c58615052e2154437889d1ebe2a7c77185c30f813d7e1ae8f5e9eeb00644954f5f852e3d9c070832103d63d7a7b3c009015a0c847afc6e9042d30f61a8865715223d7c61e8a9e9ebf0d7479ecf6714dd3c7e4dc8a3705ee0efc4838f1f1006267c4ce88cd187e235c423831d19120e341c5829303d602b430a8859107a22dc4478f7502a53c7e48389fb146e0bdc1df865d0cb63c7c4c8898b119a2fa4601831d071a0e2c40080ad1e113c7e32b8a910cb6197448389fb137228dc1df8c890fbe185478f87b916ba2a7a78fc2f712f625e464688d71806211c1c58801053e3c7a06bc37d142a0d4c06b4e798032256a6cecf3d1509035e06b85cf05ee0efc4838e791ebe001648382f7077e32243ef861517d60014401899f133a268c46688d710962f84423838d0716082427c8c9f90b23dda002cc890d42195c32585fd05ee0efc64f80050132291c6288d41175e28cc06780ff1b3a049a002cc890d42195c32e864b077e1f7c5f58615120e0bdc7b1883d000a00ec01c8a0b111e31440a989f7071a049c44088d8920f0bdc1df89069eef3d2c45b8f749cf3173c17b83bf1cf23d7e4c8898b119a2fa460188471dd20c741c6838b1002200c10480ad058a19745f84e798b9e0bdc1df8c890fbe17f430a8beb1ebe39e4401899f133a233446b8be1108e0e341c58cb904123d2c4578f7580f609c273ccc89077e192c32b86a11cf2327e64f89c918a226d273ccf731ec61ee451340d79eea0d4c06b49079c2a26444c588cd17d239e206bca07148627142e782f7120e035c7bc8f7681af385441c80d69ef3196c32e82f7077e3d8c4c8898b119a2fa4601831d071a0e2c40080d11e113d8e32d865d05ee0efc64487df0c2a2fac429885916c6255c7b18801133e267446688d71e960e327b1c2f7077e0b143b7838b0e92236446689aa97d70bdc5f549079486271417b83bf1ec6195c658899f133a233443f8c3f1dd20c746448e151eca185448380e09ec7173c7b1864b1eef273c4014f75948627142e78ae106b61ee47b9c2f7077e25ec4bc8c3f191a235c6018c891c2a0e3440186150cba3d2a7b8c99510961aa27b7c1eb052609c2611c5ab18453db654b8f6b8e623da64ba86f29ecf192c32b8c5115213d96055853f0b19308e088834918460d34185830d0afa10dc0224f3d8c96195c6288af29c3f16a42e18a76800300a40138001024921e61fc83fb05ee196c32b86a110ae2d8c64f888f10f2214c14b839102a63cf470f4f6394ea3cdc5694f619bce2d8a7afc2f7077e298c52187210a8e294c3dc897b191a3d7618e80cf1eb711842c14f5991a2320c0924f5788c215f27aac8471dd208245b94f538a7e02c42c64f4f88b615f27a5c2f71dd20c7441e80ad111e054a78acc1f1e29326e0348c9b162a2a8c7a2c3530c2232244c88c75119a368c17b83bf0f72211c18e89ab167a081c06d8b2115123a5c57b8ced1c8f111437a4c9b80d20df450a83f31e8a2a547238c9b06a60bdc1df8f4b1006267c4ce88cd10fe30fc46b831d19120e3406d855b034e29ec2c68e9715d13d2e17b83bf035619ac1c68ae911b2233418e80db1e39326e7238a950b9e3d3c64d8a4f13a20bdc1df8f511e9620027a8c2f7077e0b141c588d911b623344cb884713561f7c1038d6d16113d3e54a85cf1426274452783531e9b0bdc1df8f4918da3d2e4cf899d119a30fc46b8ec91dd232241c686191e7231c465c4f4985ee0efc42b885d111e3d1c64487df0c32186c65c8beb9dd20a5c5f588c89e8f0bdc4c8898b119a2fa479c838c9c8f2a5417b83bf16220d6c723897b12f230fc46b8c030fbe0e2c400873904d61d943988b0c9e8b1844644898b1806200c32d865d10020efc17b8be907160b141c68991119a368c2e78417173e3d1451b89fb10ae2d8c447815301ba0c842b081eb1e813d161a988030cba200416288cd0b9e211c7748bc19e7208245e04f3985ee3b2418e80d502a52e7e29c8b9e97ef19a45fb4e6d8a02162a4dfc66911060dfa27bc64b0cae3c6a223c65b09ed084642e844716c501a6108806915722a2c4df8e6d155d39ae72c86a693a72ad43b38ab0937f28f44df8f391565253e3fa87f30eb22dfa39fc85d16c63c5c39f8f411a4d1cfe06c80d3088f32e4223882e8cdb1b5c36a882e8947195c463406984220df40348b151626274c5288a950fa2128c56b85470c521cfc6e48b110c9639aa251cb15152a293c4e88a130b9e0ecc1a984a31312211c58482070de61d3458644a386a60ecc1f987d105ee23244688c8d17d2300c60988e3071a0e2c4008803083e10740d582c50a0605c4174885d16c604844498cb918c624ec0ec81530cda036c29f8ce109a2158a034c2f70422253c0348aa1167e128c543835907e63cd27a1cf1716ee3d0629b8539105d3cfe0d581d30d42054c29c8f0c9e7b02c40834edb83fe0a22251caa106a61f4455085cf1db62cec1f98e9715ea32c44cf899d134a235c424873d09453cee3258f378a9a16dc5264edb8fa2299c51587b912f632341f98a05863232f2034c94f05ee084403487a70fa22a8c5998edb15120d6406d8f3711a2323460988e316ee17f43fa83b1140a25da79bc31d063e0ec41098bdb16413b6e3e88f371db53ce65ed874d0fe21bcc1598b7e9e6f1f445998aa306b61ee44bd8c8d1312)) (q (ReplayFast.packedGroup 6 0x1e459d89e5144e2cd43b783191b4623345cf8ee91d920c7c10482108dbb0bdc79a43198fa2192c2e7835901b63cec03c89e513ce299451388d90cae2bcc2a6865d0cb62d8c792876505ee1d9c597831902de0ef45b88c9907150c665978a2706b2036c79d8b6318c6250446c89e50b9e0bdc72c86af06320c7c79f88d10726304c1358eef0e621d3458e43199162318c17b8213041209c47a08f430726244c0a988bb00161b7203cc0db06b2196c32e87d105ee356c39f897b00f2323418c831e9e77027c04d80990d5e04a444089409e5f0fe432d865d0e7e2cec59a864b0cba196c1fc873f0cae2bcc1be8f2e9e4b0bdc14783bb041e2dfc78685f51e8205247924f2f8a9a3cbc08b8c4d185629944f38719164e1c1c66c870b05be144c7464f2f989a168a39fc0db06b20bdc6ad80d712f6260c6058c8d19062f8c18f82090e7e00ec01c812489ef1f4427b8f2f1cd113de27b8e7e9e732b8478ac72315bd39fe3e88e68993309ac39844f78c96195c27b8bb994ea3c6456944f78fa200141f9880109ee027c04d8a630d5e326475c49738a9a293227bc4f70eca195c32587d105ee23645dc83bd12e60e2c1c68b3b150a2bcc13581490a9a04442fa85fb0b461fa4316843d0a1e1cc425f4bb991ca236432d865d0b9e1f4417b83b306a610741c5838d05ca0ba45dc8a2716c6318c0a98f39181e2e7a5dcc5cf12fa054c4478bb910ae001e003827089ef31d475c84f7150925ce1ad87b916a23b2206bc35b1e2901a65138723144500161be8069142a001455d8aad01ae2aac3008f5d1e75035e002806906fa285455d80d7155a25cc7bb8e7f13493d8e1e087df052e0e2a73fc849154e39fc5388f630f7d3de61fd83f916c53dde002806906fa285455d80d7154e25cc5568e690cae2d745544f6386a23d161f98f4492e70014034837d142a2aec06b8aa715162adc4b9899f133a31d461f8f630bfa3ddc538836586ca1ee27bbcab70a8e2a2c3908f809ec73de455b4973800a2adc034837d142a2aec06b8aa7147627fc4de8aad151625cc1b287b912f6260c63a8c3f10963ddc4018d9f07f60fe47c186151ec62aec50a87ff0eda2ad27c1c80307f20fec3f087dd0d4e111c1e084cf16f53dde54583650f7225ec46b8c3f0b9e28ec4ff89bd0c96197432d865715523ddc30a86171f0620047c28b6318c6214c1e087df052e0e2c1c782ff02a53e163b9880f15613e0e51d89ff137a0fe47b1cb6310a60f047b187de9eef2a2c1b287b912f630fc7bb4f81955e3dfe2e08f5692e729c406b8aa7155a25cc7344f7995163dde3ee8f638e723d8a7b9c30b06913d8e3908c81155d25ce325865718a22aa206bca3b137a2ab41be861101ae2aac32885351e76267c4ce89a3187e23b442589730fc217642ea82a109920f0c1c08061117a242421984a709e21a9a79dcaab11d22ab206bca8b01ae0d7c1c48aad14e22adc30883f31e763d764ce8c3f18913cee65888031e762aa21c4c389151525762a68f3081af2ab454580d7156e0fcc4ae898b132e300c4248cb110062aa43258f3714e23d161dc8f1d83ae107a6eeca3d002e006c00c8944936326c43da495d955a184462440d7955a184451d89ff137a1ee44bd8979130630fc601884b0fc21f7422383c10786035c40088030cba25743b78ab492bb2d8c040885312ba1d0438d877481af28ec4ff89bd07f60fe45b188530e822ad2002c06901ae00145518ddd15ca3ddc5518ddd15ca395c64489951096264463a8b150f722cf47b18e7f19ea2a226eecf451629001606b837d00d228540028ddc9d2f30fc644400586a60012704c6111c11001606b806906fa28540028ddd952a2a4c1f98ddc800b035c17b8069077e0df450a800515f20fcc74b88c911a62fa46018997071a200c2e88c889d2f0fcc74b8f1d15ae0efc1be8a15108e26ac1038b091eba262c60188031ec72d747314f5d86fa35b44b94f1d95f20bdc1df837d142a181c644899113162334601831d1006036c78e8e629d2f2be41be8a1516223d744c58c031002200c38d87651d2e398a7aec3bf05ee32243dc897b12f2235c601838d0ba2200a74bcca91615327e39c8c80920f081c63f400581ae0df40348a1507e6241c6ee89cd141e292c7b987b91606001446488d31806265c7b18802800b37745258a0f139a241c7ae82f7077e0df44238ee90412001453c8f791006267461f88d712e632241c6838b09aa327a002cddd000a262c6018cb11d2e2b9a002cddd00093df62a285809ef7064c0a34f5d85ee0efc1f98ddd139a283c5258ad50c2232244c58be918060e2c400880318da0b1432e8f489bbb18043288c89116a200a64dcddd15b5035e64d80d715462b947ae8f7786b60d647bb8b3c8163069c05881529eef39fc5444f5f983a32227aecc9b01ae01a45728aa30a8e3d4459e8bd715c93d4660e8c890bfa307c1df8ae50e422c8417b8f5c98cf0b0c13840d79936173c1be8069142a035c54a83f306a6293c4e88a1305ee0efc78f8991131623345f48c03063a0e34400880318da05cc0568f510356319a78fc2f7077e32243ef84d517d624d40bb8181071a3b8e18e88cd11b124d630e883d126930f660f831c81af326c2e782f700d20efc1be8a1507e6035c5478a3713723c7c1a88c3d1006267c4ce88cd187e235c6448e150fbe) (ReplayFast.packedGroup 6 0x1f4440189a510923c946ba8a6e818b015c062869f15c60fcc1a986dd150e0b04328882116090b061a983f30dba2a1c1d989e914ce28ac3e882f70582200c4cf899d134a233446b88491dd23b24423838b083a08241728bcd1a562bd4001c3710005375607f88c6978314cc2c548e98e222ca234fc7d105ee1a7c47483f307660d4c177841d11ca238c47088cd11ae300c18e88471dd20e34401880118da05cc10481ab0ca21dbc5078a4b1ec123a63e882f715be2c0447486510a6a17fc1f983b3133a0b0446b88ed16360e2c2ea826b165a12843a687348d3f173c34f8dd5133e26744d288d710923aac5e04f0786e208d25e0c8cd0fa20bdc56f83f307660d4c39e841d108e0e341c58ee905ca2f026eac5cf0fa20bdc6ea8e7f0cba0fcc1d9835305de200420e876f11ca238c46688d71dd20c74423838d071602b40b9820917e137563e88a8307e6200c658864b1e6e2bc234fc3590d3e2e146ea4ecd8e5e38163f485f29bab0d643e883f31962200436e8e0515a522c62d98b688d3f2b7c1f986dc818b03142ac88b10d3e267c4ce89a5119a21246ea4eab87e6387e1d98ecc9bab235c3e882f707e60ecc1a9841f083a0c74423838d07163ba40ea82e5015a3aaa34fc8b10fa20fcc401864b0ca21a7a474c7d111d22c02458c8b1170b26944248f24939f118424f86f109361394467c50901ed22c61ac83f30fa20bdc401880118da194432e8a0f14962c041d98f25119e1dbc4728857119a223c458831d01a2054a062c0570ab2173c1f98b85139e1f446588af50b52200c3258d6b175e200459b85470ece2ca424087b5018a0c2c4b54b8587e6015c6ea85cf0ab21f441be89cf0c52151c4018cb10c96387c2f98c5f0afe15f41de80f101ce10e41b88b8502ce25bc0de81bb1ee5375631485cf0ab21f444e788cf100605243258c5e9043192c32b882092bb16fc7ab48219e6e2bd218cce6b0be5015e00280570faa208202dc6111ebd015e18c80571e1a257454f835300b51f1637b89750e69016e786805712ba2b8459d8a9f133a23b44cf8da30fa21f1402d8b030a6a17fc2ea84a105822cbc58e874d0e6a25d465d47c580ae3c344ae8a9f15c21f443e2495d933e31d46ad887f0fa20bdc75c8a8f14de2a7438b871d15322a5c4ae805b1526375429a85ff1e0e2a424aec95d1522195c299858b08ce3364779845512563c662aa830d0f693c367868f1916753aae1048eaa9cd3180c7344f19966a2a7c50684611e321bc2792c3f31e370ecc7214f0d80ae267c63a8f0d1d722a82786c057133e31d46ad8f1b000a3c347928a9c9e5b1c5c54c4f25937628e438e8a970b82118437a86f1056a1fa43ab8e9300e13c3678680569dfb0ecc77e4f1b9d7229ba4e7c7d106a6273a78cc74d165d2e1631485470b5615fc073857d170a04442cf84371a86011a786c99f18ea3ae202bc057063139a60a585d880af1f4402b8e689e1304142c94eef877a17e2735c1bf0bf1396e12587089c1f215c44b4c858d5a13343544c4d84961c3a5dcc4310b15271e12283468e7f1c1c57643bd831202f4018405780ae0ef439f8a9e919f0bdc1d98e43071a235c471473f8c96195c5798b35189a169c6b543bd8cae192c02b83bd138e2a821dec3bd06ba1ee44bd8c8d0cae1944325805705ee0df44678a931522169c39f48cf877a015c1ae87b912f6323432888cf140b1c8c58048cf86ba192c17b837d0e7e195c2d388798e462bc239fc5470c522e142be857f18be17cc0678189017a059c21c84db063a024404183b1097e2dc43fc43bd80ae3cf432b864b0e460ef214ac2f705291a7e73184f798a229e21deca8318a22bc202bc05706332a5418c8b1087770bdc18e838d071603540d58f0887272a5418cc723161d015e3e880571cd2016e3288a0f14962a4c56a8b0307e60c6202bc05b00ae39fa175c74d0ff10a561de8e0e80af17f43e882f70c96197432d865700ae28dc4dc89fb153e2a3c548854d0bea05247968a6f06ba356c06d897b191a235c18e83bb1e2e3de44008393071a0a541628f1716c5015e27b80571e7101e626a885280af0d6435080db00ae02645318129190a3ae202bc3590cae196c32e864b0bfa173c3e882f700f227945138af30a9a17d40a482eb10022cd43b78b631e2e0eec02b8ee885d701e451389e50c1e184c1ac869f0cb61f443fe8f791e2e0eec7748b35119e232446882eb12c62fa464188790f4513de32b864b1772195c325873f09ee28cc78c8a468e7f3c6c54244f78cae192c2e783f3063227dc78c8a0a80f3196c32e873f07f201e218cc35b1d7225ec64687d11409016e2e787d105ee13dc18c880307f60fe402d8a37137227ec54f8a8f06ba356c06d897b13062a74646884b1d920c7435383bb1cb1016e3e8880307f20fec1ac805b138a290c5038ae11ab6035c4bd898315be323442588b11cd5016e1ac87d110060fe41fd87ff05ee036c79d8eef13ca289c59a876d1ef2318c72d83bb041e3ba478688c90a723d045f4826f0722016c0a94e5b944e27941ac80db1e76046c72d89411b4623347a18209063d3bbe1ac80db1e761f446ad873f1306212c223431985ee0c6454f8a8f197f0d746ad80db12f632341d9831c93cf1d3437b431986323ce2458c2f7077a32fa18cc3590cb619742e787d105ee036c79d8f2f1002))))) (q (q (q (ReplayFast.packedGroup 6 0x26d2494c8871251035e7cb80d6920b1b6445e40d7877e1f4417b89e114be0fcc401899f133a30fc46b8c890fbe3d8c1c6835302ee135442c8957119a26ac3a440578256084477e80d70e462f4c02b8fa91209015e391805714c6289c4f283bf05ee19847a68af3132216c42d288cd150a3cfc57049058e46015c5318a2713ca24144c58f491e012416391805714c6289c4f283bf0fa20bdc34e8c891e3e186c30c8f4911923cfc4828a850cd616c457940579f2a3ea402b4f958cc23eba02bca63144e0efc17b8f951322262c4668be9176e0c7477482090b722b8479f8ec9150a16c4579866900ad3e565318a2713ca3c047ca86691f5f16b45794f018b722b825e9c35307e6035c3918a63144e27941df87d105ee3c0433286671e9a26444c588cd17d2300c5db8ee907163e841048bd29e9b199c33283bf0fa20bdc6448f6b0ba2182c306838d10a6236c5b189a51f413c0606b872314c6289c4f283bf05ee2c0c7808991131623347a4831d15c23d2e0678faa9e03035c3918a63144e27943e8869d1e3e3d244708f00920b0efc3e882f71e9a3d2c4828fa09e930efc3e882f717d2300c1c68fa118da06ac7a44fa986b2171c54240d7877e1f4459a89e114be0d6c3908eb901ae25ec61f8c8d19121f7c14a84d5058321641604f878a6603547c34f958fa232247b5861b0c323af2781c60b0c1a3af2752c98b11d617525e3c14f0296038245fc723160504ae1088f031f2a2a8454e8fa90b8a04aa453cc13117d04ae325881f13f628dc3e882f706fa3ebc1f983b3114e2a4c33286670cc22a440958a8f0a6a3a944648c8d17d2300c45d88e307163e840fb841d16c60bb45e34ea595220ecc17b8ea506393ec6173841c9f531f4417b83f30766200c4cf88cd1f4a17242dd8a6f151e322e1aa8c8a9d4b036c7524f959e061f4417b82111f523e9c5158a67166e0fcc1d983531f2904ae40f86331f3e2ebc7d8812b0d953ece1f98f929f63207c3198f9f175e1b2c05d818f00613ebe31186cb0fe21fd40c88fad856e0f8a7d5c5470c3e15fa7d4cf0304223e9c7cb8b369f4f17147d24f9786a63e5a7d2c81f0f793c0e3e88f0315422a7c54e8e6f07e63064400876515361c747a88a969f47111406785629f2b3e547c94fa18fa20fe47cec76f10012fe63ab8bf88ad33e7405180a70ad21b427cfc6331f2315142bf4f039f223c0a77ec3531dfa3e5c59a4efd8e460d4c3e883f31006267c4d288cd1df93e7605180a70d9d3e6e01f803b0b1d3e6638a8b249f2f1f441f98f931d9e200a7c8cf9107e63e5c64688e31f313e5e7c883f30fa23e5c40089a510923e663918f009f2f3e443b28723165e26247a88b1c9f2b239447188e1119a235c6018ee9108e3d761c68f5d07153e4e1d98eec9f232cd41f98f90934f16e44d34f919d722cd41ad897b130a323477ec8491df93e3e2dc8f8d8c3e151c7ab4b698b5a2da277ecefd16693e2e1af8f449f133dac7c08cb90c2a1d043ee4f818c2e0f0c3f049c78616271a7b5c3c112bf1d0c3ef411d90fe368c463811d19c11dd66d1887f1096338474588c68713257c3ba421184222aec3e88aad15160e2455a83f31f02192c328865715562aa42a682ef0b66166c23d8ab10ece20044d288491ed53e067c08aac9f0f04142c64f8187e61f4440189a510922a2c1778f6b9ebe26ce53889b304693d7e1af81d708453d463a68f6a871308441c48ab69e531c8c5454f1d8bea0ef42c14e7787e63c72108c0051cee2a8c7a88b3d04220d645448351046903161a88359018908465518211164227ac59c421195463d4459e821111a6265c7948c889e8f087c3794f299cae2c543088ae50a8e17f44ae427184e20e2a108caa31ea22cf458a8f5f15ca1844644899105ee0efc5518f3f15122edc10382110c963e246d184159c8e157a108c9ed15462edc1048611191226446d18ec914d63ba451783bf05ee0c7406a8f29132e21241be8a151e5e3dc40e78f87131623ac4c88da305ca10541088f4709e214d42ea4f719ee232227afc907176d3d461ad8f5f162a0d6c02d8ae51cae151c7a84e77800a2c5459f8e771f013e26299853515ee3cdc5834e7795462ce473b871f164139de5518b3905de0ecc7c48c8d11c639da7c4caa306a60ecc423820708d22cca7c3caa31cef25dc73b8235151103160628a889f0b14d42af4f8384a625da7c0c00515463b0c59e4f798a8a169c2be4e0f8a8e18a42bf4dc59c1e0762002c0051b893dde44788b70de6081c19080d50ab6054c45e807b1ee707dc1384ee385ee17f42e88d41071a033c7714f61919a0c7202bc3f907f61f4402b4dc5952a293c50987d105ee0df41f983b306a6371447288e311c2233446b8c031dd2211c1c6838b10063d766368801041206ac1628bd29e8320e46444f3f86b2322a6f3c8390639015e6f38f78800b015c3ea882500093cf62a285471cc53cee23085809e7314f42c54f3592c61e8a797cc891a9a1a9a786c6011911396604f8e588583255c3a440c58b861f0a02bc057018a0fcc1608a8f1e1a192c328865715262a4436e8f3714dd1b761aa86dc9e1b1f441f98803134a21247928bcd9e0e29ba410ca990d3f1c4454b42c180ae0314550837d0582192c328865715262a442a386290b522ebc2fa857f0376030c1de80f102cd0b06062805707e6) (q (ReplayFast.packedGroup 6 0xbca817c1110b6226b2816c849123940ae16e824ca053075c06d8122806b00d401986f4a04f10743ef9025987e238a616cc2d00451e7e3cf8424a0470f6419b50218c0e1f2c3f0501f8a6a181c2b04ee7878a3b9a14cc3c506360a6420e501d8c2232227bec5ab1ef9406e3088fe6a0330a141d75017913a085a80ac8e3187e3292809c2d70e6140461428403075d403e2fe86caa01b0f2420e4e7b878e39ea637c7b918de107a77ec3c91df9402e1e480db0c220c7446888cd182626442b087a71949402616d83ae9237036c48d8cb2a00f379c3ef495f815a05421e7c3cf12bd401631490038a8e160a800c6510f9e200c2ec83ed02920ea27ffc6190fb93d7629a8f5c985b00d4019871d18593e263e68f889ebb036c7ae4ffd917625e27fdc73512911cf61f8873c9ff30d7477e4ff78eda19a44034ff590362042266c4cb099a33b27f9cff3083e05f40bc8ce09fe7060c0bf8ce09fe31db432d87fe9fdf0e641444fed8cea20527f5c3bf13193f461f98fd09fd30a143984d798fa235e2371cc3f0dc61f722aec55d063d1b8e605890b0dc6157a7f3c7c919493f960e281bf07553f8e0eb841f11ca3f8663a8d0c8daf1b5436b882c9fbf099413482d105e51f061bc87c09fbb17243e14fdb8e2224c27ecc5c50f793f5e40f87be9fab051c0a181b503c50cee19d87089fa7126c467849e9a9b0f243578d4d0fcd3f46184892696e71cec011444b889611245b94fcf9176262a7e6c5110bf13e462d28f909f971d443a780709f9303cc1994fc7887e14242424fc588d611b45b24fc387be0f840384bb58fe61fc41ef83e117692e2e3f987f10de606645c54fc18a6a3b5a7ddc2b31f753efe29980db1236158a7dec43709093eee0c583ea9f730ea415483ae9f6f31a41d682d91c3107461e681d108493ed63d6831a9f6706e40f04faf86d62efc1a380bb07fe04627d4c39f0fa62b0a7cbc2270ea21d3c1988335032a01c27cac7cd073e2b0a7c6ca510032005c4b24f778dae0be445e4747879e1d1c3ef4f6d8dae0be44854f6786d60d1a7aec3bf0c0e3d6618e8c0f0ac13d363468781102d3d260d88b629e3f034417d831c8b1315fc2c081990b113c06025849a97d711747bc49738032006c021429393de158a095c5350bb1047e05d803080b308440958007146e26e44fd8a9d07e6016408f89730526171454f49b19ede0e2a4b9c3bf0fa20bdc4bd897918ea30fc6018c891ed6200c30c861b10a63d22149cd5b1e01047e4fd89b9146e1f4434e8a8f0b7a16ec5378a9f1ab63c7c4bd8beb100501664fd8a37077e1f4417b811f05262a7c4b988031f4220046368765153626c44c8898b119a2fa41c5838d0356020445b8f6f00b22eda4d8c3bf0fa21f7c39c873b1ed925ce4dc8a37077e0bdc4cf899d119a30fc46b8c890fbe3dac1c5838d0c0e186430d87390e7620f442c8f77152d0a4e08f89fb146e0efc3e882f7136225cc4c8898b119a2fa4601838b071a3e8463681ab16c6226c737829292e7192c4fd89b9146e0efc3e882f719121f7c7b58f4d0c32186c549883d10b2214c447889f1e92233463a87b906ba29bc4b98a910cd619a45b18fa1133a235c1c68f6702a53d263e888d9133e0e347d08c6d03562d8a77ec0db1ab62d4418e49b1823e26e451b83bf0fa20bdc401899f133a233443f8c3f11ae32247b5838b071a181c30c861b152620f442c888f113e02c4149835d14de231c77e411f93f626e451b83bf0fa20bdc34e8a8f1e922a7c08f8beb133a3e844008c6d0eca2a6c4d88991131623345f4838b071a06ac42b808110e222dc7b78bb7064202b40b9835501c126c64fd89b9146e0efc3e887df1e9a1ce439d8a93152e151c4d8411f951e27ec4dc8a37077e1f4417b8803133e2674466887f187e235c64487df1ed60e2c1c685fd02ee1d0439d8935107a216442a85d3029e21c444f88bd03ee085c4198bb7064210c40678bc71a82047c2c88a909e932a3c4fd89b9146e0efc3e882f70d3a3c7c4018fa118da192c7a48991131623345f4838b071a05240d58851113a0a4c1ae8a6f18a22a4433082c715250a4e38e831b03d60a4c10b4f4993f626e451b83bf0fa21f7c7a6873b15263e3454b4f1f877e0bdc4cf899d119a30fc46b8c890fbe3dac1c5838d0e821cec0bb883d10b224d4438889f0ba622f40fb821706360c841ae8bc69e03171c5374efd952219c44b94ee983de085a67dc71d152d0b1629980d78b1a015e67d87b8800f04ac108805701ae0b141f985c500b2001a5f5c3bf0fa20bdc61f88d719121f7c7b58f4d071a1d045e9c1771269001e7748beb17a63bf400388e11f65001e644861b0fa23dac30c8859116e0efc30382f717d2300c7a4838b1f42001a5e9cefd1dd22f4a77ec2f717c232344718fb29dd327ac1df87d114a63ecc47288e3119a30fc5db87df1dc7081c6b64bd38d3a2f4c5f5c99710923eca5e9c3bf0fa2322478f86611e9a281c7718a0a9357036c09242c581ae0fcc52f89e114462f4c1a983bf0fa20bdc77483bf0fa20bdc64487df0c32186c5f5885910a6255c3a489ab11922fa4601838b071a200463681ab058a2d8a5e9c35314be288c1df87d105ee1a745e98ee99322262c4668be918062edc7748f5c97a72b7c52f89e1077e1f446448f1f0cc23b8c57840278052009c4428be11eb2) (ReplayFast.packedGroup 6 0xc8c52280db14693f8631181749acf29b46578a5514c2359c7f08a34a19719c42328a489fc33f8452485c708c93f862d88d389acf029c05180850106021c6b38a4910c216b436486711a261f3c4018fe1133d359e1b180850106021c23286bd1a1a25ec4bc8985191a300c3768849100629743d387a90fa20bac2c68a4107620f6420f8d671bb9361e2cb87b49a3b34741b18d868f3f1e7c35650c9866a02ec6da50c78f261082862c0c30be9430e40d87f4a18318a40ba50bf814e02842308498a17b05941d650bb814602841a88109027942e66248a40a16f021404180870c22181c52886751a2542d61d88322a167075c6b050b182ca17e2857c5af0ad13a8e29d8ea3208142b60678d26a1570294050824306da099a854cdf70b1542962a48f4ea14711143784d81888a2fce5fd87dc88cb428c6c08923214e295452c80a70142019c24e849f08ce10dc23290a50f7225e460186ed0b1616443d380ff10060fb45f9834f04861c8451c50a7814e028c32586570d922942852c0a5014602840428083010e0d444a18a35028a051c05d80f311be09246ee826706b628e26c0d0a314b2029c05180a117ba127424f8a4508ce111429990a51242230460589830ac61ee4067835112863602852c5332146296405380a30142162c2c7864b0cae03fc52886c90bfa157c605897b0f720d440a289431469428e2c386fb014e0284043909ea14303cc2bf509f893a3ef424f509d8e9e11643978517088537a61ec8de8a1370d2c8158348a133007c07c5097850e1cd27e8c335066206547e8509586060cc4849c3d507ae01c2848c305066a0cc437986f5032a13a47e8c2b700e13d0e52c86f30dea3d0c5928305060e11547e8508f8cae1ffc2c5850108dd3e7614283a705c21cc22f7c3ad0bde1cd215ec2bd1f390f0e3ee87e10e820f0c65c508d86ea0ddc026508b8dca1d22844c5450b5215f22a1c4eb033201c22a0c5410a85421e1818fc88cdb23b43e785d50256200c27e81a9015a05cc165885710a22d8c44788330cda054417e890a9d630f6c3f945dd8bba17540d481771d6142165b883e10fe9420e1208708a10330743f0907f8d4231ba83ec80118da069415f8b62a0f71c2438384750492011a7dac6e51f6941e607680f502d13f362a38fcd18bd41de06e905b20eb20d46705073818e2842834ca350032006c00b89389e8314843078f40a0b7075430986a8a0b31ecc1a3834b038204627e3c49f1f8e126a825c0c101f53f2e0ca80309e730cd40608db4976b0bb45bd442988523ce2008c01117693f0e0088fc292e700444b94bf980222fe27cbc0111f9538760088e1c9e8700447cb4b8b80222e2a2c4c0110b1137260088dc8929f00444a74c238022308a793c0111e4d3a360088e8c944b00445124e5d80223972045c0110115266e008899a8113004404440438022010a4edc01113b50236008808c808b00440224cc580223312023c011008d272e00889ca9b7f00446df4dbd802236f26ecc0111bb136d60088db496ff00445bf4071802201c25c1c01117052dc60088b70971b00445c64ebb81b6075c4eb905502523d0c4268048977b06640c683aa800b0044022804720b624b4002870b126216fc82540058022001446f9059002200143d98ebb0afa13a42bf8047008206543fa849d0022023401180f7103e2ef282dd05b00093fee3e786610ffd3fbe2e080309d77004400288df0fd21fbc31e9068800b008c0028bbd9fa2256a193c0110f6641ca002c011000a18cc31d808d01ee011c02085bf093900163f887f9177a206440f801112961ecc044804311be16fc2bf857d032a0c9c22e807103c6251401883db1bea00144934bbd8022022c3fc8fef177a1ecc046895b1d76160c7fd907189b612f27f7c2a91fdd41ae15782f29fa3004402280470e2e41aa75dc32720ee3aec4a24bbd80221fc43fc8023011241c43259075185a207c35b894b12b63eac8318fd120ee2ef44035075802202243fc90710fe2008c83a88191012256c4e58717126141de1d882f5019e0c9c4a28357063941d600887b301120234413869920e716a46624fe386c63f8a838c7b30bea0e6c837c18b02cd41b61538288a0c70044831506b8e1624c2834ce1d1291419e0c681689e9313d47a4506580221d34011892d008a010c38f8c151255418e3b28767139624c2830c011008a010c5df505f86660cdc1ba822ca0bb0d9c116505b8e9a252282ccb711291415e33583f7100d3d0632b86a6985b206c3f849e387921f9a27fc58f09fe16324ebc20d05f20c7a4ddc36f0f8d00d67a08bb6805f1dec7f440158eee204a009c1bb0231004600889e3006a1c7c4eb4011805e0054009801113760dbc6165055878a085419150538a7619342c5505181fe0d3a827c6bd0be941361f68814a0971c4c4ad4fdb822e0d3a1bfc66906fd00be0178fdaa02721fc2514fdb802a004c008892b006a275c38f80228067404c126402f806a275c01780150026004401982650046090c7ed501385be404a824c53b209130b6616895aa09319842c6504783ae048a822c61120161ebc5bb4bff81fe2ffa821c3f716f541063e78661100540fe29d864d0b1940f63088ceca0771c4401150398a66163a81bc6d90db620ca81ac5f32067146439750318efa1a2440b41a58346069440142d385a6))) (q (q (ReplayFast.packedGroup 6 0x1fc52285b91b21019e053807f148a16e4050849f0ad2028c2f780a700fe29142dc86c90cea202448b808700ce118422984bd1386297269cc17d083d34762dd8cf786de1f0a665c5471aa530de2a28d52976b30643ff4b958c1a182c42949238f1a1cc22b4c07f148a16e42b445ef80fe291430f81748363200c0d6858c80ff06c42e3807e88cb0f34207c61b0fc101fe2078a6d00fe299448b8a690f9206c42ac80a701460284042808300ca018c04384651492218486586c91a26192c3038535124617bc401811106d204fc1f58d01199517be48b8a690362103c53687c900fe299423288610106021404390cb1a26181c29a8923133e267463a8c3f0bde329452c871b1af5248e2328a491a3a028c05090ad028d01fe2078a6d0362156405380a30142020c04382370b921b245ca8377028e039403f83ed07e6290461c8301068e1a6c3da85ed0aa60ebc0ff88de80ff028c0d885c90142245c5348559081e29b411b80a70d92192c5ca8377028a03fc3e48803133e21fc491807e972b0dc45a1c0a30142018c0a38145017603f251ec5c91ae5248e61c81b08bdf06c43dc83610bdd21361738bb4881f103c40e8a6514c206c438b872314b217be8558a38881f06c42e38568836328d40d8840f214d06c648b8a69036217bc536897b187e213432580a70146248a371c6e3089921364bd8c3f0bde29b40d8891714d2029c051884d12471b342fe8815080242e2426c8ed187e17bc536891714d2021404180870cea42dc68987cb025640840a483b1175242e22f7ca61122e29a43e48d39036214cc51a80a70146103c53290d912f625e46058c3f18061bb42f787ff0b161d943b38d888bdf192c36685fd1246345c5fd855e881f06c486842bd8aa61ed20d8c1b114ca298440e8a6d1b4a020c0428087122e29a45ca86071a26186430d85fd1a7214cc51a869d081e213452c8ceb147228f46ee80db0792016452083090bde37fc4c889931316233443f896318062fdc19190e1041e0af22f7c91714d220745368087010a020c6ee80591482018c03283eb14c2029c05187390e76295420d86f30f7629744ba85ef0d9128f60d88a6513030dac20d484d8362299453087db0e3228e23edc36f083717143e1440f814a02841a8835f06aa28e451e8ceb14b21c4469f8a54836328d41b181b0857b27c404b89af00c2214c4888b630a461dbc15e87a2836334e448b8a69146a1ee44c2884912f21bb43db8da5010602140438b950c0e344c30c861b0a66025c4d78cf7036213fc5fb80ff14da19d453090e910a62134207841b083a0fb45a18a5c883725e437684ff01fe39b44c0896307921f6c51e87a321ba13d42c5440f85ea0bbc51c8049081e1e744c6440f881e106c3dc8983190604a463780db077228f4520836708020d220d8cd39122e29a451a87b9130a21244c18c8312f21bb46d28b950c0e186430d8533012e26bc8728a6121d2214c42690e70206072c2c68127036230dc02450e987961d0c4c650e78ff61a7449b866f0b16119c3918a390e2e2d4c52c50e58f6e245c41150e381b60c8a870c1030cd6163286ec46d14b21c8c6518a389cdb140c7364bf78dda300c5fb4cf7922e1edc67b8822972715545c94cf7946a245c5348efd147a0c046d28083010a021c5ca86071a261564032806314c233dc52083e90772263439d8a55219b347c2aa855301f2237c857c221066d33de69c8587172a020c0428087122e29a43038d13146a3bf451e8da5080229741808d1f0aaa154c67b88df069e0a1c6fd83af076217c486687349b4b020c0428087122e29a45ca8607215e344a5cac91714d2021404180871b4a344c5ca90af8f921f345368a4114ba19d440e84011687299453088170eee2d0a5caca61146a42bc5ca8a6d103a429e6868a64972b42bc69c8533146a029c05090d914ca08dc2e290a7093e12742228467172943663dc8943168542be69c8533122e29a44bd8c0b187e157c3ee84450e721cec3788a549b4b28d448b8a690f963694536881d14c2299438e8d0d06c629544bd8c3f0fba1ce486c4da5922e34e405185cf02ea029c2c3808701061fec34d86c90b8a208a69cca35122e29a405380a3010a020c0438a4910c234e453285af215e1b2440e867114da344c86e8da4a1bf267c4ce8da3187e36042af4bfb888a2fea86ec60701b63f9c86dcbe5203d436629a86070f7225ec60590d7a146157a867ca5d0be612ec32350cd8e72245c4c68a689fc334fc51c4d3994c229242d68d389b1f1f341dc87de995f1ecc2a880f9066d30361e5841c922f245c40f8a651036028c7f080a7195e192c3648c0d122e207c532881b195e020c042808714da198468990cd1b1d337625d85f2922f3374868891699bb337486750d585de1092869c43b0f6943462e28568a19f3f843f850cd995e298452e8fe105d61d3405180a70c961b2453680850106019403190cd14820f8c20583f30fa2433c400899f18ea1ee41b08c531471433e1808085010601943b287670e6229641448edb1a3e00746e7854d068e04d408c50cd9fc20bac1d8874d010a020c04390cc9acf224c0ec4caf94da3f8453080850106021c6578a551ace0fcc5208a5d0e9a0bac1d890cd87b237741ab87b912f6323486650cb814e028c86586c8a19b1c5c39186f314b228e41038c812156) (ReplayFast.packedGroup 6 0x2844308d5d04423b1c2c588c708ce03fc24c8fa3027935766758a550dea3e8c19a4bff99d629542fe817519da11143da86f5044208ba430ca65148a019c52887b91306212c2c38ceb14aa029c0508a350b9a43340eb849f1aba111443048df860233ac52a806714a208dc6cb88df06d629143df8a391a6608d45248a3503ae43346ae8941128e368c43f8849219e29a440c8a6114da0bbc2518bff1ebd433e6758a5500ce294408586110e72428c67650cd803a08846da4d5d80ce29440428083010e3b1c6ae50c18c02312285dc30f0f6942ae6758a551afb35f437950078ad61ed27f5c5450f6921862fe886121821ee4522897b1fc3302c6764f4986ae0f246e08ca49e1f35f43784ec780ce29440428083010e192c3268d13045e433a6ccc441097935f652e864799d6295439c874d0c8d35be1848401068d355e2988d1e9a530c04088836906952d0e00e80308eeb0c046da90c9003a426a323c10b14d115a62da849e882b184460e8d16868726443ba899482172d0c20a899118ea355c20a899710922654425898b11d626446d18b4300ce294408583130686191c52286110faa33ac52a80850106019403180870ad208841b58d29149214cc2b080cf06660fa41be87b5045e344c3e5864d20b61aa409581d7039e02b406f8ec702a134a685b87b48ad3237c51c8a4500ce29444f88097135e15a41d887b50a6234a419a8377146a075c4bb85610abe1abc354841f05ca0ba406c84cb10a63d22694c5310fee29122b4c06306620cdc1bb90aa882b2d0c0338a5102160d0c3238a450c22018c6758a55010a020c04387dd1be61f9c3d38d13076215a420a8a6506ee433220ac3b100ce29443088ceb14aa349c0678415066d15a6675856914a92d0e052810a8ad30cc420ac2210ad102961a88ceb14aa0294050841514ca0d847f0441586a2237c51c835f046a28d2085c647010a020c0438ddd02160d4420a8355146a172c5a14415810e02140418ddd06ae2992085c10b010e02140418ddd0c8e29140338a510c22368c20a410b810e02140418ddd0c8e29140338a510c22042c20ac99113c5042e20a8a411a5229940438085010637741a18647148a019c528861110fe042c5248cb319c233b451a80cf088a35bc3da8a49148a1f540338a51014602840328063045e0dc409e80ff094629b420083eb1bf60d1a6b7ca4919d629540338a51014602840428083010e344c81f80ff027a0de477987e58aae1ed2085c087010a020c6ee83430c8e29140338a510c22042c6b78b768217161c694810b14c910560438085010637741a18647148a019c52886110f9a0efc3f289911b4623346b78bb7040e019c528861119d6105452a4d558f9a3faa694c087010a020c6ee806714a2191c52286110f7233064bd8c3f13c50d0e6608087010a020c1a18a65060237743e68feb010e021404183571bb934263e683bf200d0d0e18683010686019c5288647148a18446758a55010a020c0438ddd1a523c1c51a80db0dea1114787834314723c1c51a8647148a021c04280831bba0bd46aa8f3e8687191c03188df01fa34241a14d55877e33021a1c087010a020c46f8ddd05ea191c522806714a20f245b58991119a0d0c1a88379201628d21a1c2f5014a028c050826904ce081c19080db146a0d0c09e4d098f9a33061848a408c8f33ac52a86471b2e299246fcceb14aa02940508cc08c8f020c042808700ce294446f8a350c8e37746ad897b187e37cc68985471aaa237c51a8087010a020c3238ddd1ab625ec4a1cc3f16d5237e4a18d0919d629546be821b11be152c07390bb1b3135f6684836d1af9366660e8087010a020c3238ddd19d6295487a8f5a9afb342405280a104d12f7607983730669191e6758a550c8e2f72682c3670661191e4a18d050ad6191a682cceb14aa2d34684494399d62954031801f08b615244a1858710c215f42c185ab1b31250e6758a5508b634245a68ceb14aa116c2a489430b0615f400f80631fdd250e6758a5508b6250c68486f51a0a170451a8d7d21ea43cc4c850f58bfa278a879cc751ab533061138cc0a1e30efc3ef50bf8b8643aa4a1cd0919d629540428083010e365c5ee8461217e29942e086f5169a11d451a8207043637744a188df1ab6152c4bd8c8d176e2904877c3110f69342651c90ef1a122992877cceb1b2e2952876c2010f6943ae1bc87c2a1cf0ddc3e150e581fe40fa688c2f51a2143760fd822ca1b317042bf50d1850e1cc25fec54d17f9432e11d83469aab1f346aa50b99032315285bc5510a9e237a856c0cf07620cca855ce0301f1429e00f8030a05335644004da58c22345a6cccd1f0061357635485ff0ad2344a691c29d05421092267c4d5099e1aba675cd5d1a4633ac51c871f14c130e661c806714a202140418063010e0c2418683011482377401883f30dba35045224d9180ce294407f8111205228d26c4c2310409360e1aa90449af70c047b34d73810a020c04387d10f9e29046898d3f8612378248bc99f10fe231a2f7c76714c115a63da822f8aaa154c46f407f84d2099c0fc822e80cf01fc52280a30bde029c2dc86c90ad2019c532881d010e020c6cb8a5514c21c4452c8d370d36151c050849f08a63662033c07f148a16e42f780a3014e1b240338087010629b4865869b122e11ec6c18a58922f)) (q (ReplayFast.packedGroup 6 0x20540e18301069e0cdc19982590499440603190850fe60f7c7e183d909ba4404882c7350e5e0b6c144510180c6440445f87f307b2421487d8e6715a23f0c26e83df1b7e1cd439782db0efa3acc881c81511121a3c2ab510180c622fc3f983d9210a43ec7338ad11f86137439782e121fb1df42048eb380c6006400b801b124d22fe031908521f63a543e988bf1f861fbc26e9101160643f4759872ea1fb1f4c74a801515fa0df438b90fc90db3d9408280df10da21d2880c063210a43ec74a87d3117e0f7c3f78fc309ba440440a88130a321dfc68981c318954406031837d0e6a1cbc16d90ff0efa102400c50ff85b20a2245fc0630fa6421487d8e1d06fa43f40cb830106660d9c1b588bf152543f656587d3160143ee031862d0c5e3f0c70e508580c642143f850f980c60f6470e87f521ef065c19950f580c611847ab86f10dea280427582b500e143ce287843d097943c601084b70515433e08a834ea16f086c72850ab803e046284ec783102d3a760dd8e9ca0db181c68b504782ba0eb2822c27f0e61402e23b859a9f8b10242038ddc9f5f0f2c176841c9f47012c2e6495f8bb617540d5895e9f3f07040664f9382c2373c0444f878e222ad27c0c0b502a13dce08e86a89ed735e445a8d8e9ec716bc2cd4f5d85660e9a7a4cd8f1e1f22d473f4efd89ba12fa773c64d0d4d3b962998fcf0fb93b6e562821315193b1e2fd85f3031a059a75bc06b0c913a9e565873b15893a76061816692e7018c00b89729d1b2b6c734cab11616360c53f4e4d8e2a1c4454e4d979c122b5c3038af89b2313642fd85f3031a138c32444d98a0e136407b4d7d87ce17ec2f9818d09ce1922452c1d7114a2dda6b9c23f068d357606d8355208d355e0f181e5031e012c0a14d47832a0faa69bc36f075e07fc1264d119312324c7c94cc7880e331a67fc68d19d71df44084cc78efe204a657c2e10f1132763be8b309873018c00c801b002e25aa612c1c11739308e3be8aee981f111424d4b8f85be020a536c1170b3929a651a8a768107018c0414a6580c61a3c72f8019002e0114021834e94c338243ee4a5d8e3e2a6247cc7ab11f1001e127800680b31fec02c49fd8a8a32ba3c3c30d13f91e16031818900e1190e3c280930f0d18fe31f806d0c85296606d8f86800f1fec0034a55807e3f1202cc31300b129463e68f62895312a484e4a4985ee3d72522c3631df929061848fae947327647724a3586aa402a50ec3531dcd27c63e68f8091bf1f347b546478a8a308a2f7c7d31cd1177e2178e9c886710cc75342c98a32393211bc7cd21e108be3bb870e82eb16947cf413f86122e3a085c2971ee5029e16b8eda814b07ec83640a380c6006400b801b1261028661280968027030c009409780c6005c00d80191395021e54f8243164d02160318c9c81070064746406784561bda031c087010a020c0528ddd00c60d5c1aa8a651e0e28d2031c087010a020c0528ddd19d629540338a51014e02840518a65046e365c7838a45146a036c0858a6d00c6292469985b31a6e30e46f08d7306de127c52c8d13147211142f78651012e3ada031c10b14da33ac52a80a314ca365c522806714a2029c050853302ea1bb432b806319fd042e0518a65021629a440c813e82eb33ac52a80a314ca365c52285330b0e021c0428083014a37747838a3501b6042c534823713e2029c05089131192158c6908d110646111417b83b102ea1bd424c8a4105d6007401081fb090a2e3c032c78b20f5018e2c3806714a233ac52a810b14d2028c5328087010a020c0528ddd1b2e29147838a35046e019403186ed027e20643dd8a6d143a195c2518d0714ba03fc2ff864705d6344c37983e307361ed4117834a827f019c5288ceb14aa042c53480a314ca29840438085010602946ee8d97148a3c1c51a80db046e27c43df87f506de0ec451c832305de323460740a391be021c0428083014a37744f880a3014242ac16482f50f5e0bdc3dc8a4112f625e44c18c8d0dda320c5308cc70646033c06d8a35027e29242ef8d57027a0db46a34d5780ce29440428083010e03fc09a84a3207e29b46898d6f0f6a08be0fc822e8bbf029c05180a10bbe127209fc087010a020c0528ddd014602846c885b5027d0b265308087010a020c0528ddd13e20b24663ccc702eb021c0428083014a37741d98a410612042c53487b5076233ac52a806500c608bc0ba8d0305d60a2a663d0ab19d6295410d8d46981f238c4bb49f199d629541038d7c90c3221c48e410b82161ce44308a4519d62954379820713e228d40338a510c22021c0428083014a37747838a6506ae30747a449f1810e021404180a51bba0f240338a5106aa036c1918c0f2089237e46f8a4493df1e943ff49af840e27ba430cceb1902295204bcc8d1816021c0428083014a37740338a5113e2025c4d785630ace1ebc3078613198e0c7a052c0a510c1309e613855e97ff033c199486190c2237e6758a5508c23c3a430c86114d2042c39c8ceb14aa237c379822117fd237e52288df14ca29243dc897b1816433a685d0510b1d2ffe85b8d1e90c3237c5328a4500ce29441808ceb14aa0214041808710c229246ab8de11a2617fc3dc897b1816157c2228f0e90c3237c532830110c20d9c6854861948a29943dc897b18162ffc4bc86ed0a6633ac52a80a70146) (ReplayFast.packedGroup 6 0x47864078bdf0d1e1a344b951cb8d1a020a3a5c06112b21d2a8d9c30d061600128d6c4090d02205a8bcc1bf06120ebc71182a90515397e8bc868f0d1a397c4068809012e4686347868d2342092c8d6830b23821c3a8d6c24b069e46cc2cc8e4ea3430c3400b824b219d397e8bc868d0d1e397c08a830d002e101c88f4e5fa2f21a343478e5f1026101c04b4e5fa2f21a3c3c187771cbe467c4a45179a34245e48f051a1803a46b48e58407081246828e5d1ad061a205c38290cea2f3472c40b909d237e373c8e085a322f21ecc022834ea397101c204880b233e468404b808d2396478e1a2870ea3c332b440a91d5080e10248cf801712561c8c01151df861602228eecc7102a1216e466885aa3b70b5c1a751d9819e0c7464b8122a017169c80551d7847e0d3a8eac4070812006a018c581140200c28e9c23f0699473e35b91cea3a311d45a951c586da47128e7c6b30af9473633f8ff4a37746b434791baa397006c23e9178a39317fc45251c78812044c1a7512f8f0244ba8e2c409238704341a651c18902011a8dfc11722f946f600d8948a37746b43468016a3673f6c1a790cf22fa46cc0214fdb88123f6a8dcc3c9083d46de2418dc307fa0ffc04b51b5971e1c2a8d9c4810e1d46c600b801b129546be28c81c505c200628d6c1150aa2168a8d5c77b0ef225ca8d4c89d10a9469e34781170812023c6e7870522f2168c2a88088a34b12ec88251a386020d9c6e851a18902120c00b8046a33f092400c87811c7546760c881e0a337006c00b801912dd46663918a98a32f20a440a5195832e03e28c9c26704ca0ab417951918efa205a8c7c30106ce35ca8c6c07108c615f28c5cdb501f24626035822ca30f30fc6f951858e12092c050518384420cd28c0cc41189145fe1258407068d45f63c0878312e545ee4148810a2f3397c2a785a2a2ef2a8c55d8b4d16411066183830512951046121834a881b195c3e4861122ee1f8420687b912f2260c601884b082232c2206c657081a10646b08cb0a2ef18443e486571322262c4ca8c751806212c3dc8cb108261aa283ec6070bb50a7629a85ff1a4d05f62fa85f302ba12cc038407987921f244728991133e403420f8dff194a0a7483e817d00f1403e1e488e51322107c65281c9201d45d639b897f014d45ce2a98555126145c61b8836f009945be2d48d6a9c370f6c70d50c38c66430a70bc81b1c2d45b62df8cf6a2d70d9c1808fd09f670d8c54046d18da23ecc3635169a0b208ec022516787620ecc5d48ac6a2cb1fcc3f8863b1f85458e154828ca2c3101c84e515f83ba102408681c6a2bb086c37a515b85de3d7a8acc219066130d64c486d31869454e11086f69e0715148a98af0972b1f4c4bd8979187e300c7d08b951e061db433287fe9e070fec46f87d31e0621741e14b9592f2300c7d0897b187e237c3e9880318da199c42e8b63172a0f0a8abc2210de515ce2b98336a2ab1dfc57751538a8a152c2a4896f0e3a1c8c5758c7f152145462038018a29f0a0c00c514d91b20e2a8a5c7b3043a0f7c19b51458f06204a729d14507be0f8472951458f660cdc8a2857117f21fe28a4c3ad037a05a28a3c3fd003145163d980f5066d15be37b84630ade450e3fc914187ba0f6c038513f8fea1fc41ee8bf89ca701c45fc8e5298ff086c63f513d8f02205c89dc5150e1d44e61b08a90a26f05a403881bd07b609ec1d351359026205416d8519002d44ce1d190fe97b3173c4fa8bd8a26344c454b871b162d44c638987211531150e58f87211541018e0318542a11b018c8464fd180c63f4284ac0632129424603190908023018c0084fc380c63f0a5fcc06317f13e5e0318f969c3b018c70e4b8b80c62e2a2c4c0630b1137260318dc8929f018c4a74f2780c63c9a512c063144939760318e5c8033018c00c401780c6005a00dc0630035397e0318e5e9b7f018c6df4dc380c6370a6dec0631b7937660318dd896ff018c5bf4bab80c62eaa026c06300992e760318b9c80e3018c0384b8380c62e0a5b8c06316e12e360318b8ca0cf0eb41d381bd20cd3ff62998ffd0f7144be23c870c9a1f0db4687512d80c618ac3138070a2571ecc2a4854b066a086402151098a8a0c24450867b0b4a045408b88170b36145c4b9910905b644a61d79127831605a2892c36d1dd5448e1aa8f1ea243018c7e187f3056a0cda73cc063003639e269dc0630d121a2c69d4a1d905e214c17c8a1ca23f204c5c7834ea23b018c6df8760a237018c1138c530dea13a47e8509380c6424a88cc2b3222f06641f45115856e0ad419c51139e8a40946c7511180c6126424a85cb0099443e0318b710e613dd6031801b1ee93096031834b0e163094384510d8a2615342fd8bfd0be6442e0c68e9ca213100c1d382db102d388e0e28e22a20f018c318863500e1440e31385f8a20343e42aa855312d61f244a550f9a0ba2cfc3e58b06a0bb1f243e78b04917f2cdc3e48b388fdf018c84291010e9a1fbc5b88755031a065c45f830321f20eb419b828720b922fe03188bf210a43ec7338ad122022dc431e81970fde13ac8838021060a222419b855703f633fc25e87370efe3acc2049102a20f22fc84290fb1cce2b4466388bf210a43ec7338ad1220e204c40881c505923aca883c063117e42148808b7121f6399c56881970fde1df43bb8eb30812)))) (q (q (q (ReplayFast.packedGroup 6 0xd25bcc3db16f14e1e187827b075d4e1638f8aa0a5e3491497853838a321e2a9c0c6730cee006a93ad27516194b1e83792c6a6ff2a9c1098a8ea6fb2acc56e8b0d1aba2a029bdd093074d37ae2a98319206a4b9c00d4923861e37aa1ccc3110732022c4915379873a1cd29b1c30f26c54dde93c87fea6bf0c3c9af537582c60eba9b9c3db0ff14dc628a8cdaa6df145428c870ea6db0c3c91c824700314dae1879369811602340449270a6cf4d0456f42398f6608e29b2cb2d21aa2a6a9b1c287075d08e600c823924714d860b186770bed48e691c8018a6bf0064140824504094d7684b808d26b71cbc973878ca6b34c5408c469581261a529abc08b011a022481d53558e222b129a9c24b068d4d46976909aa69f1c54551534d8a8e4b247e68899269702449135349962e2a644c48ab0a68f1c545475345a5d62b6a9a1d2f315e94d0659b8611161d4bae9758b28a67f0cdc198837701f14cf63d985f9063236527f6c81d1fd94ca61ef9328a677212470f4f0f9e1e312299cca150fc14cde62488b51af14cd63b38d78a66728543f083b915a23f9c55253318fc20ee46528aa4a65f0ee41e48aa4a65b0c1c4ad532b821a25ca994c3011a3e155490853279d9e35e28d9d1b30f6904be1a3812f069d4c96041897306994c8e2a686710be54c862aa9306a63f2b2c02c8ab4a63b030c021531b84222b0a98ccacf1586184455e531787e62b1a98ac1c3262948069008b3ca62b06ec2fb4f339e662b92953cd79159e4a9c56153138cee17dc0d986cca06b12e481a5033897240ca988c3f3261f2b0c32b8abea61b0d5c55d4d058602341290ec67124394c2e1c89309871606a40a953078f660d3c04192fb00894c1653a8eaf151d4c0e56b8ae9155a313c53d5301a1aa2a62633c39118ce0e3297fca9121aa2bc2967c7cd259d4bf65548aa7207a2ab297dc7b325f309141a752f78f66394492152f589f2293a979cae90c222b4a978d27716194bbe1778a969c9f025c72789caa5db02ec021479f83ae1e7a96cc67725b14bae3088b0aa5d34b5456c52e78e5e0b6c39a503b802e028c00c903aa5cb08e410252e3a59a022a970c08f0f194b7e3f387e10f9a3a9a96ecacb19122ad213cc77f04f21cc28efc30d23bd4b6e39d8236a5b317dc36481b302cd495611f8347069e0db492a52d784460cc296acadf25a71c4456d52d18a262262967c3bf07214b368a78730a59709f439a52c98be64af42fc52c7a44e0cda962c7b3069e0d1c1b49072a5872bbc58692b519614b061a48347008609144b952bf9d9e39da95ec1bf244d4aee95a8802a5730fcc56252b787e62b3a95ac3f315914ace00b8166a43f487c57852b184fe1cd2946c1c5251949fe181927ea55f48bc13f92ad8e621cd4955c4b90f194aa65bf83db129d4a9e6698abea507154c00f84bb25054a9658a8ae51576229454452a38c4a01c2950cae30a662bd294fc2f71ff14a760cb8199066d4a6e1b38b60a5332acc6448ac8a52f2af45728059154d4a561b48b60a527006c948c01924914a3e185830d01194a3604881bd113217ea945c98d16614a266d987e0a5074a0c2fd528786c22a6a942c97b187e1f745985283831a06f40b3528185d60f6c1ee839500e2136c39a527fa1260cda6b5c54d1ad538f62aa8e3d002d49f65c992570be549ee00b851121631554858527996461d9c59652778fc249d63088adca4e7497c59952718f16025a932d265159d49be5948b3b0e2e2cda936cac70ece2b2a935cacd167a016455b5269959a2adc17b838ca4cf2b3c59f926580b22ae2931cabf00b22aa2000c0011369498617b83b30719497e5598059159149761088ad0a4b70bdc65f4be397c6270292ccae515a22aec5448b3d05ee291292bc8990872023276dcedb154911f62d2847c9ad71a0c00d8017198911f62ce8d6b12e6045423e8046a4ab030c08c5253802e008a928c689249f17cc926c5530aaa0232925c01b2493005c4a4524796661f445645227817a489a922cd4b1661490e2a985550115490650487dea47f01b403783e8a47b0f24557523b838a06f462f52398502081291bc403080a006291aca091661484e9029212a46728543e88acea463200c40092090ece482a917c2e105b21cc2909d213167d48b60e281bd0bed45462049150a4570844914cac5158e1c4456552278312059a42fc2f710bd43b6876870e831f050c0a2818f01f948965858ac715623c6c53f522395962ad458786dd1505488656f853315e1487e56f8ab5189e2a0a90ec54d0b35486e1088ac8a43314cc5775217957e14cc55e51fda3fa2b6290ac6890bed484e3e48b30a4230cc419b836901f145661ba9158a41f0dd4198520d967e2bd432b8b12a3ff47fc575520b9616195c576520996722bc432b8b0ea40f349458c5203a4062bda902c7c91665480e58a903d15c948065798657162147fe32b8b08a3fb184458451fb95022bbc6278adca3f30f7403851f79e063d5a81dd03b1259411e8499046a3eb07040dd83aea3e72ca43038afc99bb154c66e51b1803246c2811c30320453f362a38fcd113217e261ec583019e30f28f8c6290a8e253c3f8874d17f2062c0ca8fcd0bf222642c151ef99da157c29a8ae6a3db0bfc45d51eb8b361674241810f12e547a61b08eeca3cf11ec38651e587ce12628e5c68f2395) (ReplayFast.packedGroup 6 0x15f26cac18d1b29531e00c9252a19b0c1486654c5a5da263aa61c973177d3d9e18092ad177e3d9c0e0922f081553063888b36a743005c9d05355a6aa2b2aa5fcd1f06d624642aa85530eea41640fc9356929b17244a654bd83f20112924c815081245448ea9248a977151c3148dc8a8631d5ca18547da64651f4885c5f3221617ea9f6c2fd27d952e65bf85e50eaa4b2aa5bc8af1edd523e7fa8b11159a523ca4e949f156e39e40f186dd09722a142fd836d0212489c6fe4ee58c223b92a2ed17b235a517440b54b59d962bcaa59c759043e1bdaa58cac9295f32f455954ad8a2612faa55cbf90ff21bdc15983e2a9532c340eb8a80a94f089c94d54a59036188c7fa9481294e155466b881520de529465754a78c46206c6e454a58a2617daa51cb0f15be2ad46ae8a82a9430f7ca00549f880e205aa4ec409102d526e048801f096a059c2fd549985d617d4a4bc2b3292b062c03853dda7ba500a5f8c41d083e0aec0cf8bf0a927045c4b95491955e1b4c558548fa1f6523440b8b6f080e10240428973182952365bf87ed2801522e17389dea9130ecc55a5487965a52163918a9aa9070da408c54818122023c3c4547b9f2e1c9c312947aa8ff0fb48f4547d8d7a26b271cc77d1c7151ee0ab85f6a21b145c88654798812465aa3bccdd1d6e4f12a3ac2a716e94f1625d8cdd278a4692a39c221011151c6315912d1f2e2d04153873092ff12e44bf54619f2e518264ec811193a516e40a82e128b551be25c89c2a8db2e0c15483e8a8d71f743f083b91d4d2dce00b801916e624b2a34c06d09d633a2a33c4091cf14fce2028089256715549f941b38366061c959546592f630fca2c54639bba0efc75953bd8f9a4ef2a30d22f0e62029437b545f8622178a64cc3b90f9a30fc46b8d8f07161ce464c545d880e39e29d0c019003624b22f1c5e3274149d693a8b3099ab4acc00d8cd4a8b7102461c5459a48a49d4944545787660d5c17b8c3ca8ab100c72e808aa8a7151c2fa92270b0531ce0a98c7305e1512e00b801b289537ae25d8deaa75701ac9d5544ba89625aaa28c7e70fbe1f3498c544f8d0a20424c3c553130d513657a934318922afaa25cc49124d44ce40691330bf550ee13f943b16ea252aa24d2c92005511e5b8862f288b2e343fa484f909e23daa21c3bd1f99510641387f0a87f136407b850d0e5d50f6552835d14e550ee13f90bca87318b48a087f2a86f05940464e9f8fa23a7aa1ac5c10af950ce1fa8e58a86318b43f850d98a8e4362a17cb710ff150b61ab8ab099e71f441f983b305ee33caa15c54d284938c62e3837301de077c718542981ee125a87dd0fb2109509e3888b0ea84b154c2aa9168a8470a1c10254218e82507e30a8d16a66b2cdc99a8acea83b29cc6248a86a8371c4456f51ed8e222bc2850c5c121413bee77d91ed105908b611681fb27e94c2e00482fd03d64c2aa0cc30f0759505e16c83a8a82b0bdc48d4ce98be633a42fb541380363e32a08c01d01f1503e0a49260a81b0ecc1ab841ca8172afc17b8aa8a8132b0c17b8aaca80f027c04d86aea1970c2c86554059cfe2a92a01c5470af950061118d04a7ff023425f51a5804246929fec4bb12fd4fee6248ac6a7f312cc84b53f78966065c03853a992da18444b24f9f86224ea47cf8016a7eb411c2598734a08f0c0c82380709cbb0c3c72e53f386224ea29f8c7c9132201e466fc3f520852446030885312222d8c2928cdea7df0ffc1fe8e78a7db0bfc52a53eb813602742114f75802e3dd28fcd3e71c3647e29f4cfc30ff14f9e1d483a702ba4f921e6c7c90cb619745b188530c2e0f343f053e584fe01c269cc985109225ec61f83cd1a721f829f1cb7f02f9303625984ec85d30ba4606440f87a2103a9d1c5470b724e8a86ec2a721b9410e2329042a7c306cc9efc18703c14f7680185c107794f6e08a8473008d45ae8b5923f1a094f661b0836314dd2d465a88cbca7af03b480153d5a7aa08a45bf82eaa7ab0acc3a682211f8612cc88253d396fe1fe29e8cd7915794f3e6bc8aa4a79b491c9e5d2b527714f2604886771a614f1e30d861919714f162fd818d1f2d4f0e0808a54969f17045a752aba5561cc29dfc10900852d3e2a38b4ea55b00cc9df8245255937be6468c3f046e37bc5db53c18a9a347a9d5c54701ea4eaa679c8d9133e0e2c400826b19e54efe0ff8032a77b0efc17b838aa7772b241df8ab2a77349e44004c5fa25a317a908c06b1f720f540b29210a76f12fc858527ba4f62e4a9dac3a1096a17ea1ccc2b3255e0e6417553b392ea1cc2954d2a90fe1451e1ff9146a17b0c4485e53b1906208a45bf53af8aaa256a9d6d097050e081425c873105be1e329d5d12d0b0512be2a985f50be605742578070a75305945c98fb9075217ec89692a30332137432453a78a8e44b42c18fef0af92d9e5b3808c9cf3005c73c53a58f660eba951c62125453d767ae822aa747187c2be53a19f7244b29cfc4b500353ade0378eb6a73b31a41d682d905154e6e15983eaa733154c00d81630bf532fe65f8a76a72f0f2455b5395967a4cdc56653938f66179c7dc5391a4f22cca9c7d09306064cfa9c3cb331fce2aca9bdd27f06060a9c9bd4399a56209fc2f484b9270e3ee41cc83aaa71b2ba45568fbf14f54e2e1548734a7132a7459b8b1b15962ad4541821306b2)) (q (ReplayFast.packedGroup 6 0xee461187c716b628f46dd8e811e322fec5588ab5154e26f44ff8a3b157629c43b385331af23dac99b899f0e721d043a185fd0c36368c37886f31972337422289450ac607a40fd80d3105a1cd423586d9094210d25fdcf19147a0bdc79b805906de50943e187bf0f6a1af41858cdd12da2fec49c4f3785ee2b945fd8a889d030ee456e8ab305ee2ccc02c927906de35e43e1899f0b92233479b4c2396b620743e387bf0f7a3fb440882e1081217241a88f611d02308a7b0d0fd15913a06204881105c20ee4740877d1e323f148ea906922a20bdc5fd896c9d030ee4657850d0a262b745408e810bfa50545594e818d9a4f7c2fb4dbb95a62afc4e48a4714162aa457b8a77192b0fcc7b04b5b992a2d6c5678ab915c62bd45898a67145627a459b8e810f86135c2e58a8689af0ecc17b853303ae036c1aa86dd1916135c1f883ef1192234464686ed1096238c6dd842516c60bb478b4b5b96b63254783951ca8a3209462a4bfb81b60d547df8bfb1a114d1e37a844520794bc697390f7814a1cd25adcb5b04a22d6c1b583011b6a525c807d0f70be92d6e5ad900f042245a64128daca01f2af45619319157e2b4455286571f1b341c7838a729f130ee44e88a13149e2ab4a8f8b149f0f29ec53b8a890c2253da7b1cad715a62b945538a7507e63cfe7928ecf19612d6e64a8b5b157a4c645618aa51e0e29cc6c18a351b461ea44c8933096b71f1c3e68c9507722d6c7838f3f0a6215542a98f631f0e52f482c91711b4e1eec7e3845f0dde50fc71c848509393e1e37a86f3088a1ce44d494510c2226446d193029ec74bc44c88da31ec6111437a86f1056a1d8426f84eb28d248b4a654f6395de40f49814f3f9e7e51dc3da82f506160c344b28945146a24e279fc3b925e226444668ab307720bdc79bcc8b150132561b58235268d2d6e1dc8adf15ae281c52189c50f9a1f1c55382f7192a1f0c1b8836f14ea4c145ad88e511c614c446688bd187e448c36c86db105a3e2264ac3b915be1f1c2e58b5b0aaa154c56e8c950f76369e7c68810992b25b456b916920b24c140fc88e30de630fc39c945096b72b74a3b87b506160c344b649a99b4e4cc2498c37904691f1ea8792290f8e15347c385af0b3a3d8c23989a915b62d6c40e8b2b262e3cdc08a8a7f1262295c50d89d91ec2222455849a98f8e3e1c2d795248f8f3e1c9748c950b8a2c5c7c39523158a0ee43e68b171f0e1f1c1a88c5506de536c4d48aaf152e3fb417b8f3f07da23348074c95a452325451e8f86992b3e1c2e287cd25d2549c4ec8a1b14ae2c9453f873b07721f7c4c888cd192a207459593171ec22ac4a94c36b268d3d861dc82f71ec132563e38c9506de4d22a93cf870b8a54963de9523903a536c3e1552188ce147424a551f87e63d825e9ca5117a60e324f5cad9154e2b7c4f58a8e9d032cdc5898acf1d0243561d982f706a2075c06d831d191a0dbc47190d515413e1e7c3950f963e5306a608b289f0f3e1c1b587c30b963e1c69993479b6a347a87bc5fb1d6e137488b90f70c913e1ea8793471f0e15346be8d91268e3e1c2d99517a2e2127a9a3c351158e2c9458b8ab12a3a27ac1bc8a989f0f4d1c7c3951716113e1e9a383510c223e1c5628aeb155e0ee417b891b13513e1e9a383710da63e1c30883c925be26446d18d8314e61f3417b94faa68f2b641b79346aa1f34cca87551d958e2b6c5858ab12a0629faa87d50f16122b5c58595179f2a2c3ca048ae9155a1b4c2998fcf16d9543ea878ac715b62ac417b8a35046a29faa87d50f0f521f3455e8aa5146a08d4539550faa1e545c3d686d3292228d411a8a7caa2f543ca8b935505ee546e55a95198e222abaa8bc6112662264445e8533155208d4a7d54db86d60dbca6d5515904a1efa765cecb133d544e5849427161554463888b20aa1f506c56c4f6186aa036c7b08078aa1b14cca85ce7f1d3e2672a4bd50906660cd491f94969b6b0c042aa855320b252f46da5509817a062407c550786d634ca2dbc5b721d51fde17a87af0fee0ccaa82ca550b15540e17b8a34aa032aa4a7b8ab8a9ff2f946c154fd9a0e2a1aa7dd331132222f42998a68a9f3195c68354f78cae3c3a6e4c8192862253c40a8d931b921fc42a9874d17f252b4657818b242953d655f8ad315d21b7453b54cf9032364c3f887270bed522654e8acb156a52241a982f7299d53ce55794f18e3e2a2a911d22315bd3e3640a840905c20fb487e877d1f8a47548a88f8d002e41a436e896ca9df14bc2a9949aa9db007c2aa94ad0bf5419640c88150fe2373483254eb8c5a2dfc7e182b50fe5141e0c581911a6217dc28386cca9d3212498254e7822a426aa72c94f28623f0aa71cac5155e2c8456c8b0914fa53861f986dc914f229c2af5313903e188c66b87f11f86137c272931328d1303660693e8a0cb48b46744f67a1f60c0468f85550aa63d9c832875316e21fac7e8833303f203bc82c545b90221df4a2d50fd902a204466390fca9bf005c4964c239846466aa6dd4dd26aa536c9a7d34f1641537698f8b38a9b71c44a6cc059155d535e59b8767167d535658d876716414b8604892e0a9a72b3c5718b3f16262a1c55c92b70db953462758762a99f2bc456f891b1505445611491150ded5336044808d01163352a65d481102d50a6023808d285153262a3861f0b76) (ReplayFast.packedGroup 6 0x4486037912094cb1a3453250778c2641da7dbc3031f6d001e189800696e7006c5b953358cee51ea5b3d24d16cd4c86037937aa59f15ec9a652398aa64c82884c30f24712f9e3e78be6a0fb1f2c83e4ee78bfe3b9a76fc4012211342617b8d08944b289476f52838efe5152919c6fb2721460e17b92cea2bf4a0c66e485f8f9a217a8acc30522b14476340915ea0171514805510389d64472878c54722053c9e1258f26a16b19d47fa50738c52500a838c3052305413604990f0a03b1fec91945978b2e41ca760c43920e1018e15b80629c7b0bdc30887cd1f9e3222445c3f1039e31ba0d9c09b013a1092007c00f06fe173c4f28a2714c62b845888af3156e3d9c59a84d7150a3b044458ab715c20d441a98a9f00963f8c0d98555061a04241a4834b07da102420380851c7a1df4317948e8367256c2a98cdd097618bc5bf85fb22162dc407e949b04f206cc6fe4fe3a19608ec20391929d6b073c35195048cb319644f8c1cf0d51222e59a83b305ee2b845798b27168e1d3437986f1040e111422a845f063623446098ced0bfa52642aa895b04361c6454f44358ed22d8a007c37f001e2b1c566805b8e2e2b2a007c37f0b9e003c02d842d96161c5c587405b8b9e0dfc21a842d1052222c5a5835700b6516c59f442d90522b8c56b89f11d6a0ee48268fe2801f27945138b2715c22c445798ab716764e5c29982f7203a18443e68991131626544d48da3296a2fa4425842d173e158436986db107620dc00780dd116e223c47b844d00be132c63386af033e054a21ad245165e42d45868435169542d65718ad7154e0ee449c9276a0b30fd43b988069d6b2b5c5698aa715ca30043e88eb49ecf27945138b2715c22c445798ab7167a480429982f707661f441f98e7f133e26744d1887f117a235c42584a30db21b6c934905b01623d4c7564ec186fe2cba445c7fb24660fcc7608b3b15ea2ae44458c009d831fec30893332a023c3c4c88ec1240127c65708ae3138a290c56b8aa706ae0ee43e68c0105ee26344bd8c3f191a235c65289f106360c7430a829f107a32e44478871115e4c2c0708f21815a319a620cca51273310460045079f9e4cc221acb2f06ae016c598437f86fe3e9c21a854d0b6616743e1833d1bc110d649c825112720dfc28390fb086a0dac1808db51ece52342fa85f32a1212cc7e1833292733c8421a837f0a0e4cd478388d38e9a1bc422f943f0de6081c2228939157a2b0c55f921714e62a9432b80db06aa313c452891d0bfa234c85a82ea92731d34378845f17161bcc22a87d11ec63c64a5e89390f6a41648b8836f0f7625d424e875d0a2e3ef249cc30b128a24e4a708964a66b10d499a893124554cd6790843524ae4cd456389d91436295c56d8b0b15da2ac426b8a7ea66b495c38894e2a0871f448215257a05a2b2a790c4350a0e0dfc5958b391e425444827c74d27aa1bca790c43524ba24c482745079e0e141a657c3f31af23c84930450786fe141c40f8435248e32bc2a6933501fe347c5999279256a20044cf8ecb91024df2657d5291592141c1bf881f266e10d49238ecb195e2a0478c821106de50942fa85f30f6a0c2c92b86f129562d9c3ab8157097e04649cf823f069a0fb491889a510922acc78d8b0ca66f10d41bf8507103e54a48274e298fd638a47e14ecb9d964f04a948ecb995e0dfc765854d0bea17cc911806b1d3a4cd62d9859c9d9710d41bf8507103e481c65792472436413c93c836f284a17d42f98dd7244601ac74e8167037a0d2417a8ac91d963d8a911d2230ff2062c1f1522389be1d7a657c37f0a0e32bc91183770fda2dfca4683010f860cc4199821d0262426a989c2290de5488e65790fdaa0e54a2657ccaf0a0e0dfc3f48b7f103e10d43798225042242ce5638acb21231c6454650658b6616749ed859aa09f2b946e48ad0995f3c1c6574da79b4e2ce2657c37f0a0e207c21a921b086a0dfc283881f0bfa0dbc3e185b3195e491c7b18dc924f2413c5548aad14e24f3c32b90b2a09f481c821c2f71d970fcc6bc8ecb1f8940b61f992229b932bdc4f68a2f14d62a2455d8b1509ae2ce2283c43506fe141c62a87bf06de486a283c6232626335c3f882b71b72141c1f14da796421c445954caf957a2b0c55f921715a22a945398657114910d61bf88190f7e0dac1bf8d931032205417088ab081210d46d3877d0c46335c00b906f299d10d61bf8819102a364c2048b9d0f7e45c445587bd0b660fb4a528caf0a1a12642229043129e37241d885fd1f8a10d455e8ac3242e2a945398b77205a390a21ac8190f7e0d4456e8ab305ee10d2821cd930a26419431794ee9f8b53d45544f73989240947a2437f9ee60dfc2a685b30b3a0cf43da4fbf95ca2aec59f8ad1162a540c5444f739a660dfa7b0ca3515053a066458a7a9b77137c3784cc9844e341264ec53f1991308e1109090970f195c7b94419844e446c37a845508312d6e27386f08f8f2e1c64444359f7e2a021bfcb5b086a0dfc5948ae3159e2d6c55c82f7076628f45438c8b1192300c3e39335167d1f1e40e8c9c86ff2d6c1bf843586d60c0462a8a3d1b6a1f0ca4b904e86ff2d6c3e38c23142a28f46dd843514e6270451f8ac7157a280c5688aa515960d541e48bfb1322267c03c8fe7079e0dfc1fa861920852fee06d8da3119a313c7708322886b))) (q (q (ReplayFast.packedGroup 6 0x280c55f89c115862b445628ac915961d9c3ff8d2b1e0e234c98c4891835e1a54369864b1432224449d8aeb15de2bd43a68469014a1cc2448c1af062608443d287ab0f821b4c325889120860c4c6e494e324ae39fc4cf89a31b4621fc42588d318b63e6c97a8b0d09ae2a02448c31304221e943e086d30c96209470087ad062627a47c387c71f111f0655e821120863d8a0d7c68b0d121b4c4d781af103222443e08ac5159226a4759489195d62bbc4d4919a8f833f1440c86d3196e1f044488b0913522c32448c6d3112226a45408a1f13ba296c26b49a98e9a1dfc9178812912329f450b89d514a6135a3e0c0170036504c00c9069059e00dc01284d6835f26bc34586890c9606bc55f87c1159d06be2e78f07035d1f1e3d587a50626184499889a91e5e26440168da310fe23e42c541af8f5a392c4f482b9035e29a457441af9122284c58789d1149e29ec0d7861b0f8d224636d86d90da61eb47b086110f8e3dc479789f7136a073c0ea88911cb1392ea099069146a30e2013c00f004e2bb456d8533158e192c725950b1655392e576868b0d122b6c5858ac70a6638f459488190146331c5914e3397ca1f7229ec017003638ca013c00f004e3c1c5618abd0c962b2c29e8acf242e29cc45285fd1f1a2864848869506de50ac8168eb3081614448658e4b159140b60e281c306320d248ef84bb15913e36344868b10323acc6638ac8996f36b48aa8f8c804f003c65b8313004e084481690438b96012c2858699038606e46fa502d8626372481687672085009e78380269f8b20644554027801e14f43458689196e0bdc32589e910323f144a783b1004e2ba453b81d706aa322c6468dad11c64bfa013c5331f8a206417b8dad22aa4be41aa8c8b1236009c46488d10bfa1bb442587f11f364bd43a684d71619455618994890bfa1fc43a68b2c9f8b206418993af1f8a466c1f6915510254ebe40c8dad1f1a1c4450b8b0913aa294c26b8a7ca5f341a46638a809f1b2c6c740c715153927a658989e914ce2bd459b8a2b09ae2a1a65bc31315be32dc57287d11e0e3d8a65bc53d15c6192c40c88ab196d38ce00c896c996f20641d98ad714ea075c6d69305194e239c56c884b0d5217f471987f0994f0ecc5479305192626225d3caf52a1a2cfa49bc7151535236e1d982f719162624537453d8a7a2afc3e0cabd0faa4c64561864b1f1914f63ea864b06262e9c412893b042224dc46d853d0f812e9e4d78f0711b526be56f8f07135d296627280f6935f1a2c34483130e222b6478c8a11135e0064185915125f126be4b6845500364754779823f06de0d3249dc7d526863c3c57b49378f9a0bdc32585cf15ca290c5698ad7138a3c3c73f8f4907e617f426a8617133e267445e8c3f11ae14c429f885f14a2052465c85f918e214440a9819d0d31236e3e682f70faa0c4c46d8533268653ec57448db87721f3417b88bb1c7a2324740453d87721f3417b8533117638f44648c8b174d13d629e846b196d07c606d8c4f135e0c82007c00f06fe2c9c18981f10c4613d43698b1d165e1d3423482eb19ba30b46dc926b2932086c9d744f5801e07c4311837f159a2bcc5708533164e13d458e8b35165e1d346168b3d1d3e1d9c456c99d1af113d61bf86df168d07c61bf81f109ea2cea27fd45d0efe39e227ac37f164e2b343e6800f0d3a2bcc5708533144e298c4f285cf166a06bc06e861b194e11920d7c6db0db21b4c3e6853309fe1d0c17688df1322264c4c5887f12c62fa437e858f0b1613d40d7866f8ece3daa27ac50309ea1e8a0d7c1af0cde24dc49d8c63024202c41f792609123237c4c88da300be14cc5cf8ea10abd13fe3e683b305ee224430c87b109fe23241f988ac91231f341d982f70a6632944c8898b1b4621fc5f48b9f106622344598c670162054c0d5858c89ff1f341d982f70a661ec441e8cb91192233444788af105a2fa4376899118ce02c47a984ff27b51ec665c8855105a227406a831d06420d4c10b41f186fe2b845668b3b0f9a0bdc57985331216248444888730f62236c45d898b117a0ecc007869d164e289c53189e50b9e1f7c62484650e7213549ee8b6d079e2cbc429883d1972215443a888f115e23cc6798a5927b611b428184ff0e0602c48c181f118cd4f6e1d987cd0fbe312426a82f727b606ac9efc3f124c1296617b8533121624843d888db1176244c65b88c708d602c422692610ac60fc452c53dd86fe2cd29edc66f126e24ec429812107de2942309c0dd0c2615829e7c0dd0ac1003e1bf8acd0626003a336c5350cd90f0e46f83c2a4631fec91852818e9a4a0289bc01d226d3a8e3e78ea29b6b15346da537b803a4dea9b5c31126d535ae3438d6aa343101c8d05179838a45e283ec53520f9471e18691c6a19f0c3486753918eee513c00a8cad10221a3c9c8539d8eee207440886750cfe204c0e29391810a1c3c04b82d90e6e48bc26f90f29d770d5475d466d805219b21ddc5030775244627c89109d6b026c75a4cdf8f92337a994c06b26510f0e3e683c29f3f05947cf52d9a6c24b62769c3551da523e601f88f8a5130104a144d4b9a964a2289bd13702d53d0e1138f42a6fb16ec7d249bf88da26fa657c7d1195d4dee18694e6a69b18a49ee533786064e7292ac08f24a911f62a2847ca077006c81d51a18f0646828bcc08f22f1) (ReplayFast.packedGroup 6 0xbfc17e8445019e07c458e85071846096c68f924d28f213fa283c44516220da41b38a850b9a01340eb849f0a3a1aba12dc2f50fee308c88a923f07d2445c0c5900f249a34c20f8c6111892265442589911b46262c3e68e8f08923bec435890f0e22149435781d703aa037a0d7c719154102ae1bf864b001e07c40d78b0b15b62bb45638ab1164a245c558864b0d121a2c05182b914222c2c52b8a1b25d62ca49fd8991132a368c43f884b19c2231c82d86590d4e1aa4055851f03ae39d20d7c1f10f561e941bf864b001e1b4c12d8aa5157a2b145648acb035e2b443b387ff209e2b3c98c90de84b707c436987a506fe192c007825b0d2a36dc46994510f8e413c56e8aef161a2ccc28392ba8f8f1a546db864b15b22bac59087c71611234e1bf8abb154e27a410894911566410c469425b86fe192c344868b13b6096a508c81921f6539490349db86fe1a2c344836b0602347c78c85532582021420394c293531b6c36c86d30f561e941dc86110fc226444ca8da310fe212c81e8c5b19c23e6c46386a701561334750425b937a28ec5548aa7155a52445598ddd0572096c55c88191351096e36d87ab0f4a0ee430887e1132226546d1887f10963384463858b0cb202ac52a41f186fe192c00781f116162b6c5768ac71562096c48bc695165636dc3e3ce7f0a0f267c43f8cef0945096e56d8b0b158e0dfc3258aed15622864594881921f62c8a0f8c37f0c96003c0f88abf154a2af45618acb035e1a545688db70ece312c07f84a310fe267c38887ff254e2b148279246835f0dac1bf86890d1606bc75941f186fe003c3e381f10d2a36dc12d8aa915e20dac62581c312e61c44575871918aa308c5488825249a276a12dc37f03e21a546db825b04220dac6bd8c4b049a00746328a11026304c43e1425b83e20dfc34a8db70a0e192c1b790cb04b6312c07f81c312e649345348b15122e39fa534c0ff0a66192c2c6887f133e39fc50c8b3f13b7070c34a89730a22338c821948d002617e212dc6951b6e0dbc86585330c962aec5569405133e268c43f884b2086128c2c58a7101fe119c0eb834d06921ab4186851d0e22276ca7184550932096c37a4507956a2c3c59c8c4b0fa20fcc65880ff2026267a0f8c37f03e242e4344868b103237746638ab283e30dfc34586890a0e2ae40f88c388a0f0dfc344868b0a0e2aa4574919b15e251341dc8407132e463c4248a9105de25dc518cf0714ed141e1bf868b0d12192c283836b143206bca094a198c2214cc3e68c49132226546d1887f117a212c62d903d19c23e6c21482ff05fa416c354882d03ae21ac06f45078a661f344de8a3b155a37741dc861105721f842838991132a0bfc17e887f1096162c32c8a5493d32aec5568ab90c2254023e3c37f001e2a9c3e386951b6e506c56c836b06023c1c6bd8c4b18462246126822721911f1e1bf868b0d1214f40f8c36b035f101c4e392431a3d003e013800f035e19d459e8acd05ee2b845798533164e192c1d987c70da61b6436d8b1d165e2244311874d1bd61fc451886b70d720164679849d1b46233402581f11509224659e83f307660bdc5138a6313ca2cec7a48f0f1cfe135430d899f133a233461f88d714a21ec23e3d50b167906be0138b27035e2cbc3698b1d159a2b84579800f0c960c4c2e78f670d121a2c69d877f11222c4456687c7167506be0138b1115c22bcc2998acd001e0c4c2e78f671c7a1a243458d3b167606bc597877f11231d349668279234a3c644ad453786da474a0d7cb47004f003c32580270cea14dc3d287ad035e2b1c36986d90db62b1456489af159e2b4455e8a3f1382280c56587670ffe267c4ce88cd187e22424d7c623103e1d343f84891879237fc2328ca5079e13543d841af9f4e06ba29cce91164106be3d687a50cea19cc33b869d0c96173c0d7853913b2295c0518b2b16520ae498b8f0f1e92200c30c861b133a30fc46b8a51277a216445b810a8a731b4c2e7864b0d3a19d40d7831307ca1eb433985c50a7239fc02c899f133a233461f88d711221aec35986b9135e27a41d98c8b1e0e2a1a4f4c3bf1b1e1ce437886f308be3ef422a8207044a086c24e832100e20104067815b033526be36d86d90da61eb43d28313163e4ae45298a1713aa2c6c4f983bf081e294430c87b0912317144dd453995ee2cfc59083b31e0e3cda29bc00f004e19d4325853715b62bb4563950d165514de00780270cea192c29b8abf15a22af47d38acf079240742e28acb26aa1d9c3ff899f147a1f0c539835117f514de0138fa7001e009c33a864b05ee1a742e781af1122291c57b89c914162bd43e88f0f07e60ecc30c861b1cfe267c4ce88cd117a30fc46b85390a6e156c528838b064221540f588329277322c54448918a660bdc5d383bf0f9a22ec464950b19161f067838a8883ef322c53e41af85ee290c4e28ae515c60ecc3e88f0f07e63d2473f84d5133a30fc46b8bd2804f003c32585cf004e1e943d587ad035e286c5858adb13b22bb456387c10766224459593171cfe41dc4cf899d10fe235c251858b071a0e2c2188f53016207dc75648918d121a2c40c80a311222c5c4d48b229123331c69247c1835e2bb456d864b16524bac5858ac713b21eac3d28ca513223cbc3e38da310fe162c2798e9a835f06bc36987ad0f4a192c18987c11122)) (q (ReplayFast.packedGroup 6 0x2ac5878d370e322a523d0cfb905150956427825515161c6455a42558f6e02ac20b87a114d2213c12a899119e625141e486110fc21ea451a8bcd0e321eb24a2c1af166d1e8612a899f082e1edc05587a11576195c669880715722acc1f6874d06123c648fc82bd27f2251247acb3f079218444f183090fc21ce459987b52202425c25c85f1228e4d8a3d0ccf3109e09543d0899f13223c1c3928cd3035e23d2392cb3f0e4a2a2247accd3166d1f1e1e48eae8f43213c12a899f0f6e02ac3e3894111ca1c645518f07137227ec53786570f411f1e59c9209100e2e9c59647258c2228d43d48ca488d70c241a3425590fe33cc29984170f6e02ac12a872508d62ab455d86570946162c07f84670e322a2c47a8cee88d7095438c846b109e2a52235c2550e3233cc392887f1102368c29984170dbe213c55186570b1611ac78387c701b60d540eb8cb3189e04a4307804891eb0de402585cb1bea3c0424e8d5708be024407b484f8f6e34dc05547c78e3229ba024c049109e1132392c2550f6e02ac39287191a6e2a2a392c7b70156105c5348255110233cc3928719154224c45898a871aba03fc184840106de0d22392c255082e33cc1e487250e322a544988a7b06aa2fea392c7b70156368c6c187191a6e2f3212acab50f8e2c3c20b8cf30e4a3c1c299887f1f36368c62d8353119a220436f8a83243e528c90480db03ae32cc08084290c1e113409488ef04aa20b417c8d208e4b2c3c783887f1b461b7c3db8a83243e482465984290c1e1c9422688f512a91f1e67984170f6e02ac5348b37161e368c3e38ab49cd305741d74e4b99ea29c26e4c68b080a20526c0c719151d34de4988cee99e71edc0558cf315b51e861aa81d70d5a1e842128423078a0f1c692c3f7286533ce56f8719151e24c438c8a8f19df354c1b7942a94d320644a7892da8624502488c5551aa5105e3fb8a69082e1edc05592e912222c8458b8b0923fe535458d892d17a71c6454b492d99de267c4038b1907da0c241b78e1b23f2432c15e8349068e2dfc259892d262a2f4a677caeb20ee14cc5298a1713aa2c5c43f84a30b1603fc236830906de1f0c1a485cb07da29f4403835503ae341c87089a50c1e2134424842283a7074c3544911922233968f68aec92df12cc9fc90b112dd24469748a69122233bc52e8b0b1656195c3db80ab126229fc6728d0699df1c444884ce58bfa24a407f830906de32dc15e834905ba08ec02283ff24f524a66ae8929118d32de1848ce492232c944888e80974f0fb41848e1b23f20af45bf875309664fe48588022922329a49748b0f241241dc5d388e51282267c5968a6924122c9459c90591446278458784170f6e02ac65b88070ee224c454181d71c8632141e28910996f0fb4184836f0f86386c8fc8349068e172c5bf84b3262a04645e9c23f24f52e9e1278a5f144627845d38931150529a620b87b70156206450894471632105c3db80ab10322844a238a68974f368c44088cd1d7529a65348b2c96e720646d64a698e222c8a508d4390fe1105e20b87f7aa362ac220bc7f7082e543a4f4cfe7116a334a3fbc7b701561fdc59883a30f5630e44adc40513b51fde3db80ab0fee2c641d1895b13b64e843d5c7ab0622059480849db82c64d8c469495b880648dc202801b29bd1fde97487b701561fdc9a28b2507921cec3f389911b463c1c73447f78e221fda469c08f0d16245c9f947f7961e4d041e487f713221f9c59687390746234c4ad8b730efe3fa24adc08f0d16058c95993630046245e25d939891a7100c2028b728fef368c3e3cd830f5b3c1c54147ab8efe0a1494187a589761cda1d1c689206212e43be8ba1249a49442fd8eb729a20e8c3994417aa2620946d387c925d2184420b8b1723fe53546a48fe6882f184420b8aed24162c946838a7f1c02297220bc41723d9195675b94d08a0f0c241a48d37069d13fe72e82bd1289108640187ff07da1d9472e44178cae184429987c9194a26444c589951b4621fc7bb8c031096105c5cf90590d4e3ad4354438f811e058c2fa85fb09ba390475b8649075a065c7cf82ff097e008414542ff89760a1c044427184e22604552427184e20dac68f8a3d1b690ae68f68aea85231f343e88b3e84e30dfc33a86730cee192c4de8a3b15622a9c6ee8abb05721f441f982910f5a1b6ca488ab3135e2ae455a89d307723c3c7a48c7d0e86186430d899d1972235c457827085230dfc33a8abb0cee19cc6ee82b915522ac43258aa70a6628ec4de9405133e3c1c53887d110fe22f42c590e127d9096e3088c0b187e360481e41f1844e1bd4611911b08aa4cb2055c0ab1622003c55b8acd164e2bcc57081f12402096c36989a9163a2cbc8278b3a84b72adc5798b3d24022c9c57085330fa20fcc73f899d133e21fc2c58b110946268c425905b134a21246d185cf14322cec12d882729c9096e23588d715c214cc5138a6313ca2c74747890b05fe0bf44168833197222341da80b1071e0a441368421039e29520f8c0ab1622003c55b8acd164e2bcc57081f10da62c74597904f1676184478c8d1f1892154c4c8895b1b4608849a341f18156003c55b81f11676096c8278b2e84b702ac5a341f1801e02ac5708acd15e614cc5888ab7164e289c4f287d50f9a28643088c490c9619544c889951b4652d4425903d19c2) (ReplayFast.packedGroup 6 0x4acc1d4810d254612bc9ac808905fe07fc9e48d7b00da0faa366c81f0c46335c50883dd228213945c086cd0d8e4d842e481e0926f24dc58c438f81220e3a7c3c8191ee3100440a413182621e943428f679a7e0dfa4f9c9f325b93d8e06d83209ec301b403587629e930b7c39b4b7b93ba287c52d8b7a9e6f275450b8a5316f53cbe27587609e03011c02185a29dfb08c472849db82220dc44ed8eea9df7102c9924edda82e0eb2765c61129fe3f9a756cecb1321138624e849b09c203da748cac315ae29ec55683b319151e9609887a511a7209460b47a591a604c43d28e910b6630ec90d4d6b9ad62efa748c1311d1f16cc67b4d6b810a312a653c08323251e9609888d30a9a16cc67b8d1f24ba04c42a685b319ee234c68f931b11a604c42d98cf70a9a0dfc3418e911a3e1a1c6b587a524ae538c7478aa7194e2af2747c1310b66234c1bf86871ad633dc3d2854d0d063a4468f925729c61c4474747a58b66153408883710b3e1e949bd8473048a0112748c54d0e9a378478c935b061612ec66247a586960d34185830d08160b6417087a501153a3e98b8a7f15621b745634e8185160eaa73ac5fb1dfa17d2726c8250f7924de49b8b229ad71a0c34380191ad535ce18483fd1ae5379e3fc84ed2281325e64b8d5c9b5f18bc5bf8bf91c55369e1fe83ff2075353615982309a6f0a1c95690970e6211ac25c82e10f19345615a823099df0b541334c65856e0faa603c111180d2e9e1598f9c974b511c50849db810a0d2a48cc043008a0d2a469cd3f02611f066728aea88b3116437843a39bce1f8212ac4b9249a17e2116c15d1f2d04c63db80ab04aa04c411687c115de1eac5d383a313b6234c8cd4417844e483a116c13115da105c15c4131845a04c456e4775a9524d92098cd150f6e02ac12a891906d610046b78c4b174a07e463281310ee92e9612a87b7015624642008c4b01fe0dac6b78d15045a1f046778303131e093406782df1732192c93a8ba49a2b246412a87b701560dd468a8d218802432a68ac255045a24643db80ab060610048c78d1505160a9c9084d158f6e02ac2008c4b06060ebc498801299df0c0c1ec88190fe61fd46e68b7f29d60aac85e933e923308b43e082551232544c974921319e62ccc91a92790cae1ffc4ce8c3f1b4a2c7c9c28b369233246412a87b701560f648ac822d0c861f04181836b11120cc4298821d03f607e45bf90471bd20eb45df883109be0fb48a385ed01fe139428d84670b1e21fc4cf8b331a2a47fc726920a92331f0412a87b7015633bc4128cf306060dac84d898f1232432400990dd065e0eb2679c82519c533be3db80ab04aa08b43e08cef19e5345693c880699e70c0c1b58d532136154ca624cef8f6e02ac1ec830306ea483c1998223266e24c4a844cd18a663452116c7c10f6e02ac12a822d0f562e9c1d189db179b234c3c849db8f56006491b89da974f206487d422d8f821edc055825506062e9c1168825179a4eb4a5f92e90e721edc0558303241e0dd41d88335019e544ca878cd10f92369a5e6c7b7015609543e08ba7045a209410c94be845b0a1c00e830307b237a48ac83ad02ba2dc499f92af04592e9e3db80ab04aa0c0c78c82bd20c129a634593f292df01b44b749e98de61bd4274938f12df01ac3b047c184aa1edc3e080aa92cb0c0c11094228f830dac611836b060625146a98f192136154c02144178f6e02ac12a84170f8125561bb88a8928b0dd488d48a98606424c84a8333045203bc038484f8e9e411a3e0c36b1a3e36d44128918882f0e641ec830306d6308c19893b117f205747db43998e9a4ec437942558f6e02ac20b8255073229a457787ab0f8210148cd86891c7212e43be88110ea225123e0c7ab2062276c8cd439984aa2aa457b839915ea2b4c57493431fce26446d18d8314610e6612a84170f6e02ac577874d07324aa43f68b7f04fe4ac495784f98bd20eaa1ccc74d05d637ac4b7914084ab105c3db80ab19e60954558839914d22c8c3d584f9080a028c344877d12fe12e44088737174245cc89944f98f5640c44ed80a287332c2c29987b701562cac1cc87c116524d143e48ca51316300c5fb8cb1059613e23e0c76524f21d343978731096609fc427439996562c2c1cc8b29268a27a21ccc3990612190c3a687b5057a3c649ae85e50966450a1ccc30907322c8a3b8c2f91d4113fe2fe841d08460ec435288a90ff10e663a687b50e620a1c8b942558f6e02ac12a83991dba2c543b28b0d0612100478c82bd1cba25921ccc7b70156105c12a83990eca33cc3b887c109fe2e64344868b0f221eac5964791810625cc6d744ff8f6e02ac3b2879115660c242008f1909fd1e4630885330f22368c6c18b9f12aa027c04d878f1a9925563c8887f1f361da43b5876512aa23d42c64955879235dc0e78659035a24fc4a38c3f1092431c4f147918eca25044c889e30f221a9c47ac64b17311f063b28b310612100478c82bd1cba25aa3b8ccf30f6e02ac20b825507321f0447a8b390ee21dcc4e984f98cae18442998fe71a0e26444ca8da310fe212c5cf8f9b0946196427c8d7691eb1edc055841704aa0e64a6b47c18ece535c55d88f51b46360c3e048f5932223d21ccca69073248ca4a2cba10e6e493489943998e9a29a423486f108aa117c1cc884fa2824f4a12ac2550f6e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xb5212ec7c91ab21ffa116c5150a321c1a032c25d00ca009c6a987b30bda08b43d0808f038a0ebc9b181ff13d31e2c38447a180320a047cf83ae8d6b1f8439d923c85ab1e841d742d185aa0b4438446b18d6a1ae43de448785ae0b6c38443a18d62346212ec065004e4dbc6a98249249908e69c992a280cb08e401384af00c908e6032924d1aa508b601391151aa501961d0830f045a009c032823926da023c0b1878b075a07fc3844239861e07e40fd87090bce0e9a032c02704720e8411691550b8a1f0c00e86cd090e019484983d706524234310852d26da4b6444c849e80cb007412e8d4d26da023c032425d861e08f4384878b05aa39442f3825d218d121e11c85c500420074366802713d2445c37986f1043e4e6c24392a303221b221d0c22d004e0e846a9422d804e08e411686cd228e2e92727c4870d912e965088e4e845b08e43668027222a08b480990bd1f3e4acc5d280450ea212ec00d877b138542f60139115122e43bc0444e3f9c8234c4324c06d1c7d0e3e75b86490516066485e42398472009c257838ea26717dc187862d16fe4504488c27b075908e611c838f249a24443da93b501190e3e11c9147071d3c067768aa28743154c2aa9368871f0e8411c80271f3e3c048aa838f222b154c2aa8044871f058c0138867071e17ec21e936a9e03058c48b80890aaa3c027cfc271010a2e743844f01804e219c2fa85fb1c82137425d8649008a065c1888da79dba3e7a1d0c239004e451c1d045e785c21e2a1d0c911008a154c3da8f01074218bc2fd8da70bcd3c062f985f502c609c421e80469ae7144c2878cda8bcf10f48aa4045808a011c385439b8036006478042398736024c0488239004e11e4050850d0bce35cc959911500422d642979110a22b49346be8b669ae735cc2f350e183fe35ea2f3c39b0bce402604980910aa64e7c2f945e7804e0e6c5c9808d095f092463b439b87364acc11c8027095e19545d2915508ea4dac9b487b52266179c804878a974b4acc508802f003600640238ba4895f0e6c9598825004e44543df915508ea4dac9b487b522661e2c97b90e1095e05741d3832927354556385870705be1e2a88ad2b3004e284466e8ba5008e393e72e877b00312e968da8e4e873735cc88a8239004e2e4c1cd8ba50f66154c9b491330f1612bc97b83a707b637a411851338e12091c0ff9375012d44567b38026a0771f0c2478266974b1ed42f985f5174a4daa1cdc39b0f6647e43a984b30ff24de42fb439b8f6a4f8c1cd8f9d8eaa1fe27b3c36f1c89369e5b883a4974b10f40b182718e162e3c38342399a7e009c11c92b304e231dc124911484e3009c11c8825115609c24f4c9e904424da2138d2b304e241ec0478a110f15261e23a8455130d08e601382390122024c63b84f908f202842868ba51ae644445c9845f222a45046fd4ba59b5e08f492744f98a26143c3834239804e08e45d2839909f12e965d28b7f1f124e4c22a936b0f692e9668a815d17f21bc46d387f889f32e943a684691ece1fb44ba84f90e6908e66d78f671a2a058c0ae927117f208e437890bb24f93d9e3a68e6985d636ee3788da788be45026b9cf9d16fd34562fb8d3109b636ea1bfd2372495009e09880270cea34541bf4d37880a100c3c84d1588023fb217fc2bd05fd32de009834885ff25cc65b42bd86de35ca116c06f0c4205f2013c131004e19c47b3402782621edc013822d130204c211cc08f0126490c10d8238845b0bfc1f681310b8a0ffc1fe8cf722aa39a4116903b0ce60af48998b32857b0ffc1fe903b06120fb415e8da7097234dc2aa924d067e4d741438d15040908b609891551cd2171467b82ff07fa0ffc1f6822d24262ccc02693b9133e368c55992930a56127c22291fa845b0c2415e8f1922e61d4495191d30ce612e411651d3814600647ba8719004545ce379935d12ea4aaa8aaca3d026144ce91a9279226624b269bcda7097249345d08d370eca1ce44969133269e2caa899c7c91002267461f8e0707924186a798ab4925b2ca458f871515410bfe496813105fe023c51e90611e320462830c08f012648e46a94e698b8a207c31187f507ba450429686d085ff171467b8309147a39a417f903b0ce614ac95981190a0e0d3c0ae93e1049a37ec1f58f9d0d9139a636686730cee41846a9492d826217144968f07226601343de91550126427c35f86b9172639a28aacf07026224b417f9155256619cc00b5155925a0bfc2e28d530232141c91c93e10bce17b429586c885ff19dc17f51338fb604c288bc96f18c944565b38455011939a688a830f05020e9c1d78e6902ba3194379438386220e0a88acef308aa022a496c623125939a64ba8e69273544063e48803116a381a814c7c9205143ee15783a6a1c312bc9d285f4a18f023c04982db171e0ebc1d3826302ba4e6a257cb93050209dc257808aa0c3165c91c4271a566354c08c9238804f009c138505984fe3e5c39a4cb786120dbc65b8085069124b640f892d0fe9411e7c486f109be01c2821ca7f150640b63888a7c845b33745c9935d045a17da809d2a302f9369e18482bd21764d5c0b292b30bf612e46d3500f80c61bca7f4cca515653e769c98d529f1b069420f4f898dea0ad43784a11922e058c95993630111245e0478091122d0bfe0b1808f06120ffc28383af1f72) (q (ReplayFast.packedGroup 6 0x2b1a0c3c1370eee487c0b081370eee151c80187b5259202fc25d921101150586345868925f204da002c1370a8e18a480292dd259212ec6a187b5017e001209bc54702c2187c33a85b9058e17cc24b8899012214ac28786c9093a061c0f081371f55125e9d18160864b14ac28786c9026e125a0b0d1fb0c4e332c19280310a8e375c0b0917b1e3252049688ec682c343b43158dd70c4e11742298ccb064a00c42a3924b22f61e0466a8e751d3a4a340b08dcf2999442e245870aa1db151c19285f30c4e00c49598dd78c4e118466583250a8e18a42fa85f31132488c048806b1bae059a313c3250c4e3c747c4912c9fdf143c21e8e748c4f00c45a383250a8e47b42fd80311fde18a431390ed221653b48bd50ed804212fca56850f21d9442e192854723da17ec26c8ccb1fde189c31593ff293611d48e8910b0b82476a8f6c0311fde18a4192924b23da058400b878122f547b67f785e9064a332c2a38ec70f6a1d6c8ef4fef864a3c727e5d48126593c762a394351e39252620281631f710e0e596833b8e3a2c62192c031165e0c94896833b08c23e22192c5471a3e0cec23085471eae1704192838315662cc45648a8105ee0efc342c35d18790e0e19d854708c2400c7ab85c1077a17e43428325006220a41c146858d161a2467780171fde12fa1c1c46108060e0c16d8812864b151c19d846125060cec8f8880d08c2400c2a38f570b820ef4345868921760c94677801712920b52192c33b23e2203423083832006033c2a38f570b820b5c5598fb315023004a5489831906048c07f832487070e0c342433b80620cec59741cd839a396219dc68b0d1249f4018833b0f062d1a342c5470afa400c2e083bd1f950cee34286290d1217f434580310676007400f801723da2d1c9229235080e0c341259285068d0cee3458689067600c472d8b468d0b1a2c344927d0a8e347c34244d189a2132c353475b88ea110a342c6850062151c3ad9343259e15fc2448c4d168d4d1638e8b2ca687151c80180bf0f694aae55a871d155d1d6e34280310a8e1d6c22992cf011615fc24490ed168d1d6e01890030eb606546e687f9080e2de28edc04d09313fbe036845d0eb51a16345868924fa00c4342840316f320a4409475b8a8e15f47f790028d0b1a1420188310ff245041ed83dd08ba4e9c5bc9005003a0c441c192ed23b51a1620186850a8e1d6c6e692ab21420c0c6f48c330026476a955c4030d161a245bc9343097e450485892ab01154d0e2a3845d09be4d342fc4b79803e114c9d3934d16f1256e4ad8e78a683350c045532d837a205a98dc22916813c762a38f1c993b327448552ff8c521d549b944f58db213d297cc7ab0f214bde4148cc6a5d7237c8128faea5bf0da41a452dd8c521a2c2a387ab24f642ec67780050f694b6638b8b2ca50b0d4494287b8a583058c3c852b3a5a245ea957cbf900e21fe4956c2b30de54aae1878019050248dc1d352a9965e4a9e9488b2ca5330dcc88d52918e2e2c8a19dc01906754a260188b469f5b37347d652839592515c559527d99de4a4293ad1bf0b4549c63bb8811006218a4414504789f22264378896f208d494659b924f8e3a2c7a925c78322f548e640d94baa43f1a243458096a3db100ca2f808a92930c3c002433b99de2522018c0310a8e31848f6877706761ed28f6c03118c2487c8f68781225e0cfc40b51eda43e00c42a385bf0f7a207463091ed08a639d491c816122c2005a91cc5bf0a8e350c885521f8062151c2df87bd103a3184344868b1012025c8f684531e32022c3da921184021c228f6c5bf0a8e15f431380f72a2d442e88584530082011c270510b8a8e15f4313928901ee11d424a4e9da21612fc73a806d1d390906120870c9a23075420f4bcd887a1c1a496c407228900c62a380310d0a350c832403197ae206440e85470b7e45b48f6892d179a347c630835106e245c40188fbd16de40c425c85fd07da4e2468886890bf605249084d1195422c7c5678d11157148469089519156148461e492df1316265c5f4884910be107c56181d714e53ef67de84e0806331841b88030925b45b42df8bd71032151c630837106d600c46a992cf0afe17f49c4892d16324a644c88711119a44d2905c013069d00c678c85bf0a8e47ec0184bcd88021eac85d90311799481e1a98a6ea3f7151c68f4cef8d121a2c00d4bf183d602b45f84ca7994e2e3c67750e78b86439a8f6c54723a716fc87a518b8b7e302289ad349158d3f2e7e583aaa1c31a2465550838a8e350a7f6c77b21053a063bc946e9c7f090c1b78c251ba1356627c843d04e129a68c5898e8f431ce43789234871f1dec39b437f804e01941bf80910d1610140b18dc91be23fb440c838f061e0ea41d790e11c7d0e3e0b184050d16023c0488a6905aa154c18185f51c7e3adc740437f80ca009c1bf83090802474c6ac801f02ca0e3c1c183a90d1244d43c8881922fe1eac1b587a0a3a710046e7824922fa1c226acc065004e35643448791236b1e0c72d51738106011c877c22f129140ee1ba903a871f009c03290c7003a15540b28b93002e17ec3c084b90956364c1c750c78806427285ecad7260a2b7a6acc065004e34660228ba51f3e427400d4ba58f0211fc383437f80ca009c9ce881d0cea3fb4655840306fd1e863248e41276d17b604780890622) (ReplayFast.packedGroup 6 0xe6c3788de108aa477a1cdc39b168d043e0878e9889af1c9c702439b84f21a2404b816784f20004344854d004a059c1cd44cd9596125e38e8ac482cf15340e081bd02ce2ff21cdc2790d1200042a680251bc61e248df91a717fa373c86791c0804b005c1cd4001800a000426b802501561ddc8de800109ae09e4002802501561a2404b4025800209e450880250efa45ea167d42d092d00de0678dfc804b09e43448001012e001450884d7232e0fb48af91510812466c61c8eb30a7a005ca0980a30f9a0b3c012803727520ee4266893921020c041a889188787237c9e383c29423000450891d50e9a38e28ead1d5168d47969639214a3ab0004508877d09ae46f625c897f236b1cdc0538708a18b1c5c5764a11800209e426b8689012e28443a6904f08d23c64378820708aa2d4438b871b0046086c54e4b51958e50b45588b510f71284600082790d122d1c04bcdf10eee102404b44d780021a2413c84d7112310048188a110f21135e000868904f2100418490311c3647e43c88b7f0966058c2fb439182a60e42000cb2f218a001434480010f720d4426b9173168e308c9268d1e89af1ee41a88b4722e60c0461191b509ae097c1a38891069146d620491d5002e24628b9c7b922670d5c559503981463434204825f14fd402658587131611000681c900900020014a32512f9a3e1bd4110924ca1df0c041b3911aa18b00043448279105232ac924503980022cc2804c00104f23e8e20091969d8f088488a4001965e00045964ebb844e38a4682400180024a4268cc2a7051526a620288168003000459644d7802e020c4d443e7881245448ea925280030004597425f86023b1a000c25f09ae3c6400082790d12347c2a98d19249a02241f34d19860200141248221040a4ca4146412d844e04b226bc001000a2b744ee8a1f14b62c345778ac91566135c54094870e7b2d4c1218cb5238a2eaa12fc68904f2097c1b1835706c234642048ab31536328c39e89729a330d4440b8781264a346418091a3069204345374d199cde3464538425f800a000434487b912f625e464686ed04be4a4c2048ac915ba25245868aef16323aec55991a329093b1e08692de9d77296c4ee898909ae2a6c5408d19848647124a4c03f007640e4505425f800a000413c86890f02205c1f68ac915ba097c445873da1c20014651948d025a402410c808d249a431212fc7b9130a21249f584ef12f632346058b0d13ba287c5778b19156652bc7f9820d05ee1cf414c948b281904b61808ca304864a6c6828367219204b4835825e87cf005c00c8d18800309e40028689173210041848781102a1e440b1894918662ea41d782d516fe45043f581fb03fe373c89985f509b635bc07f810d0a621bdc1a8837b049e0f9c2338b2f0f7225ec4bc8983181632343768c830b1e00045238a0b15a62ba45758aa91d7629da69dc781252533ee11e8c7699df48dc8de4cd591162cd43158b1a9117283467d8a9e8d1300144458689004d222e66a8cef159a09e469d8af30a9a00145708b11011e024ca4f84070efe2e3c8678ec71116136444c843d17fa03fc0888a85093201348c78ab705ee0ecc64b8c8a99df3354677488b81263a74018808a87cf0f9c26c888b1f46125269dc0050b0e1a2466a80ab19df1eac5974cd584f21a1434492a69433089403849a986020d1ca41834e911713648f24689a2c209e600286890d1609e46778083002e0064023888b21de009a266c9a9099a2862445c2790d121a2c00c8cef002e335401144cd85ee41dc6008357076625ec4bc8983130a222c7fc8c0b191a1bb44258849063a231c5e080d508da35dc08283ef10ea0a642664cd584f21a243458d3b19aa3eb638b80a299ab09e4677868b0d12005c00c917284f3335413c80051f5a009a87bc03b1aed43b638b8ac6a1071c5c594427999aa4bdc66a87ab1fde1dfc3458689168e1d349668279234a3c6404550039b1e2af27f7ccd51f5b1dfc72d4f1d95d61c7c5484cd599aa00148da80269baf0dac180917e99ab2cbc66a8b2c899b3c5c42984cd0d4d33568da929099871fd47d687f096df2b5c4638ae896832b5c6708ae89273377449c944a952f023c0498f9f1be1272e0938a328ec708ec1a746278e262ca2163c243225d059e7f785fa826f0a2c09f4031880e0914185834e800b001433a82c70b7200c405e8faa806304dc0028675058e3e3c91c85470c3e2dbc66e81670062189c84180888c4f020c00c8047045e2d1a0b3c08f0efe189c0b340059e320012342c77f293d18ae3908a9c8bc31cec55a418796362c2453e8a9725de25da0b0cac3198629ca002c031000a11840b08b47026e151c9388df116de48ec7cf4161806204dc002846108a62d1c3bb921f18ae272a002c161225a3e240b08137000a00c49388b4682c3001409b854716de33742fa816127564f5c0b392c128a622240444167811e1eac0b341619e3a001609b86890d16058400285e1030e18ac67780830032005c023822f251118ae09b877f1335061e896862b28e23e5c5a0877f21ed00160b081370a8e061c00293ab20064b24259807126364a22313c06d00d6270c3b184bb25c500160b080050d161a2401885470afa17043138d3b18723acc6ee906928c60bdc3424627826e05842a39003259212ec3da80bf2681125e5948ab11aaa))) (q (q (ReplayFast.packedGroup 6 0x2c124a5c2190476099248dc71d16710b9617283ef1ebd237e28685190d9d22462a4854b12951ec629a8b068f57207c3f987f10d1318dc7e1441986ea106233accf722da17142d9802715ca2c5457b8ee7160d15e62bc80ff15762b441d982f71512009c572893b191a238c1aa81d716723b4c21283ed05de0d341218aa28af32aec56883b315120d540eb82f723b22aec56882f7076615e41c28ae48af32a2464b893a856b0c0c199909501ea0ad4038453d87920bbc80a841c87cf0d541e486071235080610087b318ee1c243bd87270632006213ccacd1a122ada11cc8091016071a096cf970dee08a4110910509ba01c2012c57903120ef45b88c0c800b51d48d24001804a000433a881d000a009c87089eb273a08e2012c0010cea00140968279004a1df425c86891022237c1f3800f148a2ada1f3c12d04f200943448acd00021df485a8b3b0cea024c44889971092205c59a83ed0a7a32d44bf8a9f2546387c6778ab6804b09e401280010cea04b440888150efe519a012c2790002206c1f38005025a19d4a2e80970d0a009473c800f156e2d1c99a8d7c87cf09e409687ab12b509e609680010cea0f9c675812d07ce1ec4663827911291ec609683e7000219d46a28cc704f23eb21f3c12d0002206c1f386890f622b2c59b89ad1122264463a87b91a1a0d5c1b08b471a622ad24d6cb370d122b2c1dc87cd0efa38dc65a8739153a0d844c648df800219d42a6947c9123363c39c8e388f631c5c09683e70d121ec446f8ac7135a0bdc55888910e3a2c5a4d6c12d07ce1a24563877d20620fb44d6942d148b22445a349ad8f7232644bd48df812602443be80a08f63000440d87b12105224634480010cea1df4818915f251e12e40488d1f1c7225fc89785550dde4a8c8f247b18efa34fa344c4b90efa000433a8ba1249a404c2fd93fd286d0f9e0028001103604b433a8891012e1a14012868915e22b2c59b8adf164a0f9c3e683b9112a237c4c687b10e720bdc55a8d7d168d237e1ab8363156a097c54147b187721f344f08a2314be1ee44c68ffd12f61ce436986d90db630fc6468b1b189235f430c8ab506360a7c3d848958036531a344c12d112a009600086750d0a15343448117004922560008675025a206c44889ad1b221c5c00086750d0a025c34e800515b6028c576853311be25ec44a8c3f05ee363c55887390e7635f458b48df8f7240e4a164895833a295c4ec83b90f9a25ec4c28c3f121621246c788df1352119439c873b10a6215458b8895113a35f45588b51285a29140f7821703b2093c9804d91800219d440d8097210535f668f85530aaa51cc37949ada1da025e6f88407012d224600086750f562242344c0010b5a26b20b8c19f02e23712096c12d165d12ae17b8c8a847309e4949412d89561a2411c8b2d252204b47d983610e7a2a6a096cac913ba00045968a5b000a2b746d987d5248a19d42e787b9131a43a44bd8985246a1cec3a08c3f191a235c42484650786215463888af113a04b4a588d7d26161e0410b947f102d04b65968005025a52126becdb315921f54922929329622acc0ce930b05ee0c746e58c669a630c0454e9299150533be0488d1f06023c6492682211ae6479211cc239254d26a63a08ffe847308e43c080010cea2e6211cc0010d1219d411c878913524a4a11cc68909564a4c3ea80010cea10140b18ba91aa608e49e48d150c92468c66bcb2d16321c7c54d44ab89562cc4000867519de52946be86890f22000433a88150c4642d42899215072e335a677cd7d0002188c344867521c233bc00b8cd720de17dc5c08d309afb000433a88150c4606f49168b81279133be000867521c2205431186891b9249ec67747b187663b243d84d3f996a1c8c5504d3b880e20524f5c78310211a2e17c821706451a267f792a88957000440d8b3084f31a2c6d44001800a09e43448001004e12ac3bb8707012e001423c8026927327ac55e453d9be2025c20484b91c6e51a474044ab84f20004002802709560dfc29e90471a7615343da85f30bf624e46ca4d3b800a000401384ab0a7a411c1bf92450d123c1c78c907b0f0230ac49c84090f66445471f8dcf04924c546bd83470bfa3adc79794890de211145778d3b266226444cb8da3109233b498192fd07924c1269dcae316262b3c54390d5157130ae0508bab04e12ff678c94bc927300140008027095614f482382790be617ec75b8f2f02ae2d6c038453d8a7a09e46d480010a7a12ac002837f004e24e44058bfd222a09246e78d7b01fe04345988ead28b12ff649c880b0956000429e800506fe009c13c8d7d1b2202445fe8c2b1d3a3e4c73a4c2b88ea38fc8884bfda3be474423a911094234a7499f49398a7a09e4a4e453d8a7a000400280270d1209e465592928a7b14f40008005004e1a2440580a08a7b000400280270d1209e469d8816895709e40008819102a10240028001004e09e46c98777103232ac34492928737469c7ed416782c639d2000c00104f2059c1cd84ab221a45ea26bcadf096b1c7456c44ab9a7e00021cdc1670002153413c8d3f221a20441cd84b91d990e6e13c800102ce34fc2a68d4301221a241cd8c2b237612ac25a93fe8737000423b8167800215343448279004a51e413c80010a9a1a24012840904f21a2400081670a9a00946f1881509ae) (ReplayFast.packedGroup 6 0xddc18183d9054e20c415a837f12d60dac1988333019e03e4a848dcd075a31a439482870e5643741f6845907fe0bfc6a9854f087e2904348851b0486147415c8b2b15fa2b6c39f8a1116150ae673182b918222b9458a8b070cea17fc83a4c1198222c045878adf142328448204c118ece1c444038ad916122bec508c9a310963b9a4b9c7cf0ece2c024b5c96b054e20c43ac874d07b20ad41bb9509266e0dac866496b87b20c0c499c36b06650ad6153883112320f644998bf90eae03d415a90230f761bbc2c2493392660a9c418830307b225cc2df896b00e21d7c07a828720bd25ae1bb84e909ca41cc4b58fac92e70a9c418830307b237a41d681bd06d60ccc15a907909d225b62df907292670a9c41883d900de0dac15a42a7923220641bb830307b21fa44dd906712da36fc153893292db28440fd82a708b225cc4b68a65a1a61bc24b9c0f900e22d6c82f491987b21fd44b98919000226ee314806492e70f643f987f509d62254181801d12da38740388fb7017a44824b6c06b032e417a48cc3d90fe61fd427588950606419c1558dbf00e228440cb81fb20bd1166046808b011201021bbc30307b20ddc19980e501de421c1bf833112da07ec153891900e224c486e8bf908b125b618183d9229237a24b5c30307b20dd48ac92d706660ad407680f50ea63edc0b4808f037a0a2c6f4493386d60cc2495c36b18c1249e2d4847b101e142c270490d927e24f44768c032001225618183d90fe61fd45ed8bf90eb2063494e8221266d201639d8df28f8b194473f420d87be1fca023c74d0f89006e10685411215005e00c801b002e011c011479197f21d643a683dd1bf103460688da88c3b24cc26a8cb90c3a0a7c87146cd86ae01e2051c3d91991020e2ff85351821011e0208e790032006c00b804701061c5c38580a2820304040518041112a39e2080c0190036005c0238b5281a32e3471c404192e6040440280d123620104a0986cd103e30e400c80170036008c4b980831eea01641778353124e1f24184834f20c60fb44008ecf20191b363c8919b01a246c402094130032005c00d802312e6020c4028f751df6418c1b89069125635e44938309069e0fb48208801100e24343e4864b0d9a25aa495c35300460bbc4cf89a51b462124755892706120d3c1f6900d083a25ac1d887f526fa17f4659896c900b03441b78efa81a30104a0985c501a104066b58ddc81a30104a09881d0036006400b80d1137624aa068c019002e006c0118c2b0e32028a05cc2f70a76053c08080d11e3e02e4468417d85ee30d2022d0490cc23b62020c69d0032006c00b80470082138402280011a26006400d80170b7e25b42ff85cb20d21e448cd864d0a7625cc04188a51009011600c80170036008c8d8804501461d9c3c8869d0d2646c400b8019003601140be919b0cae1ffc4cf8da314c905f600d8019002e1f243e787d112d624349498927004e151c31492ff02f929964b98083177e377434e80190036005c02380411e0e138483485bf12da009c7e08d12900b2efc6ee47918b66006400d8017208a25b40238973010633142d087b3100a19eca098a650f222efc4ed83ed124e377436e9068900b006c00b8019198a153468991b10f9e008c831804712e61684325930707da201400d8017003233142a68d1323621f3c02389730b421a5c298904512da01147d28c3926ae181c86f50458b52411277dc01b0032005c48c83091df541162a28cc4a073430c31982b7185940c6319857e912b1c5c44a50158b7218cc7ab501380d609fc8874ded8ea241125d8c1c30232165c5d84c7b8b5a31ea318c6311bd93ffe5728611167d3ff65f28ca48b3316640e182709fdf1944452466d8f9e19b43ff4fe1860238fa7d9c47b1a6a32a428691549f5b013424f4ef196a612041218c77196a433c022830b1b9e42dca4946cf8d8e1b3c0c9c19303c11b8e699908d1de11b5e031819909ce10e49c58070862f0004580417f9496000453540af987e302c3e5853520421f742af82a102fe134c65c883d00c221c447b8959015e037c18b86d7121502be00580af0dc513ee3e5800b015a41f409584fb094d3eae2dd8faa9f2701ac3224f4984921c22799c65115fd3bbe7f089209da7395c59f4a6995d22bd43008ae68177263c05d8a689d9b2ba42998ad69d67195c6588bd517813ab679980011bbf377c5228ad29d3b181c56e4ddf948a377a74cca7719ea2ba2430c8610251351e7dc8d4707513a062d48cf69ceb1f3c57f4911861e2442723ce0f0c523bba71cc7f50eaa36f2702c22900e1378e23085bf0b0a033c37a82070645372e4668da306aa2b9464580db0f5e0bdc1918ad1040e01945838fc1162a17143ed8aa304262c847d28b3f0c0e391c2b241d38c06074a6afcb0f16162be47d48d5f1629372656c8afb0bfe2c226e2cd97160a2c4c2ff8ae29b531fcc3f883db1b791b5e36b87489b2b018c8b24c0f88ce303a6c8c0cf131d35f622e85849aef13e425f4d31814e3d22677c1c30d25326609088ff0a66231c2c58d77001611ba64bc47508aa1262606c07117f2376a4d6cae315ea2c142ff8bec88e3114400d847113592d46180911a8d330c0494c46938d26000434c4a5789d619024adca4512b61582522c5350a662b9a4d6c527093125fe58f8b370e3a2cea4adcd970bfe)) (q (ReplayFast.packedGroup 6 0x2b0455e8a731f822a92924c0150eee35140e2869326e20b227d6cfad15a9491657e853515b548ee57b853b160d48e62ff8d06a46f0fcc560522d819a0222911c65116192ef640981c51021080e0c68bbd0752080c145521f914a29fa089cad105ee2aea021c1130085485656487d315fd1ec63d88ae491b7236c3f848b18b6611ec45885190b3148462d98c1708f6209440491bf0b4147ee55191f180b22a328c6c71f15193d7e3308e7e9d9f0fcc3e28ecf1ebd10e618284389a7b347c3428ebb2589073635481cd0d4d295e3fa8a570fe533fe67f8cc71a7a005a744caa91d12195c0008aba808f011c8c64fdf88ce47c2158c375044e314c13482b11fbd3dee0778f7a9fbf089c7ef4a658b6634d423d8ca90a1a1382084c10914ca02228f8c7650e0d47b697884f91d8147962ab88888f57207c3d591b123b30f845fc425984b21c2a8eacebb1aa5470e1828307011147068e183df07c22fe48e051c3903646c28dec0ef237947066de8c2ca37b0da419951bb8002206c320412d912a1d348428bdb0022066409651b18fe61fd43ac8dbc81d303a404451a58eb24c4a340c67f0d01466e40c9197902a204ca4091058a321a4a702ce050661325e64b847501ee1434383443986060c1c8828439011146363a68bdb0fe206649568070a2f745ec1bf9141097a0bac2898659276545ee39a92f112ea450432c82ea808f1d4c3f88b8109ce011a8b2c02108824412340c681002d0c461888088a04b14540e1801691230db48e1475da04a1092062d1d31122031410d86f50ad633da062cad10a8e3a5417b831315461d7459f83bf22be1ce423086f5040e45944c888cd018a0c6a8b2c7df167d457e37886f325e225d48accec10a261cc23aec74d08d21bc497889751d82144c3ae453986262c841b7844b0a8e224482a8f010a722cfa780c3130896151c4489055160e0d443e58f00a0ab0a1c37890771d82425a780c3c90e723e5c59c8b6b132e212478083ed13af248c0c59362889742ec3da8ef30622116c044431fa0aa0c7c4eb832305f60f1c225494d903e253283dc01d19b241ec28b878aa2933aec3da512f903e1fc2752cea50fb944361b790e38f7e1f0c2e28824a1930c0c1d650778e62144c39a4e3b8ef238ea81dc54f0a9a4066398873709be12f275dc5510a9e02226fac1c5002d357e1e490e29aaf0ff480c4d378122024c20545798bfe2c1a11acd5f06de15646ab8fa7162a34dc03282350af134de2ac8d331d5a355c7d38e631a6d355e6d68d571abf45b45724d5786ea156459c8d5f16563aeca884d378ab240ec0138fa7126234da0c7c5cb0096063c6fa801f1aae024424284e09a6f2c1c58a85ff0ab234da81dc5590f7e08d440f8b151abe4a942ff8b0700ca15e26afc0f90e1b09441808ca32346090c86481c10446102c16982e120761c32344d0850d1215c2486c3ed1ecd1966747837f0c7e36b43f6881901f217f47318ddf12624a9483b865915ae2b544868a748cb3398c870865915d229ec1848cb31226300c71f8d5e8cb344341be912f133e368c6598659150544be7fd904107da2294541836f1c8a1d9c53f50779bbe29c45568aab121b075c35483091219230e3b38ffa8cb31f3c83b899f133a268c6d1887f11da212c6768b9f085204ac2ea8f4109e31964353815109e2230a890caa9221b229453b47e5861e1f92870caab15f2229453c4d37960e14d49524cad995a34dc6568815228a1a3e34780169e9f16ec833857f1e9e03ae0758088972733745c980889a0334046a350d586d6308c11390cf0602426c61d81190b2a347a869d0db20d9433e180836b2136023c0e0824d1af542de37a86f309d23f42451c553114542d61439418a12b1dcc1fc88009def1b6477b5087a326023c6534c7f8a96152463f8088a0eb11d42298494a0df4e5459d4247848e394438450698902166c33c85998b3e16642cd5067a20e46320dac1b50d91418e37986f10452118c038505f845a09c2823ca8914f2011453b4f398f663ce2822c08d15f5377626f90f31bb940063ee8b3e9f5b194456b4f7593ea1f7a667d01f0c0e333a77dc7790ef6005a76cc60715cd39e63848c770f1538e62aa8e038aa602226fcc47b0b45220e73387fe811b1c74580408b8a76220a044c089011a022c00b4ddd8e4e1c1a6d4cc1d1be535ae0ab85f89ac7181c6204d5195c2181c5814d138ef20282687cb3b04ba2cf2675cca5204a1f1a153c2a71611331657d871f152531a69c28b1e98732c045788ab515062c3c59b864d03ae18043e58d508a171f0c8b8850a84831a34347847b0482005a61ac3691dd51b1e2dc8f568327064c3634bd5a0822f5482448838cc2220c82042c7880e102416380169857012c52681111a1e06e46ab4b9d996a3bc41218b53173a07041a5848123bd30460008c110e621cbc87f806f21e53046000874f0ea243cc87f8736971744b4a244a418ffe0b2c4014a11802e19fc67549739b522fe431c83dd0fe925ae630846117ae423424f86bf1ac6161248cc74d0fe21bc446dc4e7171520d61b78a9a8e7f1e4c21246758812005a2b8c7f50c7238720fbc31307660c6c0fb88db26fd07de0fb8ad888b336fc2b8914a86ef05b40f2819a8573201c4b98802856b20d42b040f987b20c0c07c836b1c060cca153c71f152903e648c8819103e) (ReplayFast.packedGroup 6 0x2e5c3dc42018ea24a8c0668f970e9a08042aa815b0bea35fc3da8fd9017e1aec3cac3e5033508063a892a3040202242a98cdd09764e047a78027090e0e3a100c7e70ea24a8c0668f970e9e1e140ab8fab004e08043da85f10f2a1de48ba8c768fcf1d449518f971a86151c01387e70bee12e439387090e0e315c2e281f900321bd40ed8e4e8fcf19dc33985eb0f2b0104395d14f071d06b60628aba819b0334661837e819b2f347cb815d0ea2033495186770ce6005c0d684bb0622355a0d6ccd7248617e2066c001179a3e5c3a78739019a330c0d68b11167a2b846d287c91316300c184864b02ba200c21083ed0e564f9c0cc8254835b330c06680010e9a213c5e6864b1f2e1ce40d6879522020e7c4c88c75261a1ee23cac15d076242d43ca864b02ba000439c872b261a09543e488030bfa23523cac15d076242d400087390e5609542fe87b912f630fc68b83c9157506b67cb815d07da06b41d88ba2835b213c5e6864b0e9a00040668cc319d21ce41cf89911316265463a8c03109606b455a8abb155a1f2430887950ffd0e7e3ef8e070fce3ffc1cf41ad909e2f343a68001019a330c6748739035a3264689cb3919f71c5c5954c9986ae105421641ad87da192c64c87c91c0e26444c5899510fe300c42587ff0eca06b264cc0010f723ae41a88e45154506b63e487ff148206b45b7d367188106b697a876d035a18443cac7950d4d06b637d8d5b142632a45748b6f035a3262674c739154e0f240008ae50f920d5c4c64cd7a6c646bc5d04cc39f2e05743a88cc2819b213c3a68bcd1f2e05743a88b3b019a2b8c661c547225a17e425d8b6786221ed2066cab90c96057466183090e564934621825506ae2bd42fe8197058a26ec07f8445019a2d9a395c15d0612355c00b8e2307fe06641d7872b1ad642c47014cc3a6c60a1c8d787370a22451a5e6cf9702ba2f349b190b5033217dc613c4b9228d2f367cb815d11460c443a8874d17262f340448063032e15546d3484f9f2e05743a8874f2126213c85a872b184e17ec45185550111309e7cb815d0e9e424c85a83031dba388c6138016909f213c9fa4c27860649343da4bcd9726493425c85fb031a059403884a9011127a62998bf68c3b18641e48985109225ec6468c7527e2217469188930c3a07624ddc533184d0c46187831092db344c00b48cb8b5a232a18bc5870d3a193418b9208929f1b6c45e417b82f6060c354492d8eae118c31d84ec91b7152431d8dbf0eaa4b2c13e9077097922fe59b87cb062e22fa458c0f325291fa6000881d1602180458747918d2a0f6c5c68dbf0fe11a563fa863d1c39122e64084610fd23a4c5fc405580aa0c6a1c2cc1719522fd440c9210860f07147cf42d188f6336475d80c881ef03cc7ea40c9916232a2032c38501ee2dfc168848b07be01941118375241e0ce4183919480cb335c16880f70c5a188c3178b7f070a009c00080650eb21bc47a38daf222a01343da80c914ca1a52064d1150002032421b949b22a9032688a8d77011203242fd46958d2a08b400b9155086e477a245c48b0f22000411a479180020e140328ac901ee188c1688001070a019495a878b961a2a0456e84df8dba2aca257d2571671122e07b862311b50b4607b862305a103de07b894d01ee0b461c2800100ca0944498921a81ef3c641c2802709be0004032879101ee2fe499e92af0ff21bcc3da8ec71b7103de1c280270f22137c24584af070a009c26f879105a201340368fa701ee34d41c284df0f22009c24593590f1634540ab8f9f1b9d1e2e26f8385004e1e442458fa700021a5483d448b811244542fc83190be6062c82f822d129e120424542d1870a009c0008b5505a244542fc83190be6062c116894f0917207c34942d1843633ec11e8b5922ba1c24245878b05a2098a3c8c385004e137c0008065125a330c40f87911b9a1fe40c585f70bf215342a9869501124e0c6c6921a8f2300041c28065125a330c40f84df24360e14013800100ca4cf46f087b50f22445467d823d13d124b61c290fc8f230004047869519d1137e0008385004e1e4426f87f900ca43f46dc44df870a009c00084df0f21236e1c2800100ca486a3c8c791179a35da3c8c5130f1652b40478d58870b0e144b643e3832a0acc19783e2870b332c96783848f131e24000924706fe16fc3c480012426491c4dd837f0a8e15f47e6815d0f2233dc66b479188c62fe48a1478995fe436c89388190f12093c41a87be8f13485489380f91566436c4968a8106aa2064758879111b64514340839f0f522a6c3c48b190426020c4f5c7bd0b7e2b72496d0db1f8a449a46dd2150802436a3c8c815195627ac20280168f1332b440c80f90f121f947798309125a10043c888daa24f28b45984eb1a1b6485440c80c28f1344fc6df87591d61030e18484011ee2204c28c94810f12447c16d813f075e0f740618168a1b739d45994be59b2e436c652472595121c945f28b7691bf0ebc89383a68327237c2868192a527238c7555207a526481c538529386aa0d7c5454fbb9f760eba947cf1b1c3e29ba946c9f526614a265438b7715c540ee75d914f20754a163be877f002d4a0e8a8848319b515e62bc8ae4a4fb033ca53527b9b4649c656e8b0d15022bfc7e08ab29daf29fc57e8b0b1dae2ac2929c23d177532b640c8caca497)))) (q (q (q (ReplayFast.packedGroup 6 0x69e00c874d0e720a0c07d832711721f6c0d349098e721d3400c828301f60c9c45c81a7103a36b20d3cdc5034e1ea451a890915562c1457c89310a7124267d487cb15722bd44eb8908946b2b8c3e58ad4834f37140d38ae315aa2b5c56987dd0c9a2654425893119ea29d20d3cdc5034e275c3ee89911b4624c46ef856112a63a245bb8a771d122ddc3268a7893af2c14589864d15e9069e6e281a70fba2ae45898af5121324c4a7e41a79b8a377c4c88da3034e2ae44989288834f26446d189551b8a377c2b081a7155a036c4988a7a834f377c4ca884b0d4e147c78389911b46157c4ca884b09a21aa42b0898b11d621fc8708e991d4a176481f8f650852047425381a7020a21ec48449559e0e30e245cce8f01f514e651a8a78864f0c9c07d41ad8a7206b2193cc7f23a503ee7cb832701f506be3ff8e7f24d903ee3a681af050603ec55a8ab10f0f1c6454540fb8f2a03ec00c87391e0e22e44aa87871506275c580495595fa275c53f47879e0e00643a687390ece01645b7895506a21c64549878714de181c4c880db0792368c4668323172f3b842b24b6f8a6214d46a98ac093af036c8694955a1f234cc20d8e631b8a437c3ff48b995be1f8e6c08ada8f2b03ec59c8b2b0e322a8a062c019160e1d3459f90f90e721e546308f0101891e567838a89167e2b9430387dd0792142e6e58990867b3b5c56d4289a3de2b4a07dc74d003222e44aa863f05063e5c07d8f070b660b24779845501120c343da904b0196031c84d87bb198e09341a791c7080207943ca40fb9e0e013400c895501f60b2419e82888593155c6a1428991720a0c3a88ef31f7a024c3be82c90512205c39b8c1109b2127219ec0fb12aa22e4141801908021f947798fbd0a16464207dc95511720a0c00c8f970e9a0cf475d8f0701f610044eb40fb8aa203ec02685310c7e1ce41f283770122296424f84450fc5284658981d7150d1f8e6e281af265e1f8c4c889971b4621242af90bc867b0a0c3da8d43061a022477984370f860cf42cf49559f2e0c9e4aa8feb0a8a16a4185830d1402116c19341af966e06bc59449559e0e16fc230804d1f8e474a3f1c9f5265e1f8a45cc81d11722516663840914210a0e180828291ab088410248b9903a213e40a88130efe1a023d2c8b91ad20222141c2830f6a25143a8874f06d63f4461190cf2136031c86a808912aa11043d284071a6234f23d2c28900821df439b478795422a3c8368a928cdf0bbc76745558ca22bf2141c74d03e30dac87140aba3e62b6a00cc023003200043a6800f28a1006601183010032347c2aa85530112088412482050e521c2200cc74d24de003c01193c1060200043a680cd05221d447cb8739015600644bd8c3f0fba07c46c7931880331ee41a880190e46446c79642019ffe2c52055c0ab08c24eaa011c0cd0ea2008c2a3884f02033c6410040238e9a003c066810100460a0c59d8acd16222adc570950315090a0e000874d019a0a0c93387390e9a0004066800f00460a0c148878726322af45528a730fba036c4c88da316ee159c298866e8f0f00040078283042119be6a18ef48a2f18445bb42838e9a0004886402382021d3400780cd0046000414183c1904a22aa141c00124d5008e0808023049e1bec783804b06da021c14142cf9fda25b2080c02300021d3400780cd0e72040455d8ab9155a2a9455382111b4a10544c88c751a1a29c4025835104860a0e7f6919282030004007874d004603341488283167e2c4c571926716a632d47f685170202534c5a9846704860db45ce8af51d660fb444842838002003c3a680cd05220a0c98c8c4085071ce41ab8d5484f332d4121804b18ee421a011c0010e9a003c06682910ea23e5c39c802304f20a0c59b8b6f15690a0e39c8717059d09e68968279210643b4141871715610a0e11b899118ea0a0c38b8d5b14fd09e659b8acb156a08dc4c88c751ab60a0c54140238002003c066875104f22cd43d28547109e350c78c802284f300043a6800f019a1d447cb82790782009c5708b3b167a2c9c58887670c2241ba1e0d12d050703c486c4279850600043a6800f019a1d4439c802701562b8459d8b3d159a2c9c588926b156e2a142a687670c22036c1df825d205209e432583ed06a24f143c390cb01110a0e000874d019a1d4439c912d05062cec59e8acd0cde2c9a141c54712b908066a18088801f3e3c00741f1909e151c45c88890111003e10083c1001e2cd400c8357156900661a8836116a22a72007c3c106a20a0c1008019019a2354593800f156e1c640f88a9e91ab0f041a880190e9a033439c87170e462a647a182ce87830a0c100800100321d3406682911f2e05bc39c88d513c2288c52f8b3716722b7c59a8b25159630743ef8d170782186465c87b912f2300c84a8af113d23af46e3885c85071d449518f970a9a4c8c33882830bea12ec0adc15b0111235600c820111aa2c9c60e80190e9a2ca40668ac70e72363a46ac201019a235438b8acc91ab000410088d50e2e2cf246ac7390e9a080433788d4971703a419948d58e2e2cea148c291142a2b3a3f3c21b25c90a0e1858de0803300643938f490fcd00663f38751019a0a0c8da87e70ef24cd400c428385060e3a427c5470976116c5c547e78ea24a8c0668f190112337425d93811a621dec38446bb8a66) (ReplayFast.packedGroup 6 0x2af46ca896722da2a324b3cac314e6075c3fd85bf094e1ef44128c611382280c12782ef009a249c55f865706d62a944b389690a3a13643568d6116ee25043b28ac110fe14ec8544969894e249c55f8ac30cae1fec2df87bd104a127483a8467236614c42a381690b16092443f8709133e1d94441496785de075c4b3896910962124356897722b60f146924d9599ba35d455e4d618f461c7c39c8c81158908ae0fc822a99bb17f42ac8d610d3a17fc98c8ac11e0e247e0008ad1094e01946b88abf0cae1a74565855914e6261c54690fd154a24a407f8cdd1c7233646e7846707da2f0448f915a99bb040423a8cdd09761c1c73591049ae31534064498782d638fa0b0c4a700ca2b2c1758469209e261c1d882b302c203b471f4161954a2a3411582ef06a607f46f08abf1e0e29cc0b08bfb11c9358656189811586129c2e28fa5159e181c560800115a21b8c55f8619154a00944e08a3f140628f4539835519ee2b2c5cd8991133e01e41e78cdf16fb19a45be4b9b954a368c4668c4f173a111410386f51db51b8e23d921c894f48a46b88abd004e2b0425386070bfe2b3c561881f12322b22253d2291ae2009c5608abd0dbe3c1c5398b9b1586075c5f98ad10dc6250449f8da3187e492c85c84a68dc735c40138ac117362b0c7838a7303ae2fcc5688c6b0f7a206456786e31b46264461d928c8dc735c40138ac117362b0c7838a7303ae2af4354864d157e1abc28e85352496157c22286e297e719446b08bf29737171461d85c517ea2b445638acb1e0e29cc6b8802715822af45528b9b157e34cc1b79090973732cc5cd88c29ae335c48594509893e126c2848a5994b232026b8d22919ee35c4076845b0de2069c5644d71a4522b2419390070de11a5634a8d9521090d0e326860706862012635c5cb0b6629cc6b88abe985737ac61c4bf39cce19440d746c18eca32d2012c4cd004a16f66159214899b2b3c148800113e90096012894515a100962668e670c461fe40128aa50b7a413c56245bd9cce188c266912f092e2b32012c3131b720092266c4cd1f4e2b32266c74d0999009680e8e670c461f448978acd27d22a943fd924706ae009426644978e3a2b2a012c62308d20bac10383b11b81003e3e88acb0ff6491c733901d0a8e18a45f98ac3001e1fe43f88025092e11a4231949907c61adc81840258c52151c8029073239e16f436080250be9003e007849697e7399c80e87d115961fec92387b70d3a2fcc314944097e7006424b45038a060afc42e44fba3860cda03ecc6b18e21754215807c894f2b145678535158618042af84450f962fca03ec5350f9617642ea84fb02a201f42534d8d844a36f26c0ce53044205a26bfc0cf245935de3dc897b187e18644dd84d31a2d355e3b98d569abf0fdc6e34d5b8ede355e1fa8800834b19740d286a8815f302c057901e9857000492345b586da16d461549459036213e4a2884e9a7b1a0440a4d319f2e418a68ac5b1149933a640c8812998705a43da486190c215821ddcec90775030e00080c28e1b45b4386495b8ab2256a64ccc5b1d350096314802498af0004a1d4c3981da1ed261ac1691e9d14f61a9853c980f06fc7e54bcda8123a425cec3551abd2dde2a38e4696df0c2c60345ed82be17b25afcd9b0621235618288d491b70c3446d49b7860246f24d7c54f20d1237e75d90649197151c6da463f80023b7a1d2c3a5062115461848d568a970c0461a44df8eee1cba1bbc9af00c90c36a5c8e3882d7474407641698a9205aa076c30b02d10226076808882b30564044415f82be022208ac1150111038e071808881cf039c04440e581ca02220b2c165011102fe05f80888197032c04440c1818202220b5c54b011102f605e808882d30c3404440c7818e0222054c0a90111007e00f8168803b00740b54335803a05a208cc01d0231078e07e8d1e832729d453c9021150d05b65498607151d03f675d8c2301f9050623b85b50b4103f675d87b302da0d2c0ff834922a2064c19a84090aa210041f6854501fa232c0f183770b6a05021bbcadd161a2a0426f8ac8866b3e5c83b41938f6605b41a484090aa20004200834b1d7600c48e5915107da153ca5e81ff047609242a28335066234cc46584770b4216d48258377240e18fc3ea8193136e1ee44bd8c0b24e10cd63d9816d06963aec01891cb0692454420083ed0aa2153ca5e81ff047609242a28195066a0f943ea819311be34cc4dbcae1156e2b3446584771622168436e85b51509237e59686cb8e2e46620c9c8b920ed05b675d85510f66000408b816d080235bc0ff91291bf505b636585951d76151408890cd0f8614c40b6943d14e62a9455e80db1a4e151455e8001158204442cb81170b2a3aec30385ff159e2b0c0c991511c2d05b608b8551000205b408885971d76151446f8817219645f478289f091bf3aec2a28407233e237c53f87171505237e5a4925b1695064e40d81931fe91b2e2ca8ebb0a8a044486687c30b2e045c07f854f0aa21ecc2988a8515c22adc46f86cb1599237e0008401136e237a365c35501b6000458183b305ee292418e8b3b11a2304c6418fc10ac2048c58885fd0392206c3654a35950629bc70f8a7293e32ac45938adb14fe459c94f8ac684c3086c13049518bfe27c245cc74d034e49ba31ac0f10c6a2542141c04b16bd)) (q (ReplayFast.packedGroup 6 0x2bfc1d085d90a762bba107c5c3161a16ec61d40818b862c342dd87c306d617f42e18b0d0b761f0c1a88a8100ca2cc452d89dd143e1db43b78ab3079227ac4c88997119a212478f8dcd1e322bfc30581cb0c1a2dec426808116c63ebc45b83f3106a2874107800d04ea0a8a0e5c3f7039646e278cd4c928863eaa6e6c7930e821d0c39f81d103962dea4f5c06516621e3c6ff45c395021a7403287fb104a37343fd80650d3a20945988ecb13d5019693c8765196a019493c937d1e322a6c02685c30e3e2c6278ccd7500cb3c1c0328aff15ba14d493c8a811e32207c58694a90ca217fc35488a5128e2acc42480f9256a3f848ad8a9a9e332a040328aff15ba1efc60b8f191e433e9c5864f1995de19842ff8d0706d62aca780c81d16653bd69198b2a940328041b58ab48b5f16bc2d48e8f1b2e0dfc0b093c104213b7e1d88932975b2eb476e85f50bf2144400b4bad82c62eb276dc7b30af9332e665837e9d230ef46a34a018f5a0584500881d161e0f241a88b0117b218041b78997006a2a744248f829403058459c836f00b10e862d487d51db611841d046459d2215fa1d0c5450b5216742be8a010742191427586f09db7151476d85811402429c9764edb88b60452767c0e100123c82764c65f0cc62142284c4610b7e1422422c84506fd24ce18089329d8f1c3c1a787810ce93af66df83df0c7a36fc5fc82291d7a0cdc8e1845b0ded3af66df82290c7a2fe42bd86f69d730c0c6c087b4983f307c1914e8b8c9a3a2c81f406780de1d5c0334eb184220dfc0b04ea796021eb47e08ab49d371c6454d4a5d8e222972749cb2116721c7c5514e91817e1ed2735ce9d15fd394e0c486e2886b1dac21a4e4781961ed26d5c73b1b1d100e409881108061a025ded1cd177a36ac00b4e138f6a263c79c80c123124262096c6071891011e096804694932bfc56e8a8115662a6c1ac8a489c2329e406d8ad49a7b451469e4e07a63e0584a6c805929e1380e1848d53005e05a484b82871ae6451c00b91f51b9d378654d87151631373662a8ab29b8f14ec33181030b1902be30380ae81ef0dcc07b4db587ee3842536c679201519f633e8a6c9b4f0fdc7c64da586d23f220bdc64d0c0225ec4bc8983187e1bb442587e1054205ea347c68d0d1d05ee476853b0b1a05ec3549407121617640d080b319720e048ee4d9b8c1a384a6c8c6790cfa005a67cd02115fd33763dc8c051ff531ae54d872116312efe3438683002d2e6e3b2804490c3036c4304b8784220582552c36d15492d665ac8eba954b04445a98411123f120407641b18cd606c2373c991131631d460187b910062c0c3288b108dc71b8c0dd83348dc74c740dd801e8ccf1694241859a8b6330941a3455d8b622d5a253c66707ee200a186c3c9204105be373855c82c305bc0b0830d159e133475387dd132a212c2538ac10dc62b0c67c8c6b0f851b8e5df830d159e05bc26681611d4e1f744c888cd1e0e29cc55e85c519ee30ec5528edb1739129e5df830d159e05bc26681611d4e1f744c884a71e0e29cc55e8001123e171467b8c3b0dc62e6c55f491f95a22efc1868acf02de13340b08ea70fba265442589911e0e29cc55e8ac31c9a16cc5c38abe861b129c7838a73177e2af40b78fa715863374560800100ca247c568830d0f6a35c41808abf29f22a9266eccdd19f305845628acb06de463266ecac3177e2af429a85cf1e0e29cc3e187bf0b6620647318161094e2efc55e816f0236075c45286a9154a2504180836b2a0e0a3c6d18e3f1b2215820b0cbbf157a05bc2538f0714e633e466e8819103e2b445618b8b154a058456085351fdd058667c8cdd103e2efc55e816100ca0c340804cdd99f23c1c5398c1712322afc0328cdd158133e667c8ad11b36207640e8fd89b3733e45688001158213345678f0714e62efc55e8ac31b3630ec55280db17c9366e67c8ad100022b042668acf177e2af40b785b318d62fd455f4cf9899a2b3c7838a73177e2af40b787fb1b362b0c72685b3157e096c32b8cf89b3713345678f0714e62efc55e816f0b8a106c61d8351154a4cbc99980db13220e8c6d188cd0f5e15946cacee1173935861f68ef09a4b4e449244cdd977e2af40b78c551fb22a94561864d1a0d040600c8005820200143794b8b9e0e4694180836b16a23034611804d00da0f8464b8b8a9857207c3444bf584b624fa5dfcc2b1aea29cc5df8aa506aa05bc66e8ac30b762fd49be8ad1159e3f9c9978991119a11846f18f89220d33766ba916d009a129c615869d0b8530d663f90f4985745b45468ac50e3e2b2a2e1c5bf08c2126c24f847914b1122e5eb85c309152efe87384a7187616a45bbc28f140705a468f428f86d60c041248a0282df337455e816f0b7630ec1474a03868e2efc4b4c1c102310a3e66e8abd02de16ec67b8a8d159617f44b4828f0e3e2afc56285451ead25a666e8abd26fa05ba147ccdd157a05bc567932f094e16ec5528acb004a17f44e08a3f14061c7c56290a517ea2b444b48d5b1abe0a3c560854702010a3e2fe860d0c163fec3b2876d0e122d8c1248853051e30d24b4ccdd157a365453983550bfa267c4668de292cf2224044416f95962b0c4b48ad112ce337455e85fd02de185c3018acf1582151c0328b71185525a65618cdd157a00045608601159e20645eb496799ba) (ReplayFast.packedGroup 6 0x314011806501520dfc59881011565067645a906c8203040456e83c9033a26444c58c0317f63fec53c419d879233e2080cddf15a62b9c53b83c9204226444668d951ae102a6062806502c2499c5c2931e8047325c78383770152009c1bf802302020f9437986f1209638e44ba821f25e2117c66c873100e217c42f284890ef6066c72681db12d902a664b8377018a02a40b09267252e498c02c8aab0c0e064e3308f0e81530ddc87c8f07192e03146a983090aae145c7798739034e3e5c222845502b202a4063855112da06741ff83af07521ca41d881910e0e071c233864b1bbe481c6c5819315722aa455586070ed1064e6ef81930ffe290441f4d8b95c62b4c6c587de907f20fc3ef899110fe35c45198a771506164c3b690f69ae3368c06d8bfb1db2159241fcaf5150e20fc6274193933e267461f87df03262b8c5fd8af4992f0ddc0f84a158032455c50a40e9865a03a47cb86f2982714b422f849e970b0ee45c247b181f6009c28bc7b10de50dde062851706ee3c1c7d38a610f120194586927b133e3ccc3ff4a6188d21d343d8c9750f571bc48ac87348ee333b422286a72a422f022bcc9a31096267c43f8da319da316c7a08429173e1dc469543778a2e0ddc7584517a34a30341f08ccd234a30340368251009a088428b87ab192e0c0461d836b219e426c2d990aa8a2f46941108c0d07c215e21acc4690e9a4bc43788ec108be115404980a519d5031674985170de21bcc22f845506b2031411482211f8630342bcc0e9126503165518e9316660d6428b86f30de2115422f80c5133245ec8af80271e0e35c42bc43599d262ccc28b86f3040e1bc422a845f018a26645518b3f04021ec455d897507822a241ac803502c20dfc67547b19d26145c37884550de6470c11087b1142b38e43da47b1818a3a4c599899915ca145c378845508be1bcc1148071044203a459f8a15040211143d8855f1b4626446094517818a3a4c599899915ca2c5439c874d00320f0459f87b121f22a2453089911b46145ca288aba933326644f54dc78aa228761ff801681931514064457996722aec58a8a890af20dfc0b083b31b96239475745799d5a2c54731857925490d0e1a18b0685cb25044a3887f1092414c6e3903f05ca4f0a50aca1d1429373606789329b67322455d4da183ae0d7c09341ad95762c840d687c298273b7c3f04bef9aa60c246b48169050e33ac83b8bee808f207c02348d186d60c041478e12818b03147494795837a0cd2285cb83216903167ec80c50b8a207c59f8b330f2a32040138ae521f22c1c3038c3b1e0e2aec54483c90a163292062ce930b8a031461d8aba818b2ccc2e28fa5167e0f2478380c515121bc464086f31b961114572820713222e7481088d1160e304c6b88c4f15ed33ae39887350a2612f25f7c64914912e161f98d7900b2269454588491dd9296e303866104b929261d383ff07fa005a514c093011e1a6a50ec37f21f127ae4128bd693bb013428442a388c22fbc09c8f7c84eb0194780807d854609d403e88f5858e0dbc0b58dd08e7f1cfc38448358126023c34990c684eb20d43ea806504ea00044128bd70f7a31541bf85cb1f7d09d641a87d504ea019447a923b1cc6395c4128bd70f7a31542e592a491eb01f43b288f512ef101c204c409014123d603e8765106a205c78387650e0e1c2472d80a108ea409412480ed189645e43da816102d2292241ac07d0eca0a8c29e8b308f8b2c4c7838a8713ae2b8c6e289ad1a0e25044a38ab91b46212467080cf12660ec47578aa10f270b1c8d147699dde2f0239fc5bf21ea11840b481f90de9170e072922c8a7b364c6748819080e07143df8017067e44ea151c065166509d603e87651951074640c8c1680fb2cb40328ef5164601f459888190f7e1c6441a407d964601f40e889311d362cb203ec78900ca2cb477a881d161a0004514807d05462a044988e9a80fb01f41288a8080fb019477a8001103a2c34514811b00fa075c3b288f50d5107465968a8100ca3bd4000881d145201f458694a915fe1e246d981d1156624ac93b89970d5e1aa442487990c9a25dc57788351a6507465968a811b6605840328ef5000220745148b0d0ed61da43c48ceb03a22a6c8b68adc80fb2cb40328ef5103a2c340008aff127e30fc4028b19128e21245408a290f1252a41d08ab30a7a1e4c03e8db30e7e25dc1a88b51153501f659680651dea2074586800114521dac4a0887f127e30fc57f878907422acc29e87430e8223b46d18a5b13ba1da41be85c315de09d456e853508ca407c2af8b7b1972194c03e45c38606000457f903f06d6100473e453d8f121f721d0ca2919490a8e5598ca506aa26544cb884b10921d941e481d7237210941f68799102e192c355427586063faa107cadf0bfe52220e5cb850f89019659681cb0f860dc403241cb8b960192040c5c5181101962e18b0d1302020456e8a8100ca2cc43b6876f1566072c3038aff06fe05849dd81d185ee036c1aa8c8b1a1232344718dcc83972acc0408add1502019459880db0f120f246d040818b862c342dd87c3106a1db43b78a1f14b6019459887fb150249e42e18b0d0b761f0c1a8820f156602049c389971092072c42b888f079226444668f1f131623ac3b2878905de1c7c29e8eab03a22c6495a87fd02a21c2418488450492))) (q (q (ReplayFast.packedGroup 6 0x32342ba8357052a0a4c17b8be1046e13545db829f10b222dc46b893b05871f341df82f7071a460c1618f6e92771f3461f8237191a1af42ba8357176e0a7c1df87e1052a0bdc5f084d50526156434e89350ba6242c1df8c8d187e15d41ab87cd046e2edc14f87e1052a0bdc5f084d50526216444f87230b6d191e1df8c8d187e15d41ab8f1f0f9a1f8414a823709aa0a4c17b8be1176e0a7c42c88b7113e235c29d87b9121625e42db81ef0dda319c7cd85d117723d522bac9510aea0fb43234575987e172411b8b350e7615d458e46478b9230fc3e683bf0fc20004581860d046e135414989e5166a0f3c42c88b7107a21c48108d510bfa235c64682f706a20d4c1aa8a851d9e191c190893b13c71da44854951987e17240008237166a1cec58e8b2f0e721af446b93bd10be09ac0a487310e6a1df43bf8ec1002e37bc1aa911d150924ee35e869d0002172449d8c3f0f9a0efc3f0823709aa0a4c46b8c8d05ee0d5c65e8be1052a0a7c49a88550a76282c446493b960614ec57948e18da62baa45aca2713ca2d92446c5d30a8207ac8c146bd877e30fc3e687e1046e32344468bb7040e000435e8d6d13f122361df8c3f0f9a1f8400085c906ae3982437cafd0dcb1c5c58046bd80021af200dcc8d0f9a0efc17b8357197a3ed400d46bd987e0efc1be82370e7621ba2e4c5c9060e30fc11b86bd103a1b9439d8b091e1a2bea3b4c29f235216da35ec0010b930c1c0708b21187e4b6c59c43078ed2000407086bd1d2e32341df87d505ee16fc57282010b9224ea116c22d060d1da635e80e1187e0efc3ea888d160e1da481085bb15c9223635e8c3f0f9a0efc3ea881d046e1f8439c8dc50de215ae22d856b187121be5878bd916011b965878f0d16011af66468c3f0f860d4411b8ee3176d193e03d815281c330fc7f388d707e6217c0bb8dff09aa4ef417b8a51052632343e683bf0c9e00a4056885910aa32e444f88b710de31c435e888d16da1b94423835501c204b42ad815300f6042c48546e583d61b9410b488d95be322c3d646e59fce05dc1f9831306fa093c98f8e1f1ede238403d876f1806054c2e88c7c8d7b30fc6ff8fe709aa235c1f9885f02ee0bdc5288293077e1f3464693bd0c9e00a442a886f10b2227c65c80ad019e17f42ac8d4101c20d545db81eb000e085c2db873b14463274578464f863a0c841a98355005607ac3d6885916da2f4a149c053009e01d403b805100e60a4c79b8c3f046e1cec52f46158e2628e22bac7390ae90a4e61f82370526327c5214575991a3bfc5db4293987e322464686110c0e293c0bf829314c615d406d8a330b9243ac02c4575877e0bdc18e83510aea3f745194575877e12aa149c6071496184452783bf05ee3fe451982930a6640bc52342938aea0bdc1df8607187e08dc39c8c8d18161f34485861501aa0c8410386e50526294a30ac7cd05ee242c61f823700ea01cc02788d70c2a223445981530216460a30ac7cd05ee242c0288c8d113a32f42dbc6e51dd115d6303800702fd159e0008a0e89d73aec7984229860234a48158eea822717f4000864f167e08a40628dad19ee1af4599801918a61bc42ba81128453000445a84eb04510f961b680128453000445a861f15ca16dc95182250c9e2cf459f82290bfa0f9422286150df10f9600087b912f6302c61f856724fa0f922dbc00115462cf40008ec289d72ccc18486252546416413f85e90972371c1d74339805e005a114c22900021852114c00104522aec19c85fd0de608945bf92a3225a2cfc08989511679044e0008ae50de6081c55d86f106fe11140b08113077e0f944c88da3119a480c7b185b715110ce60628aa306b62cf2114c35109d60ce41148b7f13c627b40318b5a8673403c19c44eb832e2d3c114807109d62d6a5a7c0010c2a1bca4f6c9e32126018c88c86f293c70d445c4495180020c4c98648b580020e7a327cb7f0eb23d1c00086230de636bc8d282b324ba315c599451f8a3e193c35346178f6642bc75d461580322cca227c6f11f121d821cfcb3d16722c5445a8951170a2c84227839f08c22b9410086151322368c63a855f0f7214c468f930c8c2b2b9459f8df320022c1c902801917f50e7e5908b3f167a2c5467c897b187e363c6f98ad1160e0e7c55d8cbb04024eac6988b32873f0d5c1cf444f967e2cf458a844519f225ec61f8d8f1be62b44583844f15764c341cfc3c913c62dac1cf85fd0f52151c61e444f96422c5459f8b3d088a33e44bd8c3f1be62c1c53589ed1976080430886170c2a2d3c9d5844f151223dc698836300c2484c8744cf98f720d5c1b09176997737cc3ee8b07240a00643784951916a2ce459f873b16421ce459e895115ca08045fdc7231546314c55d930d079231043dc87a71b8225ec1038c0b1975254659f873b193e2c82329c65312a12f4e44f8216970b246c59e48b5967a2ce445a895f8e3a2c8245acb33104e246241fd4450fe11ec641e8855111e20cc215895e8ed343e476987e1167d1ca671c8199032a35ac25d922c8a2f4d4c995834887cb36cc56841fd804233aa002c547000902fe2a380010f6a07f405f8e0f1c990dde5e98b16834f43e41bf829082032c043288b0e80cb3a9c5874023992e008c03282d10f6102a607d851680cb008c783804d1f662cb474d8b2280473c1c64b920706ee) (ReplayFast.packedGroup 6 0xfc40238a370132026c1a3834f06da0b0a1f8ca5f00e601d40288077009e014c02383f1146d0f961a383e5069d0d6e0238a3706ce0fe41ad8a4f07320fec180809d0136027c4c189851096212435681b308460ec41f68da50a96290c5238ee7083110e632684198cae05fa1fdc3990f710fe65198047146e0e6404c809b07f2294ca5380cf190d0fe651983990132026c1fc80ff024f324409343f9808e28dc03b807500e6014c0278051194618521ccca5f06ae28ec1a88047146e1c741cc43f184861c5c51c435b808e28dc68f835b0b8e012c4a580e5087610fc24d439996a2294a1c8cbdd043205a21adc047146e4a5411182190b8e012c718814300e24efc2968451093d0d0e07684531db50b0e07f89ca852b026404d8a430a6a17fc430429398562dea023c07300ea014403b804f00a6011c51c871914bd09ce1818ccd1af607e4126809305ae2922023c07700ea01cc029804f00a2011c5bd425788a615f2119c819004502fe5278a6b25ea501c32b85af148d011e05f8257008e299c1198a5f149e093c38f8a5304a20c040268a65148e09cc5218a150c22292ca0387cb17e909ce39f87771331095e119824f103a297c38f8a53192e17144b5423380ee01d40398053009e014452f82330e3e3cda119c233008e299c51d809d0136095c1d886f30e72006452587cb0fbe0d4c3ae425784ae297c119804714ce28ec04e809f04e61bcc3b287770e72006487c87a312862582139c2330de600646ee873684af297c1198a3b008e299c127809d0136121c139870903fe0f241a9842511c60a4c3918a3f14c6095c39f8ba9004509ce1198e2e84af1c1c12b8f9702b2055423f801684af1be4397843709b605948794233849e25d4103804714ce28ec04e809901360f241a98a5f0e46109453188e511c609cc46685c904ae0c6c51f823305ea1c2463b870b1492370c7dd40bf94c61c8c52f4047852a294c3a686f1088a11a4127804714c60d8405f91a508720b0c19083d9106217f475e84e71b7a290c32089bb032e291c30b87b4864311a41ac82c387324f5205fc24f052a294c02389190e9a1bc42348a3b14c225d42e780011c6e1cc439a817f0ef6136c0038827002e28fc311867716be4a048fc404792321d34234804710320c84530897505862dd405f802286431d34378846901f2413c8f642c38e9a11a4530897516ea2ff43a686f109121c2a14ac71f14bd08de08b91aa846b1c3c8d5834a8403283c7fd8a0a83d7383457841a9a77e48b20c0cec3154505de08981539642042e00d8b84818b246c59040b7897637ac95892a2805701c48838c788037006c2e2802a8037006c015ccf70189006e2df85cb0b66006c59080c5046a2cfc5448b151672261c57b8ae5004e0d0a00dc0c5046a2cfc00d84191575006e58a87d50b7e16cc2e58ae504023ab439240098036002459c8c3f046e1f341df87e109aa042c14f802b00120a4c46b82f707e64ef442f81eb02ee21644ab81531216174c05b4153853e422a05bc10b187e08dc14f87cd077e1f8426a82930056216445b883d111e235c17b8c67016e054c03d81a90e91042e0048c8d0b9232f459a40098b920a4c46b8c8d187e1f341df82f7046e1f841e7873909aa1cec00485590302183414a8847064200a441e885910e222dc767835d02150a560c088d7187e0efc2e4801b0f9a0f3c3f0823709aa0a4c306802b10b222dc16185d3113e0bdc189837d121616dc127872324d506060048559187e1f341df801b0fc208dc26a83cf052632341898391030200ac1f8824f06b6084414a869d12690fc61c88181187e08dc39d87cd077e1f841e788d707f50e4661f85c9046e1ce439d80090217320458e4009987e0a4c2e4800913ca006c57083c3115e31c43e6840f167a0fc41df87e1046e235c64682f7000e0fe4190855b01aa0e44485810b071900261f88c3f003608dc39d87cd079e0efc3f088d703020024572800707f70fe40bb9183058607ac80b88b287f300ac61f82370e761f341df87e109aa0f3c14988d705ee20f442c8769111e227c45b890b042e0b0c05b83f8801306040158c3f046e1cec3e683bf0fc213541e7829311ae323417b840f0786216463888af113e0b0c1c8831d06b6085c00483f983d64c221c8cc3f0f9a103c1df87e1046e235c17b855b01aa242c0a981a90ae9060661f87cd077e006c3f085fd046e135439c83cf0526235c64682f70626211c190835106ba00a40c08e6f107a216442a888f10e222dc767855b01aa242c2ba83ed021628bc5998b071bd603b46e890371655042e1fc83fb02160e422bad3bd10be193c08543f1987e1f341df85c900361f8411b84d5079e0a4c46b8c8d05ee173c810860d1aa22b944e28a07107a216442a8871116e001c1f8884706420d7476743f1987e1f341df87e10c1a08dc26a829311ae0bdc44689e28037172414988d7191a30fc3e683bf05ee0c4c1be82370fc213542ba835717c22edc18e8295053e20f442c888f10e2227c45b801b0586052405683f102a640842e98bc7140e242c08d86470b6e2b4c1278f550db2397c4f843f180f60fc43a4cf6f27791af6580902115bd006e64682f7187e1af42ba835717c21f341df87e1052a0a4c11b84d5176e0a7c030895910aa1a742ac89351276288c00d8748927730fc3e683bf0fc2)) (q (ReplayFast.packedGroup 6 0xe45178001141e14ec100803f144d014601c8a2f0002283c01d8a0b0a7608045138363007f015c7cd403b807228bc1008a270076284c01f89f706c6049a01fc03d143601a42d58c512342014201dc039145e00f450d80690cf6199c04b8a1e807301a41008a27007227ec01d8a0b1e0600fc50980690b4a080451390f5087100fe1008a27007227ec1b0803f024e27da01fc201144e01a401d8f03141600f47988a1a80770804513803913f60d8401d8a1300ae0fe201dc201144e00e44fd843900d200ec2dc84611f1e1bd4507803f0f9e2e6a01fc069007a286c87a870903f205a201cc03d1436090c0b58419046a11e401c89f706da309428b4039941608045138069007200ec01f8363024e284c3dc85b912f2260c3768c831c1a04947a58a0e846b00f45a98a1a80d30804513803d1436281c1f8806913f611444fb8363024e1ee4509897913061bb46418949087e27fc12183670602328c8d1811708f60fec8f382350cf2179a228c45100d227ec503803d143625e43768aa51291114603489fb0402289c51187b90e3a285c1a88201144e0d5c5a889fe80d30804034443f807200ec4d544398e42285a138c47b19521e0438591a704e10fc621c83f114160804513803d1cbe286a21cc3f11416106601e8b5514350fee23d8b5916d10fc62c38a070402289c4a488c113061ee41008a27007a286c1b0835713f61e4c4ff4399974a4efa100c20114260fec376839907f2282a100c5c5144608041f88a16840300f450d8419103a28bc1fd8c0307323e3c39f8765040110661cc83fb0dda252450343f9807600fc2c8903f0cae0fe21fdc98b07f6106440e85c51f4a28bc61d8cf7145627fc0118dff14461cec50b441990fa00f450d80390076284c20c89ff04a20dac4fb8da113f623d467980f90e1910661fd8a0710fa00ec6ae8f0713ed0fee43e8039007645b42df8d7513f630ec4fb89ff07f6368450943fb98c20d444fd88c9131620747d38a2f144628ac38f83c91fce285c2fe8de287f3159c51743f199ee1c7c4fd4399807a0b4450d4127807200ec0eb812686f319e468a42b586da2dba149c5a71e7500f6511803d05250a565c1828728d900f61cc803d1d1e282a01ec03b007e00f4507853b056a28bc1bc8295103a164c509887f12820fc440c8a2b1446180438c89fb126233d44fb43f186f236b41ccc9fb0e32288a008c22700221be21bcca270e2e288a15ac03f007a283c29d803b0cc2164c43f899f0b0e08043b38a22852b1984326801b103a284a01eca23007a0a4e38b8a26807b1bec0138547007a16ec30f8a230e223d5c50b403d800228bc50986570526249443f8873133e288c01e803f0ece27bc3814293800228bc5098657007600fc2c8418f885639ca05dc36b0f66234405d909a82ff162c573415b95a617fc57441559c72056c91640bf8602090c8d183671849027e4fa87d31609027620283a704fe0ea40aa80711c4637c45b887f3103202742738098813b0554a17409b9d122ab204cc6f1168d0206143827f02be0554258807080ef024452440758d6a345a039c7771969014e03780a680a31a3c8f5404f861238fa023c051009e014c039807500ee027453180811472011c525802701323e3c05f40998102011c04c8a6702fe0fec523807300ea014403b804f00a628e4527843925ea24f46018cd30ece297a023c18f0132299c1fd8a47013a298c0238a370136027c2e787cb0526293c21c86010d56250449f8da3187e45b452187e11f82256c1d88dcd14750a4e04e8a630b8a0274531804719ee28da0c7c09d14c6011c51b8a3306f2063c7ee8a4e831f0fec523809d14c602045198293004e292c0c78a6b0cc2290c04c8a67008e28dc04f8ee71282368c43f85cb009640f46078bc0831f28cc1498a43013a298c04080271496011c51b837907f6291c04f881d149e10e4773894110fe172c604818e852702745318047217e28da04cc09d14c60264023916d146d026604e8a6300e601d40288077009e014c04c8a3b052a0a4c5274295948602745318099147603e404080271496011c51b809b0bfe2fcc5b98a6a813302745318081004e292c52183fb148e011c51b809f0626026406d8a33052a0de452784391dce250443f818f9baa063a04cc09d14c602040138a4b07f6377c5218a5f148e027c04c8295149e17fc15a8ee6852b28cc04e894d14c5026604e8a630102009c52583fb148e01cc03a805100ee013c0298a390132026c1aa82950252293c43e881d1806230c53540bf9e6e1c4452f40818732011c51b83f114ce1f241fd8a47017e28ec0408a4f07f20fb48d14081813a298c0238a37017e020451d40bf808e28dc04e8a6319ee171404e8a63008e28dc67b83fb148e0e641f88a670f921fec52780bf07f224fc1f680e11ece28fa1fdc047146e02747478a6287f3026c04f84391c6a32c21f8c3f107f60fe452143fb813a318453143f9808e28dc04e8a6307e23f5c527809b013e0fe452384390a661ab44a0887f17950fe604e8d3314c50fc60238a37013a0dbc531439994d60e640238cb5146d0e6603b807500e6014c02780510eee2dea1adcebd0b06118c22d8fc309f50b0e11383311842470a0d9c009183505660ac8070813b0e6404e809b06b628ec3dc8983130a320c42481b308460ecc1f68a3f0612) (ReplayFast.packedGroup 6 0x2c02094c98715fa01247888afa80931edc024801b103a04a45558251056201341168cf1139d08b60948aab06d608b212dcf890de2127c12d8c590ec1096e378849f09361d3c467422d8092006c40e8af902522aac56a822d103237145828d3315ce2bfc1398c0b04b6256c676809f019e111418186f106660f5c7cb427395fe012400d881d15f204a4555825114f208b440c8dc505622a4c5808b0511c624fc757915b19ea0ec41dc83ed0c9605846f88272856304a45558c09044e0ac424886f4825308b4024801b10322c1409487a9103a2be42258ad51e0e14e2225c22d0092006c40c8129013e1e24193844b0a910c9e03983270de61bc410d845b0622330a2a4c049003620744ee444b82521e2411680490036206404f8313217e112c0b4854920aa0a1c1938ddd10ae1ddc80c41298092006c40e8af9045a2064582812915ce3c1c53c87c715aa37147fe8d828f8f012400d881d1e0e16a467b89dc825304a456a846102522b54116804900362c0440e8af910322c1440f86f10dea35d439c820714f22dac1aa81d71322265c4668849176e1f1c8dc8161121a2a4a40fc12915aa161c3db8cf118c245c44464129845a012400d8819160a207457c8611194a26446d18d831e0e29e2024c22d00921fec4128a3d02511afe01185bf08c2223424f86bf211104a63fd881f0252008a40fcc810e72207c2dd87c302522a4c1168a7906be01340248b0506d62aac1e48dff132223342308de30d7e127a40fc0490ff62094116460f92ea3d7207dc0fb17dd122e1848cc2825304a4555893114f20124582836f22da106c56a8ecb15f104a64988a7900922c143fd90f906ea462c20d8d3305862be46e28e630762075c6a74049809204a4113846915fd01263fd804905733a3c15180228093012457e898702531fec116881f00461424245804c80932aac58088d10f6e2c043b38ae70ff608b440f8e6315f21b7c127836f19ee3c1c53c8049133e33c415c888315aa0fb41848e7d1251012653c835503ae368c440887f19e22b547088d07189e04a43078429009108b66d688c315fe08b457e8dad15261c6458042cd9ee20b32116cd45045a0052468c7191525230e5eb8022859b331c408889f102907d6049808f0d2507ce0f981f5059923064768920916f23f42b348b580c223da44fc40b0efa101a1fcc30b07f122362308fc721e9102e970840a82731184630895d1f8e161463f813885473a047d385090546013243ec1690b05116622c816890f3151468f487380de3e4a438c3011b492186200920b17512176044857e90b303cc68f836920e205a242bc7790e6d0c5e18b8af089ff1aac27f48558d2634ec00b485382c20fcc7928a348e7f16142c08dbf296605a2151c2a30a1119d607983730b82012c850912b02850e463d98390868329747cc8a9c827304e402641ad81da0d049164189a1ea151c582873f0eca1ecc0648af519022cdc55c86df1f2e1ddc0d6819503123fec1d689a5256e4cec5674407880e19d2428d2f10ded0f8e1f186f6909b501455d483d8b82161241dc2eb15fd20de5558de9158120ce3b28731105f09d459747298eca32d493c45ed98fe3d6a18cc3090bda005a0b3c72902ce151c48b84bb063244b413f92b1056e3f92394c1670042058c04783090bdb0ffc16a45e394121f7225fc163011e3ee41d482d50e520faa0b3c16302ce317c18883ff1f71059e0b383110a8e07140e185e3105e0c620b3c547062202440b381c50bc60c6425f806d02c60ebc2f681ff1c46151c0b18fcd0b06070c0e2883306560d32419c54702c63f342be8583038607145a1813b069920be0b183a91f7212cc9b1872900e120b62a3845b16cd20ae71c81650bf11ec65888af3240219340008b028ed3267c6d18c9908fd16be2d7888e878f0f1c688475d91c22bb23a5c55b0999011e02388b48583011c16040398072011c3d847498072011c7644579807215e2057c039008e02ba172c04705c910d601c80470869187602380390c39140e02380390a05073601c81cc863f011c01c831e8cdb00e4023866c8d9b011c01c86cc82e300e402381708787011c1e14725808e43da381c0391d411ad6023874a8d5700e4023884c8d3700e40238c948c9f00e402393f08c8f00e40238cde879b011c01c83cc80f3011c01c80788c83011c01c8b948bbb00e402385dc8a8300e42a04617808e295230ac0471e2d0eee02380390775174e01c804713bd172601c8e588b6f00e441d45af807220da2d5c039105d164e01c88328b2300e441645758072011c5b145678072011c428455b808e00e442e41218072011c09044fb8072011c42b44dd808e20f2030c04700c1136e023885489ab011c42944cd808e32e223fc0391a55114601c882a887f146434d4439a12e13740fe44198b8e476a1fcc34b12d20d1a1f8d1071f210e6639b85112031027e04f84cc8403470c10042358dc6167a100c0e50665049e56a864d15ad04964fa87e080d323fc23740578fde39d2028cb010c0e2b7a01fc879152100f678a8a8e80772ffc80f403980d2080451380390f6600ec1b0835706c627ec4ff839113ed00ee03480390402289c7818531007d00e601c8a2f007a286c0348201144e01444fb803b06a20d841ab89fb13fe090c18088b1182a47148bf82190732005a01dc03b1416))))) (q (q (q (ReplayFast.packedGroup 6 0x3fc810899110fe40fc61744f186e20dbc2f040038b66000c2788cf7187617861c38001009214d40d186110bc226444cb8da310923a9c76b87870792360c0c3871f14dd17863e58df30fc232942f0923c89e33c1c27846b18abe242485144f189e20e1c1b581e289e3068c1c3800100921f2c29a86110faa13c407e804d0b6602a412d84450abe368c4c88fe881fb0dbc07e8d5289e33a3c0d18611070e000494689911b461564054927081bf14d44c8898b132a368c475884b0ac2176467a905b015a037a204c0c708761bc21c3c5590346184400d86b1000a1b341c387d5034e209445580230812381c0248ddf12aa0df403a8991131626546d188eb1096256c8f785d50bb23a64268842b02e602b427846cd8faa07c2358c7d511a519b6056817302a1178e13a8d490bc5198e93d89908347198c2ac81a300460e1e3ea91688153000405441a3800201240d18aad1f2a1564783895317c9068e3ea81f10ab2198c1b58d331d9a001461d8c4704a229ec36f8b0f1f2a274400080491b2e204481089911326262c4cb8da311d621246768b410baa176421584c7019e02b40b9844d16c2529c47788f7040e2a54638806105de0d7c3a182e910c610940d1838702a1198ea898b0f16121cec7ca85590cc6365c3368c470b9629ec3588aad1c6632ca358cb0f16121cec2ac86631b2e19b42d985cb1f2a1f54180836b051e1f744c88da31682033c4c788f519e519b65878b090e3e33dc54a46638faa000400d8559081115567d3818888130dfc2aa81f11c0d062659b8189163e1024388898716511836490887f1816267c6768561089219b2305c15f075117464ce88ed133e368c304856102e617622b5c4a7148215d22aac987004d0e161c281d889f712e400b4123824616a467b84088837249c40786b11a69102659b818918d10e1627d88968247048c2048d7516ee0e12091cd1d08362a84091916888372cdc0c4871f163d102659b818911d22c7a1d2c1c501090e160c48123167e381c59883091c063d846328cc3108a0a1c6814189831216cc204854521e906261c28123074a0dbc8b8836b154210242df846113d63e2437a8c13220e25d422781890b0910261d2836f0246008a1d2c12321c50e160918385083617141b791710d7e1ef21c2cf07150e048c589920d074a16fc0138ae31bbe0e1445281f115710e96091920d16263c1c5438af50f8630ec8b88ab9111a009c5718d07070b17f46e281398b7e04e2091c3a5103a2c4c00080491e0e2a1c5088b37070a34cc1a8836f22e20dac5508ab90a1237145718535114a3f0406d864b123a237c44388490616048c8ad8eaf01fe0fb41d883b3069e37ec5674385874a3c1c1c284090b7e45b4026888c8813207458983a51e0e2a1c57a83850002012429d89d71422371457189ad114a250455c8da310fe0dac180895b118e433406780ff294e426a1d2cb1f29820e1678383a50b660e121d2c81d15ea00045088b3711ea1f14026850918d10e860fc824c860b100472e4131811e101416a4127860a42ba002c005074a398c14481270262192c38c82590eee37c454b840885130c5c5874127800a398c2aa86cd1d0a049c04d8227103d049e0028e6300920a243268b0f13a2197c33186cd1d0a1f2c2b588d913220e8418683cf194a049c2e8860b0c1a0c9c26681610ab60fbc42f456b9b46001473182890aaa1b347428cf70ad60e92419c18b0dc515ae48486f1088a15ac6cb8ced024d0a262aa80050d9a3a1402487cb1cc61f5453483a51212314c378809b088a32944c88da319ee15ac144481f874a242437947c78f8e24ca408c3b1077224cc0b087c788022ea47298c4a8d9b155412c800500921b3432694268d9b1554672461d87da0e2a2aac0051cc601cc1d24005800200143ea8824878342ac97642cd8aa2005a12ccb0b0ae22bb2098ca950ae22a42002c64b074a00140988d451cc504c61d285550ae20c5c1e0816104b2000400d813123fe0fcc1dc87cd0f7e0d44889827314ee38045484005874a15542b883c1059a398c3e08005004d0b361d2864b059915561e0864b0aaa006c40a88111a8a1dfc44f455587821fec73185550263006437886f30f7a04c43df455587821fec731825902c21f547b587651e161c245eb8d8f13162fa41f983b90f6e18742aa82491c7115563fd8e630c963c8c2aa461d8caa3adc05388328aab1f341c682f50f69001600c80048783332c3258e63102a204420288550efa0e96586857115dd0966325873907822c3c39d8b0d16121efc3de86f30de20e94098c555000200140988023091209622aac64b0c390f0639c864b062e1cec2b88aef15d615543df86f30de20d441e0861d9cc62044978877d1d810f060b087d50002001400d92f307823dcc53b45718cae193400d8001009115563258aef074b0e947318815102210143be8854874b0dfc2a383a50f69040678581010ece15522a4ce951cce2b42156c80f08f61a1c82f42678c7636fc3149141226e244207bc04b06e63dec07b426584ca0ab413344f78ca2192c73284f715a914e61e58d231319126e3dc89791806357c4bd8c3f08ca14cc5fb8c7518821b346ff83f50c39112e2b88afe8563100c87c42738e760bbc813422d861203e47018cc30eaa09241438d8882533314580404982522a4c0248afb0e3e) (q (ReplayFast.packedGroup 6 0x1bd427e822b0e1231dc3d98c81024603c40978f97080e179a091c7b3190231fc2308f890dea13f411587090ada19140678c7712ea15142a38169009a2d0c1de849f032a0eb428e8a5902464df41bd412386a21d9439c896f0eee0dec00d8123009205845008d0906ba2aa47fd82ef1e6a2682322c5b108c23e2437a82430492280c115456388f63aec08b811508aa356422144fd88c205a411086f489371cd439892e10a262e3a224c823104a16ec0b4864486bb016454541b5838606d2075c1690afa15fc22e80eb00e10c8e0b4885c82a31f3c65288390792015401a83230f5e0be42ec85d504ba05cc27e8150862b0d445a893d88157012458187d501562b5473587d700922c0c3918a931c121cec57d873918a62aac0248b03139a2d5465a8ae70eee126c58341ed80922c0c3bb80ab8e2e02aa0b7cad5191a2e740248b0315aa036c60585610c36273430c8c3f06ba323435f83cf09b622742b1816f001a1124391821682df036c60585610c36186461f835d191a1afc1e784db11e613340b7831d1e3e07b42c8416f81b60d746468c0b0ac21afc30c8563062a242c0b7844c8d7f1ea43ec831c8d633b64569466d954e152c5694259800219b456d924500062ca412c8fc514fd09660018b291032305c40e8b0b03ae00040018b291032289457e85ff164a09648cb86a9114a0fb44a38ab11092338c8ad8a988cdb2c8c4848c808bc72fe4078873e8bc345041758d8d08d116d62da85c5856a3aea0d2c983109625e460181a487ef169c8fb41519fce262c47587c910060fdc52083c90ad6159c63185410bb219b41d182fb02a113ee1128bd0860f13ec39941fd8b7633dc40e8c6117ae45c435f40fb850e248c32481fc80eb0c1c40e801b0bc201640b080fb0b8a0c4c3ea80750a8e05a45f782871ec231946814075903a006c03a85e19a3a1712183c5c522da2c8c6f080fb8b8a16ec67b85c5103a006c18987d5060e01640b085e101f63a6c2e2881d003601640b087d50626178407d8b2c860f171440e801b06261f545928a99060e05842f080fb16450c1e18392928bc320b4a6445c580064b5440e800315b217142f0419d833a41020a2c1dd021a051203ac0591aa60582001c559000620742e280750bc333dc01140758006207403a81610036178402c87db0005178600187d5103a17140f88cf720c1069e0b08059003501d600185c519ee000c40e87d50ab217840f8837f0092181c78381a7061201d20d3c6b1156901d6001881d003615641bf80490c0e14d43ea81a700ea262c60188eb1e3a19848208ffb0bc617542ec83ed0eca12840a4872f07523d8463246b18006207400d8fe71322368c466866319662e7457582131521198e3d68a6f0e3e29f22f0c0030b8a33dc16887d50ab2000c2f0837f0092181c40e801b0fee3f9c4c888cd0cc63c1c5418b1b153a084c5ce46639042297438c8b168bc320740f8451592460a1c3ca83ac89e31a9c74c851d19ce2f021c3cbc1173e10cc36640b58a2a1c1a001cf0700060e1c05a84f10b97468434744f1870e000c05a84d10782205a268c7810f0646fc20380171b9e469c75d8fdb123e168a1e0c40703474a0c2418ebb23c6168a06fc7770f6a37c49418eba816b000c1c3800100921f2c0d18611016a40843ee83b10e72037c6eb8ccd0f8e02946a587770e61037e0d18611070e02d400080490f961f7439c902107621f544aa8663251a20141b7813f1ed248f205ac1a30c22265442580051d321a9c28e83871322000c00080490a6a368c2af844510fe2f0423388f52221000e0d186110006001427880df016a26444ca884b0d523a6417a811d205a29fa05ac0df016a172c3dd8387000613c400080490f96068c308946b2042198c1d887c681bf02d42e587bb09e2000c1c38001009215642f08301219a037c81083b10666105c84d90cf0781037e36f8387000600140008049034618444c889951b46212c17a80df09a1178605a85cb0f760e1c00184f10002012429a81a30c22198c4c885e11b461ac2331c00120424a341d88309080232dc5d445cb870e13c400080490f96068c30887bf06d60dbc2e580a91fd217862ac86628b970dbc1b584f10bc102ee05d8d1e89e3172c05a44d18f9614d430890211322262c4ca8da311d6212c2af85d50a3e13442158ea8816b02d400183b1070e001400080490f9614d40d186110eba24fc06f891311d613c23aec3b1000201243e588ed09e317640a48ba918764cba06fc3b1000a068c30883c919ea28c467080cf126626ca05ac3870006001400080490f9614d40d18611204226444c589951b4621fc475884b0bb2037c3ae88bb016a1dc461d84f08ee31b7c0028387000201240d18fc105f228c462d903d08521344381475d81be1b7c1c380030002012481089951096068c0028611132221fc6d18c3b09e23f0451886cd9782316c47c8ee689e31dc455440df834618440018005070e00040249021132a212c06f82f599ea1eb206fc38700020124001800503460bd43e585350c2240844c588eb0baa265442589911b46157c28f84d10856037c480886a85eb0e1c00080490f96000c0028535034618443ea9021131623ac2ec85d5132a212c4c8887f1b460c4c4aa875d1c7a22ec0b082f5080213c4366475d8eba2f0462d8ee71ea610cc47c46cd8692) (ReplayFast.packedGroup 6 0x1fec4e6864b1cc6197432d86a10f7225e44c28c03109235e421182bf0aea185456a883b15f61c4c4078afc887f0fcc60c907f1cfd0fee16f83f300922c0c0558af90ee20ee48408c288283152c20381110d1a0502185c30306d210044db8ba90dc60d2206bc0d702d10b7e58381a18dca068457e42b19d760a1c83b40d781ae2bfa133c63d04cd07b60c5833481af035c40f416f8a324b8434b40d78342156401080ab15f201245818b0701ae0fb40b78b0521f21dc43dc8979130a300c42488031e7a2d9c5608f4509ed05be06b83ed00922c0c0558b0702de1ee44bc8c030dda00848d985311e063cf42c5880708ce1d9466d416f86a20c2c1248c2481af2c1c010830b1b9e092407f834706a2035c58281ed15823974143816e81af012458180ab236614c47818f3d01ad07b61a88049160602ac57c87b912f6261400488491556468c1b48a931f1629e2098c1bf026106860d080ab0b9607d415881ed05be2b04184834f038640948be870e85bf07b415881a10b9605e45558301258a1ed2158c0ab034210044068d2515fd06860d081ed84861e520d0cb0110722b043848049160605e45558781080e07b20b7d1f52355049618088671d7609241438e3b1491034613f8dbc815702ac58080d100922c0c391871715260fec57e40ab960201245818125160a05bc555808d15f61c8c54980ab0eb2314a055c16f1556049458280ab09863f0c0468afb1b7a20ea055c049160641140b78aab00922c0c055835106c22d4454940ab82de2aac0928b0523822c1c0558049160621145738b01139a1ee44bd8979130a302c60188491fee3fcc57f874d03421aac20e83b105d617f46de89bb088a4c6a0d0cd5f20ae15243b28831202636f20b7c125160a02ac0248b03108a2b9c5228b01139a0d5c0bc87b9158225ec4bc89851816300c37688491fe60ac40468afb02de25cc31b875710361fe458383b11fee31bc20e86ab0cd606842c642b180922c0c261904502df05e45608125160a45041848aff05d61d3431c8dbd0fb209fc82c84b71491049609288451602012458187710f7225ec52285590e461c5c5498afd0e7a1e4c53c816f1555049658080ab0ee20124581884515ce1ee44c288491f5e25e4601897b187e1f5458390f91abe356c41640ab81562c04024812510462c0c1f680d10e2e2bf46f88afe824b02ac1f6881b160e48dc18482b1024a36f2158c0ab10362c1c91b804916060ac41ed83dd181a4112158c83b0f8d07b68d1843e81571dc40558b0503da0ac46de83db07be0b7a158c3ed01a20ac440a8b06856302ac5828049160648dc89f904483db02ac2258b04824b386c57f40ab80922c0c58080ab07620f245558723152601245818cc9208902ae3ea804916061ee44bd8c3f01a202ac09287e11ee243e2055cb01108a2bfc3ea855901561f7c7ba90f903da0ac2197c5c51a29095e84984630dee0884197887c81d705a412b80ea908b207c56a81230f8d20e67418b989067039c044837a905b1dc40248b0315ce2734522846509f920960b4825706450e26090838890430a146ec481f8dca2bf2404c3691866542481147f7861229243e2c833075d10fe3918a9281a32c040248b0301a21c8c38b87c51525034628c881f01a21fdc58342df955605e456040d180922c0c3b2864b01a2220c4cf8c75087d03460248b030eca192c068905d0ee22ed2068c2df01a22bfa16fc80905be43e45838e750a922c040248b030e46411454987d78bc21d346ed443f8ee21ee216fc76500922c0c4048b070c961ffc4cf8c750a320b7c514843f0f1a1ee40248b0306c20d8c3eb481f85c237d23ebca930fae29e216fcd9105be2c040248b030e2e2eec57e47f78d021dfc57f453f8a7e242a3ecd3e519d51f5e121889082b30b840e28519002d0206142827f0102005c256904d02b11afe3b886be8f8f01248228b028f8b32d457e47bd80922c0c38d872115fa048c57d445782d2115c19143c39f42156c1e147718ee21e565498049140a2c0a3b8c771011a2bec0248b0306020d8c94c8a788f0f1c4c57e40f78b8203dc33a4771955601241ab8b028dcb01243728b028e7f1a0441445e7874e0ebc1ee86e288070c2416d82df0aa20e9c419834e84a720cc1d3419f9036251420180c3102a1e0c340417985ee0ecc580837d02f248dc583804916061c8c39f8a9282f30124581875d12f6323465e820700122c14580837d02f216f42f3846915f505e61d9804916060d5c3ae89851092107c17b897b191a0c740bc8299197a235c1c58bf124c102b61d982f706ae267c4ce89a5119a235c4248cbd063a0e2c930841f0532107412981790576067c0568c728ebb01246008b028e7f01245818717208a2bf4091873d15aa3fe453c408d8092023458147338db6164a35fc0490f722c0a322c61906ae26ec3dc84d31981179e024871d160515b657d8001164113f63dc89790f922fdc6bb874a861f0c3ca11449f95e62b4c5548cbf157d0d7675d85a2824708ac091825b82d61ed2115c46104560c041858ef284571ed4091c7b30c8a048c63f84fd0456013412d85bf06f5096e2308f890e7e1614883825a84571ecc0918c7f08c23e2437a84fd04561c243b28c7712ea32046ba85c10e7e16142fe91072206018c3bb8a4924ce3cf41cf932f04b9048e63f84611f12))) (q (q (ReplayFast.packedGroup 6 0x11ac142824c82072a3c38a8ad881fb03e4027837f14c101fe07c804f06fe01fc53080fd195a030a07ec2b900ff013c16889370b660b443ea855501f2013c1bf807f1aa60ac475d828721a2451c21c8403034a1e3203fc755171a08c46a98ebb0a9e0a1c1878923228e04fc1a284770b4205bc1cc404f86de34cc07e87d50aaa1964027837f034a060c18481ad00fe1ed43f288b9081101fe07e8931035a004c07f87d50aaa1964027837f034a060c67b810301f20af41b78049061207941f690cb1c360ea4179807f22822e34248849303a6379c02084b10085079600d87cf24622f544cf89a315e22ba4576884b023906b607e89310faa155432c804f034a0dfc731818319ee0124081853500361f3c07c82bd06de0c241a483ed07fe48c417f81e5133e26746d188ed067a06b40e98b71171a08b42b085d9019e05240cd422d809217fca138dc883a71fe41ed914120d601fc29384ad0922379a0d6c7d511724a0437841a5903220fc0614103809e03f407c8aa706fe0c2400d836f1a661f542aa8fad15be2b6c3b380490f9e1ffc4d288491346212c4d08963133e21fc56b89c506de2b4c4988bcf008a29d407f810303ae0d540e98349190a1aa41f684fe81fb1f6c0c4800315be0dbca8a8189000603f456c84011ece4b4a07ec18900060dfc02487cb06de0c243db81a50fb6371456b87e1132221fc0d6806f080203f41a490e515a506b63ed87fb22d1069600183b10792105c55341838092006c3e787d50aaa190c67b8e8f0fca398c3488ddf26ee3c8456e89a310962674476899f10fe368c15e80490f9e17fc2ec85d50abe1a9c0a484a1088a1474498831909e2123c28d411d803617fc328836f126234cc3548e99023a40b20bcc003031209d418480f90aaa012429a85590f9e3c1c1688e6302f20dbc20880ff008a411c574817f9552056c4524179800609d42aa804d161a2bbc09dc5ff1ff6267c4d18da310fe212c676844509e104065968b230e3245b454d40c39032030a075c04f045902360b08acc80df006c59e40579b7e03aa024c06f0342436c0248b0300ae2aac0468afb02022c143ae897b191a0d5c3d4813b07623cac18d413b80de068486d8057155605e4560808d15f604ec13f8101160a1d343ae897b18161e9c17585fd1b7e435c56a413b82022c1403781a121b61d343d541299d821bc2055c7350e62144c5244057809202ac0808b0500de0684583882700ad041e2c1835b08c61bbc9f44101820201bc0248b030faa43e4516877710dd040603787d521f227d4200806f009202ac3ea8b7921f1035e30b82fb0a7d01be40f810115561d744bc86ed180601bc56082df0ff602ac06b8e630ffe1d946a985311bee05fa06bc12900de2b0418483ed01ae29e40888dcf2291035e2c382df02520fd40248b0301562be40808aab0eba25e46018db51306212c641897b191a0d5c4e681d7191e15d42b3887701ae357409d897d020d035e0378ac101ae2b5209dcd5d0c2a041c1e29122825302ac57c82df02022aac3ae8979180636d44c288491306320c0378ac11962200c4008c6d15ce192c3b2813b14f2035c0558af900922c0c4e6812915a904ee088813b1d76373c8db8cda827704441848a4d0b4612048db8eeb069e373c09d81ad02be3c9a094c357078e075c6ae8e43084603fc1e282bf1bf2174c0f48eba82030124581810114f20d8c61880ab15f2040453c81d700922c0c1b182df139a300c6da812907ea069458287b912f6260c4c28c75187e212c4248c8f0a72156c0c18d9f190a13320d2cc0302520fb40378ac118660c4c41b83d905be040418187fb0156012414d836705d2408c0d290dc85d3542406bc0d71aa50a6e19983492a1206ec83c412981562be416f8db5020229e40378803100231b414d812916090a6e0558af903ae0124581836305be27343dc90810dce260c4c283cb1096212421182bf03070f34267941e825302ac57c81d700922c0c1b183130faa1ee44c1898510962124211841f0a060a6c46e890f07a601740c186af0f321492080c10115261ef40248b0305e22c141b4806f158204a445484c30dbe0404549836105be02ac57c89cd15aa103420a87b915ce25ec4bc89850a9630fc601884907da11941748803079a356c16042f180de2b04094804905be1fec05581a5904e2252094c129020306941138afb0092040458141a586d206944c88c750d7d06960378ac106062f74198806f158202ac1d883d9160a37143f0406f80922c0c0bc8aab00de0d841b18a9314f20c0494c87c682031c4c05f8afc80df112c0248b0301562be40bc8aab07f62c1416f837d0ff61ee44bc8983130a0694601884b109235e473f87651cc604041788a791a520ed4036806f014e443c57f43b586d20c047e189b71c090bc61f980ab15f227340eb8e7708461abc1da83b7057e1724580410180922c0c16f80ab15f21ee44bc8c031cfe35e44c288491306212c22581a507e6273457d810103ae39dc21186af076a0edc15f85030b92231439082f082032bec16f87fb0156012458187b912f2300c73f8e630c9635e40bc8aab14f20c040888d29096e0da40808afd09ef09244c78ebb188a0392080c0ab0df6040225bc11100922c0c651878688970fec582804916060b7c1f98c2900922c0c0558af9087e0ed41d885fd07e6) (ReplayFast.packedGroup 6 0x8e011836b01c204dc02781610422013c0b080e1155a0ecc09b80fb023604045878a9506be01340a885090002013ca048ad7271a11141648ef28203013c0b087b701c204e45568137152a2c3c0af8b0b020201bc38f8b0d01522c220afc13701f6046c09c80e1155a2a54587804f02c2057c00d8eab11ca238c466800913122f340c482a31611057e07085cb09a20f046f88b0c82730dac011c0e1161e03840118137054d008e3e18139026e008a0a8c71f161104e663080e115ae000c0a841379d1e03841b781370272054669681888273000c8b68ad6826f0dbc0709515130e013c0b0801b0fa203841f99231133e23341b78b0f161603ec08d916d1b5a2f343888b090586089c71440fb81c229ec498813701f6038409c804f170d04e6070825114f504060808eaa826f038453d8189000635d456b40fb81c23f1453d40e18fb6013c0b0881d0036155400180fb151e260455380e111c63aac56f40fb9a3a03ea080c767264d03ee2dd87c306d603ec2aa881d0036013c0b0932f263e31841a881a70f9a2a2c55783f304e503ee09181fc804716fc01140eb83f63462061c5bf111901fe28c850d0d91019613f83a707560c449588b75087a08d2027cccb06120194200807f06de0af46908349009e0b54371807d80d6062c09b404f8092030c0c4806508020c2403f836f069203fc0278d211ece20746b4832700fa4c749df8043000a2ea494283b1102603ac30087e9172227e2075c7cb0fc226444ca887f109639c474c40c380ca100403f8f67009e20643c880c280ff013c245807f00ca100440e804f0612099c43980fb01d604040988ba9180e063419a413183320faa080c06508020c246bd80f9189503ee4918287176501fe0328401061201fc0808131060a248c9b18287250a062c8fa8c4b18ca03ea098c48b009d040602783091986019403f8401061203ac080834f006237ec283818b180e0cd2080c06500fe1004027830901f235bc6bd83711d2204046a08118820352040e18b9881f307fc3e28dfa81d7019440e80490312100402783091b9e09247f58d6f1af644f41a883710fee21840fd83b1222e1bcc5048b0d230e238c3ba407f88022074027881919d23e1c0d2879116ba1e048828cef1b9e45e2032c04f0612330c0328189009e0c24133807f0f6a1514091813880ff013c032818901f242ec075807f20f631dc1fe84870fee4bea07cc07f009e03e4740836f1aea0fe207ec30f1a9a3e7411840f980fe01940c480f90262040207cc04f0612099c07c87f901fa1d54118830e82630c241ee83970dc60d3a081c42126ed040603f8065031203e407e90b51a9a0c3a07ec101009d01fe124823b00fe02861a08377163501fe032804f061206243da85450492099c09c407d8a8a0c246b490bb022901d64cf89a310fe212c81f8e9880cb013c3ea89eb0036013c2dd806500ea01fc61d8b1b19ee040c02783090f6a151403e407f8246013a03ac07503fa013a03ac04f00ea01942dd8c3b155d019636f804f0faa012400d87cf06121edc032807f014203f478389e115e22a745bb92070cc22ad410983c902062dac8808bd713160fb460188eb1ff605443b2882f0bfa39746b484488207013c39c8e03141103f61a080a19a3a013a03fc04f0b7633dc00d806506821cec36f804f0b7630ec03ec7d50092013c18487b71e3a01f44178e030f6a3d840b48c650a2901f67fd899d187e37fca794065809e16ec18485450cfa45b453689db0682013420d404f80fa0194027818900062a3c56f871f00462b6203ec0650312000c1bf804f103a10046e28adf00fe265c424807d0b0e0284553866d102242f2050c00315ae0f24783930480fb0dfc0328189103a371403e807f800601243e58ca50fc22044553407d80ca062440e800500060dfc6ef8dc500921f2c027898b132e23ac42485d902922ea478383b1217901963ea855500ca2c340328add00fe019405087d50aaa01f43c480f9009e0dfc02485ff01fa030c00d8e630ffe2c8c57787110af2008c55740fd80ca01fc3ea855506fe0c2407e8103103210044098f8702624412081c179003503f61bf87e481430dfc6ef87d50aaa03e40248adf0f5a2ad45878317239101961bf807f1bbe1f542aa80f9009e012407e80a102be3c1c0328ce90036398c0818adf0f5a2ad4587923915e1040e02682a702de040c56d416f8bfe05bc4e98767243d05be3e787ff194204ea032c04f01f21f542aa837f1bbe01241f684010036398c3e78803133e368c19e80650e321a7a09dc13b0bfe3a620afc04f06fe01fc16480a102de093407e83091e0e01340af87b507fe370c00b850d093a126421d80c70a5e426c3dd883e82df0ff4201415f86120d3c1bf8403009e3c1c02680a100fe0c240099363075205bc8a087b5018e165c21d84711f8e4b843dd8f7081430dfc03f8ddf0faa155407c804906121ed42ab81ad03ca006c73186910f9e3c1c050876502be03fc022904715d205fc569415f8faa155418487b506fe01fc2ab81ad03ca1a4478380a10ef2013c0268349069e1c1427087bb107e060c8a084e309ce4442050c3091cb61c1c050847502be031c1d481c707ba079a0f2c7770a79074e3e78941127a21fc6018e0d1fbe1ffa0d6c3ff07fa25b20c1ce2514ad01960328ade82df013c1bf83090bce)) (q (ReplayFast.packedGroup 6 0x3941b18a88814309fc1d682b70e69013e25d8553009e17e200cc0010522006402781648033000c2f4800105222cec143873500324942045c04f00020a4404581650bd22e82045c00300020a4402783110bfa2cec04581990c4a065c76e90b51626055400b8c43277e483468d8a8681170004148808b050e142a045c00300020a4402783110bfa2cec71c808b097217ec32586731626346c54381a901ce0102045c001059a0a42027c00300020a44027807512fd013e001808b15ea154c25d85fd00020a4459d88a30c96013c0b381c50cee06e40e18ae316260c2468d83a9150e1b5c221846719a21aec067835106c204f40258aa0809f228c000829101424ff44cd92a3009e1a4a050d10525464e0405b827f056e0b841d5408b80020a4404588a30aa22efa045c0010522015403ac16302ba154c25d80cd20b24b9c03884a9002d0156001897e809f228c339903300321952020c00315c62cec06787a71a4e01040728363150d01060018b3b06ae2ae2013c003165d008e2e0888c8037090c0b585b0800b3af43fa4003817603840278161000a16cc67b82110036000c0c481d10009006e002802700360b4456d401b800a006c138801b0082009c00280bb0046013c0b08ab104b20ecc6ba8a7f03ae0d547409301192644d200dc027000a013c00d8055262e35d405d80e1009e489447288cd1d020134284913480ab03240024041804e02ec0278b2515be45b4020931f00350106002804f0002172c268916f175e364c2418481022e062402080ed140245fa013c005004e16a467b80bb00aa1bec03a804f03124cbc01180e1245600040d0860117b2265c4248d75030e1c449c44075800a16a40708cf71e0e277202ac0051d0216a402a40278df6001405d804f0b6633dc94b8027103233fc56e402781762a9c5478353009e062456e80a912710016783800501c2013c0b0808b004e01243e98ddf026e0bdc01187b7023a006c73180c31cfe02842ff899f134601d445e884b110a1b4c23f8e98823b00140458027026e04741b78dad103204ea08ec04f02c2009c02487d31bbe02ec0119207027217fc0af857102a2229408e8a6e82a304e400181891032013c0b0802701c202ec512919b07da1e2a09cc0230176009c024804f0fc6083a02acd8500a9022e04580490002261c02a40c395a629d41d980c28117173c0278161026e001401180e10f6e3c1c04585ff1b8a056c53a83b3018601bc0f28adc811700140708f070b9e04dc011804f02c21edc0458adf15a63a1c53a83b303ae030c354806f128e23d4a74408b9e0e001409c818901c2173c6ef804f02c21f4c09b82f70176008c0a888190036398c2579121114a0fcc0e989b51006022c751851f0ed1054678380050b9e377c0278161026e02ec6d6920702a2057e17b8a7701b60ecc7ac4151827206242e78ddf004615c402781610f6e02ec90388a502a22394429806f03ca2a020a8c3b305ee368c466855f03ee3b8418d4137800a02ec070804f154e000c0c48137103205446928ab282a302ec0028aa70006062409b8819004600040d085ff1b5a2a2c02781610fa62aa429980e1013626f455888ab14e233d44a082e505fa253a09bc0e10176026c5548005154e008c027816100361f441f98e7f04223acc4d1846710962d4c0138049126217fc7254005a2da0012061c7d107e63b42050c04f02c21f440118aed14fe4c5c79f40059aea013400280c30141047653f817d14f900160028055809e058407080bb0421001605d802301c2013c0b0800103421f4c7838bd7045620640c48955000a18044f98f1d131614ec47585ef009e058405d89f3132e2124997802300aa2a2c7578a7080ab038405d804f265e05844f989971092061c4ca884b13222334903802305ee01543318be1251e08541f781cc8177094405d40fb8002068205dc0fb017604741b58c5518c2009c119813a823b02ec07d83752316338c1618227004e38a409d40bb81f602ec59180fb026e0544050836b0006062402480230bfe02ec3c480fb01c2013c6d68d331032398c00d81af133e268c425811d05e905464958add01770c041b5804f02c203ec495802700921f4c128802301c204eca838151017636b440c801b1cc606bc0af80ff182a312c11f8d3708161ed479c8223014e126c3a98d990e6d057e4cf887f2092056c03a40bb804e479405d4151809e0d6209dc0e103123714699813981c2000c027816118922654425802314ea075c00286a8820308e494240fbaa0e04e43db810100de038440c804f1a4a03ec577410181f63f84548802315e2038402781610ff60fcc1b5830104a229dc147810122b6012473188e71096330c0ad8cf48273541c0c4800301f624ac56940fb81c2013c0b0892b026e03ec0c48dc500060ee46248997109209440f888f5217903ee0708b8b0b0e24ac12881370092008c2b8804f01f62b7c2ff82f506d60c0414789411b463384067898f0f261c3207dc92b04a204dc0248023009e058407d8a7506d6315440c801b0e1a19bc54740fb84a2013c07d8139211a01343df88190e1903ee09b8049004617fc12885710f6e29f467a8c5503a603ea09cc1370092161c49582511bbe1edc09c90b900dd04e601185ff0ae2161c070860d03a604ec7ef858a826f09441b581019196347a07dc81900dd) (ReplayFast.packedGroup 6 0x2ada05bc003150902860018b26813f000c58e408b80062d1a042c5330c221f846a789911316075c0e78da310fe300c5fb85610b1a3d94520872480ff17542ed81ab1f0101f65858b290c024fea020c0011a8a0714340808505b208bc1c7843d203100c62008309000201f40478041069e00c416b83a701760eba020c07d0126100400087f7050247540018b2f008201f4000809308021fdc16d8b9903ea48d403f86b70d66192c16b8d6f06a203fc184801901160da45d8886107620282045c07d01160104000809308021fdc16d8b9903ea48d403f86b70d66192c16b8d6f06a203fc1848019013e49541d48d47076215fc050cadd131a0b1457a409f808231aa045c0410002024c20087f705b62e6416b8d6f0b2e0db4028407f811e024c20083090002359488f82db0fed01f601383090002100403e808b01f235bc04f83a907620d443da807f0082006405b8542813f0c24000840100fa022c07c809f0f6a01fc0fd80410376442489e893680ff00040508ba900fe1b8a050c40121960d4402083b1004e48d405040b794122632050c019251501fe001840121960db42cb8f7117320c2400080f9013e07ec0dd83e527c20634884859500fe20a2045c2d50142094a03ec401061200041a7808b048608ec16a8c071c8e01f400f408b808201460018cd4808310041848041069e01446fd813f17520b5c70c80eb0f6a1bdc21d80ca80a30c242008041069e01440ff82d7073a0b52028c309080201041a4834f016e0adc3b084e90116373c12180510de9022e000830908020ebc603808b0177062c00f8e46816f0c2420083af03160ec4020834906a22cc400c80b706ce0fac27d8001004e1ee44bd8c3f1cd61f8205bc30908020ebc0208349000202ec603808b016d02ee184840100820d246e780b78de60146194860e80831004184800100821f141d3404180060c2400084010082028416d8d6505ae01441d483b11ade0d445cc864b04ee03fc59887fb003220a435986b70cf602dc8c7836d1a8e2cbc2cb85891d5a1ee44bd8979187e1bb43f0858d0d6102de0018351000202ec9df90a5165e00643dc897b187e1f8405b86bc8177000c1a8808f01fe00040d0801921560dec1918b2f0f7225ec4bc8c3f0dda1f8473886b080a3000418484010082028416d8b9900a2361c0fa405180820004371818d263a0524184840101420b5c6b7835105b635945cc864b166206843fd80190d6e19ec85292551d5a009c3dc897b11da176402880b78e4605b2054c43b0ded028616a828b00d61b8a020c4010612000404f82810081027e8fa808a8083000c1848001080203e46b783511662006413d809f008202840dd8117075247941d8910704ae1ce44c68b2e81430c24000840101f235bc02083691112027c3408b9903f609ec00b81190c7e1654050919d212601fc2738f2f0ded02865d49509024d010604f8681173209ec1848001080203e46b780a1021a04cc09a8041002d028604f8681012a2e640fd827b166202a4a4080a10c7e0462054c0030612000420080f91ade0dec8be839b0e1621841318131091a123c0da40a18006006459780011cd63104559409f80062cc47d180030612000420080f91ade0d4407f81a10032192c0e1868f02320da404f8af31cc22adc652899110fe39c204fc001034200643dc89790dda39c45548a691881022e1d381ed075d010603f813104060cd45d440198032449c00092128033000c00c804921f21f2c59d80410eee2ca438b88be81030c4430540418006006402487cb1676010492840758e62020439740418032027c87c8b9900320104397851102510106001801900921f2c59d8041117234fc45f40638006204c39f8816809f000c00a873f1be10106001801900921f2c58f8b3b0c4e000c00c80490f962cec65a854280330004148804100c60c440b2828700321cdc6138dd8803300041488041117e00642e78063062205943e4808b009e1c7403a408b82c60574089808a80330104000829100c60594188816302ba0064050808b819a425c2f8808a81430004928807481174fe481a8071002e2e9c7284075800601bc3e48b3a80c7000414880410b9e01d4027810b00060004148804100ea1f244bf404f963e1f242b640418002010402787c900de154c25d80630bf1010600082910622010405083a9075a42d413f8e39175a02dc054808a816f38e40e281c10bf64fdc91640a980020a4418880a1216a38e45d687c902ed0286001804100020a4405b87c901420f5484983d709660a5441592a3073d02860008291008202a40008291062202845c982550aa2005c0e281c3097d028605b87c9014102de001804100020a441888b3b01760d8c1ab8a87157202a405b8e390b8502ee00180011676010414883110f4e02ec84983d7096643c414a882b15c638e42fe85fb0116349c0e18d7e817701040008291062215440548e39016e48b40ca8d4718ca0e541ff8306816f0004148804101521544021801701160952054cba1184e4d8a020c00105220c4402084b90e5a1c9c1d7922f14390286000817680c7044c062404180020a4402085fb0bee38e4143873500c642d2020c00300020a4418880a10eca1e9c325851919ae38e441585fd254644b40ac83af07520a141d88bbf1a1e33bc91680cf00821f245728e411a4e)))) (q (q (q (ReplayFast.packedGroup 6 0xdd6397827500e10dc633c84831c76166c11e8eba86df1cac00b40378a7617fc463856101fe00da1b5c6d30ece3b121b2c04b0ad10d76038815d05910d6e3a084d486b30a3c139835784fe0a6c0d040f1a0ce03c41f8434b84ea06821a2c765221d0d0613f872e867f14ec3e78ffb148206c48478e6d116d0cf638c871702510cd614582650d8d0ca6194812316450ca696c80268047048c0258022823304646e7430b85220c2a149c5ad05250c9e6e7835c85ff0bfc25542939b623aec2cf8de5022905960b282c885031ecc75d828125f609144e3811105250c961b488a8852723543f38134851f0a3c149807086470a44418400381da000c9a8431f99ea04720b9c45f1f85056e08e80c30bfe14d40508113019205bc0ad88a709ea24bc45d812b12261584226817311690c661b48c230429032e0d180ca862f36c465a824316a61bc43c084371756101c0768043069d0c2e13981a0860f090c73c42ff87620ecc66480ba85bb33f42af40eba1923b740754077811e03ac03b42a7823a02dc6fc80ff1ab909ee153827b002d093618083690a960b7469481111b6e13da125c11d0dba262405b8aa50251079e0d092bd0091073e510889926960b22052c1d5039e1d2a049c08f01260c043bf903b0f69007643c894519fe0c0407d80a50efa4a144058fdb04be045c1a4836707420934404802103fe1cd4168806d03ce007408040a58d1e0c0440b8b99080e347c83b8ebb0e5e029413e84ad00e24a749f441fd9a8607f200ac015080e1e044bb41a3880e1e042e581a2816b206c69e4015808200548d18050802b010418080cb002a1ce407d8d1f1b020b4c05a836902120d2205ac01500821ce418080cb2382347c6c080fb05a614c4378845f088a10ec9f48fc3018217f41998351016a02dc06480c302de047467e8cec816b1ee44bd8c0b0abe2b5c53a884115a500560208301002a02d469e88151026468c0658781220a347c677825f258a373c026870502d203e427040b5880e1e0405a8caa802b00544058976818f0fe4063834a802b010418080150197172c7a68817213a0e6c00b40158082005417f824b01961a0406640cb85fe092468f91a3102e1e043828b8f0f42097c21d804d0086032c0e380cd0d861b1424e42ff80621ce418082ff0f6a4b140b4909d246a235411086f922c615ca17fc301068e0da43fd8ead069e03fc8d182ff15ea2a8454380e106ca25e43768bc90b1d0bfe180834706a200c407d8027012f1ee44bd8c3f1d3a352a00ac0410eee396c39c8777002a014c6b2840100ea30cc06640538eee1cc426f830101f6349406687b501be110417f8407012e0b4402992c485ff1ddc39884df060214448c884ad1ae643fc9f487a500d646ea00ac7390eee1cc426f8301002a46b4340804f002e2e642878d7321fe029438782a9067e0cc2020cab5035201040398ab285fb3fb402740419e5202ea00ac777103647340208014820b13cc29d846f11f623fc481887b020a3d4c26285d685f711ec66c84ea831f132c0e786a50d4615d40c785d485eb14d47e7902085e709242d842dd9a520b742a542f19b220cba01cc64d007101fe3d7807e8473144411c42e98b7a4b0a03ad0d100e9041e6c08106833f10040cf41f78cf207da16fc06b20b10b6e2e78696803b173c00e42d58b9e0cd200fc5cf003d0b4e2e7855685a3173c25e42cd8b9e1302024c5f900910b262fa804882cb059402442c38c5e01220abc157009105760ae804882c7058c02442bd8bd6012215cc5e500910ad63148048855b18b402442a78d0e0122151c67700910a6e3398048852b19c402442938c4a0122148c62300910a3e31080488517187c024427f8972012213dc683009109de25d804884eb12cc02442739c720122133c54d009109962a3804884b31f5400c8b6c84af1f5400c8e1484ab1f5400c87e084a71f5400c8ca4807317fc3664029805200e20bdc7cb02f501fe3d4807e84a31f3c2b5423f8f963a92016c02d063d08e62e38324846b16f495d42338a6a17420bbd40b02ed08c61568ef8845b0c24430422b85c2227a015c5b90055041e75e81068003000418540df8b96037a114c123111908561b482288427106424a420f8f9e129a022c7cf0089080e016870283fb364423e41fb8b0e0fda0fbc5450ccd07c62e0863483db16e431841e58a8a0a4a0e9c63b17d500fe01f80c883a31d4498941cd90362ef20e2c8db02d1070e26b80c283834aac05d41b5885a04720d6c393023906ae5a480c283532d2c05d41a79cde04a20d2c7ef003106261ab818882ff44941d2817e834317cc024418d8bee01220c4ce6f06a20d8c538804b1696090c0b58c5d04ca0b4c6e8418792f630fc096418382220ad475d8d150aba364411f853702fe0b6417080ed087a1cda0bfc11106da0d2a0bec7d1100505e659b908301c1000e001883282ef000c24f416f80061ec20b6c003073d011e00180468133000c04c41678006343a0b0c0031115057e00193ee82b7000ca5a415980064e5a0aac003168905460019268827b000c92c413b800649aa043c003010d04e60018d9c826f000c506413580060dea099c003104504a60018a9e823b000c588411380062792085c003104d03e600185cc81cb000c59a40e180062cea066c003105103260018af28187000c57040bb8006) (ReplayFast.packedGroup 6 0x3de42298c38801f00140098189011e1ee44bd8979191a300c376800f0f9e00ac0e283a717c64ae404982cb0ffa1f3c4768e7f041e2afc829853b1cda3db400580c5067d003e047800f000a004c0c487b912f6023c4bc8c0311ae0ad404d80d710064ae40738713262d039e3da80ed04ee0dfa04dd30f0fa2026a06bc01305d1026e325809b261e0b241f9940e811f054c009808f000a004c1be8d531e7a009c059c2650f9e05a40f4853103123c0c3dc897b12f223b460186ed17ee290440187ff0362383473885750ace002c42185ab11fa02cc23787011215031e38e8b0e8017002c21785dc818b1b4c06b40b982ba0ea2047c10b0f2101ae0a48ba28027001431980132186067c81c8c2d128a36e4038875f032a269a015caa90cc22132009c633002615140ba85a50cfa15f40358b5706f210dc00b80ed01ce091409782d9005603c410f82048057004c0358111005501ae00986330b4a15147ab801302ea16942a2867d000a18cc2be8a6d0686114c00b802b023e0454035808b08f6494c77e8cda80572f7c04540138c6600142dc8343046a05a400984610b0a52cc01581f10bc652ac038856f0a5a07e4496812f0472451a015c5b9002630d40268228802708d40b482650a620014047806f01ca02ec064809f0f9e1984009802b011a04ec17b828d06d60282015c63301fa009a009c08f019208d4132806f0cc21f3c04f800501760394089816903d202dc1aa8013011a0bdc1d983f31cfe02e4751899f133a269436a88cd11ae21242c9831b0716107445982e71edd004e047809f01ca001411a81690042099431985b9004e00ac143858508ba4504a1780130445023e11a81690c66046404782351e0600140b48265018e1ee44bc8c030dda0784062408f846a023c0b48633023103f60458005049203f4146c36d04f104662dc808b068601441b682f2811f08d4781816904ca18cc2dc8343000a031406387b912f2300c3e786610842023c04540c786a20e4c737408f804209240638135060e023c1fe8118846b18cc2dc83430f69088e38880a084332ccc9e6899f18ea45ca0fac15d17f1078600781e11c1a19843b2846719b606ba0f0c00f1ff620040edc3f3157d073e1ff81c68337410486240f58fa6009202bcc1905c900ae1de802b032a0f6c5a18056805750bc85a806b00ad00160028fc30c760acc0154093962a0fcc561402b800a00ac7e1863b072a02260288793011500ae07a802b000a3f0c1ec809301121ee44bc83991806074c1d28b3281eb00ac0028fc303a6117431d83d90762024c04482650b06079c13a87b912f2066c6018b3307e64c3c11a402b860200147e1863b07c20f7c0e9845d0b7200ac07a84570b0a35a43a9832b018e09240ff849a837f2ce41f98aca837b2ce48208af08337261442494a9083d041e13281cf0afd03d67e1863b07c20f7c22e85b9005614b422b82650da200843f584ed059a144404881e103d90016002830108b21ed2002c005285e0bac07a81f481ef0b4439b401381ee0b441b781db0336004c0de8dce81ef35cc42b4005800a041c86181bf01ee01420dfc107037e07d6180839a837f00140df8dbf0c7615ec2bb90c328020eaa0dfc8790ff2001486182d7037e041c04541bf8602347c0b480210492031c196820505560a340fa9160800b21c410c83a1072e0ad46df8459000a169c2c0845323860cdc10e8115178616749168477037e0b6a002c3971b7e0ad410c83a1000a024c04494011caa1ee44bc8c0304460e721d6cc19074f3fec3ff865115d10e5e10c8397074318cc2dc83a1104a15fc2c2914b08ba1d7c3fc421984320e9c6df94010c7615ec2bb83ab809a3f4a1d3c219072d0e9611a931103890e7e1cf86a6843318cc2dc88250742086402843a19b0240520e7c26503ce073c2be4223a6420fb4111439f8c9a194457b439da44608d2172caef256a4102111cb33038b2f9c8208ae8800b042c002409381120c04013869501260ec41ec8fc30fda1fac04681d308ba032415981c501f625146b4811d02de014c1ce816903d2088c05080b703ae039429d811302523abc17288e50d5a21fc28e858b08ce476a1cec9670b0507167e186950fda0acc05b81d3019211741ec808d0fd60f841ef83b1060201bc0e2811d0b7200ac412858522ca0cac06380a70492126a0e2c3f30fa24afc65840df8602037c00e4093804e0c0408381c507390076049801c873b0c04a1780f507370ccc1b380508733042c34a41c5838a1ed21cacfc307b236043ab846307c6160a10cc2191a090b5e116813f080237ec16b8e1884470d9c1ca41079d7a041c75c80f517f24fa43fc846307c502261a8808904464f641ca8d1e872f042c3fa4223844618ec159c0f305650d7e1b08aa28567117441e422381120c041a88fc310e20ccc19880f500e2088c9ec4089811204a41af80b7116203cc43885c105663f0c6df8d7c81130d44a508dbf06020e541cb80f500e2074c18094a11b7e0e541cb8675072602221cbc3330b0611747e143958a8a05a41c8839384760fe2044cd690111090640791e10f0609021c7c5a718690dfe229875a86f709946a942b78fe21fd415b81a105922e04a4a430f84fe068211ec541120a164a10dc21b047a0c3a1bbd2e7212e005c13982a303410d6613f82df212e0d621a0c7790681)) (q (ReplayFast.packedGroup 6 0x94073817d037a1ee44bc8c03033606bc33081da837b1d34378846908be115497884f905a105f60df81bc81cf01a4012811900ae1d34002829101fa04841d88fc301ce05f40c887b912f625e464688d7180606bc0f081e683d33cac42341e78f7225e46018d7921d907863b387fd13a60eec563419185221d3409080fd0de211a4957845525e2064407687b504e60af466c84891c9d05f63a68005252e36c438b827304b62b6a073cadf159606fc55a87b9015a25ec0be8d79191a235c1dd40698232015c18481070f9e07143b287b912f2300c7fd880107da00fc70d8c0d00da178202bc06900ae046403480250f7225e460193cb01ce497c56487291af1039e18080e70442031e123907a80d30df40b28b2d018e01a457740c782322cb4063929082cb001456e40c7818e0592090c52d08be04820e2c74d202636f473440ab82321d3406886f108d2117c22a91410bc20c444ba80aa80d314d43e787b90cc21c5c4bd89790d7623b460189e91abe200c6ad8068837b30640de41659b7603f208cc16502ea04620a8c35506a605420bfc17f038a1dec6c841c582fe08dc63d419f8a5612720bfc47b19b6313475d8d9116d105d62d6808b00a211ec1b88b590b31054e654808a8233054c0ba8119011a05fc00280511af2267c04f808b10fe0324061853304861c2c233858f01fe328c01680ba82ff067c0bac119038a00940ba92b91002267c63a8d0d011605fc0284175811605d46bc8496838b06e40454175933e31d4028871d02e906e63b281568233022c08c80c9038a079c0dc899f0176001406181e1013d06e60dc816483cf046404f808b01ca1c7c05f812882bb1d940ae41e1805a01420e9c28d0251071608c819f8eca03940aec7670142055e65a80508233059408c815d038a2bac0c487b912f2300c0dc412184ea13b208cc19f06fa05943b3876d0ede055c0e9871d15d62c5c299818902321ee43e7866112f625e435d88ed1806083c82080698242002c03441d3800a12d20e5c71f151d055e0cf8767038a055c58b41c58e3a067a0ddc0050385067e0b2800515e248840ae81890f7225e4601819f03733fec08c808a833f2bc43dc89790dda300c736808b0232083c0cf417582ea1ee20cfc6fb02320e241fa81bc8307099c5b4417f851a29f20bac35106c609e454141658706009a016cda3119a0a3405b80db06aa313c375802c82bb022c0abc0bf00a1034618183d91062034405541518252060c05b413f9d761fe46de8639043a27f208cc291023204fc151829b2026047c00b83dd02ba0a1476e873704ee0c42092c3d90249035e13380d704ee30e209fc77b0ef204d4151801682330a4409a9013023104d63bd8779002e058c0c682750e4e450a012c7d1004904be29a8604823f2dc41ba41198522046413a8277228201c4059815d216904665d0830a820f1d341ac829101fa0ddc13a914081fb0a443fc40f1996a3bc4170830681cf09cc68f40d7852a0a4413381a0818f354c1398309052225cc5fc87eb02ba0ea48a3829b1ae60632062c1f5064502f6a0895091f6d02ce1398164800b00142308123016602663a6809881670ca400240039686429c0014005800a022a052c7d3029a4f7a007c16f01921bec07d8087045e119c7054005800a003c039c09f01ca009c039871f0251026e1f78fb080430a3405b401384d61872002c08b000a004c0c48021001e010407d86fb014a27545848ac50fa60bdc1d9809b15d61ee429d864d12f625e4646890b0dda32f418e81ef20a63d9421885b710d102960078383000a004c0c480210136031c02087b912f625e464686ed0e3a03ec5658af11312414c54e8467048608ba04dc5450127032c2e581a301da205c24092748043026c6a981690a8a1ecc007801301260a1c010800508020c1409f9363250a1df48a08b8d0376121422e9097069e0d2426c823b1d7e04d204dc0271aa61514009800503121ee44bc86ed1e06003c07d8169161a40fc07f87b3013603ec200834f03fe37ec1d783dd180e0b5204dc1890f7225e437680fb20a6119c81f80ff106a092476340938eee0c12047c6a90d4e147c29080a4805707543018bec801f004c0b6808f000a004c00782650a8a00ac05d809f011a047406483f305ee08440e58ea3016e1b4c14680a0805709943e78f3d02d21ecc0c48f0301661ee4108897918061bb44018e7107da08ec828400f811e004c002800f0176027c046811d0fa20fcc01580930ca2200c4cf89a5119a21244c48f25025216d405b40938056169c002800f0176023c04683f30fa2027c15a81070afe033c0f3827f0126192c401899f119a262448a8129016e0d0c0bf4093856a3de422985a70afe041c0e982c90292489c05e878502ae32bc13e83448057001400780bb011e02341d983f30fa20bdc009811d013e05bc06482111cfe3b444ce80b711ae05440a4802b1d461b4c12d80a08057170415a810700920b2413f869319de06e4141400f800a004c047800f0056026c06287cf03121564049899f133a26944668c7511ae212468680d705ee0fcc1d98cbd24c2503418e838b05762f1ca5b886a81af2b1453987210e262a345528ac68127004c047800f0056026c3e788030ffe39fc95c87651952024a062c1891832213204dc64b0ca2203c80440938e262b1a015c00f056a) (ReplayFast.packedGroup 6 0xc4c3298aef1306212c4bc86ed0c9a40fc0158e8b10d9015e18080070092470407d87fb000a1bec0658ead015602e402b87b8817325ec4bc89830dda212c5868c0b11da02d63298aef016317fc2af85610c9a414c81f8ee71d1610a408240ab800a001c18080cb0092470456b8ad301561ee41a8836122362a3a055c00701f600144bc86ed20a6119c5a9803c8113049c8ec915280d3001c02491c11619012604480068037073405a8781080d001e034800702162464045800700d2042c48c8069000a006c0618007021605b407180d10176267c44080b10f9e1f44055808d0ef63bec0b180b901e2012205cc273107e0ae44b84049800e05b400d811d01a2267c43f80b100d2042c05580050192030c3e787d1011a128c07f8048816303444cf8da30036038c05d809f0df603bc00280c301ca001c08e816d016217fc7e08119016e2a9402840b181a2267c466801b01c6027c00280c3000e01a408580b101d602e2078c27b021e0a9a05cc0bb02da02341f9824a816303f406889a31096267c43f899d0036038c05d809f000a030c003811d00d205b4064905b0a66128c7bb80ff017202c41f98049011902c607f853311ae02ec0898049011a498474f8f5301621b542d740499df61de40b1815f0612373c02440b980d2006c003816d01e20fb41f9808d061202e2078c0070036001406186fb013e039408e80f102d903f6003801b023a05b4328816f023e038c00280c300d2042c075810681df01a4003810b0eca03bc07e40d1803601a407e8007021605b4068880718fa0fb404683090ffe1f3c055877b0ef2005c0b1936300930ea41d7827322821cb4156804881a301a407e801b000e0474085816d0c96194408f88010fa202ac04680d10269047e003801b023a05b4328806902160fcc075808c820f02ec04686dd016e2a9409d40e38df603f400d809f000a0394003811d00d2042c0b69085034a038c2fe8651020e268c425831f016e04640928aa5049904660618535023a19444ce88ed0baa04ac4cf8da31346212c43f89a102260324119812f0ca60e7c70686a90abe147c7a986ab0866063c2ef88bd07ea07ca083c007003604740b6810b00d2038c3288ffb18fa0324092808c81fb006c072800702ba05b2078c0a101923acc233870f0e3e021a055c7cf0fa202ac04640b9a026047c1ee80b8803701a4003810b1232006a077c74d0fe22f6c0cc87310e5e0aa45c080708037006c04540eb907e034616182ad2282387200dc069000e042c48c801a8157404c08f82c3107d006e055899f18ea1ee40288351003502ae068800702da06e46bc81bb015601a4085871d15d647fc5628ffb100e0c2407183ed03120b1407f834f04860142073cc5b1391038e84282c3055a3f0c70e40ab8156267c63a8d0d1506035e14680508157001458d8069000e06e405580d196aa0142055c16d1af22b2c56f810b05122bc43ff8807034a0fb40c48309058a03fc1a782430c5501a601380690156034406b87170e461ee454c80110311035e59287b90e3606240088a9c81a3022c034c38300d202ac3dc835103120c5461184ea815701a4003897918062c341c180ab0b7a001c085816d256a035c5644069870602ac00380d1133e31d403487b881af2f9c40182670c960adc15682c300e22fe4715820d04210346174816c8157001c0858383227e02ac3f98b5b228102ae003810b0706225489f85fd000a2fe41618add0a6a06243dc897b1816157c4c1884b12f2300c476816d0f9e2cb46ad8b0d0ca2111c354818f0d4d019e17b83b3136232f2032c2bf2819016629a8609279d007e0b182a30591001e08c800700b2039c013874d00ce007c032813a803f1d3403380d70fae007a033c01101a1016600381190faa019c05580e701c622e406894dd19f61c5c56380591561034607380d11a3e3aec09f817322a5038e055806701c649ca073c5ad135e03b401240e38156001c1808025018b1b2c06240d1876a08543ab845f22a503167828b248157019c0038119002202ac3a680d7003f11a4149801f25e211cc23b8db905a102ae078821881472b6c5588ff914fd019e05580a280cb07149708065245e354c158878c80cb1f5c083874d0b5a019c17589231b7a18e475d806480cf45041ee845f00ce0b549b140a3800e0c2401292a680ef0c2489283fd05e1009623d8cd92291007e3fc8d8d0de5001e08c8005000e0d4400f80690e9a05f403b806f01ca030c04680a1004a0fcc3b38801133e2334190813b01760bfc6d884690de202dc11284550b8e012c60693bf01c6050a03bc119003e001c034818902fa1d341a8801127b20ed403686370a5a117c8a984ed006612c49df834d04565182034c02703124a1c008d4a7044e33240ca8e2917f2004202bc351003639bc9ec91a5076a01b4606401f800e046400f874d0fae03440d38e6f06a602ea00fc027000e0464899830906a20f64051833306624f6407780eb044201dc100801f0189001e08c800500ae01bc07280c3019214cc034808d07e6009c0be80a10ece35e44cf899d134a233442480e7064202ec1d982f7000e211c74f8caf0532053c22840e78e9a023414880fd02420ec47e181e9017501a6055802700af046402b8b3900d2039c67d817d837a0642073c057166501a602b80ab1665015e08c805700d2))) (q (q (ReplayFast.packedGroup 6 0x238c6af8065071102260008019166e4aac1e492351319021658d8b390f7200b402892ab12f625e463a8c3f0012300c37680190e8e366c4f08acb079237fc03c820f24821ce43a283ed07ea00bc26a857504860c242778665069e005c3ff81170a0207aa005c00b067d00b60008b36805705ec3dc40218056055400080190056027c07080e50e760084061811d0c221f744c88da3017600b407d8fc1016e1c7c0e9402d800200ac06180e1013e0394010811d017601bc0ac8ecb0e3e02dc0948aa500d9008601580e500a2030c05d809f010a26440108047005a0322010c001119a368c07080210c0e14d406d8b9d0dd61592042c00104b20382041c0191b4d012600c8535009100ae00080190056020c58f91fd18822aba041c1890002015401580830f721c744bd9367187e094a041c71d156900ae0e18083155e06240008019163e00ac6b1856c80571ee4000801916362c7c4ea897b12f231d461f8c0300f200ac1e789a90c8e05d45be8aea8107022c0e0818900aa01441e4828d00321c7454180db131a1ba460f405580020152036c001003201bc08e80e102de0214064406782a2009a02fc019199d016600c83d10c3603741d1405780321ee44bc86ed180606c427e404d852a099c68a4047852a060a01bc001166100ae0008019163e28245b540198002006200ec0c90a76047476a80c28037099c789401384ce09ec18782c902c6005a008c7231519001e55385331551001629a8e208003001400d80c3003a1b7c0038001008203ec3ea80e5005604742ff804d0e9a019c036808d0fa60bdc1d9808911c6248449f89610022011c14f829700260d441a98355034e02dc2da80c902de1aa40e48413006e4532009c2ed023a03ec2ff851f011a015c1d982f70fa6028429a8f59013610742128083108e03541f680b71192004c36d88ba808f006c07287d5000a001c000801d0dbe00ac026874d00ce0474036808911c6248449f896100220bb407d80c30bfe147c020808d00ae0284023835306aa069c05b85b5019205bc02c90530d5223bc47884130ab610d413686ff10c9016600d80070002010400280fb018600ac08e804d00ce0284036808d0112238c490893f0faa007436f874d12c2004402f82f70fa617fc29a80c902de414c27a844d0dfa229a023c2ed0bfe147c02b83b305ee14d47ac809b083a109406d80d507da02dc009826f0416216c42340138226011c21380ed00260324892833c802714d475a8ee6802303ec02080c3023a023400883b305ee1f4c2ff80e50a6a044c02c86b50a42134c26484cf1dce1a9c2af81c903ae03243258913016e33fc0888be911d6176c0a481010e62004c40b40598186047404682f70fa602842ff80e5022601641a98355034e02dc049808f0b6a05ba02cc11d0bfe0ecc17b853502263d6404d80db011e02dc38c816f0b6a04a2008c3b30bfe075402c80dd02960042049c0a1023a0394173876b0f4616d429080c902b61bf48294089800e0004020801b00560474026806d011a0ecc07d87d3003a1d3400280c30bfe14d46058c8d11da157c7e08445016e21444f384a109b2081c2ea884702de0d4c1b281a680db00743a680070612100470d806d07ba3032036c30917520274942807480af194c0528be9127900ae003801b00550136013801b8002001c0c4804d0f7225ec605801b003a03ec02b85350bfe157c2228099165a1c5c00d8b2280af001400d81aa809b006c0da8007128a015c00380fb0a6a0004020881b003a25cc56482f723620ec407a801b03121ee47fc897b12f2302c64688d712161bb402c8bc506360c7405281ef01aa01341f683ef1c2e20543258b2315de185c5e04057800e25140b2401b80ce001c13880fb000206243dc897b1816015c29a8983109625e437688ed0df602d4033801b1619019e00e8001000e1d343bb83171ea1015e002806715ba015c0034067800e0004002801b15ae06243dc89790dda03ec3fd8ead15a619342c584671ba61c1a00dc01b000d013646b838d029a0e2c64687b9130a212420f841d03b20aec44988af00cd00760458007003a01340028001008203ec08e80c30bfe09c4064816f1a0e035c05b404d8116000400e8189000e010407d80050df601b4026808916121ee414e897b12f2260c06d8c0b11da1bb44258a7d0ca602c45758aa51cbd022600393450eee055a026c005003a013456c406d8ff614c40498eac809b00140008189000e2b7c3dc89790dda2b5c07d8add009a08bc233905315a6015e0d185cb1be1013612181ca80933bdc399890a80572514013401d800e006c0454001800e00040248301019600ac3a6801c8023368c0c24001800e000400280c3002203ec08e85ff009214d4061816f21de04748d28c0d00da0ed405b80f9009a0b742228fd2806f368c43f80368057000401340118002001c013881b0d11000600380fb000a01248e0830100221d343da80df05a600ac029803306420f64000822c80a7529c11380a9018100ae06f83010eee014c26f8b9907b2144471186928023015c0088007009200ac8e080fb12f6302c0b28535161a17fc2b0855f019e11140448ebb1a3d01a61b381e28057015c0158011860201243dc8351184600449ec909b076a1d5c084402b800a001c07d87fb1d5a0594034897b181617fc2b089831096) (ReplayFast.packedGroup 6 0x6c07280a102aa000c0e1833c8037006c6894013852a070400980b31bda087c728401b82ea062400d81a9003a1ee40d4803912f625e463a8c3f01ea1c5c4ec8adb15da04fc0cc403980061a7459289e115be488457883c901d61ee46bb813501e225ec4bc898518ea186c6468c031092193c0a981570053059414f855b173a359a00ec01d0d961ee4127801d0036008436f800312f630fc646800901ea1c5c4ec8adb158e0f2409f810700ee028c26d8a7f05f2227410b8b9c803b1ee400d8adf13c2008436f800312f630fc6468107061a094c076804d0c320644541401b818a000c0c481c30015000e0b6800301ca02843b3811d02aa02e40ac80bb003a030c0368ecb0c2202dc0a4864b0ca2006a00ec0e501421d9c08e80b902b202ec00e8355016e04e40e9825c803b047405080bb02f6023461b80e50ece047405c8159017603240b78cd304ba26744d189a503a630fc4258849016e1e7c076400382da000c0ba806102da000c0ba81890f7225e46018029003a043c1f6897b187e002c01c81b50cae053408180ed0612183c6b64039800605b40ba8109085a00740c4800b0f7225e4601810f07da195c0a681350612059c2fe85ec80070424001816d02ea06243dc897b18163a340d481890f7225ec61f87170071000e08481210312002c0fd81e5032e000a090c189071e002a084c0c50312002c0b685b5004605d4030c1890f7225e4601802903121ee44bc8c03003a06d409a8cd30c22326a01ccb0f20362b7a00ec01d15e100a655689d319a62aa200ec1890f7225ec61f80f512f2300c57489c904ae05440ad8108801b030c064853b023a02e400680091c7a248449f8038801b05bc06480c30a6a02e408e8601022640f400e8613173e00348c3823f124224fc26383870856048417c8202801b1d043a1806111ee11340068429118200a20eac08d120e00d20e0c267052a0a3c0e0835c834309dc0d041d38bfa18041328f7e82670bdc1df8132839f06cc56541cd8e4602220e5c47b19b2158c1934109821215d4a1084d4836f14d40db411981ea04fc08c84d4838b06cc563401f803e0d5c00b41c38b7230d20e0c267069506fe16f80708197181c048898b11d6032a055c0ab0e2e00b20dec23b04c106ee60d8c3f204202b20dcc005019202645548a7715a606de3038d2e836332d45a9836d1b863912056c0ad154d04f609e87b912f2300c65a87651ac203420d7cc1d04a9069e0be8ae4834b05f456d41a3861219f408b83ff0ec63aea0cdc7b9180a037a09ec13d015106660a7864e83230b0414f8b9c831f4d8c13941858aa2005c15181dd021a073a0c1c0a900de2aec0d98ad081c702e4004899d11c60efc17b811300b21a6c1f98d790106107c0718773070901b603680c282fb181c09a40ad815a002455e417b817200244ce817a801f05f407d800b023a027c05c802101ca20144c8887f00a204dc0458241001e009a0bec00b013e02ec05c80e504b2262c601871f025205540378021046205bc36080de82f702e400483f31cfe238c78d81388033006411e400180020bf20bcc01905e905d6000817880fb000403e4031800200c2031c00100c5013e000804e8263000409841038032040a0b9c01916f9059e0008e9082cb006429c4029803200a20b0c001089d0576000911882b700646da41578032355a0a9c0191abd054600c8d5a829f00644f4414d803206ba0a5c0011a010526000816682870004950413f803226a209ac019188104ce00c83a2825f0004324412b800225ba093c00124c90496000941c82430064772411f803234e208cc019081d0446000916a821f0064918410b800248fa084c0191fe1041e00c8464820b0064874410180322fda07ec01921bd03e600c908081eb00641e740f180322632077c019025503b600c8b6a81d700644df40e3803231b2070c0191175037e00c87fe81a3006440040cd800204ca065c0190bb1030600c85d48173000407040b580022ae2058c001019902b60008ae28157000459440a980022cfa04cc00115e9024e00083e8812300643ee408f80321f7a044c0011541011e0008ace8017002c045402b88024954808400b8056002c044808f0f72000458f804112f600240238ac4811f058458d4089963200ae38e802a808f0004167840505f900ae00580fb005a011c5878da9161e278407d8a090e8a1b843bb815300562bc2023c00100a2002c07d8021165a1ddc7f682cf05fa1c1c3408091036e11d40f682d11385002e023895f0042026400580a9161208c457581b91c59002e04480990016011c9558021012602a40478ac5001202b44ce80aa811f00841458265011d02b604c8d55255502ae00c828b04ca1ce43c78801010a4ae2054c71d008d024e19d80468017006402386fb0042024c04c871d13aa2c241188aeb075a1dbc3b687b9183225ec4bc864111da1bb400c8be70ca214ec00590528127011c01085b901321c74049923d13aa011c9558aeb0f72027600c866112f625e461f8c031b360f3c3ef8b7d06b60942049c54501250266000924f008d024e0fb847b0b3102260b0804796720144010804700022c3c59b823115e21b047164085803e01961a08338808f0084042828b00a2099495586fb008e2bc40448065011f007c16740658002006459b8acb037e00240568d7918da)) (q (ReplayFast.packedGroup 6 0x6600c8002802f000c000800700de02c4692802680170004001800700e601ba003c00101ca02e40ac80bb00061fec003800b001e04a409d82ef0246030c036801b133a269461f884901da0c3480684250e72009c1f681c900ca0a8c00b401b800202e40ac80070ff6000c005800f024601b434e80c301ca04a4177813b019202ec089815302e605442ba81191322262c4cb8da311d62124806842507da072400d86610c0e32cc0b880ee8037000418480030036037c3258027002f0c2400b8efb02c6071c9b183af008609cc39684550eb5006e0008765105e005e6f688211cba0a3c139801e801f000c00080c901ca02ec08980b9196a1d94007808d002e030c2998023124221fc61f899f023200e200bc001000632d43b2800f011a0c241218b531b860d3c07f80c9008a0dea007c001017602e400488ac8017000400380e5001e04dc028800b011a000407280bb0172027c12c898b180600842dc80c90ff6033400186fb051a021c00b83ed02be0ffc820829b0a561b3a00bc00302d60a34010816707ca0ea41d78fb90262025415285852216098a005c00101ca02ec05c809f04b2265c424873b07e6005c7b540078002000c00381290016023418480248017000407280bb01720024949400796aa000a000c1890002010455d8ab5016a26f400192ab02462a9c0058aa9000e1ee44bd8979020a30fc60181070027054402b400b8002000c55a872316aa2a2a000c003001600b43918089002602a41638001006d004e005802d0e4602240098189003a02643dc89790dda300c0a180030046006a00cc3090031008e1848cb504862d4c6e184671a150076005802d00061c8c5aa80888037000c02381270d8235e200bc7972019002e00180170026002c0148309034e006620080310eee019a005c0170016004c00e83c903121c8c01480190f7200fc4dc809c8033000c65a81b10eca33740dc400b8312002c001801900361c8c014802304e22a8a014c1890792005c00981ba8037006400980170312002c00187fb0e46006c0118a8f05f606dc5374023996a2d4c6e18ef08033004c00e801781f6005c0c081890026006400b87b918ea25e4011872300522a444dc8645029e04143274017802e0c2400c80fb000632d41218b531b860d3c1f28135075e17f42438307204a1cb40c640298032004c0118723002e0f240c4800315a62a3c65a8b530eca370c716813501e217f439c802880470f240c489e115be2bc43dc8645081a04d4078897b12f2261463a861b191a300c0a7884900f2020c01140178026006407d81890006060c00b872323e232d43b2828d0056005c0c481770f7204140d98645033631d44e086690c9d00ae056899d27a100a656e8ad700ca02140b1818e8047193c1fa8028803303ec133801300321c8c6a9801b831247ec001800b154a04f200cc2671aa6005e0c481ce80270624005800d8246000e00181a901f6006c05c80e501420134064853b00c2004c1a8835306aa04a405b8019011a0bdc02e809f0096008c7f180c3061a26446d1800d109e171c0a280170cfe1ae484f4017a50a1a1440b80171822067a00cc401061200ac1a48063021a4a12009c00300c2006c02680c90142039405c81a901f60cf4388801301860c343038019132202346d18401061232cc006814b00ce02dc942836d021a07746fe401380360284072833d0116070c00940679042018a00cc00301f6006c05c8607009a03240d4830d1322368c65989971092262c5f4887f0a760284072815902260bdc09980a5013605e406a86d90db6006430b85ab0e9221d478440618036009a02ec6d31b5603844c54013800603ec00d80b903520474007860100260752026c01b0142039405c8003035203ec02e802101860c344c88da3119a013433d80fb0172181c29a833d065e02dc5ce80db172d017600d8003009a009c33d88a1022e151434281fc809b006c00180b119fe009a00dc0ab0036000c0d480fb034a000c07d81a90e2e00760be8ade803702ac00181a90312002c00981c50e2e000c0d481890016073c009c3090062100407d8d691aa605a4182892326c61df4097818b05a206fa001c01b00de0394050876702aa02ec001801306a20d4c1aa8129016e007402680c90096171c609814500ba262c6018d7901a202341f683090296051c0ef8071044a09a404a90fa80bb02e4061815914b6039405d8113011e046439c802700722674004808d06b206146538074809b006c05d801300ce000a009c01b00de0394050876701721c440aa81590176044c001869d019a007406180e3011a0c2400980c90e320cf402689911326262c4cb8da3119a258c601884902a2415c068817300720fb42ad814b1126243c03084c300ba186465980b703b2012c1b685c7084a051c17181df143209a2030c52300c21d0c17687a280c3226c26a8e7b01ba1a2a026c01b00de000c34e80a10176030c071808d01ca1d9c05c815914b60554089808f01ea04fc08c8739004e1e743cd803906b24d6c4d189a509422124806864708da19a4282403982a2415c0b9857480270c2406180e50ece02e405d80131322262c4668c0301be034432583ed067a44942d680b703462e7436782070a56005c14091d70b3611cc9af81148027030c05c80bb04a60c3401385fd052a099c0d08012803b) (ReplayFast.packedGroup 6 0xa001c0008009080200a2000c0010006002c064800d0a7601bc33080090046003c06180110e721d3c0ce80cb003a0fb40354011801e00340048d5300160b4c0038009005e008c378896d08be11541ff801d0101003e00381230045003600380090022008a005c0070012005c011800d22910026003802300120004046800b0002000c003806f0046048c01a817f0186181c0c980c88017000404680030002001c08e806f0046048c01a80c30ca20ee4096806d131632a4601876518f9001e000800701420554007833c800f000407240058002009a001c0b90003000c0028007005a015439180890056004c00c803109d2000400f4007800a006c019803727b21ee44bd8c0b187e002c07d80068017181c0058090800f00cc01080250006005c0038273002a031a01bc037003600f201bc021024600ce00d80508003007422a803302560002019c00300260084015801909d2007c00b804704360102018c1230041006e00d802080531ddc00b8821009d00960018011800e09cc006c249007100160018017000a00b402a8723001a0222002c025000a000c00b801101ae00a402480450076003c27286ef042646140198dc30a2d00a6012800301ae376c02640258062022a006c00d008d001601280b1000600a401b82fb00a605b400281ad0e4600fc2068ade80770ffc01d4037851a0092014c029000601440218d52804b0094058800300a600dc018c04b0061014e2008f711aca00ec882403782da00dc01292e92a2610343e040378052022a012c037004a022a000c0bd00010136192800080971a640004049a16e0002023d11b00010116454800080870e44000404181d2000201dc25f000100e64b28000803f49fc000401da126000200ccb4d0001005e1818000802b08840004013844e0002008c369000100361b98000800b00645484003800200141a8800327b20c040218227294e3324088819501260abc0de80530f69000e0018001007603ec0028351008600e400e83010026007c30380410022005c00a800d0772264402f8da3019e0ccc08580091f0a11140b0403b808e0114002803927b2010c01d801f008200741af82fb227214cc39183f3009203f430380351535012654d90410069011e01c8010808b001401c8043002e0102021c03900a101061b08a9c8077001401c93d9002700a4000800500724f64079830106a2263c17980128073000487780050072006c1b1904280730a3401bc0010d32022a019c52908f2117c109402180460084018c031002f005c8cc4031802e2c92012c3190001008e028802180360004877808a803f0d84547401d86c2022200cca95081a2a3a009c00527b200648984005800200cc002802d21de0732006c0230121002e39c8024800b00340198123000a03ec04b8009800203ec3bb81d11c4e1c2438380a708f211d407b4005801a00cc091801d0f7225e4601800512f630fc5998c0b0012352c56e861b002639fc5779219020219ac005401d800a0034019847b1952455469b8519039500160068033024600dc00e80050f7225ec4bc8c3f1806008404887390de21114018401d801a00cc01b812300360bec00e8723003d00de00680350065004e006803302462b440098aca806b00040038273049208843848e2f11a9004e55e8abf242e0414009401180222b2a019c00d00360142018c7b912f6302c61f855f26720ee455e40238c0e400a010c60715ca2af47af8ad2803702fc000400d8156022c00d800d01f61fec011801d00423ab43dc897b181630fc47680090062181c693855f204204fc6a5812527f6024406c80d3088a1ce415084dd09b621444478049094241f41c0807e8063006c0d5402180020034011808b00d2008200ecacb15be00745414021801a006c01080fa80470004045801b001a03ec08d869900461ee44bd8985181630fc4248035000203ec1808369006200cc81083b1007500ce000830101f62b745478d8f07721ed48f4873905a60fb40198346806b302c00480af15bd00c60008abd157e181c81090ad19c1008e011800c8037022c00d81c30d9600040458e491649006e0558001001a03ec04581b50f7225ec61f8bd90762332400d402b98a60002014c8590001009629a90d6804705040004021803e1c6c5638adb030e1ee200fca6f151e2a3400ec6072302343200dc00d01f6006c3dc871b12f62a545468c3f2181006e00680fb183a01f200cc00106d20c04458887101e608840ae909b02d2160c22d93be801b02ac0068d12801f43bc000400d801a003c4ec8ac7164a19043dc400f80020034045805b077239240d58607035d0036689808b003227645639317164a003c975800d15da0cd456d87b90a6625ec4bc811f0202015c61f8c0300f60f0a00cc08b002f000438d871721de2a72007cac7262e2c2c1dc843f01f23c3a006c267000d002e59683c315b9002607389c4800f347c00040038626000600180010176001c004835302520d5439e80b68013000405d800706a604a40018355016e2a94007806e800f0004003806f01f6039405c81590176044c001800b0032023417b800911c609c404d80c90a76003406190210c0e01641f3898b026600d405b8be911d6035439e80a502520bbc1048425002e1a740ec88930ab6164432f84a50181)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1.H2 := by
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z275 := (m.upC 5 1 [1, 21] (by decide))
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
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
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
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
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
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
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
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z967 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1029 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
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
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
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
  have Z1110 := (m.sepC 22 (by decide))
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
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
  have Z1163 := (m.sepC 23 (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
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
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1438 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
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
  have Z1588 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1598 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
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
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1719 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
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
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1853 := (m.upC 36 0 [37, 38, 32] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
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
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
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
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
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
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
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
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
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
  intro h32 h44 h52 h53 h58 h59 h64 h91 h100 h113 h120 h122 h123 h125
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u113 := negOk (f:=f) (i:=113) (fun eq => h113 ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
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
  have u36 := (R u100 Z1799 100)
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2471401 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z3233 u59 59) u64 64),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z832 65),Z3948,(R u65 Z832 65),(R u65 Z832 65)⟩,(R u91 Z1573 91),Z2332⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3434,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1041,(R Z4027 u53 53),Z1041,Z1041⟩,Z1786,Z2418⟩,⟨⟨Z478,Z3661,Z478,Z478⟩,⟨(R u121 (R u91 Z1246 91) 121),(R Z4136 u120 120),(R u121 (R u91 Z1246 91) 121),(R u121 (R u91 Z1246 91) 121)⟩,(R u7 Z1977 7),Z2606⟩,⟨⟨(R u6 Z651 6),Z3862,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1434,(R Z2167 u122 122),Z2849⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z3311 u120 120),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z880,(R Z3970 u53 53),Z880,Z880⟩,(R (R u32 Z1611 32) u64 64),Z2357⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3500,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u6 Z1077 6),Z4046,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1852,Z2439⟩,⟨⟨Z533,Z3718,Z533,Z533⟩,⟨(R Z1294 u58 58),Z4152,(R Z1294 u58 58),(R Z1294 u58 58)⟩,Z2025,(R u52 Z2662 52)⟩,⟨⟨(R u7 Z691 7),Z3884,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1466,(R Z2221 u123 123),(R u52 Z2878 52)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3331,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z931,Z3988,Z931,Z931⟩,(R u65 Z1684 65),Z2377⟩,⟨⟨(R u65 Z403 65),Z3538,(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R u7 Z1122 7),Z4081,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R Z1904 u69 69),Z2478⟩,⟨⟨Z576,Z3760,Z576,Z576⟩,(R u91 Z1356 91),(R u57 Z2081 57),Z2767⟩,⟨⟨(R u71 Z729 71),Z3911,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1490,(R u100 Z2264 100),(R (R Z3101 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3385,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R Z999 u116 116),(R Z4008 u120 120),(R Z999 u116 116),(R Z999 u116 116)⟩,(R u100 Z1733 100),Z2394⟩,⟨⟨Z443,Z3614,Z443,Z443⟩,⟨(R u71 Z1156 71),Z4120,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u70 Z1944 70),(R u52 Z2542 52)⟩,⟨⟨Z619,Z3827,Z619,Z619⟩,(R u32 Z1393 32),(R (R Z2140 u44 44) u58 58),(R Z2803 u120 120)⟩,⟨⟨(R Z786 u96 96),(R Z3931 u120 120),(R Z786 u96 96),(R Z786 u96 96)⟩,Z1526,Z2304,(R (R Z3181 u58 58) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3245,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z847,Z3958,Z847,Z847⟩,(R u91 Z1579 91),Z2336⟩,⟨⟨(R u71 Z308 71),Z3441,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R Z1051 u69 69),Z4031,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R u100 Z1827 100),Z2422⟩,⟨⟨(R u91 Z503 91),Z3670,(R u91 Z503 91),(R u91 Z503 91)⟩,⟨(R u121 (R u91 Z1255 91) 121),Z4140,(R u121 (R u91 Z1255 91) 121),(R u121 (R u91 Z1255 91) 121)⟩,(R u71 Z1991 71),(R (R (R Z2642 u113 113) u116 116) u123 123)⟩,⟨⟨(R u70 Z664 70),Z3868,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1445,Z2183,(R Z2855 u120 120)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R (R Z3316 u96 96) u120 120),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z889,Z3974,Z889,Z889⟩,(R u1 Z1644 1),Z2361⟩,⟨⟨Z368,Z3509,Z368,Z368⟩,⟨(R u70 Z1091 70),Z4053,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1879,(R (R Z2458 u44 44) u64 64)⟩,⟨⟨(R Z553 u44 44),Z3724,(R Z553 u44 44),(R Z553 u44 44)⟩,⟨Z1306,Z4156,Z1306,Z1306⟩,Z2039,Z2730⟩,⟨⟨(R u7 Z700 7),Z3896,(R u7 Z700 7),(R u7 Z700 7)⟩,(R Z1477 u125 125),Z2252,(R u57 Z2925 57)⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3339,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R u91 Z939 91),Z3996,(R u91 Z939 91),(R u91 Z939 91)⟩,Z1701,Z2381⟩,⟨⟨(R u65 Z411 65),Z3563,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u7 Z1129 7),(R Z4085 u53 53),(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R u6 Z1915 6),Z2483⟩,⟨⟨Z580,Z3767,Z580,Z580⟩,(R (R u91 Z1371 91) u123 123),(R u121 Z2098 121),(R Z2776 u53 53)⟩,⟨⟨Z739,Z3919,Z739,Z739⟩,(R u32 Z1494 32),Z2268,(R u57 Z3106 57)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3408,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R Z1003 u116 116),Z4012,(R Z1003 u116 116),(R Z1003 u116 116)⟩,Z1757,Z2399⟩,⟨⟨Z453,Z3619,Z453,Z453⟩,⟨(R u32 Z1174 32),Z4124,(R u32 Z1174 32),(R u32 Z1174 32)⟩,(R u70 Z1950 70),(R u52 Z2554 52)⟩,⟨⟨(R Z628 u69 69),Z3832,(R Z628 u69 69),(R Z628 u69 69)⟩,(R u91 Z1404 91),Z2144,Z2812⟩,⟨⟨Z792,Z3935,Z792,Z792⟩,(R Z1531 u96 96),Z2311,Z3198⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z3258 u123 123) u125 125),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z858,Z3962,Z858,Z858⟩,(R u32 Z1590 32),Z2341⟩,⟨⟨(R u71 Z312 71),Z3454,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u6 Z1060 6),Z4038,(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R u100 Z1840 100),Z2429⟩,⟨⟨(R u91 Z510 91),Z3696,(R u91 Z510 91),(R u91 Z510 91)⟩,⟨(R u121 Z1261 121),Z4144,(R u121 Z1261 121),(R u121 Z1261 121)⟩,(R u71 Z1999 71),(R u52 Z2648 52)⟩,⟨⟨(R u70 Z673 70),Z3876,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1453,(R (R Z2195 u44 44) u59 59),Z2862⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3320,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z897,Z3978,Z897,Z897⟩,(R u1 Z1656 1),Z2366⟩,⟨⟨(R u1 Z379 1),Z3519,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u70 Z1099 70),Z4057,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1884,Z2462⟩,⟨⟨Z557,Z3739,Z557,Z557⟩,⟨(R Z1317 u122 122),(R Z4160 u53 53),(R Z1317 u122 122),(R Z1317 u122 122)⟩,Z2064,(R (R Z2748 u113 113) u125 125)⟩,⟨⟨(R u7 Z706 7),Z3901,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1481,Z2256,(R (R (R u57 Z2929 57) u58 58) u59 59)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3372,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R u52 Z958 52),Z4000,(R u52 Z958 52),(R u52 Z958 52)⟩,(R u100 Z1720 100),Z2385⟩,⟨⟨Z424,Z3569,Z424,Z424⟩,⟨(R u71 Z1142 71),Z4089,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R u6 Z1923 6),Z2487⟩,⟨⟨(R Z601 u5 5),Z3780,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1375,(R u121 Z2106 121),Z2786⟩,⟨⟨(R u32 Z751 32),Z3923,(R u32 Z751 32),(R u32 Z751 32)⟩,Z1500,Z2280,(R u57 Z3118 57)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3417,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R (R Z1027 u5 5) u53 53),Z4016,(R (R Z1027 u5 5) u53 53),(R (R Z1027 u5 5) u53 53)⟩,(R u100 Z1773 100),Z2409⟩,⟨⟨Z460,Z3633,Z460,Z460⟩,⟨Z1186,(R Z4128 u120 120),Z1186,Z1186⟩,(R u7 Z1962 7),(R (R (R Z2588 u113 113) u116 116) u122 122)⟩,⟨⟨(R u6 Z635 6),Z3839,(R u6 Z635 6),(R u6 Z635 6)⟩,(R u91 Z1411 91),Z2150,Z2823⟩,⟨⟨(R u1 Z804 1),Z3940,(R u1 Z804 1),(R u1 Z804 1)⟩,(R u32 Z1537 32),Z2320,(R (R Z3205 u122 122) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3291,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z873,Z3966,Z873,Z873⟩,(R u32 Z1599 32),Z2346⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3488,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u6 Z1069 6),Z4042,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R (R u100 Z1848 100) u116 116),Z2433⟩,⟨⟨Z522,Z3712,Z522,Z522⟩,⟨Z1286,(R Z4148 u53 53),Z1286,Z1286⟩,(R u71 Z2004 71),(R u52 Z2654 52)⟩,⟨⟨(R u70 Z679 70),Z3880,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1459,Z2214,Z2869⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3324,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z925,Z3982,Z925,Z925⟩,(R u65 Z1673 65),Z2371⟩,⟨⟨Z391,Z3528,Z391,Z391⟩,⟨Z1110,Z4061,Z1110,Z1110⟩,Z1892,Z2469⟩,⟨⟨Z567,Z3756,Z567,Z567⟩,⟨(R Z1321 u122 122),(R Z4164 u120 120),(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u57 Z2074 57),Z2753⟩,⟨⟨(R u71 Z721 71),Z3905,(R u71 Z721 71),(R u71 Z721 71)⟩,(R u32 Z1485 32),(R u100 Z2260 100),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u6 Z260 6),Z3378,(R u6 Z260 6),(R u6 Z260 6)⟩,⟨Z979,Z4004,Z979,Z979⟩,Z1725,Z2389⟩,⟨⟨Z434,Z3593,Z434,Z434⟩,⟨(R u71 Z1150 71),Z4116,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R u70 Z1935 70),(R u57 Z2502 57)⟩,⟨⟨Z612,Z3817,Z612,Z612⟩,Z1389,Z2117,Z2797⟩,⟨⟨Z761,Z3927,Z761,Z761⟩,Z1514,Z2299,Z3168⟩⟩,⟨⟨⟨(R u7 Z293 7),Z3427,(R u7 Z293 7),(R u7 Z293 7)⟩,⟨Z1034,Z4023,Z1034,Z1034⟩,(R u100 Z1778 100),Z2413⟩,⟨⟨Z469,Z3642,Z469,Z469⟩,⟨(R u57 Z1225 57),Z4132,(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R u7 Z1971 7),(R (R Z2593 u116 116) u122 122)⟩,⟨⟨(R u6 Z644 6),Z3858,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1421,Z2158,Z2844⟩,⟨⟨(R u65 Z821 65),Z3944,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1549,(R Z2327 u125 125),(R (R Z3209 u122 122) u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z3234 u59 59) u64 64),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z835 65),Z3951,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1575,Z2333⟩,⟨⟨(R u71 Z301 71),Z3436,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1043,(R Z4028 u120 120),Z1043,Z1043⟩,Z1789,Z2419⟩,⟨⟨Z481,Z3663,Z481,Z481⟩,⟨(R u121 Z1249 121),Z4137,(R u121 Z1249 121),(R u121 Z1249 121)⟩,(R u7 Z1978 7),(R Z2620 u59 59)⟩,⟨⟨(R u6 Z653 6),Z3863,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1438,(R Z2168 u122 122),Z2850⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R Z3312 u96 96) u120 120),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z882,(R Z3971 u120 120),Z882,Z882⟩,(R (R u32 Z1612 32) u64 64),Z2358⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3501,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1079,Z4047,Z1079,Z1079⟩,Z1853,Z2444⟩,⟨⟨(R Z550 u44 44),Z3719,(R Z550 u44 44),(R Z550 u44 44)⟩,⟨(R Z1295 u58 58),(R Z4153 u53 53),(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R Z2033 u36 36),(R u52 Z2665 52)⟩,⟨⟨(R u7 Z694 7),Z3885,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1468,(R Z2222 u123 123),(R Z2883 u64 64)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3333,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u91 Z933 91),Z3993,(R u91 Z933 91),(R u91 Z933 91)⟩,(R Z1687 u113 113),Z2378⟩,⟨⟨(R u65 Z405 65),Z3540,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u7 Z1124 7),Z4082,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1905,Z2480⟩,⟨⟨Z577,Z3762,Z577,Z577⟩,(R u91 Z1362 91),(R u57 Z2083 57),Z2768⟩,⟨⟨(R u71 Z730 71),Z3912,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1491,Z2265,(R (R (R Z3102 u116 116) u122 122) u123 123)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3386,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R Z1000 u116 116),Z4009,(R Z1000 u116 116),(R Z1000 u116 116)⟩,Z1736,Z2395⟩,⟨⟨Z448,Z3615,Z448,Z448⟩,⟨Z1163,Z4121,Z1163,Z1163⟩,(R u70 Z1946 70),Z2547⟩,⟨⟨Z622,Z3829,Z622,Z622⟩,(R u32 Z1394 32),(R (R Z2141 u44 44) u58 58),(R Z2805 u120 120)⟩,⟨⟨(R Z789 u96 96),(R Z3932 u120 120),(R Z789 u96 96),(R Z789 u96 96)⟩,(R Z1528 u96 96),Z2306,(R Z3182 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3246,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z850,Z3959,Z850,Z850⟩,(R Z1584 u96 96),Z2337⟩,⟨⟨(R u71 Z309 71),Z3443,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R Z1053 u69 69),Z4032,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R u100 Z1829 100),Z2424⟩,⟨⟨Z504,Z3672,Z504,Z504⟩,⟨(R u121 (R u91 Z1257 91) 121),Z4141,(R u121 (R u91 Z1257 91) 121),(R u121 (R u91 Z1257 91) 121)⟩,(R u71 Z1993 71),(R (R (R Z2644 u113 113) u116 116) u123 123)⟩,⟨⟨(R u70 Z667 70),Z3873,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1450,(R (R Z2191 u44 44) u59 59),(R Z2856 u120 120)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3317,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z892,Z3975,Z892,Z892⟩,(R u1 Z1647 1),Z2362⟩,⟨⟨(R u1 Z370 1),Z3510,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u70 Z1093 70),Z4054,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1880,(R Z2459 u64 64)⟩,⟨⟨Z554,Z3733,Z554,Z554⟩,⟨Z1307,Z4157,Z1307,Z1307⟩,(R u100 Z2042 100),Z2736⟩,⟨⟨(R u7 Z701 7),Z3897,(R u7 Z701 7),(R u7 Z701 7)⟩,(R Z1478 u125 125),Z2253,(R u57 Z2926 57)⟩⟩,⟨⟨⟨(R u100 Z187 100),Z3341,(R u100 Z187 100),(R u100 Z187 100)⟩,⟨(R u91 Z942 91),Z3997,(R u91 Z942 91),(R u91 Z942 91)⟩,Z1710,Z2382⟩,⟨⟨(R u65 Z412 65),Z3564,(R u65 Z412 65),(R u65 Z412 65)⟩,⟨(R u7 Z1130 7),(R Z4086 u120 120),(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R u6 Z1918 6),Z2484⟩,⟨⟨Z590,Z3773,Z590,Z590⟩,(R (R u91 Z1372 91) u123 123),(R u121 Z2100 121),(R Z2778 u53 53)⟩,⟨⟨(R u32 Z745 32),Z3920,(R u32 Z745 32),(R u32 Z745 32)⟩,(R u32 Z1496 32),(R u100 Z2269 100),(R u57 Z3111 57)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3412,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1004,Z4013,Z1004,Z1004⟩,Z1760,Z2401⟩,⟨⟨Z454,Z3620,Z454,Z454⟩,⟨Z1176,Z4125,Z1176,Z1176⟩,(R u70 Z1951 70),(R u52 Z2557 52)⟩,⟨⟨(R Z631 u69 69),Z3833,(R Z631 u69 69),(R Z631 u69 69)⟩,(R u91 Z1405 91),Z2145,Z2813⟩,⟨⟨(R u1 Z798 1),Z3936,(R u1 Z798 1),(R u1 Z798 1)⟩,(R Z1533 u96 96),Z2313,Z3199⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z3259 u123 123) u125 125),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z860,Z3963,Z860,Z860⟩,(R u32 Z1593 32),Z2342⟩,⟨⟨(R u71 Z313 71),Z3469,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u6 Z1063 6),Z4039,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R u100 Z1843 100),Z2430⟩,⟨⟨(R u91 Z512 91),Z3707,(R u91 Z512 91),(R u91 Z512 91)⟩,⟨Z1269,Z4145,Z1269,Z1269⟩,(R u71 Z2000 71),(R u52 Z2649 52)⟩,⟨⟨(R u70 Z674 70),Z3877,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1454,(R Z2196 u59 59),Z2863⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3321,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z898,Z3979,Z898,Z898⟩,(R u1 Z1659 1),Z2367⟩,⟨⟨(R u1 Z382 1),Z3521,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u70 Z1100 70),(R Z4058 u53 53),(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1886,Z2464⟩,⟨⟨Z559,Z3742,Z559,Z559⟩,⟨(R Z1318 u122 122),(R Z4161 u53 53),(R Z1318 u122 122),(R Z1318 u122 122)⟩,(R u57 Z2067 57),(R Z2750 u125 125)⟩,⟨⟨(R u71 Z714 71),Z3902,(R u71 Z714 71),(R u71 Z714 71)⟩,(R u32 Z1482 32),(R u100 Z2257 100),(R u121 Z2944 121)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3373,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R u52 Z964 52),Z4001,(R u52 Z964 52),(R u52 Z964 52)⟩,(R u100 Z1721 100),Z2386⟩,⟨⟨Z425,Z3570,Z425,Z425⟩,⟨(R u71 Z1144 71),Z4113,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R u6 Z1924 6),(R u57 Z2490 57)⟩,⟨⟨(R Z602 u5 5),Z3789,(R Z602 u5 5),(R Z602 u5 5)⟩,(R u32 Z1386 32),(R u121 Z2107 121),Z2787⟩,⟨⟨Z752,Z3924,Z752,Z752⟩,Z1506,Z2283,(R u57 Z3124 57)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3422,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R (R Z1029 u5 5) u53 53),Z4018,(R (R Z1029 u5 5) u53 53),(R (R Z1029 u5 5) u53 53)⟩,(R u100 Z1774 100),Z2410⟩,⟨⟨Z463,Z3635,Z463,Z463⟩,⟨(R (R Z1213 u96 96) u120 120),Z4129,(R (R Z1213 u96 96) u120 120),(R (R Z1213 u96 96) u120 120)⟩,(R u7 Z1965 7),(R (R (R Z2589 u113 113) u116 116) u122 122)⟩,⟨⟨(R u6 Z638 6),Z3840,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1415,Z2152,Z2824⟩,⟨⟨(R u1 Z806 1),Z3941,(R u1 Z806 1),(R u1 Z806 1)⟩,(R u32 Z1538 32),(R Z2323 u125 125),(R (R Z3206 u122 122) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3293,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z875,Z3967,Z875,Z875⟩,(R u32 Z1601 32),Z2348⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3489,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u6 Z1071 6),(R Z4043 u53 53),(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R (R u100 Z1849 100) u116 116),Z2434⟩,⟨⟨Z527,Z3713,Z527,Z527⟩,⟨(R Z1291 u58 58),(R Z4149 u120 120),(R Z1291 u58 58),(R Z1291 u58 58)⟩,Z2005,(R u52 Z2656 52)⟩,⟨⟨Z682,Z3881,Z682,Z682⟩,Z1460,(R Z2217 u123 123),(R u52 Z2871 52)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3325,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u91 Z926 91),Z3983,(R u91 Z926 91),(R u91 Z926 91)⟩,(R u65 Z1675 65),Z2372⟩,⟨⟨(R u65 Z396 65),Z3530,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u7 Z1113 7),Z4062,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1895,Z2471⟩,⟨⟨Z569,Z3757,Z569,Z569⟩,⟨(R u91 Z1350 91),Z4165,(R u91 Z1350 91),(R u91 Z1350 91)⟩,(R u57 Z2076 57),Z2764⟩,⟨⟨(R u71 Z723 71),Z3906,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1486,Z2261,Z3097⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3380,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z980,(R Z4005 u53 53),Z980,Z980⟩,Z1727,Z2390⟩,⟨⟨Z437,Z3596,Z437,Z437⟩,⟨(R u71 Z1152 71),Z4117,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R u70 Z1938 70),(R u57 Z2503 57)⟩,⟨⟨Z613,Z3823,Z613,Z613⟩,Z1390,Z2124,(R Z2800 u120 120)⟩,⟨⟨Z769,Z3928,Z769,Z769⟩,Z1516,Z2301,Z3178⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3430,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1035,Z4024,Z1035,Z1035⟩,(R u100 Z1780 100),Z2414⟩,⟨⟨Z471,Z3644,Z471,Z471⟩,⟨(R u57 Z1226 57),Z4133,(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R u7 Z1973 7),Z2594⟩,⟨⟨(R u6 Z647 6),Z3859,(R u6 Z647 6),(R u6 Z647 6)⟩,(R Z1427 u96 96),Z2161,Z2845⟩,⟨⟨(R u65 Z824 65),Z3945,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1550,(R Z2328 u125 125),Z3211⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z3235 u64 64),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z840 u113 113),Z3952,(R Z840 u113 113),(R Z840 u113 113)⟩,Z1576,Z2334⟩,⟨⟨(R u71 Z302 71),Z3437,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1045,Z4029,Z1045,Z1045⟩,Z1798,Z2420⟩,⟨⟨(R Z495 u27 27),Z3665,(R Z495 u27 27),(R Z495 u27 27)⟩,⟨(R u121 Z1251 121),Z4138,(R u121 Z1251 121),(R u121 Z1251 121)⟩,Z1979,Z2639⟩,⟨⟨Z656,Z3864,Z656,Z656⟩,Z1440,(R Z2169 u122 122),(R Z2853 u120 120)⟩⟩,⟨⟨⟨Z35,(R (R Z3314 u96 96) u120 120),Z35,Z35⟩,⟨Z884,(R Z3972 u120 120),Z884,Z884⟩,(R (R u32 Z1613 32) u64 64),Z2359⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3503,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u70 Z1086 70),Z4049,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1863,Z2450⟩,⟨⟨(R Z551 u44 44),Z3721,(R Z551 u44 44),(R Z551 u44 44)⟩,⟨Z1297,(R Z4154 u120 120),Z1297,Z1297⟩,(R Z2034 u36 36),(R u52 (R Z2673 u36 36) 52)⟩,⟨⟨(R u7 Z695 7),Z3886,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1471,Z2250,(R u57 Z2923 57)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3335,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u91 Z935 91),Z3994,(R u91 Z935 91),(R u91 Z935 91)⟩,Z1693,Z2379⟩,⟨⟨(R u65 Z408 65),Z3545,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u7 Z1126 7),Z4083,(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R u6 Z1909 6),Z2481⟩,⟨⟨Z578,Z3763,Z578,Z578⟩,(R u91 Z1365 91),(R u121 Z2093 121),Z2770⟩,⟨⟨(R u71 Z732 71),Z3917,(R u71 Z732 71),(R u71 Z732 71)⟩,(R u32 Z1492 32),(R u100 Z2266 100),(R (R Z3103 u116 116) u123 123)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3388,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R Z1001 u116 116),Z4010,(R Z1001 u116 116),(R Z1001 u116 116)⟩,Z1744,Z2396⟩,⟨⟨Z450,Z3616,Z450,Z450⟩,⟨(R u32 Z1168 32),Z4122,(R u32 Z1168 32),(R u32 Z1168 32)⟩,(R u70 Z1947 70),Z2548⟩,⟨⟨Z625,Z3830,Z625,Z625⟩,Z1395,(R Z2142 u58 58),Z2806⟩,⟨⟨(R Z790 u96 96),Z3933,(R Z790 u96 96),(R Z790 u96 96)⟩,(R Z1529 u96 96),Z2307,(R Z3183 u58 58)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3247,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z854,Z3960,Z854,Z854⟩,(R u32 Z1588 32),Z2339⟩,⟨⟨(R u71 Z310 71),Z3445,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R Z1054 u69 69),Z4034,(R Z1054 u69 69),(R Z1054 u69 69)⟩,(R u100 Z1832 100),Z2425⟩,⟨⟨(R u91 Z506 91),Z3686,(R u91 Z506 91),(R u91 Z506 91)⟩,⟨(R u121 (R u91 Z1258 91) 121),(R Z4142 u53 53),(R u121 (R u91 Z1258 91) 121),(R u121 (R u91 Z1258 91) 121)⟩,(R u71 Z1994 71),(R (R Z2645 u116 116) u123 123)⟩,⟨⟨(R u70 Z668 70),Z3874,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1451,(R (R Z2193 u44 44) u59 59),(R Z2857 u120 120)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3318,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z894,Z3976,Z894,Z894⟩,(R u1 Z1650 1),Z2363⟩,⟨⟨(R u1 Z373 1),Z3512,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u70 Z1095 70),Z4055,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1881,(R (R Z2460 u44 44) u64 64)⟩,⟨⟨Z555,Z3735,Z555,Z555⟩,⟨Z1309,(R (R Z4158 u53 53) u120 120),Z1309,Z1309⟩,(R u100 Z2048 100),Z2742⟩,⟨⟨(R u7 Z703 7),Z3899,(R u7 Z703 7),(R u7 Z703 7)⟩,(R Z1479 u125 125),(R u100 Z2254 100),(R u57 Z2927 57)⟩⟩,⟨⟨⟨Z188,Z3352,Z188,Z188⟩,⟨Z947,Z3998,Z947,Z947⟩,(R Z1716 u36 36),Z2383⟩,⟨⟨Z417,Z3566,Z417,Z417⟩,⟨Z1132,Z4087,Z1132,Z1132⟩,(R u6 Z1920 6),Z2485⟩,⟨⟨Z596,Z3775,Z596,Z596⟩,(R (R u91 Z1373 91) u123 123),(R u121 Z2102 121),Z2784⟩,⟨⟨Z746,Z3921,Z746,Z746⟩,(R u32 Z1497 32),Z2272,(R u57 Z3112 57)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3413,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1006,Z4014,Z1006,Z1006⟩,Z1763,Z2404⟩,⟨⟨Z457,Z3625,Z457,Z457⟩,⟨(R u32 Z1178 32),Z4126,(R u32 Z1178 32),(R u32 Z1178 32)⟩,Z1952,(R Z2566 u58 58)⟩,⟨⟨(R Z632 u69 69),Z3835,(R Z632 u69 69),(R Z632 u69 69)⟩,(R u91 Z1409 91),Z2147,Z2814⟩,⟨⟨(R u1 Z800 1),Z3937,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1534,Z2315,Z3200⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z3260 u123 123) u125 125),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z863,Z3964,Z863,Z863⟩,(R u32 Z1595 32),Z2343⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3470,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u6 Z1065 6),Z4040,(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R (R u100 Z1846 100) u116 116),Z2431⟩,⟨⟨(R u91 Z516 91),Z3708,(R u91 Z516 91),(R u91 Z516 91)⟩,⟨Z1274,Z4146,Z1274,Z1274⟩,(R u71 Z2002 71),(R u52 Z2651 52)⟩,⟨⟨(R u70 Z676 70),Z3878,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1456,Z2200,(R u52 Z2865 52)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3322,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R Z919 u27 27),Z3980,(R Z919 u27 27),(R Z919 u27 27)⟩,Z1661,Z2368⟩,⟨⟨(R u1 Z385 1),Z3522,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u70 Z1102 70),(R Z4059 u120 120),(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1889,Z2466⟩,⟨⟨Z563,Z3746,Z563,Z563⟩,⟨(R Z1319 u122 122),(R Z4162 u120 120),(R Z1319 u122 122),(R Z1319 u122 122)⟩,(R u57 Z2070 57),(R (R Z2751 u113 113) u125 125)⟩,⟨⟨(R u71 Z717 71),Z3903,(R u71 Z717 71),(R u71 Z717 71)⟩,(R u32 Z1483 32),(R u100 Z2258 100),(R (R (R (R u121 (R Z2945 u113 113) 121) u122 122) u123 123) u125 125)⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3375,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨(R u52 Z967 52),Z4002,(R u52 Z967 52),(R u52 Z967 52)⟩,(R u100 Z1722 100),Z2387⟩,⟨⟨Z431,Z3589,Z431,Z431⟩,⟨(R u71 Z1146 71),Z4114,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R u6 Z1925 6),(R u57 Z2496 57)⟩,⟨⟨Z609,Z3799,Z609,Z609⟩,(R u32 Z1387 32),(R u121 Z2109 121),Z2788⟩,⟨⟨(R u32 Z755 32),Z3925,(R u32 Z755 32),(R u32 Z755 32)⟩,Z1512,Z2297,Z3158⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3424,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R (R Z1030 u5 5) u53 53),Z4021,(R (R Z1030 u5 5) u53 53),(R (R Z1030 u5 5) u53 53)⟩,(R u100 Z1775 100),Z2411⟩,⟨⟨Z466,Z3639,Z466,Z466⟩,⟨Z1216,Z4130,Z1216,Z1216⟩,(R u7 Z1967 7),(R (R (R Z2591 u113 113) u116 116) u122 122)⟩,⟨⟨(R u6 Z641 6),Z3841,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1416,Z2154,(R Z2829 u53 53)⟩,⟨⟨(R u1 Z809 1),Z3942,(R u1 Z809 1),(R u1 Z809 1)⟩,(R u32 Z1543 32),(R Z2325 u125 125),(R (R Z3207 u122 122) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3296,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z876,Z3968,Z876,Z876⟩,(R (R u32 Z1609 32) u64 64),Z2351⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3491,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u6 Z1073 6),(R Z4044 u120 120),(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R (R u100 Z1850 100) u116 116),Z2435⟩,⟨⟨Z528,Z3715,Z528,Z528⟩,⟨(R Z1292 u58 58),Z4150,(R Z1292 u58 58),(R Z1292 u58 58)⟩,Z2011,(R u52 Z2658 52)⟩,⟨⟨Z686,Z3882,Z686,Z686⟩,Z1462,(R Z2219 u123 123),(R u52 Z2872 52)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3327,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z928,Z3984,Z928,Z928⟩,(R u65 Z1679 65),Z2374⟩,⟨⟨(R u65 Z399 65),Z3531,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u7 Z1118 7),Z4079,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R Z1900 u69 69),Z2473⟩,⟨⟨Z574,Z3758,Z574,Z574⟩,⟨(R u91 Z1351 91),Z4166,(R u91 Z1351 91),(R u91 Z1351 91)⟩,(R u57 Z2078 57),Z2765⟩,⟨⟨(R u71 Z726 71),Z3907,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1487,Z2262,(R (R (R Z3099 u116 116) u122 122) u123 123)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3382,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z991,(R Z4006 u53 53),Z991,Z991⟩,(R u100 Z1730 100),Z2392⟩,⟨⟨Z440,Z3598,Z440,Z440⟩,⟨(R u71 Z1153 71),(R Z4118 u53 53),(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u70 Z1940 70),(R Z2511 u53 53)⟩,⟨⟨Z616,Z3824,Z616,Z616⟩,Z1391,Z2135,(R Z2801 u120 120)⟩,⟨⟨Z772,(R Z3929 u53 53),Z772,Z772⟩,Z1517,Z2302,(R (R Z3179 u58 58) u64 64)⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3432,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1037,Z4025,Z1037,Z1037⟩,Z1783,Z2415⟩,⟨⟨Z472,Z3645,Z472,Z472⟩,⟨(R u57 Z1234 57),Z4134,(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R u7 Z1974 7),(R u52 Z2597 52)⟩,⟨⟨(R u6 Z648 6),Z3860,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1428,(R Z2164 u122 122),Z2846⟩,⟨⟨(R u65 Z826 65),Z3946,(R u65 Z826 65),(R u65 Z826 65)⟩,(R u91 Z1571 91),Z2329,Z3231⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R (R Z3236 u59 59) u64 64),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z845,Z3957,Z845,Z845⟩,(R u91 Z1578 91),Z2335⟩,⟨⟨(R u71 Z303 71),Z3439,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1048,Z4030,Z1048,Z1048⟩,(R u100 Z1826 100),Z2421⟩,⟨⟨(R Z500 u27 27),Z3666,(R Z500 u27 27),(R Z500 u27 27)⟩,⟨(R u121 Z1252 121),Z4139,(R u121 Z1252 121),(R u121 Z1252 121)⟩,(R u71 Z1988 71),(R (R (R Z2641 u113 113) u116 116) u123 123)⟩,⟨⟨(R u70 Z661 70),Z3866,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1442,Z2170,(R Z2854 u120 120)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R (R Z3315 u96 96) u120 120),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z886,Z3973,Z886,Z886⟩,Z1640,Z2360⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3508,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u70 Z1089 70),Z4052,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R (R Z1875 u5 5) u53 53),(R (R Z2456 u44 44) u64 64)⟩,⟨⟨(R Z552 u44 44),Z3722,(R Z552 u44 44),(R Z552 u44 44)⟩,⟨Z1301,Z4155,Z1301,Z1301⟩,(R u100 Z2038 100),Z2729⟩,⟨⟨(R u7 Z697 7),Z3895,(R u7 Z697 7),(R u7 Z697 7)⟩,(R Z1476 u125 125),(R u100 Z2251 100),(R u57 Z2924 57)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3337,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z937,Z3995,Z937,Z937⟩,Z1698,Z2380⟩,⟨⟨(R u65 Z409 65),Z3548,(R u65 Z409 65),(R u65 Z409 65)⟩,⟨(R u7 Z1127 7),Z4084,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R u6 Z1912 6),Z2482⟩,⟨⟨Z579,Z3764,Z579,Z579⟩,(R (R u91 Z1370 91) u123 123),(R u121 Z2096 121),Z2771⟩,⟨⟨Z735,Z3918,Z735,Z735⟩,(R u32 Z1493 32),(R u100 Z2267 100),(R (R Z3104 u116 116) u122 122)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3390,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R Z1002 u116 116),Z4011,(R Z1002 u116 116),(R Z1002 u116 116)⟩,Z1746,Z2398⟩,⟨⟨Z451,Z3618,Z451,Z451⟩,⟨(R u32 Z1172 32),Z4123,(R u32 Z1172 32),(R u32 Z1172 32)⟩,(R u70 Z1949 70),Z2551⟩,⟨⟨(R Z627 u69 69),Z3831,(R Z627 u69 69),(R Z627 u69 69)⟩,(R u91 Z1403 91),(R (R Z2143 u44 44) u58 58),Z2811⟩,⟨⟨(R Z791 u96 96),Z3934,(R Z791 u96 96),(R Z791 u96 96)⟩,(R Z1530 u96 96),Z2309,(R (R Z3184 u58 58) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3257,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z856,Z3961,Z856,Z856⟩,(R u32 Z1589 32),Z2340⟩,⟨⟨(R u71 Z311 71),Z3446,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1057,Z4037,Z1057,Z1057⟩,(R u100 Z1834 100),Z2427⟩,⟨⟨Z507,Z3689,Z507,Z507⟩,⟨(R u121 Z1260 121),(R Z4143 u120 120),(R u121 Z1260 121),(R u121 Z1260 121)⟩,(R u71 Z1997 71),(R (R Z2646 u113 113) u123 123)⟩,⟨⟨(R u70 Z670 70),Z3875,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1452,(R (R Z2194 u44 44) u59 59),(R u52 Z2860 52)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3319,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z896,Z3977,Z896,Z896⟩,(R u1 Z1653 1),Z2365⟩,⟨⟨(R u1 Z376 1),Z3517,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u70 Z1097 70),Z4056,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1883,(R (R Z2461 u44 44) u64 64)⟩,⟨⟨Z556,Z3737,Z556,Z556⟩,⟨Z1312,(R Z4159 u53 53),Z1312,Z1312⟩,(R Z2061 u120 120),(R (R Z2747 u113 113) u125 125)⟩,⟨⟨(R u7 Z704 7),Z3900,(R u7 Z704 7),(R u7 Z704 7)⟩,(R Z1480 u125 125),Z2255,(R u57 Z2928 57)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3359,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z951,Z3999,Z951,Z951⟩,(R Z1719 u36 36),Z2384⟩,⟨⟨Z421,Z3568,Z421,Z421⟩,⟨(R u71 Z1139 71),Z4088,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R u6 Z1921 6),Z2486⟩,⟨⟨Z599,Z3776,Z599,Z599⟩,(R (R u91 Z1374 91) u123 123),(R u121 Z2104 121),Z2785⟩,⟨⟨(R u32 Z749 32),Z3922,(R u32 Z749 32),(R u32 Z749 32)⟩,Z1499,Z2276,(R u57 Z3117 57)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3415,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1009,Z4015,Z1009,Z1009⟩,(R Z1769 u36 36),Z2406⟩,⟨⟨Z459,Z3632,Z459,Z459⟩,⟨(R u32 Z1181 32),(R Z4127 u53 53),(R u32 Z1181 32),(R u32 Z1181 32)⟩,Z1958,Z2586⟩,⟨⟨Z633,Z3837,Z633,Z633⟩,(R u91 Z1410 91),Z2148,Z2815⟩,⟨⟨(R u1 Z802 1),Z3938,(R u1 Z802 1),(R u1 Z802 1)⟩,(R u32 Z1536 32),Z2317,Z3204⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z3263 u123 123) u125 125),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z868,Z3965,Z868,Z868⟩,(R u32 Z1598 32),Z2345⟩,⟨⟨Z315,Z3472,Z315,Z315⟩,⟨(R u6 Z1067 6),Z4041,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R u100 Z1847 100),Z2432⟩,⟨⟨(R u91 Z519 91),Z3710,(R u91 Z519 91),(R u91 Z519 91)⟩,⟨Z1275,Z4147,Z1275,Z1275⟩,(R u71 Z2003 71),(R u52 Z2652 52)⟩,⟨⟨(R u70 Z677 70),Z3879,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1457,Z2209,(R u52 Z2866 52)⟩⟩,⟨⟨⟨Z88,Z3323,Z88,Z88⟩,⟨(R Z924 u27 27),Z3981,(R Z924 u27 27),(R Z924 u27 27)⟩,(R u65 Z1670 65),Z2369⟩,⟨⟨(R u1 Z386 1),Z3524,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u70 Z1103 70),Z4060,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1890,Z2467⟩,⟨⟨Z564,Z3752,Z564,Z564⟩,⟨(R Z1320 u122 122),(R Z4163 u120 120),(R Z1320 u122 122),(R Z1320 u122 122)⟩,(R u57 Z2072 57),(R (R Z2752 u113 113) u125 125)⟩,⟨⟨(R u71 Z720 71),Z3904,(R u71 Z720 71),(R u71 Z720 71)⟩,(R u32 Z1484 32),Z2259,Z3052⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3376,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z972,Z4003,Z972,Z972⟩,Z1724,Z2388⟩,⟨⟨Z433,Z3591,Z433,Z433⟩,⟨(R u71 Z1148 71),Z4115,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1926,(R u57 Z2497 57)⟩,⟨⟨Z610,Z3816,Z610,Z610⟩,(R u32 Z1388 32),Z2112,Z2796⟩,⟨⟨(R u32 Z758 32),Z3926,(R u32 Z758 32),(R u32 Z758 32)⟩,Z1513,Z2298,Z3166⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3425,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1032,Z4022,Z1032,Z1032⟩,(R u100 Z1777 100),Z2412⟩,⟨⟨Z468,Z3641,Z468,Z468⟩,⟨(R u57 Z1223 57),Z4131,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R u7 Z1968 7),(R (R Z2592 u113 113) u122 122)⟩,⟨⟨(R u6 Z642 6),Z3854,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1417,Z2156,Z2843⟩,⟨⟨(R u1 Z811 1),Z3943,(R u1 Z811 1),(R u1 Z811 1)⟩,(R u32 Z1544 32),(R Z2326 u125 125),(R Z3208 u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3302,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z878,(R Z3969 u53 53),Z878,Z878⟩,(R (R u32 Z1610 32) u64 64),Z2356⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3495,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u6 Z1076 6),Z4045,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R (R u100 Z1851 100) u116 116),Z2437⟩,⟨⟨Z530,Z3716,Z530,Z530⟩,⟨(R Z1293 u58 58),Z4151,(R Z1293 u58 58),(R Z1293 u58 58)⟩,Z2019,(R u52 Z2660 52)⟩,⟨⟨(R u7 Z688 7),Z3883,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1465,(R Z2220 u123 123),Z2875⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3328,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u91 Z929 91),Z3987,(R u91 Z929 91),(R u91 Z929 91)⟩,(R u65 Z1681 65),Z2376⟩,⟨⟨(R u65 Z402 65),Z3534,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u7 Z1120 7),Z4080,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R Z1901 u69 69),Z2475⟩,⟨⟨Z575,Z3759,Z575,Z575⟩,⟨(R u91 Z1353 91),Z4167,(R u91 Z1353 91),(R u91 Z1353 91)⟩,(R u57 Z2080 57),Z2766⟩,⟨⟨(R u71 Z727 71),Z3908,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1488,(R u100 Z2263 100),(R (R (R Z3100 u116 116) u122 122) u123 123)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3384,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z998,(R Z4007 u120 120),Z998,Z998⟩,(R u100 Z1731 100),Z2393⟩,⟨⟨Z442,Z3613,Z442,Z442⟩,⟨(R u71 Z1155 71),(R Z4119 u120 120),(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u70 Z1941 70),Z2541⟩,⟨⟨Z618,Z3825,Z618,Z618⟩,(R u32 Z1392 32),(R (R Z2138 u44 44) u58 58),(R Z2802 u120 120)⟩,⟨⟨Z778,(R Z3930 u53 53),Z778,Z778⟩,Z1525,Z2303,(R (R Z3180 u58 58) u64 64)⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3433,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1039,Z4026,Z1039,Z1039⟩,Z1784,Z2416⟩,⟨⟨Z474,Z3651,Z474,Z474⟩,⟨(R u57 Z1235 57),(R Z4135 u53 53),(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R u7 Z1976 7),(R u52 Z2604 52)⟩,⟨⟨(R u6 Z650 6),Z3861,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1431,(R Z2166 u122 122),Z2847⟩,⟨⟨(R u65 Z830 65),Z3947,(R u65 Z830 65),(R u65 Z830 65)⟩,(R u91 Z1572 91),Z2330,(R (R Z3232 u59 59) u64 64)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2471401 ok2471401)
