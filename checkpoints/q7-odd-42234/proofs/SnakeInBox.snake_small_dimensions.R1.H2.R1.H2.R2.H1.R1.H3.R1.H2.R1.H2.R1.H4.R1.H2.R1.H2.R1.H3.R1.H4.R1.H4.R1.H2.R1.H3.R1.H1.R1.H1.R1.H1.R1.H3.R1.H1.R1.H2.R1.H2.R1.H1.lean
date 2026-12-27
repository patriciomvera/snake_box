import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1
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
private def s2474030 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3391763) (lf 155653) (lf 155653)) (node (lf 6715398561535624495238) (lf 14362001432) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 13624713411) (lf 140202699579599)) (node (node (lf 1302673) (lf 3457353) (lf 1302673) (lf 1302673)) (node (lf 7449485359) (lf 14228652116) (lf 7449485359) (lf 7449485359)) (lf 120410282221763) (lf 15973802182)) (node (node (lf 48929945346069) (lf 3506557) (lf 48929945346069) (lf 48929945346069)) (node (lf 31339772813337) (lf 139654889193596) (lf 31339772813337) (lf 31339772813337)) (lf 1761475) (lf 139104127590573)) (node (node (lf 8191210140627843104918) (lf 1572999) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 139101174472877) (lf 1117012018962530504) (lf 140754468831452))) (node (node (node (lf 1597603) (lf 3178785) (lf 1597603) (lf 1597603)) (node (lf 101716168319113) (lf 14631108648) (lf 101716168319113) (lf 101716168319113)) (lf 125908377182403) (lf 12986944728738600452128)) (node (node (lf 1319057) (lf 3473751) (lf 1319057) (lf 1319057)) (node (lf 16040583343) (lf 128656283091016) (lf 16040583343) (lf 16040583343)) (lf 13758980293) (lf 991333)) (node (node (lf 102815008776339) (lf 1187973) (lf 102815008776339) (lf 102815008776339)) (lf 106115288703145) (lf 121510599237829) (lf 69826438324271)) (node (node (lf 2885984291) (lf 15704580202) (lf 2885984291) (lf 2885984291)) (lf 69823216672815) (lf 68725987057693) (lf 140754602934462))) (node (node (node (lf 1237127) (lf 3457325) (lf 1237127) (lf 1237127)) (node (lf 129204227498147) (lf 125356405981236) (lf 129204227498147) (lf 129204227498147)) (lf 113812943986883) (lf 9445746396616225063072)) (node (node (lf 46730922074131) (lf 3375461) (lf 46730922074131) (lf 46730922074131)) (node (lf 3691405347) (lf 126458199326806) (lf 3691405347) (lf 3691405347)) (lf 6375989319) (lf 109412288176133265261609034)) (node (node (lf 6241624093) (lf 14228168788) (lf 6241624093) (lf 6241624093)) (lf 94905178115550791936065562) (lf 53332287348821) (lf 7449976913)) (node (node (lf 99517145063587) (lf 12483436602) (lf 99517145063587) (lf 99517145063587)) (lf 140200551866527) (lf 139103322218701) (lf 1157564758855778496))) (node (node (node (lf 1417361) (lf 3391803) (lf 1417361) (lf 1417361)) (node (lf 7315234853) (lf 136351656640566) (lf 7315234853) (lf 7315234853)) (lf 119310502125765) (lf 55531981545509)) (node (node (lf 30238650343447) (lf 3539315) (lf 30238650343447) (lf 30238650343447)) (node (lf 103366241058964) (lf 138553498501216) (lf 103366241058964) (lf 103366241058964)) (lf 53331750395977) (lf 8389501035)) (node (node (lf 6375612447) (lf 16912523388) (lf 6375612447) (lf 6375612447)) (lf 68723570810925) (lf 66526963769417) (lf 8389615723)) (node (node (lf 56628003282983) (lf 15436226662) (lf 56628003282983) (lf 56628003282983)) (lf 141300197728441) (lf 69825364418591) (lf 3383707)))) (node (node (node (node (lf 286739) (lf 3211543) (lf 286739) (lf 286739)) (node (lf 8486322024707295297670) (lf 15435874328) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 1663171) (lf 9371954918371161194654)) (node (node (lf 1433735) (lf 3178833) (lf 1433735) (lf 1433735)) (node (lf 4228243495) (lf 15302393956) (lf 4228243495) (lf 4228243495)) (lf 981897982156300482) (lf 130857387475110)) (node (node (lf 84628054252196339615170568) (lf 3408255) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 66524279136281) (lf 981902380739608722) (lf 1135037413930401964)) (node (node (lf 10625473221738958618640) (lf 14228185172) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 7084401006900703232156) (lf 14832853195) (lf 2089087))) (node (node (node (lf 172037) (lf 3195173) (lf 172037) (lf 172037)) (node (lf 828755251310133384) (lf 128654135607336) (lf 828755251310133384) (lf 828755251310133384)) (lf 125908377247941) (lf 123710025179297)) (node (node (lf 1543675923) (lf 3277151) (lf 1543675923) (lf 1543675923)) (node (lf 11215841098488869093392) (lf 117661971955796) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 14832771277) (lf 8120999977)) (node (node (lf 837756402579759250) (lf 11275378728) (lf 837756402579759250) (lf 837756402579759250)) (lf 864792845495992488) (lf 52232775720983) (lf 131407411994831)) (node (node (lf 6644129827) (lf 16912539772) (lf 6644129827) (lf 6644129827)) (lf 106115691405487) (lf 12839492374438441746460) (lf 141304359002337))) (node (node (node (lf 40134926082057) (lf 3391797) (lf 40134926082057) (lf 40134926082057)) (node (lf 129205167055019) (lf 138550545711156) (lf 129205167055019) (lf 129205167055019)) (lf 127008023060679) (lf 6778806307)) (node (node (lf 46732801155093) (lf 3391851) (lf 46732801155093) (lf 46732801155093)) (node (lf 33538661834773) (lf 139652339056726) (lf 33538661834773) (lf 33538661834773)) (lf 14027448519) (lf 109412288167125515646877738)) (node (node (lf 14832345243) (lf 1785989) (lf 14832345243) (lf 14832345243)) (lf 103916399583387) (lf 53332287348809) (lf 1007667)) (node (node (lf 125906229436579) (lf 13422960712) (lf 125906229436579) (lf 125906229436579)) (lf 9371810785588751548590) (lf 9298167940976811344076) (lf 3195139))) (node (node (node (lf 1679533) (lf 3277117) (lf 1679533) (lf 1679533)) (node (lf 11611234469) (lf 109963645616186) (lf 11611234469) (lf 11611234469)) (lf 119310502125705) (lf 130307497435301)) (node (node (lf 47832447049751) (lf 3424633) (lf 47832447049751) (lf 47832447049751)) (node (lf 11437260579666835947542) (lf 136354743648356) (lf 11437260579666835947542) (lf 11437260579666835947542)) (lf 114912858317001) (lf 68726792478765)) (node (node (lf 4228112407) (lf 1187975) (lf 4228112407) (lf 4228112407)) (lf 106115557187765) (lf 123709622509781) (lf 8255266875)) (node (node (lf 88858040197222780681601030) (lf 16644186232) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 141300197695649) (lf 123710025195727) (lf 3178765)))) (node (node (node (node (lf 1204357) (lf 3408153) (lf 1204357) (lf 1204357)) (node (lf 2751782921) (lf 17046683672) (lf 2751782921) (lf 2751782921)) (lf 46734412161093) (lf 1843297)) (node (node (lf 1695919) (lf 3391829) (lf 1695919) (lf 1695919)) (node (lf 11879702695) (lf 16913006716) (lf 11879702695) (lf 11879702695)) (lf 7315497035) (lf 6913040457)) (node (node (lf 10404224882845128286226) (lf 3539327) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 66524279021593) (lf 1531274456747122756) (lf 8523735147)) (node (node (lf 123708011454623) (lf 1785991) (lf 123708011454623) (lf 123708011454623)) (lf 9298010295745849426076) (lf 14967070875) (lf 1720444884832075838))) (node (node (node (lf 1220741) (lf 3227943) (lf 1220741) (lf 1220741)) (node (lf 32438613270563) (lf 100067638165556) (lf 32438613270563) (lf 32438613270563)) (lf 1630279) (lf 141302345474257)) (node (node (lf 10134659219) (lf 3408225) (lf 10134659219) (lf 10134659219)) (node (lf 797232803100295312) (lf 126458065109076) (lf 797232803100295312) (lf 797232803100295312)) (lf 15906611405) (lf 598057)) (node (node (lf 1946378261) (lf 12214902838) (lf 1946378261) (lf 1946378261)) (lf 1531963) (lf 12617996333166656798742) (lf 140203773452495)) (node (node (lf 93469629776035) (lf 1187864) (lf 93469629776035) (lf 93469629776035)) (lf 106115691372703) (lf 123709890977949) (lf 141304358772929))) (node (node (node (lf 900799099506311300) (lf 3522869) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1053944579064430763) (lf 109963377180726) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 7896134315035445444742) (lf 7181459523)) (node (node (lf 117110136283283) (lf 3408241) (lf 117110136283283) (lf 117110136283283)) (node (lf 11363446580124630417428) (lf 15705260138) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 14966972619) (lf 130307900137643)) (node (node (lf 12684861589) (lf 15301910628) (lf 12684861589) (lf 12684861589)) (lf 103366643761306) (lf 48934106505241) (lf 206716306915384)) (node (node (lf 125906229502117) (lf 14362484822) (lf 125906229502117) (lf 125906229502117)) (lf 9371806279240076607646) (lf 9298167940976408625308) (lf 3285391))) (node (node (node (lf 647185) (lf 3350935) (lf 647185) (lf 647185)) (node (lf 15906250925) (lf 123157785346106) (lf 15906250925) (lf 15906250925)) (lf 972888033719779464) (lf 129757741613220)) (node (node (lf 100615985488019) (lf 3539321) (lf 100615985488019) (lf 100615985488019)) (node (lf 105015777091751) (lf 136354877866086) (lf 105015777091751) (lf 105015777091751)) (lf 941365585509941392) (lf 68726792429645)) (node (node (lf 12819112095) (lf 11275395112) (lf 12819112095) (lf 12819112095)) (lf 103916399665325) (lf 136904298930391) (lf 1711436586065690684)) (node (node (lf 127004935774371) (lf 17046839422) (lf 127004935774371) (lf 127004935774371)) (lf 9445602264933595480224) (lf 140202833862871) (lf 3293453)))) (node (node (node (node (lf 1335431) (lf 3162395) (lf 1335431) (lf 1335431)) (node (lf 97318121824421) (lf 12886278184) (lf 97318121824421) (lf 97318121824421)) (lf 112713432342723) (lf 53332690018385)) (node (node (lf 270353) (lf 3539285) (lf 270353) (lf 270353)) (node (lf 12819226795) (lf 14631370824) (lf 12819226795) (lf 12819226795)) (lf 6241755205) (lf 843817)) (node (node (lf 120407194837147) (lf 1106053) (lf 120407194837147) (lf 120407194837147)) (lf 136901614297269) (lf 12544200349672429617172) (lf 8523735119)) (node (node (lf 1008911880453079184) (lf 15301927012) (lf 1008911880453079184) (lf 1008911880453079184)) (lf 34638576148511) (lf 53332555767885) (lf 141304358887647))) (node (node (node (lf 188423) (lf 3195179) (lf 188423) (lf 188423)) (node (lf 10994520702001000833058) (lf 116560312827956) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 56630687883331) (lf 8302034753247350751392)) (node (node (lf 1237139) (lf 3162467) (lf 1237139) (lf 1237139)) (node (lf 3959857203) (lf 139652204838996) (lf 3959857203) (lf 3959857203)) (lf 5436465223) (lf 61030211084331)) (node (node (lf 4093911069) (lf 1572997) (lf 4093911069) (lf 4093911069)) (lf 33539064487979) (lf 14967038103) (lf 1076488969238724782)) (node (node (lf 29140078370853) (lf 12080783412) (lf 29140078370853) (lf 29140078370853)) (lf 105015911309487) (lf 139103053766813) (lf 141303956119745))) (node (node (node (lf 237573) (lf 3506487) (lf 237573) (lf 237573)) (node (lf 7315234859) (lf 123157516910646) (lf 7315234859) (lf 7315234859)) (lf 40136939708425) (lf 6778806341)) (node (node (lf 954862087049461892) (lf 3391859) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 101716973625493) (lf 125359358771296) (lf 101716973625493) (lf 101716973625493)) (lf 16040845519) (lf 129758144315562)) (node (node (lf 1302559) (lf 15704563818) (lf 1302559) (lf 1302559)) (lf 33539064504349) (lf 53332287332377) (lf 140754200232120)) (node (node (lf 8412526040113757855876) (lf 15033573472) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 106115691389089) (lf 53332690001951) (lf 3449251))) (node (node (node (lf 385055) (lf 3342661) (lf 385055) (lf 385055)) (node (lf 8707709976289488486564) (lf 136351925076026) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 58829040083011) (lf 7449927719)) (node (node (lf 819742003734659206) (lf 3391869) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 855785096552431766) (lf 138554169589866) (lf 855785096552431766) (lf 855785096552431766)) (lf 1794261) (lf 130307900350637)) (node (node (lf 14966579355) (lf 12214919222) (lf 14966579355) (lf 14966579355)) (lf 139100906021021) (lf 136903762026697) (lf 141304224653533)) (node (node (lf 100617059360931) (lf 12482723864) (lf 100617059360931) (lf 100617059360931)) (lf 5033730115) (lf 122610245099727) (lf 3244303))))) (node (node (node (node (node (lf 286725) (lf 3522835) (lf 286725) (lf 286725)) (node (lf 8486285992611741450374) (lf 1785880) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 1614019) (lf 140202699579551)) (node (node (lf 1433745) (lf 3162443) (lf 1433745) (lf 1433745)) (node (lf 3154468903) (lf 14362869846) (lf 3154468903) (lf 3154468903)) (lf 129207314784459) (lf 15973802150)) (node (node (lf 31338296188951) (lf 3539325) (lf 31338296188951) (lf 31338296188951)) (lf 66524279136309) (lf 1761427) (lf 1135037413930598604)) (node (node (lf 1318945) (lf 13422362631) (lf 1318945) (lf 1318945)) (lf 139101174472861) (lf 14967087323) (lf 140754468831420))) (node (node (node (lf 873787397950718084) (lf 3211553) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 6789194545579406164104) (lf 123156577386536) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 117111747322053) (lf 12986944728738332016672)) (node (node (lf 1450129) (lf 3490135) (lf 1450129) (lf 1450129)) (node (lf 8781505959783715651750) (lf 136352864600136) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 14832738507) (lf 827465)) (node (node (lf 120407194820755) (lf 196613) (lf 120407194820755) (lf 120407194820755)) (lf 136902151184565) (lf 121510330671253) (lf 69826438291535)) (node (node (lf 6644080675) (lf 16643981319) (lf 6644080675) (lf 6644080675)) (lf 69823216672799) (lf 68725718556749) (lf 1153061708313116862))) (node (node (node (lf 1368199) (lf 3178801) (lf 1368199) (lf 1368199)) (node (lf 129205167038635) (lf 126455917625396) (lf 129205167038635) (lf 129205167038635)) (lf 118210990497987) (lf 6913040483)) (node (node (lf 46732801122323) (lf 3457381) (lf 46732801122323) (lf 46732801122323)) (node (lf 3691405331) (lf 128657222615126) (lf 3691405331) (lf 3691405331)) (lf 7449731143) (lf 109412288176133265261609002)) (node (node (lf 10805813403) (lf 14362001413) (lf 10805813403) (lf 10805813403)) (lf 94905178124557991190806554) (lf 48934106603593) (lf 909393)) (node (node (lf 125905424130211) (lf 1572881) (lf 125905424130211) (lf 125905424130211)) (lf 140200551833775) (lf 139103322218653) (lf 1157563659344150720))) (node (node (node (lf 1679505) (lf 3440955) (lf 1679505) (lf 1679505)) (node (lf 7315365933) (lf 138550679928886) (lf 7315365933) (lf 7315365933)) (lf 110514274869385) (lf 7315693605)) (node (node (lf 47830836387863) (lf 3252619) (lf 47830836387863) (lf 47830836387863)) (node (lf 846777897163456660) (lf 139653010145376) (lf 846777897163456660) (lf 846777897163456660)) (lf 6510223437) (lf 7315742765)) (node (node (lf 2080595991) (lf 17046683653) (lf 2080595991) (lf 2080595991)) (lf 68723570810909) (lf 53332287234073) (lf 8389615675)) (node (node (lf 56628540153895) (lf 15704342545) (lf 56628540153895) (lf 56628540153895)) (lf 141300197728433) (lf 12913153249393488019486) (lf 3178761)))) (node (node (node (node (lf 548883) (lf 3227927) (lf 548883) (lf 548883)) (node (lf 1384489) (lf 15704342552) (lf 1384489) (lf 1384489)) (lf 1613893) (lf 9371954918371161129118)) (node (node (lf 1695879) (lf 3211601) (lf 1695879) (lf 1695879)) (node (lf 7449468967) (lf 15436611686) (lf 7449468967) (lf 7449468967)) (lf 1053955576194228418) (lf 130857387475110)) (node (node (lf 84628054252200188107210760) (lf 3441023) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 31339638497305) (lf 1744981) (lf 1135037413527748780)) (node (node (lf 10625756950164884652048) (lf 14362001415) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 9298023808194401697964) (lf 14832853147) (lf 69827243532351))) (node (node (node (lf 303109) (lf 3227941) (lf 303109) (lf 303109)) (node (lf 828759099802173576) (lf 136350717116456) (lf 828759099802173576) (lf 828759099802173576)) (lf 7822338331541218279556) (lf 141302345490641)) (node (node (lf 1812111379) (lf 3318163) (lf 1812111379) (lf 1812111379)) (node (lf 106114751783085) (lf 14631469140) (lf 106114751783085) (lf 106114751783085)) (lf 15906513101) (lf 6778593321)) (node (node (lf 981871590655615122) (lf 12080021509) (lf 981871590655615122) (lf 981871590655615122)) (lf 1116994424628740264) (lf 1540282755513507910) (lf 131407411994799)) (node (node (lf 11208532131) (lf 17046683655) (lf 11208532131) (lf 11208532131)) (lf 106115691405471) (lf 123709890978005) (lf 141304359002305))) (node (node (node (lf 79791760533807327459983364) (lf 3424565) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 129205167022243) (lf 139650057355316) (lf 129205167022243) (lf 129205167022243)) (lf 127007486173379) (lf 7181492323)) (node (node (lf 46732801187861) (lf 3441003) (lf 46732801187861) (lf 46732801187861)) (node (lf 33538661720085) (lf 15034171488) (lf 33538661720085) (lf 33538661720085)) (lf 14966989007) (lf 109412288176132714901618730)) (node (node (lf 10805813397) (lf 15033171973) (lf 10805813397) (lf 10805813397)) (lf 104466222637226) (lf 66526963769431) (lf 811059)) (node (node (lf 99517413531813) (lf 14227767313) (lf 99517413531813) (lf 99517413531813)) (lf 9371810785588751548574) (lf 8265136760400524181660) (lf 3219847))) (node (node (node (lf 918828892453732484) (lf 3162431) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 12684992683) (lf 116560715481146) (lf 12684992683) (lf 12684992683)) (lf 119311039013061) (lf 15839568068)) (node (node (lf 84022336846697872777953286) (lf 3449251) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 11437233557518980268054) (lf 138553766936676) (lf 11437233557518980268054) (lf 11437233557518980268054)) (lf 123709085573325) (lf 8389501029)) (node (node (lf 6375596055) (lf 196615) (lf 6375596055) (lf 6375596055)) (lf 106115557187757) (lf 119311441764553) (lf 2072701)) (node (node (lf 88859811084653856798556166) (lf 16912449553) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 7121298999747529801888) (lf 140202833862875) (lf 3195149)))) (node (node (node (node (lf 1335429) (lf 3424537) (lf 1335429) (lf 1335429)) (node (lf 3288670245) (lf 98967321215016) (lf 3288670245) (lf 3288670245)) (lf 55531042054213) (lf 53332690051161)) (node (node (lf 927837191354318982) (lf 3424597) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 12819243183) (lf 17047224446) (lf 12819243183) (lf 12819243183)) (lf 5436448837) (lf 6913040425)) (node (node (lf 1270031589472165906) (lf 57349) (lf 1270031589472165906) (lf 1270031589472165906)) (lf 11511308765289750265880) (lf 1531274456747122708) (lf 7449960527)) (node (node (lf 123708011454621) (lf 15033171975) (lf 123708011454621) (lf 123708011454621)) (lf 9298023808193998979228) (lf 14698504347) (lf 1720444884831944766))) (node (node (node (lf 1351813) (lf 3309863) (lf 1351813) (lf 1351813)) (node (lf 58827831877675) (lf 102266661453876) (lf 58827831877675) (lf 58827831877675)) (lf 47833655337027) (lf 141302345474209)) (node (node (lf 10403094675) (lf 3440993) (lf 10403094675) (lf 10403094675)) (node (lf 864788446912544912) (lf 128657088397396) (lf 864788446912544912) (lf 864788446912544912)) (lf 8707854109071898132676) (lf 8120770601)) (node (node (lf 4093878299) (lf 12482723845) (lf 4093878299) (lf 4093878299)) (lf 34638710399027) (lf 1540282755446259734) (lf 140203773452463)) (node (node (lf 1351717) (lf 11274616849) (lf 1351717) (lf 1351717)) (lf 140200686117047) (lf 121510733455565) (lf 141304224751841))) (node (node (node (lf 237585) (lf 3359031) (lf 237585) (lf 237585)) (node (lf 1417261) (lf 116560447045686) (lf 1417261) (lf 1417261)) (lf 8486466157489704943750) (lf 7181459491)) (node (node (lf 117110136348821) (lf 3457393) (lf 117110136348821) (lf 117110136348821)) (node (lf 11363464594523139899412) (lf 16644784248) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 16040714443) (lf 131407411765419)) (node (node (lf 14832345237) (lf 15435874309) (lf 14832345237) (lf 14832345237)) (lf 104466155389082) (lf 66526426882073) (lf 141303956054201)) (node (node (lf 6641602578041397330052) (lf 1785873) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 106115691421881) (lf 1826911) (lf 3326211))) (node (node (node (lf 253959) (lf 3547567) (lf 253959) (lf 253959)) (node (lf 12684992677) (lf 125356808634426) (lf 12684992677) (lf 12684992677)) (lf 972891882211819656) (lf 129757741613220)) (node (node (lf 118208171532435) (lf 3187075) (lf 118208171532435) (lf 118208171532435)) (node (lf 104465954168998) (lf 138553901154406) (lf 104465954168998) (lf 104465954168998)) (lf 1008921229322190992) (lf 68726792429613)) (node (node (lf 14966595743) (lf 12080021511) (lf 14966595743) (lf 14966595743)) (lf 103916399665309) (lf 136903762043081) (lf 1711436586065559612)) (node (node (lf 100617059377319) (lf 11274616856) (lf 100617059377319) (lf 100617059377319)) (lf 9445602264933327044768) (lf 123710025162911) (lf 3326221)))) (node (node (node (node (lf 1597575) (lf 3195163) (lf 1597575) (lf 1597575)) (node (lf 101716168335525) (lf 109962437656616) (lf 101716168335525) (lf 101716168335525)) (lf 117111478853827) (lf 53332555800657)) (node (node (lf 401425) (lf 3359063) (lf 401425) (lf 401425)) (node (lf 16040452267) (lf 123158724870216) (lf 16040452267) (lf 16040452267)) (lf 7315497029) (lf 8121016393)) (node (node (lf 102814874558611) (lf 139269) (lf 102814874558611) (lf 102814874558611)) (lf 106115288719529) (lf 14564368581) (lf 8523735087)) (node (node (lf 1008911880453062800) (lf 15435874311) (lf 1008911880453062800) (lf 1008911880453062800)) (lf 69823216705591) (lf 68725987057749) (lf 141304358887615))) (node (node (node (lf 319495) (lf 3244331) (lf 319495) (lf 319495)) (node (lf 10994736874783114616866) (lf 117659824472116) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 56630687948871) (lf 9445746397716005191840)) (node (node (lf 1269907) (lf 3195235) (lf 1269907) (lf 1269907)) (node (lf 3557187619) (lf 14631485526) (lf 3557187619) (lf 3557187619)) (lf 6376005711) (lf 59930565173291)) (node (node (lf 6241394717) (lf 13422362629) (lf 6241394717) (lf 6241394717)) (lf 34638576115739) (lf 122609976533143) (lf 1144045712696787118)) (node (node (lf 55528894308389) (lf 12214255633) (lf 55528894308389) (lf 55528894308389)) (lf 105015911309471) (lf 123709890928845) (lf 1157564759124410592))) (node (node (node (lf 368669) (lf 3522871) (lf 368669) (lf 368669)) (node (lf 3288703013) (lf 125356540198966) (lf 3288703013) (lf 3288703013)) (lf 5436416069) (lf 6778806309)) (node (node (lf 1237015) (lf 3424627) (lf 1237015) (lf 1237015)) (node (lf 103366442524836) (lf 126458870415456) (lf 103366442524836) (lf 103366442524836)) (lf 1712209) (lf 130857655943338)) (node (node (lf 2214846491) (lf 16643981317) (lf 2214846491) (lf 2214846491)) (lf 68723570860085) (lf 66526426865737) (lf 16711876792)) (node (node (lf 1368103) (lf 15301640209) (lf 1368103) (lf 1368103)) (lf 141300197744825) (lf 69825498701903) (lf 3482023))) (node (node (node (lf 647199) (lf 3162439) (lf 647199) (lf 647199)) (node (lf 1433647) (lf 138550948364346) (lf 1433647) (lf 1433647)) (lf 58829174300739) (lf 6912794663)) (node (node (lf 963857191810515078) (lf 3416479) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 104465886920854) (lf 139653681234026) (lf 104465886920854) (lf 104465886920854)) (lf 1745091) (lf 139104127639757)) (node (node (lf 12819095703) (lf 12482723847) (lf 12819095703) (lf 12819095703)) (lf 106115557138605) (lf 136904298930377) (lf 141304224653501)) (node (node (lf 127005338427555) (lf 1572888) (lf 127005338427555) (lf 127005338427555)) (lf 6644342851) (lf 140202699612375) (lf 3260687))))) (node (node (node (node (node (lf 155655) (lf 3227925) (lf 155655) (lf 155655)) (node (lf 8486322021408760414342) (lf 15033171992) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 13624729795) (lf 9371954918371161194702)) (node (node (lf 1695889) (lf 3195211) (lf 1695889) (lf 1695889)) (node (lf 4228243499) (lf 1786048) (lf 4228243499) (lf 4228243499)) (lf 129207314800843) (lf 130857387475110)) (node (node (lf 48930482233367) (lf 3359103) (lf 48930482233367) (lf 48930482233367)) (lf 31339772715033) (lf 1794243) (lf 1135037413930598572)) (node (node (lf 53328528793625) (lf 13422878792) (lf 53328528793625) (lf 53328528793625)) (lf 139100905971885) (lf 122610379350219) (lf 140754468700348))) (node (node (node (lf 1089541) (lf 3277089) (lf 1089541) (lf 1089541)) (node (lf 828759099802173604) (lf 125355600674856) (lf 828759099802173604) (lf 828759099802173604)) (lf 125907840344261) (lf 12986944727638820388896)) (node (node (lf 1712273) (lf 3539287) (lf 1712273) (lf 1712273)) (node (lf 1450033) (lf 138551887888456) (lf 1450033) (lf 1450033)) (lf 15906480331) (lf 827433)) (node (node (lf 120409073901723) (lf 1089560) (lf 120409073901723) (lf 120409073901723)) (lf 136901614280873) (lf 990910679573102740) (lf 69826438291503)) (node (node (lf 2886000675) (lf 16644104312) (lf 2886000675) (lf 2886000675)) (lf 11732412989545260630046) (lf 68725718556701) (lf 140203706269886))) (node (node (node (lf 1630343) (lf 3211569) (lf 1630343) (lf 1630343)) (node (lf 102816082649251) (lf 128654940913716) (lf 102816082649251) (lf 102816082649251)) (lf 127007083520195) (lf 7181475939)) (node (node (lf 29139004497941) (lf 3178857) (lf 29139004497941) (lf 29139004497941)) (node (lf 1482805) (lf 136353804124246) (lf 1482805) (lf 1482805)) (lf 7449862223) (lf 109411845445267746617638954)) (node (node (lf 10537361557) (lf 14362386518) (lf 10537361557) (lf 10537361557)) (lf 105016045559979) (lf 66526426882133) (lf 1657385143260282928)) (node (node (lf 99517413499043) (lf 1573009) (lf 99517413499043) (lf 99517413499043)) (lf 140200551833759) (lf 139103053717709) (lf 3162371))) (node (node (node (lf 1417373) (lf 3506491) (lf 1417373) (lf 1417373)) (node (lf 90673421238059478307651620) (lf 139650191573046) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 119311039013063) (lf 6778560549)) (node (node (lf 47832447000599) (lf 3375481) (lf 47832447000599) (lf 47832447000599)) (node (lf 1499191) (lf 126459138850916) (lf 1499191) (lf 1499191)) (lf 6510223433) (lf 68726792478821)) (node (node (lf 4228112411) (lf 17046741118) (lf 4228112411) (lf 4228112411)) (lf 11658617006051033448476) (lf 66526963769369) (lf 8523833451)) (node (node (lf 56628540137507) (lf 15704662122) (lf 56628540137507) (lf 56628540137507)) (lf 141300197728417) (lf 12913288357932668928030) (lf 3211529)))) (node (node (node (node (lf 548899) (lf 3277079) (lf 548899) (lf 548899)) (node (lf 22542605918217) (lf 16643981336) (lf 22542605918217) (lf 22542605918217)) (lf 46734412128323) (lf 9371954918370892693662)) (node (node (lf 1433759) (lf 3342673) (lf 1433759) (lf 1433759)) (node (lf 7449600047) (lf 15705047146) (lf 7449600047) (lf 7449600047)) (lf 1679437) (lf 843877)) (node (node (lf 84628054252200188107194376) (lf 3473791) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 66524279119913) (lf 51133264076821) (lf 1957999)) (node (node (lf 106113677910173) (lf 14362402902) (lf 106113677910173) (lf 106113677910173)) (lf 9298023808194401697948) (lf 121510733373595) (lf 69826438225983))) (node (node (node (lf 565253) (lf 3309861) (lf 565253) (lf 565253)) (node (lf 828759099802157192) (lf 138549740404776) (lf 828759099802157192) (lf 828759099802157192)) (lf 8412670170696942895236) (lf 141302345490593)) (node (node (lf 1812127763) (lf 3342687) (lf 1812127763) (lf 1812127763)) (node (lf 106114751783081) (lf 123159530176596) (lf 106114751783081) (lf 106114751783081)) (lf 14832738501) (lf 991305)) (node (node (lf 1286173) (lf 12080685108) (lf 1286173) (lf 1286173)) (lf 1116998273120780456) (lf 1540282755513507862) (lf 140203773485263)) (node (node (lf 11476967587) (lf 17046757502) (lf 11476967587) (lf 11476967587)) (lf 140200686117051) (lf 123709890977997) (lf 141304358969569))) (node (node (node (lf 79791760605864921497911300) (lf 3473717) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 837765199746654370) (lf 102266795671606) (lf 837765199746654370) (lf 837765199746654370)) (lf 127008023044291) (lf 6913024067)) (node (node (lf 83418980732527781374738436) (lf 3457387) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 11363464596172608782372) (lf 15302606948) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 16040730831) (lf 131407546245323)) (node (node (lf 12684894365) (lf 15033475168) (lf 12684894365) (lf 12684894365)) (lf 104466222637210) (lf 53332287348761) (lf 203417839222834)) (node (node (lf 125905692598437) (lf 14228267092) (lf 125905692598437) (lf 125905692598437)) (lf 9371810785588751483038) (lf 9298167940976811344028) (lf 3227907))) (node (node (node (lf 253969) (lf 3277119) (lf 253969) (lf 253969)) (node (lf 15906218155) (lf 117660227125306) (lf 15906218155) (lf 15906218155)) (lf 972891882211819716) (lf 15839568036)) (node (node (lf 84023517438318590189256710) (lf 3473785) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 11437260579666835849238) (lf 139653278580836) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 123709085573321) (lf 8389501005)) (node (node (lf 6375858207) (lf 1105944) (lf 6375858207) (lf 6375858207)) (lf 106115557187741) (lf 136903762043093) (lf 68726792364093)) (node (node (lf 96218610196643) (lf 16912621692) (lf 96218610196643) (lf 96218610196643)) (lf 9445602264933595545776) (lf 123710025195679) (lf 3244301)))) (node (node (node (node (lf 1597573) (lf 3490073) (lf 1597573) (lf 1597573)) (node (lf 3825541157) (lf 100066832859176) (lf 3825541157) (lf 3825541157)) (lf 55531042086981) (lf 53332690051153)) (node (node (lf 1187857) (lf 3473749) (lf 1187857) (lf 1187857)) (node (lf 16040468655) (lf 116561655005256) (lf 16040468655) (lf 16040468655)) (lf 6241787981) (lf 991335)) (node (node (lf 1270046982769180699) (lf 1105925) (lf 1270046982769180699) (lf 1270046982769180699)) (lf 106115288719541) (lf 1531272257522401300) (lf 7449960495)) (node (node (lf 864779649745649808) (lf 15033491552) (lf 864779649745649808) (lf 864779649745649808)) (lf 1564735) (lf 999920078253801626) (lf 1720444884026638398))) (node (node (node (lf 1613957) (lf 3457321) (lf 1613957) (lf 1613957)) (node (lf 32438747488291) (lf 12886376500) (lf 32438747488291) (lf 32438747488291)) (lf 47834058006599) (lf 141302345375905)) (node (node (lf 1220755) (lf 3490145) (lf 1220755) (lf 1220755)) (node (lf 864788446778294416) (lf 136353669906516) (lf 864788446778294416) (lf 864788446778294416)) (lf 1695823) (lf 13282196221107966115880)) (node (node (lf 6241361947) (lf 12483338298) (lf 6241361947) (lf 6241361947)) (lf 34638710399019) (lf 14564384967) (lf 1144045712696983758)) (node (node (lf 29139809902627) (lf 11275477032) (lf 29139809902627) (lf 29139809902627)) (lf 140200686117039) (lf 139103053766869) (lf 141304224751809))) (node (node (node (lf 368657) (lf 3408183) (lf 368657) (lf 368657)) (node (lf 3020251173) (lf 117659958689846) (lf 3020251173) (lf 3020251173)) (lf 1646665) (lf 106993846205060452603936802)) (node (node (lf 810733704834072708) (lf 3482023) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 11363464596172608667668) (lf 16913219708) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 14966972615) (lf 130857723322570)) (node (node (lf 14832607389) (lf 15436128358) (lf 14832607389) (lf 14832607389)) (lf 1548349) (lf 53332287332425) (lf 17181909208)) (node (node (lf 8412490009117514285188) (lf 1786001) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 141300197744829) (lf 53332690001999) (lf 3350935))) (node (node (node (lf 385031) (lf 3178821) (lf 385031) (lf 385031)) (node (lf 15906218149) (lf 126456320278586) (lf 15906218149) (lf 15906218149)) (lf 972891882211803272) (lf 1892455)) (node (node (lf 118209782145171) (lf 3219847) (lf 118209782145171) (lf 118209782145171)) (node (lf 104465954168982) (lf 139653412798566) (lf 104465954168982) (lf 104465954168982)) (lf 1008921229322158224) (lf 139104127639781)) (node (node (lf 10671579287) (lf 12080701492) (lf 10671579287) (lf 10671579287)) (lf 139100906021045) (lf 123709622493385) (lf 14020088513050138345532)) (node (node (lf 127005338443943) (lf 12080021528) (lf 127005338443943) (lf 127005338443943)) (lf 9445602263833815416992) (lf 140202833862863) (lf 3162383)))) (node (node (node (node (lf 1335443) (lf 3244315) (lf 1335443) (lf 1335443)) (node (lf 92919941079177) (lf 116559507521576) (lf 92919941079177) (lf 92919941079177)) (lf 125907571876035) (lf 12986944728738600517712)) (node (node (lf 663569) (lf 3408215) (lf 663569) (lf 663569)) (node (lf 12819226791) (lf 125357748158536) (lf 12819226791) (lf 12819226791)) (lf 7315628109) (lf 8121016361)) (node (node (lf 120407060603027) (lf 1187845) (lf 120407060603027) (lf 120407060603027)) (lf 136902151184567) (lf 14564368533) (lf 69826438324327)) (node (node (lf 1335331) (lf 15436144742) (lf 1335331) (lf 1335331)) (lf 69823216705583) (lf 53332555767837) (lf 140754603065566))) (node (node (node (lf 581639) (lf 3260715) (lf 581639) (lf 581639)) (node (lf 102816082665643) (lf 14631206964) (lf 102816082665643) (lf 102816082665643)) (lf 98531217785703672605851654) (lf 9445746397716005126304)) (node (node (lf 1220629) (lf 3228003) (lf 1220629) (lf 1220629)) (node (lf 3557187603) (lf 123159664394326) (lf 3557187603) (lf 3557187603)) (lf 7449747535) (lf 61030076801099)) (node (node (lf 4093878293) (lf 13422862408) (lf 4093878293) (lf 4093878293)) (lf 94905178124558541550665770) (lf 999917878962077846) (lf 1144045712428351662)) (node (node (lf 55528894341157) (lf 12215001142) (lf 55528894341157) (lf 55528894341157)) (lf 140200551866551) (lf 139103322218709) (lf 1157564759124410560))) (node (node (node (lf 9887797121271134814212) (lf 3178809) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 4094042157) (lf 126456051843126) (lf 4094042157) (lf 4094042157)) (lf 99135164195684672269221896) (lf 59930162520133)) (node (node (lf 30238247673875) (lf 3473779) (lf 30238247673875) (lf 30238247673875)) (node (lf 103366442524820) (lf 128657893703776) (lf 103366442524820) (lf 103366442524820)) (lf 53331750412361) (lf 1941613)) (node (node (lf 2214846487) (lf 16644087928) (lf 2214846487) (lf 2214846487)) (lf 68723570860077) (lf 48933972287513) (lf 140754200232120)) (node (node (lf 30239321546787) (lf 15302008932) (lf 30239321546787) (lf 30239321546787)) (lf 141300197744817) (lf 69825498701855) (lf 3514795))) (node (node (node (lf 647215) (lf 3227975) (lf 647215) (lf 647215)) (node (lf 3288719403) (lf 139650460008506) (lf 3288719403) (lf 3288719403)) (lf 1486230763086635074) (lf 56631493189671)) (node (node (lf 963870385950048390) (lf 3441021) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1515577) (lf 138555109113976) (lf 1515577) (lf 1515577)) (lf 1745043) (lf 139104127639725)) (node (node (lf 14966579351) (lf 12483354682) (lf 14966579351) (lf 14966579351)) (lf 106115557138589) (lf 1008925627905638600) (lf 141304224522429)) (node (node (lf 127005875298467) (lf 13422362648) (lf 127005875298467) (lf 127005875298467)) (lf 6644359235) (lf 140202699612367) (lf 3293455))))) (node (node (node (node (node (lf 286727) (lf 3277077) (lf 286727) (lf 286727)) (node (lf 8486322024707362447494) (lf 15301640216) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 1630403) (lf 8265145767599913156766)) (node (node (lf 1302663) (lf 3342667) (lf 1302663) (lf 1302663)) (node (lf 7449468971) (lf 15033958496) (lf 7449468971) (lf 7449468971)) (lf 129207314768067) (lf 15503769766)) (node (node (lf 84628054252200188107210772) (lf 3383707) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 66524279136297) (lf 1794195) (lf 1067481769849749676)) (node (node (lf 53328528777241) (lf 14227767303) (lf 53328528777241) (lf 53328528777241)) (lf 139100905971869) (lf 122610379350171) (lf 139104060407996))) (node (node (node (lf 73733) (lf 3178789) (lf 73733) (lf 73733)) (node (lf 792726454291169416) (lf 126455112319016) (lf 792726454291169416) (lf 792726454291169416)) (lf 125908377215173) (lf 141302345490653)) (node (node (lf 1204243) (lf 3277149) (lf 1204243) (lf 1204243)) (node (lf 3288703017) (lf 139651399532616) (lf 3288703017) (lf 3288703017)) (lf 14027432133) (lf 8121000009)) (node (node (lf 120409073868947) (lf 11274616837) (lf 120409073868947) (lf 120409073868947)) (lf 136902151184553) (lf 1761367) (lf 140203773485287)) (node (node (lf 6644097059) (lf 16912449543) (lf 6644097059) (lf 6644097059)) (lf 106115691405495) (lf 12839366271999003951132) (lf 141304359002361))) (node (node (node (lf 1122313) (lf 3375413) (lf 1122313) (lf 1122313)) (node (lf 129204361715875) (lf 136351522422836) (lf 129204361715875) (lf 129204361715875)) (lf 127007486189767) (lf 6778806339)) (node (node (lf 46731190542357) (lf 3359083) (lf 46731190542357) (lf 46731190542357)) (node (lf 31339638579221) (lf 138552827412566) (lf 31339638579221) (lf 31339638579221)) (lf 14027448523) (lf 109412288176133265261412394)) (node (node (lf 12684861595) (lf 1785861) (lf 12684861595) (lf 12684861595)) (lf 105016045559963) (lf 48934106603545) (lf 1007715)) (node (node (lf 125905692565667) (lf 13422362641) (lf 125905692565667) (lf 125905692565667)) (lf 7084410014100092207262) (lf 139103053717661) (lf 3187075))) (node (node (node (lf 1679517) (lf 3522875) (lf 1679517) (lf 1679517)) (node (lf 11879686315) (lf 12886425658) (lf 11879686315) (lf 11879686315)) (lf 114912455614601) (lf 13134568224772871192612)) (node (node (lf 47832446984211) (lf 3408249) (lf 47832446984211) (lf 47832446984211)) (node (lf 11437260579666835947558) (lf 128658162139236) (lf 11437260579666835947558) (lf 11437260579666835947558)) (lf 101553310987325458780586000) (lf 68726792478797)) (node (node (lf 6375596059) (lf 1187847) (lf 6375596059) (lf 6375596059)) (lf 11658900734477227884572) (lf 66526426767385) (lf 8523833403)) (node (node (lf 56628540203047) (lf 16643981329) (lf 56628540203047) (lf 56628540203047)) (lf 141300197695665) (lf 123710025195735) (lf 3227913)))) (node (node (node (node (lf 9518817198302440767492) (lf 3375385) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 2751782949) (lf 16912449560) (lf 2751782949) (lf 2751782949)) (lf 55531042021443) (lf 9371950412022486253726)) (node (node (lf 1695903) (lf 3375445) (lf 1695903) (lf 1695903)) (node (lf 11879702699) (lf 16644571256) (lf 11879702699) (lf 11879702699)) (lf 5167996997) (lf 8121016421)) (node (node (lf 1269787) (lf 3506559) (lf 1269787) (lf 1269787)) (lf 66524279119897) (lf 51132995510293) (lf 7449960551)) (node (node (lf 123705863954589) (lf 1785863) (lf 123705863954589) (lf 123705863954589)) (lf 9298023808194401632412) (lf 14967070923) (lf 1720444884832075870))) (node (node (node (lf 1122437) (lf 3211559) (lf 1122437) (lf 1122437)) (node (lf 1400875) (lf 139649252048936) (lf 1400875) (lf 1400875)) (lf 8412670172895966150788) (lf 141302345474265)) (node (node (lf 10109040946669330530323) (lf 3375457) (lf 10109040946669330530323) (lf 10109040946669330530323)) (node (lf 106114751766697) (lf 125358553464916) (lf 106114751766697) (lf 106114751766697)) (lf 15906480325) (lf 991273)) (node (node (lf 2214830107) (lf 12214255621) (lf 2214830107) (lf 2214830107)) (lf 1116998273120764072) (lf 1540279456911376406) (lf 140203773485231)) (node (node (lf 11476983971) (lf 196625) (lf 11476983971) (lf 11476983971)) (lf 106115691372719) (lf 139103322218715) (lf 141304358969537))) (node (node (node (lf 756683911430455428) (lf 3506485) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 1053937981860438178) (lf 12886392886) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 127008023109831) (lf 6913024035)) (node (node (lf 99516339626131) (lf 3285391) (lf 99516339626131) (lf 99516339626131)) (node (lf 11363464596172608782356) (lf 15436824678) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 13893198023) (lf 131407546245291)) (node (node (lf 14832378013) (lf 15301640197) (lf 14832378013) (lf 14832378013)) (lf 855787295844155546) (lf 66526426882121) (lf 2039929)) (node (node (lf 125906229469349) (lf 14362001425) (lf 125906229469349) (lf 125906229469349)) (lf 9371810785588483047582) (lf 9298167940976811278492) (lf 3260675))) (node (node (node (lf 385041) (lf 3309887) (lf 385041) (lf 385041)) (node (lf 11879686309) (lf 14631256122) (lf 11879686309) (lf 11879686309)) (lf 936859236700815496) (lf 15369535652)) (node (node (lf 84023517546408279781031942) (lf 3506553) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 11437260579116744491030) (lf 128658296356966) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 123709085556937) (lf 8389500973)) (node (node (lf 10805829787) (lf 11274616839) (lf 10805829787) (lf 10805829787)) (lf 139101174472891) (lf 123709622509769) (lf 1711436586065690716)) (node (node (lf 100616656707747) (lf 17046683665) (lf 100616656707747) (lf 100616656707747)) (lf 9445602264933595545760) (lf 123710025162959) (lf 3260685)))) (node (node (node (node (lf 1204359) (lf 3522841) (lf 1204359) (lf 1204359)) (node (lf 89462576903014139050622984) (lf 102265856147496) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 97926681079912863791333380) (lf 53332690051105)) (node (node (lf 139273) (lf 3490133) (lf 139273) (lf 139273)) (node (lf 11745452199) (lf 117661166649416) (lf 11745452199) (lf 11745452199)) (lf 7315529805) (lf 843849)) (node (node (lf 102815008792731) (lf 1089543) (lf 102815008792731) (lf 102815008792731)) (lf 101717107974313) (lf 1531274456545656852) (lf 8523735143)) (node (node (lf 1008894837821505680) (lf 15301640199) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 34638576148527) (lf 1810525) (lf 14093884496544365527102))) (node (node (node (lf 73735) (lf 3162411) (lf 73735) (lf 73735)) (node (lf 58827831894059) (lf 109963242962996) (lf 58827831894059) (lf 58827831894059)) (lf 56630687899719) (lf 9445746397716005191888)) (node (node (lf 10403111059) (lf 3514795) (lf 10403111059) (lf 10403111059)) (node (lf 3691421747) (lf 138552693194836) (lf 3691421747) (lf 3691421747)) (lf 5436465227) (lf 61030211084387)) (node (node (lf 2214830101) (lf 1572869) (lf 2214830101) (lf 2214830101)) (lf 34638710399003) (lf 122610110881991) (lf 1144045712696983726)) (node (node (lf 55528894275619) (lf 12080021521) (lf 55528894275619) (lf 55528894275619)) (lf 140200686117023) (lf 139103053766861) (lf 141304224555201))) (node (node (node (lf 630801) (lf 3424567) (lf 630801) (lf 630801)) (node (lf 4094009387) (lf 14631223350) (lf 4094009387) (lf 4094009387)) (lf 44535120453701) (lf 1876069)) (node (node (lf 954848892909928580) (lf 3359091) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 103916265447589) (lf 17047437438) (lf 103916265447589) (lf 103916265447589)) (lf 16040714439) (lf 130857723322538)) (node (node (lf 8117414157133615939732) (lf 15704342533) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 33539064504365) (lf 66526963769429) (lf 17181909176)) (node (node (lf 8412526040113556504708) (lf 15033171985) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 106115691389105) (lf 69825498701911) (lf 3416479))) (node (node (node (lf 647175) (lf 3195205) (lf 647175) (lf 647175)) (node (lf 15906349229) (lf 128655343566906) (lf 15906349229) (lf 15906349229)) (lf 1663051) (lf 7449927779)) (node (node (lf 118209782210711) (lf 3375485) (lf 118209782210711) (lf 118209782210711)) (node (lf 101167352037526) (lf 136355146301546) (lf 101167352037526) (lf 101167352037526)) (lf 1761493) (lf 130307900350669)) (node (node (lf 12819095707) (lf 12214255623) (lf 12819095707) (lf 12819095707)) (lf 139100906021037) (lf 136904298930389) (lf 1711436585126035516)) (node (node (lf 127005875314855) (lf 12214255640) (lf 127005875314855) (lf 127005875314855)) (lf 4765294659) (lf 140202833862815) (lf 3211535)))) (node (node (node (node (lf 1597587) (lf 3277083) (lf 1597587) (lf 1597587)) (node (lf 101716705222823) (lf 117659019165736) (lf 101716705222823) (lf 101716705222823)) (lf 125907840311491) (lf 12986944728738600517664)) (node (node (lf 1187977) (lf 3424599) (lf 1187977) (lf 1187977)) (node (lf 16040452263) (lf 126457259802696) (lf 16040452263) (lf 16040452263)) (lf 14027432139) (lf 6912811049)) (node (node (lf 120409073885339) (lf 1089553) (lf 120409073885339) (lf 120409073885339)) (lf 136901614297257) (lf 14832803989) (lf 69826438324303)) (node (node (lf 2617548835) (lf 15704342535) (lf 2617548835) (lf 2617548835)) (lf 69823216705567) (lf 68725987057741) (lf 140754603065534))) (node (node (node (lf 1122439) (lf 3309867) (lf 1122439) (lf 1122439)) (node (lf 102815948431523) (lf 123157382692916) (lf 102815948431523) (lf 102815948431523)) (lf 98531217821735768159698950) (lf 9445746397715736690848)) (node (node (lf 29138736029715) (lf 3309923) (lf 29138736029715) (lf 29138736029715)) (node (lf 3959873587) (lf 125358687682646) (lf 3959873587) (lf 3959873587)) (lf 6375989323) (lf 61030076801067)) (node (node (lf 6241361941) (lf 14227767301) (lf 6241361941) (lf 6241361941)) (lf 94905178124558541550665754) (lf 1777753) (lf 909421)) (node (node (lf 88255274378863047984037892) (lf 12482723857) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 140200551866543) (lf 123709890928797) (lf 1157564759124213952))) (node (node (node (lf 1286289) (lf 3359035) (lf 1286289) (lf 1286289)) (node (lf 4094009381) (lf 128655075131446) (lf 4094009381) (lf 4094009381)) (lf 114912455614661) (lf 59930162520101)) (node (node (lf 47830433718291) (lf 3506547) (lf 47830433718291) (lf 47830433718291)) (node (lf 101167217803412) (lf 136354475212896) (lf 101167217803412) (lf 101167217803412)) (lf 6510223439) (lf 7315742821)) (node (node (lf 4228128799) (lf 16912449541) (lf 4228128799) (lf 4228128799)) (lf 68723570860061) (lf 66526426865689) (lf 8523849851)) (node (node (lf 30239724216359) (lf 15435874321) (lf 30239724216359) (lf 30239724216359)) (lf 106115557171361) (lf 69825364418639) (lf 3547567))) (node (node (node (lf 9961593105864873607174) (lf 3342663) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 4228259887) (lf 13423345736) (lf 4228259887) (lf 4228259887)) (lf 120410416455883) (lf 131407143297191)) (node (node (lf 18143619768341) (lf 3473789) (lf 18143619768341) (lf 18143619768341)) (node (lf 31339772813353) (lf 139654620758136) (lf 31339772813353) (lf 31339772813353)) (lf 1794263) (lf 139104127590605)) (node (node (lf 14966841503) (lf 1572871) (lf 14966841503) (lf 14966841503)) (lf 139101174472885) (lf 1117015867454570708) (lf 139104127525053)) (node (node (lf 127005875364007) (lf 14227767320) (lf 127005875364007) (lf 127005875364007)) (lf 13356277955) (lf 140202699612319) (lf 3326223))))))
set_option maxRecDepth 524288 in
private def p2474030 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xa400089130f561d444b188e511ce175c3f087d7120a21243c9878f051a1c6403f87f717421f2c495881b05a20b541998110973b016448d80010c22062c5ce8820983b1d445df8792983714ac261878e98330dfc18a83ee982f085c4934c1586ea0d32609c31f05e9304601680290a29303e18c8756981b073c3364c0b86320bd2604c02d00521d4447387d7112214544a384f9127d301e3ed8834980b1d34423890711ad300e34a895298030dbc1a64bff8e0201aa5fec3270ead2fee2cd851897f31c643c74bf7928613fc4a34bf591ce2fce47d88f897e315c45f7c7b90ea92fb62b6875a97d30c7c5f44beb8ada1d625f4c1f705ed2f9e3d7875697cb1ebc5f0c3230ead2f6e2b98754978b2cfc4234bb5875a2cca5d5c7ad0ea92e8618a82f4971f1d44016802911ce1f5c448882f8a2a2e8219dcbb510a507a6386868280070414081816301b6076c5c78927178a0394497800317562f843a4892f124e076c5ed4003925e249c0ed8059000600044898395051207a441787cb1036044419d833705f20c7c4ad802b17a224ac5f1cbd705992eae06d8b8f178a0394497892703b62eac5f0c95b063e0bda5d5c0db02c6040c0828b8f178a0394497892717c2076c02c891b0002244c5e882fb12560ae4499811117560ef440d84b512c61f2c3fb875100fe23941458bde97c3040c0828b8f178a0394497892703b6036c5edc02b00522f445ed4bdd8f6a1d5a3efc7df10a12f164a18b8f124e043c06d8bdd12b6076c5f08953122a24740128b8700a2060c49b832704560ab45e24be1926e0c9c3ad85730d2e24ea5eec1db0d2a2f744a94bdf8fc224143c84bdd8d0e1124356893a97b724ac5ecc2d117af21243eb8bd591ce1d425e9c38100d52f4618b82f6979f1f7444b48c38a2a230c46a889497771ebc3da8bba979b0b445e5c897179322dc4274bc791f622425e2c91d122a1d6c3ab868707ba113c29b818101252f0e192875a97830c840e78224977f23945dec90712092ee60e782da971f036c5c780e5125e1abc5dc895a9777258c3af895e9773076c17b831d126d2ede4828bb58fc22e5e47287509063238c4184b8f82c60164000891312862e3c5cb4bb38f6a2ec618e8756971f076c0f18b8f12a52ebe19e8bad8fc2217a5d5c2fb123a24541dd83b901252ea63d58780974f0ae45d2c02b00520b425d1c31d0eb12e8627b893e973f109c23a4b9580fe2e543fb4b9d8f8e20640894b9b8dea1e0a5ccc5790ea92e5e0778809172b1f2c40d81129727227c5c8c8eb12152e3e5c386b1127521f6471887c971b0c545c54b6d96da21225c5c37f07e92e2618c82f6970f1124343483d919e20f25c2c2b906b60b325c1c64d0e992e06256806a96ff1bb4377805c96ef128c5bb4b7d87f2123c23e8417110623cc43a4b7b8cde19b4257842a96cf135c5b34b758e66135c0494b7384961b6a5b5c6450dbe1b0a463c8f7120e231a5b3c2a101252d2e5a58add0ec22b843b28ae316ce2dac5b9878496d72dd45b58b6716962b743b28ae30ec22b8456589d9132a25341bc837700d62dec2ca847f16e21e925bdcb4b15ba2dd45b5876515c60d1c3d24b75959616445a58add0eca2b8c4ca89d915962d741df894d169e09141a94b6b96962b743b28ae3132a27645658b7516ba1ccc56d876115c22d9c3cc878506f225341bb806b0f021bfc5b54b7981f60bea5bacb6716962b743b28ae30ec22b8456589d9132a2dd43cd8b7109a616541a3878496ef12943c04b7596962b743b28ae30ec22b843d08b738f562a1a11ec23d069d2dc61e083bf01252dbe2c5834c96cf2d2c56e876115c22b2c2db89d9129a16e40358377132a2d9c2c5835096db23ec4734b6b8d1a2b620f2c0e901ce07925b4ca05019228fa0f2c1e503ce2cbe597800e96cf08fc5a74b65817a144a5b1c40b0cd52d2e5a5824b132a25345a78aca96c303941744b5f96ae226a5aec5ff0bfa024a5adc7d710920b3a5abc7e1111d2d0e00781bd16852d3e283850500452d362db806a969726544ec8b4f15c62d5c5a586db169a2b2c242809316b30efc1a94b57969e2b8c5a683c106a52d561bc8b34969f2d344ec894d0ebe2b845aa83510ebe2b841bc8b4e96ab1b6459a837906a12d364ec8995129a2d340a38acb024a2d4c5a58ae30ebe2d3c5708b350db12d4e36b86db04ee12940354b4d969a25344ca89d9069605dc5a986d70db612945aa80231596047c242806b012609d414e81b096ab121c5654b5382ee27644ca894d0542024c39684d315c61b643af8ae11596047c59a4b5183b606cc0d84b4f93b225343af8ae115960ddc241806a969b049c5654b4b8e5e1cb40494b498fee2d1e02e87cb0fd51f163e2800e968b003c5a1c05d0f8a23cc3f44b4191ca2cfe4838852967b1e9c3ce4b3b8f4e1e7a59cc88311e6222259bc6a115b12cd637e86fb00d52cce1b4834c96630e6c3c84b2f80fe1f2447a87f6965b1f2c595c7f700fd2ca63b78b278fb223f2592c69515b52c8e280850300452c860f88686963f112458ec1f70d0d2c6e0e082de96332c0c3a84b178d2a2a2a58ac69514b92c4e0e7866e96231a545214b0f8d2a2ac2586ca4f16170c0c51a4b07960e2c26574868d15e12c1e3508b058d2a2b92581cb03160a2aa42a58aac960b155c2a28abc96072ad4562854115bd) (q (ReplayFast.packedGroup 6 0x1c3434044598a5e116408447c991ea1f225a4cb4900fd3396218852e99c703942974ce181ca0baa66fc2b705d1335e4488cd699bb0c941164cdb8b6a275266cc0c5059d335e0d9853f0146027c34786910cca08b44f489c9064a15e44dc89cd19ab26c4669c0c90a2933462d789d4999f1fa402e4ccd8d4e2722594cb2911d1332e1d683f0999308ac0fb89bc998f14fc4d88cc58192144a596cb2d0fd5330e1878750998314ac28a8431081611ba65fc9f10f8f17ac4ea47c58f8e1f1265ec39506aa0fc2659ccb3137932ee5948892997323bc5e78512996f23f43ec8cb591d21d42659c3b307e532c606482ce995f11bc4e44cad881232642c4878096732ce423e488391e6220a1c6c401094210ba1c5c38d00ca0e2a655c75f0ee623dc3f08905166132a618d8ca783ee08aa5e9c38317a5329625584a70cd5328e0fd868299430c6c1794c9b9936327e2e086ff0f01326e5ff8c9a993b064c2e1863a99371e043c185c317a532665bb8488992f1e743d083b716cd3256256842a9927324454d8571152d32462b9857b1579323e256842e991b323450d86a51539323635886a31449322e55f868d1581322664489711436024c34b8731144d3226358898501261a643988a9e990731fc37f87011905321e0198035127a1aac642c66f12a1320e5a6806b19030e0c3c24c7f8f021e0c1c08b4c98fb0c2c024810c969b16e45a64c7b87661e8263cc37f05b931de223868098eb10743374c738a8a3042638c2ad0455220646a888098df109c636c6dd0cd531ae218868a98d30e6c6204c67978e239a632c27300d5312e0ed8682987f2f1c28c4c3d85fa1d6261bc7e1113614aa615c76f18132ef447b4c038bae31045fdcb930a552fde475889e97b300044914b8f920e226a082cb570f1d000606d800112b60414072892f18062e3a436c07f074a1fec467886c89d713ac2594b8f987e0004604895a820b30fc000895b128604141878b8e897b00ac01482b717b10416000895b020a24bc49580db0d2a30dc4a944bb897612f25ddc34b04962c8a49dc2ad07d522b6016802917f51ffe1b482da820b000461f81048fab22b43e8c07f0faa1ffa082c95b06121d4447387d7112204144a147cb8ff61f4445485e280032fdc0728001125e312c5dd8936820706ac5a7400181b62fdc072892f000230fc08187cb18a1217e1ca8c4090930d6c19f47cb85fa00ac0148c610f9624ac49b87b90f6a1ebc624894b12be258c49985d705720d6c61582d3127e21242bc87d7127622c427286228f9731846058395126e1ee43da87af1296257c4b185d7188224143f088af0c46187c272859b127615e449f400197ee039449780db000230fc62587cb187a252a3e5c92f18ca1d4c49b87b50f5e31244af89631266175c42f892b17420e5462089050fc2211c44787ca90bf00ac15c835b170a211c42587e10fb2217c48288fd06821e3c3b8822f0e1a1c4436e86d712ad31964978c57126d318e44888fb1161318617e875a98bf0c643ad4c3f987e2fda62ec3750f0d316e093835298b30dfc3c24c57863a1d6a391c7230f1d310e18f875a983b14fc3ad41118a7e2f0a000c0db021e00045fb80e5125e044449b40018002036c5fb80e5125e30fc6218c1d12b53156213866a983b3074601c311061e249c4958bd103ee300a627c3b31741307601480271839310e5fb80e5125e036c621839500b224da593cb271095310e5fb80e5125e000461f8c43189e258c62887af126d30ae2cd8c2b1821314e5938892989f00045fb80e5125e30fc6218c4f18a30bf43ab4c4f98860bf449b87b90f6a252c4af85d70f2624143f088af0c46187c272859b12761f6c49f4c4d886e14aa621c029004e043440787e1120a310c625cbb1126d31261d382f4988f07dc3414c45877a0d32621c9370f721ebc4a589631883175c3c94c3f8a7e154c2a6895b12961d5461ec7b9126d30ee398879c987311243404c378d5e249c0fb8bd0986b2ef44574c33805600a4013810d05aa30c66108810985f0a740494c2d8fb222ca615c8970ee61f744804b5796ae2412614c3190eb1309e2ed8c258c4612f625e878e98470c8c3ac4c2191f6212260fc3270eb530763a88c19821a305e4778b9d916e20525c8cb910f21246e14d8352922b0d541a648358fb223a2417c3cf05320d4240cc8f31031206e29f8754898b1e4c26287908667165c1aa8784820b00b4014882e800723d440d400182c6043c06d8103020a000c5fb80e5125e24dc000811182220ecc1d389630ece24ca088c91d122a0ccc4af87630ebe251c499896306a604443d082fb052e2d72199c91d122a300449987670ed2258c4ab89470f561e7c3d0872f16b9000649b892f03062e744a58001072a0ecc4b185d70666256c18e8bb312be1e4c48287e1108e223c3ab87cb863a0e9c49983d500562e14608892b127e2e2416d87cb124e1ac449d87db8af21d6a3e5c1f7039e254c346894e8667175c60e4001926e24bc000895b00b30c7417a4001926e24bc0158029004e1d4447388ed0fae1f6c424883500022e8449582d506aa0fbc1f8831b054a305a000c92f126e252c000810f00b224cc088c2f507c20d3202cc95f0ea2239c3eb884900562e145d0892a8003043c0008c191256016415c8c0112650166015802917b1000602c891b0056) (ReplayFast.packedGroup 6 0x17c03182f1112218bc2e885791392148403087091b5d2246178806100c61d5c38489d500c2017c490896900c622442e8857b112e2774335866d0856349401083ff03a6086c34348978af63402448c5210af219ac6a689c885e336d44ea85af13b214fc4f28083010a0bc43d389f10e76175c38887650d021e3c2188bfa85e336d44ea85b5139a22444ee875705fa24844b482f1063226f444b8d938cde34960e48b4e912f26c46da80e50a4e27542d785b50afa273429f8083010a165c20584610a221a04447873b120e369c429889b1b250bc62cb85831b6a27542d785b5139a22444ee875705fa14fc2938083010a26e469289b10afa03246638897116e213c6dc866f08c21a1c340873b0f420e541788d95137936e64ea892112d206cc16882b913822d3c2c581ad06a136de35889b49a4b0bf44ea85b5139a165c1aa877f0cd619b420581b30a22225c45b884f1a460b52448c7570fae22446924db593aa36ce27f89d09b631a5c4e4481391d6204a6d7c6a31a3d36b63da87548ad715ac4f04cad90e6216a2b5c68f0d3627744e4856b195936ae1ca83f09b531d943c84da7872a160c3d087ab1389368e20985189a1f1bac47d8da28837029404f8969010a11cc23a841b08a533ce05180a1072a33cc68783f299e7028c0508cf29a73152469c4da583e21a0a656c69b1959368e47c876e995b27245cfc0a5013e2e7a461c8d511a50d16030805f010a1e9c3c187590f420f4c4618389068a32b436c4da18ef21d526cfcc670a2135ae6b5852a9793225c5e482ce9b3b1c5c21b8d9b97f61e3a6ccc85905d1365e1808d949717028c05083231715142600e80210a11365607280c9056e144c1748b3f111d364e29782ed1b2310c46c7c1db0d0d079617481e505cd1fe63fc807e971b0c2418789c5137a2e344dc4cb3996627126c6cc350c3d362e459862499930c4466489b49b131eac63d4d878c4a22d645b88b49b0b1d84370876e9b0713e42e84d81836619ba463c8c70d8535fe16e82e1039e0cb26becbf50eed35ee031805f0ba213e42e74d798862036c2984d778dba19b26bac4f913a935ce3d780a301420ecc18e83f29adb35b44da4d718aa626c26b7c76306b61dca6b6cca913c135ae5c788ae9ad316ac4ea4d678e2e1e3a6b2c56d0ea9358e48187df0599358660487729abf1dbc6aecc090f1d356e4ec85651361356635689c89aaf0e9c4e04d5597e622c26a9c75b063a1efa6a8c1cf045934be3c787950ece0e546974d4f93d21a844ee4d138eca344a6a6c6a313b9352e052809f08e5352634689dc9a8f1a544f04d45814a027c6a1c4490ae611ca6a0c5730eb534fe4d881b31a7b03241684d3b8aaa34e6272861c9a6f0b9c69ac90b1a6723ac42b4d318dea1b525c6c0a301422e32697c34d1381216645188b710b134b644e88fb11b134ae2958b5f0a2134a6051809f0ea20bf41878311137226d4664822d13c2073c34789dc9967028c05082fd061232ca616cc2d11d1349e1aa87729a4b26e4691c0c91361346e2188d1a9a432e3c47245838b06275268fc66b13b93476072852c9a3711cc4e44d19810225a405c80fa9a2f03943f0c7e1113614b25f4cbe9059d34560428c29995a1b52461c75907a6020c040837518520f1a3ecc5eb0c791f5e68a87d90ba626c43eb86a50d1a26d44f08d05137a039446187570f420bf4192839513720adc1688bc5978a0ba2461c9e50dbe1e9c46189ec9a0b028c04f8ca7863e329a5f4cb8f108d1f6629f8d010af227343ec8d15136215ec4ec87d713ca195c03180610d4a1a3438389b513c22fa43a487610ed227b44e087a70f061e041ba83550b2e26e42898bcb05a52fa65f487e1111e144c2cb859b13da34143c04d159a0215ec4ec8579139a14fc4f289f10eca175c3ec8d138e221e3a688c70d0f1d330628381288fb3029404f890512161f843ec888f113e3302687c31d13792fa644d852d01b603945f489bc9a070c943ab48c393ca19143eb88c313b21d84687859b1a05343e29f876f11fa1f6444985131a053326051809f05fa0c246644d0d8d4227a2685c1fd0d1534260fe86869a0f16bc3c24d058f4e27c43888cfe9a0727342bc8d018d46272267fc5d70f1d33ee2cd8cfb0a25230e29f857b0aee27244e684131186199a3ebc7d7138933f6388879099f7314c3ba4cf98f4e1d5a448c32519e91f5e3eb89e911220c9c19189b5037626e2448c1b3112233d635289b49123028c04f822c8fbb0c6416d47d78a7e1f743eb88e7112133ce1ca839b07e20dbc4e048918366028c04f86a9136a08b417e87508fbb1f744da88910d5227a2448c7dd136a06ec4dc88f911b222440d9866519e614fc67a89cd0af21aac4e44cf790a6241c4074cf58a2a02f416f4cf3863226f435589c90af227344f286450a7e145405e82e106aa33ac4e0837513da33c63b086e50ee133be4b3891d012a03040638b4499d71da415f874c99af1e9c3c047dd91b206cc4f286450cae028c04f806300c2335c4f086a113d2089c11681db03ee0bf43a98325137a26e44d882b70e0e33ac2058cef0fba2742677c5730ada272420989cc8fbb26c429f80a5013e149c07282eb0e9a21643b087dd13da275445187810a5e16bc2da8ced886211bc2be4ceb912214fc35189c90af2334c4e64ce985ce2e465c8885699cf))) (q (ReplayFast.packedGroup 6 0xb9a71bc3a31c6b17743c94b7f965a2dfa062c0c506c60b3a3e5c13f059d17ce71a809282431f2c03f40f3931227344a0870d0e2e2ac43408683089e11340fa81f10126008c2f98191024203cc0c04e359c6a0d323f8c05d11561fc26ffc3eb032606446ff834c9c6b04840114e338ec238c637087709c5f37dc51c4e2d856e039418082eb10b214c2715cbf3113938a601180bb0699389e6898e2598123612711c5d70bbe01fc3fd87f5119e23cc41287e3009a042408580c5031538863af87708f931f240074e1f8e1a1c5c61c8ab09c0306cc7004e1d86aa0d2a43bc8f510ed386e1b787829c331c3467286809c2f23ac44f852c9c271c343c68e129c2b10c42984e1398d614c2708c06b0dee378a707c1af0695376e3868b5d88621a0242dcb5d1555011e15b84550416272c49f89870f5e1ed43dc875b15722adc556853f13fe0394180885b05d6076c115804708d2042c40a88b7121e33fc38687170d122ac242dc0e50bae1d7c429885b120e21cc457880f1222188c0858cff1b9e137c026871b1bb5383607289fe9c1737b452982b7155e1ebc55c89ff0ebe1bac07283010ee223f4475884b10ae0b3417581b303b60892704cb931a39381e22286809c0b23ec47c877096472c845914e03939a25041aa836f06da0dac1668ab700d606cc3af84250ee2380636e86729bff13fc281812a9bfb092c1a54dfb869a37cc1f54df983660b326fac35507c637d26fbc1cf0ffd37d616681b3044937ce0b78143032d37c66f38ab49bdb0c6c17981ef1bd937be3af86eb0ee137b64c489411bd72d3c5554de98d2e2a526f3caa90aa627fa3f0c7e111c9379608d834c9bc710943354de181b60be26efc3530696051c5a94ddd85fa0c0c51c836907d5376e03f8d490fc51c1637a86d68e071c0c034870496d71d845b5487b91e621ea6ecc1f705e5375e15f839b067d37565988a4e9ba707f417d4dd180ce019438343cb888e1a1a1e4c3cb011a0f2209cc8fd116616843b981390c3d373e1d18dcd8bc21e4a6e5c0e50aa214ba6e4c3bb16cd2f8e3a48be29b8f171c2e2806a9b8b17042e1806a9b870f841ea82f29b83019c0348388879b05fc1e64dbf8a8214426dec2df05b6054406b4b7b96f636c601a866e9b4300cc0e18b2291b323643a64d97838619b2617c043185d36564c880929b070f143d04d7b85720adc5264b7181262dc430187a09ad726940494d4f96ba10262ca8409091534b6321864515dd33ae6758d2d1a39352647987f49a5f10042454cc795a615e454c4c298e9a34b42954b7989f22b525b7c7a50f3a0eb43e148938206353a317c07f01d61fec467880c8a430ae41664345877a0bea081c10313c235244498db513aa18bc2da89cd0b5e27642a0810313c2149c052809f12d202142cb8b79139210dc1a289f10a42175c6b54345912618bc08185830106021459e87391b420d12449cdb513aa18bc2da89cd0b5e27642a085830b2e224c3d387a1072a27145c58d73137226f46cb89b09127165c2c18db5020618bc4ea85af13b216d44e68d830a82020c04289f10e7a175c449877d0ef235ec08189e10e2e275431785af13b236d42eb8d2f0b1a1b52449c62f13aa16d44e6859716de26e4614890b11d6224c6634c299b6a040c31789d50b6a27342cb85830b5e27646c1808501061cf461489f10206278438b89d50c5e16bc4ec8db50bae1dfc2c58d2e96df36d408189e10c5e27542da89cd13e216bc4ec85d70e2e165c6ca878f0f2a1d9c1ca89c106ea2dba6cac5411af5360e2a089e1010602144f287390e1e2cf44f887650bae1e3c6bdc90b120a23ac4838893113e22bc296861f136234e607f85129a4b1d84372876e99ff1d7c67f48918ebe1dba317c62f1b6a040c29388910837278434b841b139132be16c866e912318bc08189e10af236c2317c10313c2160c05280a100be018c2e8862f0c7e15ec6d8462f9b6a040c4f08527014a027c4b480850c5e22444e48d4916f311d4239841d08a5224608182f18d2e2782081c2f10b06224408187a71a35040e17889d5112224844b48b4f0b12162c6bd89c1020616d40318505085e141c69289d91b6a27342a085270102165c4f885d70ece32bc6348793137a0e540fe8b78995f029404f890b120a23ac483889f115e14ac69c8431195d35ee12586d90efe0d42448cd251af5040e1788d2513b227546da892112d2165c6c189ed0b6a1bd44e6866b0cda15042058511111e241c44d88910e4e27c42eb852b0862040c3434d839a4a275402f80630ed6360a6c9c579173d34962c180a5014234944e4857b112e18fa692cdb50b060bc44ea8d2513e216bc4f6875f0b5627342938969010a165c22a85431b2a1c346dd89dd112e1d7c05180a11362364c4478893120e23ac48288fd0f221dcc1ca835507e227126c9c92112d2144c28880c90816364c4dc4dbb8dd6104c6dcc76f1b5f314c2884da791d6224a6cac6810a0a1142692c7ad1a371c9c3ce452193e2175c69d42f185e21d544f282f10a4236d44ea85971a3627342d58d250f5e2712692c9d913da1b843b089f10bae30ac6894d1b93ca0bc4290806300be142c2e888978f722712448c1030d0514866da89d5014a027c2cb85af0b6a27644e687550a821e9c4f887110eca175c3c7890b120a23ac483889f115e14ac69c8d1a85e3) (q (ReplayFast.packedGroup 6 0x2abc25183e7131227344a08dfb10b6232439d83cb03e2086c63a8e2891931be436786f70e5223241a74dfb85360d2a40ac7b115721edc55b875f0c362ad46f68a53120a03cc6fb8a3913fe37fc3f0cab508aa082c4e5893f130e2aa46f880e50ea223a447787e111d622dc2f0890b102a388c1d087909107216c441866e8be7070c10c85f30d0d353e5568ded14a6186c55a86a1155e24142518989139a25044ff85650ea223a4475890b1a9e2ae43dd885b0dea2acc68985d7155237e62248b229a9f37b4529861b156a1a84557890513fe15943a888e711f623e425183e7131227344a087ab0e621c9c3cc8733156e2acc0498d850b2e2aac092885b1a9e364625285948c37128c0798ded14a60c9c3d787b50f722ae455b8aad0c3637dc6c8875a8c372ae40798aad1bda294c4e683271a822aa467f890d11aa234c48488fb11f2242c475889f0bae1d7c55786eb0fea0a943b787450c36379668e89fe9b2328e415b853f0ae62aa44ff85d719fe0394180890b11d6215c44f82eb1b2214c23fac3271bf5128e3fa84a31c21216e335866d10b610940e6806a894737b45298ab101e60c9c3d787b50f722ae455b8aad0d1a2abc6a08df7155228e42eb8cff121623ac42b889f09461d6a33dc6cf0cd9128e15b853f13fe0c0407285310cf60baa1f3c3e7094639426b1c6ad1569128e251836f156e0da451c8ded14a60adc1b589cd12820db4035835507ce1e7c55c875f17fa2ad43508303155e1094335866f0dba358a5c1caad156a2aa45818685976e33fa251c3e7131227344a084a3055a0abc3fa834d06962ff455a86a1155e393412781f103861a143378447084a2326049811700d51fd65878df889470f9c4c489cd12820fb41938ab51c9e2c3a1f3c4a3055a0f8c3fa83e69107109438447e9884a19ba1f3cded14a6128c1f18e4915720f9c15782a501e6272c49f8ab1161e1a5c3468ab5152a2abc3da87b91a8237dc55b8aad155228e43af8cff056e242c484890d11d623ec46a88db11f223244698b831bca2acc370864b1b0a38ec3a286c10b3e1fa426f888308f937964e689411c9601ac555811f0699216e335866d083a070c6f280228947128c55a885b1c25241617e83031c5d216e6f68a5309462ad407989cd1282216c72a836906de0db41f2836b14723774482806a9ac71dc40d98d629cb323ac4254905956a2ae455b875f056e0d543dd86a109de2abc2128e4b15661b843b888fd11ee23ac483884b11d2241416687510f1e06cc29f85d30ce612c431c4e559caa25044c489cd1c9f1a0c0fa8e4e9caf07343364e55894638465878ab49c1723ec46444a3931225042518a950d2e2ac434181f11bd5128e3da8ab7064e1ee44e680471bf60d541b48a391c16350455440478f5e2ae43da8ab7064e1ee4556875f01e627344a08d41155233fc48488fb11f2011c1aa836d06d61dc403586dd1bc5011e1938df7147235045548ded14a60fac0c1804681e726244e689410e1a128c07982af17fa2ad458786ad0d421e7c54a8aaf15721c445598e4d06da3842726cddf04960abc15685f3069a393434286f7043e01ac0a183ee9ca7175c71640f3894603cc728ca950d5a37e65fe8ab481e7128c38680f306da27344a0836b00d61cfc1b48a3906de2adc6f68a53056e0d545fe8ab506061a8455784250f3e2ae43af87110ee22acc47e86f711d619cc4258df881e7128c1f68327156a03cc709c6ad15291fde264868081e7128c1f68327156a1c343cf8ab9161e0c8451c8ded14a60adc4ff82fd131227344a0871115661fdc0798aa90aa61d4407288e5120e214c44d82eb05d2076c70947f787e237cc72847eb8ebe38f438f807f0fee23d43f58e3b0dd21b9c02e4e51869e092472744a38e1a128c15683e31c922ae438b87f51561393e34186811c1e17ca726c6d70cda092c10c85f30d091fd64c489cd12821a0c3408e0f043217cc54a86a3155e38a41ff866e8be7111c22285f289471cfc3868ded14a627344a084a306aa0da41b7836d07ca0dac51c8ab700d60adc42d8ab90e221d7c559877111fa23ac42587f50d5a1a846ee82cd152a2abc0d986f71c3f109433947f589460dbc55b873f06d228e41aa870d10b62ae43af877111ee241c482871115661c6438d8ded14a60db44e6894106d601ac1f089cb130e2ad43dc8aad1c6e01fc3fa88f3118a387c3518aaf1c971bdc36a84a10cd5387e38b8ab504162a5435a8e1f0cae38667058aa890b726244e687af156a2c3c3d2868303ea216a702ce0511cd128e3868ded14a6392455c87170e222ac455984a301e61ee45548ab51c960c844ff8a390aa63862725c70d1c922ae438b8ab10e222acc25187b9156a1a8455780f3155237b45298df7147237c44ff8e1999860394472890711363862251ce49139a25047258ab50f761a8455786f50f0e1b5c36a84a3048601ac0a4834c9c9726244e68941064e0fac34186811c1e07d4725875b1c5211342be4e4b888e024c0b7834c9c9326244e687af156a2c3c3568a950f4a1a0c34081f5088e024c723c1790699391605f81069c872cd43c14b7f84860d2a596c75f0e321c6c5bf8e37165a38ea720c13f0ee535266a4807e96ff1d7c71b8e3d16fd38fe136824e8be317c43d04e3d8b420d8c3b94e3b8ee21dbc1b183610b3e017271cc28d0516) (ReplayFast.packedGroup 6 0x1fe3fe807e8fdf1fec03f405d8fe601723f6c7ed00b91f4e3f7805c801f1f4c00747cf8f9e003a3e6c7cd001d2056184881496332c6456f4b67808a325a5a7c7a71a292cc63b38c68965b01146e44b238f6e327225ec303097924160228b7481db00e40764189813206220c5c0990315033601480cc91f31d9c59842a981360aa20dfc02b037d03be01c80ee81d700e407541eb807607aa21fc03d087d10f601e843c882f00b420b48f1805a2df2273c09d09cd012e013804a809b009c02648e98ebe1e42469c7b51c35233619187fe91930c846fb489f8f6a2e2a44dc0351929216e01a8c8e89eb029427a4453808a114a228c04508a110b601a842c89e7029427944f1814a13c206ac03101a9036601880d881af00c406b42b181460ac215ac0a3056906560508194833302840cc404f807e013a0cdc0a10335014601f8050832f02840cb4857808a2d9a07cc04101f103ee02080fa81fb010407e42078086081a100c043040110ae01a842a8567028c15941d980660762102c0430409082602182088407010c101442f806a10ba0ebc03303ad075601981d483a700cc0e94853814237ca428c4a11a5d0e3601a838c902b154c072875111ca241c429889b05da076c67286888feb154c68e45ef8dee19b21f3c1550ba20cee0348392808f20541f38047074e294c1d68ab9131227341d483ab01260e543fa82fd064e0f641908ab513fe28e415b8851155a0cec2f788eb1216215a2f7c5ef09da384a19dcab505fa0cea428c5650ea223a4475890b10b6215a3fac7f510a1220e227868a90a32ad440a8047074e294c1d68ab9131227341d483ab01260e5444186a1155e37dc4828a39056e2142441c047156a20541d38a53131227341d483ab01260e544418a39056e0c0c19d4883956a37dc2514857872a26244a08da915662aac394885690b726244a0870d0e222acc5558857890a2dcc5a745ef90ae23a4174875101ca14fc55485ef0c7d212e24286d4902b38443fac3e717f9186e3468aae87cf011c1ed861b156a0f9c1d68ab9131227341d483ab01260e9c52983950fea37dc4828a39056e205455687b7156e1d7c19d884b0f22111c227890b152a2aa4475854f19690cee3868ce70d06111c22781db152a2aa4173854f0675205655a8ab90c221eec40a88519096111c709484b8d021a1c39481db15660b9c69a8da8902b1c343888ce71566133c69847f58c36128c55a47e1890a1ca436a461b87ce011c1ed83a714a60eb455c8989139a0ea41d58093072a272c49f89870f6a1ee455b8aad0c3637dc3ad8a390a7e1f84475889f0fea10c42278aa90bae14aa3fac98912822c846f547e18ebe23f44858b2d0f21186e3dc8aad008e0eb455c83db0f6a2adc1d38a53155e186c3518a948c371d7c1ca8d411552175c620890b11d6227c3ad853f1bc90f9e1f38e108adf1d442b289fe87cf2ac402383db074e294c1d68ab9072a1ed455b87170ebe1e4448588eb10ae1a345578df7147237a415b8d41155227fc079c30116c1011e4c489cd128203cc1f38047152a1a5c558856f054a0ab435686a3156a2abc193875707c61ed43dc87af156e2ab455c84e50c362aa467f890d11aa234c3a286dd0cd619b40e182191c520ffc343461b8c36023c5dd873a8c37024c26b8b228adf011c54a8d6317fa011c54a8d63008e2a543518aaf01e626244a083270f6a1ee43d78ab7155a2ae43af856f06aa186c5548cff121223ec47c87710dba2aac33681c3169d186e4c489cd128201446d0822c8adf27342b745f3986a188a2b7c7b90fe9064646a88cc808f011c5fe8ab50322128e3508aae832306441b589cd12820db40358425008e2ff430d819106de2adc2f98ab90ebe0da451c8ded14a62ad4181836b139a25041b6806b094603cc27787e1089215bc236461b808e128c5fe85f3157206441b48a391bda294c55a830306de2adc0798989128237e45c145f383220da451c8ded14a62ad4181836f156e0d5402384a307ce26244e687310e4e1ccc5b88ab31be21d841f2c6e1043f38143a84191939a26241f384a3008e06441f2861b17fa2ad43508aaf043e0abc15683cb0be62e6c39d461b855a1cc40498e470f410f964e6898907ce128c02383f107ca2ff463a819087cb1ccc1f24191939a128c0238bfd156a0f9c0798ded14a626244a083ed07de0ab415786a1155e24146fb8a3907ca2ae430d8193032201ac049842509de111c394846d156615bc3b287e08c370f9c251804707de0fb41568bfd156a1a8455782af0be627344a087830f0a320c37f814f0b9517ce4c489cd128217ca1f2c731012605cc3d0404789460f9c6f68a530c360da41b783e507c628e40238ab51bba212c30d836d139a25041b5806b01e60f9c251835507c20f8c1b78ab7008e37b45298ab507ca377440a8aaf084a0da451c82b70f6213bc55c885b10e621446fa8e030cfe23f423688eb0a7e32d242dc75f120623c448887730ea21e3c2cb853f0ba618e2425cab5056e2adc1f08355131225043dd872715661d84370877111fa23ac42588e91bea1d4433f8b23160520563508ab4808f186c1b78ab706d228e41f183e106aa35040238e188fc327fc3f08a528c37128c30d8ab50d422abc1f38989139a25046a787b10f6e31d440a82ad055e17ce2f9885b1192220a63acab50d42)))) (q (q (ReplayFast.packedGroup 6 0x1e0c33584ad0b9705542e54e77840200840d58b7a9ce739cc5568543153539ce2a0854915292d765ae8ad71ce628f273acd351b4139ce6e48abb057239545428e05121634cc3ab82fd063a295c4ce8e7187360ba2737c64b0e3a21cc736c9090f1d39ae26b845096bb2b5451e8ad716ba2b14731c6af143d2d766e48b5d144628ac2a58e631216399641a8cc313e5398e49489b5143238646898a2896bb37247318b5d121620d47348e6515a539a63578ade9ccb0c342a587509bf720dc3e2865104752d7672a878f0e1a37ec1868acb12922754542854b1c321d4456888e50c962e3c5678b5d0a55398e51082b91caa21cc48486af1bf72a3c6898e648ccf2b3430283310cce398c6fd4e67873e0e745a44e6592ba27a470c8af69cc7372472a8ad71292275451e8ad505722a1470c8ad10c8a38bc7024e6197622a1272fc2bf1c5d39763ac831d13f5202617e82ce81d71f2440480ea9c9f027404c86229c3339442e385c51bef2cd45e987828ccf37dc1ca8e190cce29ba6fdce4f1441199e3338769159a288456a8ad11bf6393e3548ad29bf72cf4150872d1b2a0edc5424d9593aa3652333c6671bf62b32714c8b50a56115c30e4dfb96062aac6fd8a3d128e263c4e98a2115a606ec18687511c06239a6fdca2315be28fc18682b90ea2239c4398dfb0f39199e40d86671599230620b800f801e21e222bc3fd0972144c28880c308ae124c727466795560e544a3898f13a6288451e8ad503760ae459e8e5d10821d34460888f108e199c54285110766103c52b82ff1c52077465682e69cbb190c3228acf0e4e2b42333c5970f021e1436e83550cce143c1694dfb8c8619146fd4e199c3229ba72dc2b910e538665558dc91576395456b8acb159a251c4c789d3144228f43c9854103762424701830b140537de6fb87a114de395470c8a3c9cab1d9c56b4e199c322aaa728c7810f0a0e0c59a4e199c322b32727c41710ea21ec3e2864f087939361ce862e9c93202c3fc4e3b971638be43989089c530ae416885210196030c1aa83570f9a1e143f685971bfd386e32486470c8600f428885130826030c70d4e2383121f4c4124e1b887a003c43f4e199b922b5c5658a211576314454281bb0a82274c4c789471c062424702cb8b1762295a701c2b9178e308443982d10a42191c32480cb01860d5c3e28ccf0b3237fe20a85109bf72b6c3938adc9bef37dc5694df9904206226fbca211beb1aa45664c278c3e309c2cc8b489be728641868a349be337c4183830d146137c65098303142937b65c58a569bd71d9c5374ddd8ece31a26e4cad7159636c62eb8aba9b430afc17344cb899613542394d638d4a28626a7c24b1bbd34c64ad8adf1346279c506861f0c3a061c0c284df89c6137c5a44d2f95862b043b0870f0d853456069837d05b933ee072853099cf339c50a831113ed339e184830713e533965118561143532d60b98196993b0a6c14f81b0993707ec34544d18122134436d893d0499325e3b1876114ed32564fc8b8b13ed323e3b08ad098d331a45334c758736293a634cb8b149d30d65c58d1314bd300638786c0977700cc6d84b8b87361e4a5c1c4d90e7a1826046860c8c0b1824047860496fb022c043860c96eb1d8c3af8a7c96e305f407d4979930a25e24d6c6a50d5e2ba24d4c6e10dd62b9a4c8c991134b1bac56649a194b625a4518499d9406039452b4985930a2af42a98a04933326344c88a6e932b03d417a49918ee20d6c51e498d8ec629ba4c4c2b104e2099c36b49858a96159450049818ec635bc3b7897d8dd629024bccadf158a1534506497586b61d8c3758969164e1dc24b8c04500861a2a4b6c6d5127a1c2a490c1ad124125a60dd8b8492ab0b7c16e827303a924f636a826d0db5248613481d29233150467d49078f6e326a011c945004523d64a088f491e724e447948eb926223aa471c96111c523864a688e091bf257446f48dd92ca237246dc95911b5236649e88d891af24b446b48d5924a2352467c955119d22fe4a888be917b24a445e48b9926a22e2455c949115523ee1d38c00812724840494871924221c201fc02f007d013e017804e80a300bc028404b812e012a026c0970099012e01b804a809b00dc02640939232024a00dc01b0125006600c8092802f005c0494023931a008a47ac989004523ce4c0802291d725e401148e39352008a470c9950045237e4d2802291bb26b401148db9342008a46cc9850045235e4ba802291ab25b401148cf933a008a45fc999004522f64b88022917325f401148ab9322008a438c969004502260448022810f021c0114045808a008a021c043004500fe01f80228117022c01140418082008a02ec87100b9003e438800e80ff22ac03f47ef919e1fba3e9c8cf0fa51f3e46787ce8ffb238c3fe47cd91c61f32415c8e31055202e471880a900b238c40247e791c61f9a32ac8f50ca9221647a8884907323d441c482991ea20a2400c8f3100121ae479886a906f23cc41b48b791d622e2439c8fb11b102be47d80ae90c323ec4304841920e21023f9c8730fe5219e4398866902f21cc40b48a3916e228a132c8d504c91d36470874c9177237c3a648b991b61d32420c8d70e99200e46e874c8cab22ec32a4801917219523fec8bd0ca91fee45f865484cb210413240af900202ba3f9c803015d) (q (ReplayFast.packedGroup 6 0x94c5de88b50f260e7c1ce89fb126e25fc4e185590c3e18740c384de9b4706cc0dd8da31dce3baa6d1cda303763bd42eb8efd1df53bfe02f806102060e243c24efd9dfa1bd427f871115853bf627f8abe9df706ec0d9866d15113be638b8a8a9deb0ae454489fb1dd23bc637a8eed9a262a32774c7830f020d542cb80c9059e213c5e78ea09b4706ec15c8da31216396476f8ee79dd23b9c4ee86f50e222792774c9510dea1c444ac4ee79902320c59a8db38e222b9a6d1c1bb15123b9c37a8cf38e222a320adced302b6175c6d98ee90f2223e41ca820f19e63bb415c8da31de2211c77a8ef7976224c277acda319022cd427f88411de719145614ef185721484168835501921e1477783ed04e224945a64eef863a27da6d1c7830f023b7c1c08597109e2d345e78011002600544a28931063a1d6429f8573124a23640648da29dd3242c72c852106aa1e143c181031db61a947778ee89b673b4c0dd815b0bae083c7778db31dd132062dc8c809ddf25145ed8c869dd3320c55f8ee197b6323276fc7830f020d541c08103059e2d346fdc0c91249083e27f8a8282b73b4c15c878f121639647028edf02b61484168835501921e143c181031dc23b6a0adc39f0f1e01e4039806d121639647028ec305722e9448788b51212218469981bb036a3ba4107878506aa0b3c19f833d018603240ad816305d237ec30f853f1cba26f476e4dfb8b32333c6fd88b6841f06ec3c7890b1a66040c1074eeb8f02040c7754ee9836a06ec039806d121639647028ec305722e9448788b5121221844e28a891dce3b6c37a8785151a0d5476c82cf067e030c0ad87cd0fda166427186209dcf0ae47734edf9da63b7c1cd8ee919e61a94776cbb11db93bae3c1878107022d3401a867312a13ba61ce878f1216396476182b9138a3ba429083550f0a3b6c3c14ee992fe270c4858e59174a24344618ee70dba137c109c2130e893b9e4858e590f060d541678ee5819227ea76fced30f1e242c48488611cb23b0c15c8ba51dca0d5429082cf067e06ec0da80c30192044c40e881f103220840c48ee71dbe259c08189dd0f9a1e0476c86f513c93b9e48788b513861f4c2cc881b0c3d3b96769878f1216396415c87850f06040c76d8edf05a20324770c6a51dc23b8e019803519093b866418a069dbf242c69981bb041f083c5d88da11dbb296c4988c829db724e45a687010d4a2a2276cc651116d3b4e76985d71daf13fc50f4ed39da62864767c929136a1c447674ed5925226d40de8a2519062862769c78f18a2242c6998929136a0ae450c8c83176228946468a150d1a0e6c17482e7144e076c5c38a1f1da303944f94ecf9bee28a2761c2b906b2032c1674eb5887e3ad43b38eb89d6b10fc75a8ec29d9b006c00b80429d970b3c098833e89231b0c24886ca9d1719bc33581ab1d153b26001883904760d0405581129d8f1be43384ec58aca283a761c4f91d7e2ad2760c1890c413afe3578a1c9d7b358c5444eb5887e3ad455b8b011d7a175c6b28ac69d7b28b475e8e89156e0ae44858d331aca2b1c5488bb114c60e6c17480e5141d3af61858a0e9d7313e455c4eb589f23ad450e4eb7850e2e5275ac941139a1a945578c83150137de72885b70b7237da74cc667067d10fe51e843f159532e665c87509cab1c4447c466790ce24422e5c71715b510fe56b8e990cce3954510843f061a172c2ee85db1556251c4c789d315aa1aa42ab8acd0ea2239c47288ef178e30845de88b51d6e2cac6a488211cfe3a9c75085110a26032c5a3849303121892753c59d0b322d1a73fc30d1c0b0ae473f489589c618922e5ca21061a2aac2ab875111ca2ef43c786a9159a2b5438685cb09c3344c568443f95aa0ae42938e551d4e38142ee85db1556251c4c789d315a63ad45668eb716561fe46a4887710fa280c2ac830b01923ae47578ea10372223c44a8899108222043ef82cf06b2333c3aa85731532012420884e108ba1a7c1fe843e9d771c5c47c4eb981920c2c2ac82b90c2e16742cc8ccf06ae06e416a8847109e21045e78b9d0a2a31f41fd84169d6f0e743c8870d0e42172c5684eb5857206ec75a8eaf14053ad63098617140606ec4e9898f128e0c2c0648e03102231f45ed8a989c0b39547028ad29d672f2c28c4337866e0b3a758cda70a213abe1858bcd81922f347504ea79d4e2b4a756c1ad0ce13a9e5558ea7159a242c72c8da705721d5429f8a030616032473e4eab8a2a3aa6205866e9d4f1d542b98ea58d562a62751c4e50ac61872750c55919893a7e06489f29d3b277c4cd8b489d371acc54c4e699cd2288a74cc4f70ccd3a5e34a8ad29d2b1c043c14e9389c21872748c1b30cd93a3e18687509d1b19bc3358e8b84ea074a73fc35703720b325aec6f516ba371c3c04c9994fe0c745284b5d8e021e0c139826b0ce21b5c36c842109a63262333c66716ba39fc56a4e298a82242c4878da717ee38a445b4e899716298c5d88a909cff2b5c55d8a3d1caa372473f8b031cf20ae45108ad315a20c347378751159e23945c78bbd0a56376c3c74c37986e2392743c8b50c39172e37a86d50f021e0c5bb85ca9cff2b5c73f8a3c9d0b2e2c741ca311d032ec451a4e7f9036372472a82b915561d5c17e8a03019238144858da71cb239f628a82d11cf7102c6c04e059c0a2a1273cc6f50f02) (ReplayFast.packedGroup 6 0x3c866d38ed30f2617743c882871cb20ae42908ec31c0a0b3c0da80c91e413bde2ed85dd0b3635bc47e88351dee28ac6d182529def3cb42ab8ef69e630ae476182cf1e5f030c0894f2d8b3635bc47e8da71cca0c344d189e71656000c7698f298226032c2894ed38186144a732c59b1ade23f46d388ad120222d447b8bbd106a396415c835b04a614847618e05059e268c4f381b501863b4a42ec33102b62dd41cd8e6510ba2a1c72ecbb114b1306e2ef8c1a97f7177c5fd872290bb0e741cd839f06b6166c6b788fd11ee24046d38e59177a22d47948a151e5a0c4c29f85591cb90c4e4b789b30e9e10fc6a4885d1d420c4a796c2b91e573a7c1674f299e520c2c4fd8f2906160e6c5d889f69e53166c6b78901116a23dc5de88fd1cb2369c1ce839b073e0ae41ad8ba50a423b0c70282cf036a030c0648f210a7e3c9e72e89f69e4326bc4b58ed29ccb3c845118a2b0b36155c6b78e6511f93c861ce839f1e42264c4a589d715be0c347918f258ea2157c5024f23861a0ae41ad88e711ca2fcc61088611ade1dc473f85211d860b3c24e81b50186333c3f687cd1082206441b8651022608ec1a04f218e4a3c3e2cd8d6f11fa20d472c82b906b60b3c064825314193b4e206843f8bb63b4a206cd49081a2caa0adc43f02b629245098f0f0d4a290278fc4df0c393c7638b8a429e371c445224f0f925a26e47874f198f0a1e0c3808b4c9e2f175c78ac4ff14753c4e139866c9e230e6c7414f0f990628d2786c5571a922cac7538cb9018e0304206cccf081a1f22785c6490c8e1f22772c5d70a59056e21f815b1dca2b82784c4f915593b965118ee5150d3c0616780c914093b964ec894d19061a9456c4eb58e222b720adc43f1d6a056c5168b01141e3b945484efd9d4e3a82772c0c905720c2c7728afd1e020b3c4238bbd0ece3bf462084ff158d3c1605680ee9e0303242ac87671e023bf45d88a631e0a2b1c2eb8e0918813c160dd8aeb03661d9c28587550ae63c143c88f079216369c7554f058e1a3c0c38b8af29e071a042268b7a9ceb078c73a87909e030c2c06482b905a2213c5e78847177a2cfc1ab83590ab21d9c4af89eb134e3bf43c987910bba176c5d88a6305d20b9c71c80dd03ba352459587f90f9a333c753840c9dcb032418585590ece257c4f589a70572330c4738c211d86381416881b505963b941cf839d0e321f3a77fc1af049939361cf8e4c9dfb0e6c77dcbb114c53bae2ab875111ce30847028ec311de22d44728bbd0ece06d41658ee5073e0e743c6828082b73ad421f815b0ece1da44b289f115f637dc5494edf8366309e37a866c82b7056c6138a2e9c072f242894c27952627c44b28c83112b1a945764217859e0324508415b82b6085c44a89b5125228ac6138df29b470c3c4f94c279906301e3508a24912b085c0ad8725861a0a2e1858a0c842f056c15c8da31c063bac77d85570ea2239c47288ef18422ef445a8ba51d86381416880c90d523b54392804b073e0e7414085db042d0a062ab8edf0312309a025c2b90aae1d444738c2105a203240618e051d862e9447788b511ca2ef44768c0710c21e443c985dd0bb6012c10bcd49165620846678ea703122252025c281050e0a2c10b834302261acc40e87e70095196628a865910813bee3528ece9def15645064ef1850e2d22775c2b9005606ec0da81b91d9e155c3a888e711ca23bc5e38c21177a22d47618ed50e4a3b94165878d073e0e746138edf031203243e784bb0e461c7c30e85990fe23b6e439851507f61fea3e7c5570ea2239c5e38eda8e4b245c4b38c83132d0b2e2ab875111ca2ef43c985db0bba1e444738c211d8621845e381b500560ae43e78861178e06e40da81bb00560ae42cc8ea70fe22cac43987210e4a0a1c3fd83fb067a0b2c28a4ed5923e025464189da8f9f39243e7851107f621ca3e7c7cf0f9a207c3fc81131dd53b3e4ae89e919062ba2701c9b3136a249c494896f1456320c2ab8a250ea2239c70189b51252320c512896f124e26cc76a81b71d9e3b92775c28706853b9e3a888e718423b0c43082b91c9232e41658ee69dcb155c3a888e718423b0c4728bbd178e1e3c3c885dd0bb60e7476dcd490ff22cac6678ea7081a39243e64da382b628646d18edb0bba176c2eb8a8f138625fc2ab8ee50f1a1aa477e875111ce3084761886105721e0c3c083550b2e0cfc19e8e491d6d3b962ab875111ce30847028ec3178e24dc4bf89c305721e441ce8d490ff22cac6678ea7081a39243e681b51dca0b42724c0c319711036206851081db0ba471c8e4901d93ba62ab8a0c9dcf0cfc75b833c9db7368c15c8793073e0e7454789c5138625fc49b85570ea2239c4778c21116a3b0c7028c271dbe06240648ee91db60b3a76fc821104635247538ed3897618726d1c90b106a2a3c129c5570ea1056e6288ed302b6368c1298eeb0bba176c2eb878d1dbe1a947734edf85721e0c3c08edf06aa0e042cb8103108e2d3459f8bad122e247c19f833d050e1fbc4068ef705d202b475780ec9dd73bac7788ee69deb2ec461a4ef18d4a3b4a775c7830f020d541c081030a422d344238bbd17163bda129c15b04a6358e2eb820e84a70cc477f8ed31b46094c775890b1ac63bc45444eeb9cb2148476dc3551db61e12129c3310f061e041aa85970b7214841c48847109e))) (q (ReplayFast.packedGroup 6 0x1e4c48589091cb22fcc4308d6f1c7a1dc419f833d0b3e09643f6880510563d4c51589f3060228647accbb114293d4e1878f529eaf006445e4f5384b23d5c06682d303423d4a7abc00901560b4c7a9c663037d2fae17e85d7143e368c5f58a2a99e3249c4d982b906b63b2c7a987931216242472c8bf310c214841678d6f067e0cf412a81a10156167c3f687f10fa620ac41f881f037e044c6788f5580f208ea7a9cecb12de26cc15c835b0bba176c7a988fd11ee39645d68bbd059e0cfc19e879101563ada7a9c5d7143e176c2ee8ecb12de249c4d9835b1ade1dc42cf86131de21d446b28a2a9de30ae447388e5184221845de8521067a1e441308ef09e030cc45ba8f009e9b0b4c05580cc9e87006446f4f0189f23c02782c7f11e092f165ec8ba5178a24ba765c2b906b63b2a7a0c56519853c1673f883f1e0912f625e892e9e0b01e4370823a9e0315bc78282ff1e02294a79ecf3d0226058c2964f0585720d6c7808a531e0a3b2e71e88fd11ee39645d68eca9e0b272c49f82b906b63c143c9890b121239646998bf310c20ba46b7833f02c6167c73f4f05930e272c49f8e4513fd3c065d88a809d2738f459380c49c8b176c2ee82b906b62ebc47e88f71cb22eb45de82cf067e0cf43c880bf1d6d2ebe2ed85dd05720d6c6b787710b3e206c5a38b2b0e361e4448589091cb2218473f833e90370ae45d7456f939624fc55a830d0ade0ae41ad88e711ca2fcc6108861177a35bc71e833f0f26167c2ee8e7e800b0cc40ad8b750736001450a8a1910362ec45154c33920222d430f4c258b3e3a4a40dcda30fd725bc49389b3073a0e7c1ad89f30aca1d4447388e511de2fcc6108861177a2e746b78e3d0ee214842cf82610fd62d1c780878e800b085c198815b16ea0014628881a922302a4296481b82b60cc45ba82170e4a001233bc1b905a5085610a82d2800b3d4440d839b000a270c5d889ba800b0e6c33b8005122225fc5d8897692230d6c15c8e59059e02fc0628521036a38145d2839d073e244447f88f7120206445d68bbd116a11e43c78c251cfe333c1a088371e9a3522612c39d073e167c78f4479873a0e7c15c835b0bb61e343fc8b2b0f9a2d1c76484790dce1944360491186b60ae472c80c51c0a14845d2839d073e35bc3b8859f1cfe333c6a485db184a0d04433891117f1309672c8ba5018a167c6678837036a1aec45b40059cb20d6c15c82cf0736001448088b512d630942d081370c3e175c4ff8f270ada2802612c005120222d447b8bbd1cb2381415c8ba5073a0e7c61285db087e12ec2cf8e230c45309672c82b91c0a2e943f78b2b104a2d1c0c4859f101b137c312400586b6396429081b505720b3c7028ba5073a0e7c6b78e3d0ee2167c73f8ccf168e1f4c41b8823100e062406680051a9222dc2ed86bb0682219443388b51222309235dc6bb047519de43188fd121635bc35c8847109e2e3c5ce8f410cee00f401c8037130e042c30b84f70a62262a33bc0011ade167c1ad87711c7a1fac33b40018052009c00081088cef1e3c38c839d073e1fbc595881f0ced1fae1ce839b073e0ae42ed85d70c2e1fbc5958c33103e20345a382590682044c7828e448cef35bc2cf835b0ee238f41ce839f05722d1c3f582590de60d0408980090016210433b86548d7323f46b7859f06b61dc471e890b10c60e741cf82b9174a14847028f431cfe06d46678987068220dc27b823b13161ae467f4f518d5e3d127a7c4270ce53d3638f823a9e97213c5ce81089e931b5c7a3c9210cd93d1627c8ab49e730e741cf8f389e87242c4318d6f0b3e38f41ce839f05720d6c2908e051cfe06d45a387f106822cac41f85db04761fac3c74f4189f227fa41ec39d073e20f279fc5211c0a06d45a24f3d815a14b241ec75111ce30847028b471656176c41e4f39968e3c0638c8b2a9cff0ae470282cf0fa602ac40f8112907b242c4598823107a2caa5ebcbd71cfd20f625d81890c45085e0ad883d15c628bc10b8e5d8616284242ec15f0c3d085e2cd8d6f11fa396415c835b042d20f60ad833116ea217441e8a231cba3c04799c30b14093c0615c835b1e661e4c780890a9e670ae41ad8167067e218c780ce591e0139767928a231e7239744eb894b05720d6c79d8f330f213cee15c835b050e0cf443188671cb2240c29089690ee206cc6bb8ad89e733c9451189931296275c79a8e5d950e0bfc72e4f37857223f447b8e59116e2eb419f833d03521afc11d805b0372044c06182d29e6b0ae41ad8f29098a3cce48589091cb22fcc4308ec31c0a35bc19f85a31e6220646674f2985720d6c3f78d49103e3ca46b787710b4616946678baf9c0a09645d788469e530ae447e88f71cb22eb4798833e9e4b288c15c835b15be0c3479088e711ca2fcc4308bbd0ee20cf43c886dd0d7208bc38686d715b93c867928ade907b0ae41ad859b1ade23f447b8e59175a2ef419f833d0f221e4c14385dd0bb63bdc790853f0ab220f44d9896f0fde207c61e8f30907b14fc47e835b107a0bfc793483d850e396415c85211c0a3cc40da881f116e20f435f823a9e43166c6b788f7177a1e4c2ed85dd0f220d6c15c8bad067a0a1c19f8901116a23f46d388ad1da63c844d9896f1e513c866d38ed30f26176c2ee8791050e3c8418589af12d63ca2796c0cb05a53ca63f7881f1e51) (q (ReplayFast.packedGroup 6 0x2092406c0db02111f2e1fe852a8edb07e41794659828a02cc06a461780961abc23dc4f914410b2e34e8af285031abc4f941b98572185a025c04b1cd1056e3578a2280eb0ae4167833f067a030c0b38eb6809706e40258a2100ea2aac4218ad30b3a16643e5407595561d9c3c980750b3a16644a3898f13a62b4c18685571d1e20d441e407595a6155c7478c2d11de22d4727404b8bba176c4a3898f13a628845558ad30aae01d43b68e8f101a012c477839d1eba22d43f78ea7104a056a0dcc767059611ec3c9878f073e0e740dc89b3124e25bc5158a1d0aae1c6459580031d4e27cc1878cc316da0d5c15c87510a423cc4473825510c20d020dcc28103723a02132c6f50f0d06e618587670f260e741cf878f057215642ce859901921f2c57e895b1346279c689871915ee2cac753835703720a9c702884d108e213c5e786590e7e099232cc70d045e1b5c37a865915d11f2e064855906161d9c3c9839d073e1e3c15c8cc30eda239c4778bc7184222d45d382d11c9e06ec0da8bcb0fe21c8c38f8eda85030a04740461786b21f2a309c18909be188a140c59d141a1d9c3c9839d073e0c342ab876d1d1e239c4778c21116a2e9c727896b050111ee2eb8ed708f63a0418586130c2e03245d7809713ce043460b8e8e975f175c03a8e8288f727fc50689af0c26176c186876d1d1e239c6108ba71d4e2ebc4b58f5c80eb176c2ee8bcb073a01d2025c30d0aae3a3c4738c21174e012a165c767057211ec1658793073e0e7469889b3124e25bc5158a1d061e155c66180c911ce23bc61088b51d860b3c30e835709bd34c63b38793073a0e7c1858843127e272c4c38ab50aca330c3b688e711de308445a8cd91e3d210e18587670f260e741cf878f057215640648eeb1086268c38c8f5d1a6206e47574d3192b60c2c2ac80c91dd634c44598da71df9210e185855901923bac3b38cc3179623bc45a843e85971d9c15c85dd0bb60b2c4d9892712de28ac50e830f0aae330c06488e711da2f1c61088c30a323b0c16782d106ae210c77387909087176c2ee839d0f1a3d746a484df168e210c24d82a90e890b2e1658e8099b30ae41ac8cd885970c2c2ac80c91dd63ba4185855901923bac74280758192156418585db0bba1d9c15c8cc31796239c03a8c2105960b42775c09d0132025c312810d102622ca774c5dd0bb60e745e58e858bae3a0e27f8ac4979703242ac830b0572330c3b688e711de2f1c6108b9d174e0b440da8f0d007200dc084447b93e611ec5e58e818d5e2ad25e5cee91d02279c5e58e4e9d0330b45064d8b868208bc36b4c2d8ece1e4c1cf830d0eda203474788e711de308445a8ba70c3e18745ebc1891046138c5a3447b93fe3ba423d8bd7013a02644f38625179730b4747447b9dd211ec5e5809d0132362a5ebca0d175f248c4b5804b861a1d9c775804a88f73ba45e58baf08f52f2e41a8e8f14192ebe506880d861a1d445b68ec288f722cc23d8ee9141a1db61868bd688f73ba423d802d0052256c28c830d17962e9a23dc47b0d671abc4d1447b873a176c2ee8d491042056e0c4880c800b00140ad833116ea292c5d78a39136e25cc4958a3f14261acc742890b1212243c6998bf310c2382c45a8e830b3e16847408a31057e0e6c7af8b47199e206441b89f5060a0ba46d080e101ba02b40ee81df067e0d0c3e28b2b0eda08ec328871f08f61b027afc35d0ee2096419e4f5d873e0e745954e8397e61dcc1aa8a351d0627d46b28a3b0a9a187c0c18f5d176228c415f830516c13d761ca839b07de0c745184e85800a056c1988b7514962ebc51c86b3147e3a142eb8d65147539c615f8e708d67001451f8a13148e1acc485883513ea0c442b287508d670014523815b06622dd45258baf147226dc4b9892b147e284c4fa83110aca1d4447388ef106a2fcc45a8e830f2604e41cf839d1e2e167c3598a4b16ea2fe278bc793073a0e7c3b9876f0c3a10fc1ae849716913a0e2eb84f714751ace5958b4706ba1dc436e86a90d66290462a8a36975f28f478b8a4714262ebc4fa83051d053c5e5d78a131e230c444fa4baf947e2ebc5238f110b3627d42ac8f170f26242c4878da71a6622d430f8e8114620afc69c82e89ea726e400b801b0032235a78bcf17147d2ebe51f859b136e25cc49582530aae239c47288ef17e62ef445a87730ede10fc1ae835f1ea61e443c985dd0e362eba7adcda114613d4e4db897312560e7c1ce8baf96561bb45a34005800a2ebc56b4f3b81fe187a5d7c00514422ebc185800514053c262cd8aaa975f00145108005175e2b2a730c4270cdd2ebe002833102b62dd47308ecb128e263c4e98f09108e1f7c5de8903175e1e4a784c9d3131e251c76582b906b60cc42908e05036a280c7228793121624245f98861133235bc19f833d093a1fc473f88b7107e01e435d4e6187363c047308a569bf3352409b8df89e031abc5694e658aca280a678c7171561085e555839d073e39942ab8ad2800b085c0028eb8815b058c056811297d7059473f4005842e00147844b9593ae252c4c982b906b6206c47e88f71cb22eb45de82cf067e1e443c984c5026202ac79d81671729206e15c835b1ade1dc424e881b0b4e04d409f833f059e396443145a78b4e1f4c4534005842e0ae40ad835b06622dd40028f01143a26cc4938cf117d6) (ReplayFast.packedGroup 6 0x281226fc7f1107e0d6c15c8bea86270d6c3b388470fbe2ef4481878f1ade1dc438c85a30b4a1bbc73342178096001402d812f0f7e0e6c52c831d14461f6c3588a9a825f1ed4543405b80961d9c10b835b00b604bc50e859b1ade23f447b89011b4e39645de88b50626310423cca1f09fe2882189c76705720e7c1cd839d13e603242ac8313059d08c65f98854825f11ec02dc2170096137c02d876706b604bc11885dd0bb611e42cd8d6f11ee2ef43c8896b135e185615c88f7175a0cf4143807f0fde20fc40f8f3688f304bc4ff423186b61d9c15c8793121624244878e5917e6218445a884d1ade38f43b8833f1ebe1ae42cf859b0dba1fb440286eb155e19b40d98f4c825f1d9c1ad82b904621e4c097859b017e0a9e5938d6e825f0c2c097876705723a4c49f89871c8908c6185812f05723a4c1ad890b121239645f98861109a2e147028d6f0ee20cfc19e81b50b3e3c1210ac7f11cfe20fc7aa405b86b60ae402d8a810b3635bc47e8e5913f602fe1858cb080b7016c05f884313fe26bc4b582b906b635bc47e8e59109a23dc5d688ff0322230c6d3878d0bb60e741cf87671eba1fe40018615042a030c0658113068211e437782a704621d143e68619116e0fec2884479857235bc47b8bad0ece0d6c1cf80cb0bb63d7400180c302260d0447e8e59109a23fc0c884790c4306a445b461585720d6c4268767170a0b3c7028ec3036a030c23c40bf86b60ae4185812f017e261c2cd80c91ade184e59382ce825f272c2cd80c90ab23baa05fc76705720c2c749835b025e35bc47e88ff11ee39640c88bad109a2e141678e05017d04be3b382b906163a4c3c685db0b3e166c30a893f0f95016e1cd8c571dde25ac3098901116a1ae43b388f7177a1e3c1ce839f025e016c4218719107a1882421c59b13fd04be3098901116a1ae43b388f7177a1e3c15c835b11fa39644268bad183a1d9c3c782b9109a0e741cf8d130e323d743f78839104a210c09786218e86188260ec5a118391ae64e5859b0d71358e7ae8ec91db21f2260ec59f1e71184e1ce839f06b61d9c6b78e3d0ee2167c2cd893f1396261c3778e670fa61c64412878f121e22d460e861298af0e741cf835b0ece0ae41858e9318ae23f447b8e59175a2ef45c282cf1c0a1e3c0da80c91396261c68987191d923d7262bc76705720c2c749839d06b635bc3b8859f0b3624fc4e589870dc21bbc73387f10e3220fc3c7890b121239644308beb970a2fac6b144df842e1dac00284df0f7d219627b84f91b91137e025821709be13e46e4856d1406274c4c789470ece0ae41858e931c8a0e6c62b8a56909b00a401582d28f973d747338eb7054e1bbc42688c30e8902fe05f81b508f1137e10b804b09f2137c50146b9813a026431044df86b61d9c15c830b1d26137c35c890b121239645fb8bf3059e2e946b780bf0b3e13dc4c789d315763cfc2a687cb116d1ae63b3850b0f261e3c6898719183a263c18586b9102639640008864932335bc6aa861c90cb274c43244df8ece0cc418e84df1216242472c8bf3170a26644c88d77836635da26fc7671bd904de04e84de825f016c15c8137025e0b4c6b1c341036a08ea4b0c6b1138d21961858b85036a38141ad82b9059e0e741cf87671d263d7426f8eb71d92167c74388648d730e741cf876705720c2c749835b116623f47278d6f0ee2352435c859f0dde213c6678b9d0001085e0258005042e28b43da8a18842f012c0028eaf1ac62adc5488217141e242c72c8da705720c2c064855905a206cc0dd85151d522baa10bc9610bae2b1c3b382170f221c3438b8af3187215ba10bc5d7158e0e6c10b8d410add25863b3879317161e3c1ca8a63042e1c3438b8af30ade27b44b086810d06111422381fd03fe238c76680f105e9358e3da8a851ac627ea1fec3fd0879358e15c8d6312162a04064830b1cb2369c2ac82d10a2a102c0dd8d811511358e6b18ecb8d6229fa6b1c7671ac631041074d638ece31d46b1878f0e1a1c5c54586830d0207f42228ec18a0e23ca757c4f91d5e2b5275bc30b19b238145a34eaf800a198c0254d31830a2d22672c4750cd611c42558677899213ca331c7b5150915be3588aa485030ae41ab8676842f0c743da8a62809715bc515804b05162b7c515835b0ece0ae41408217156a166c6b788f7175a2ef419f833d0f22198c3c9428194560a04569456f80961d9c2b789931296275c511830d159613e45568f211e4a0e7c1ce8f228adf15bc3f5c30d1b45198e1438ef68adf012c1ad87671cd21fac48589091cb220d45f98b850ea21dc40d986630dba15bc50e8ce51e9e28923f5c04b0ade25bc49389b30ece1fac3c984c50bba34c47a089f29a631d9c765835b11ce2fcc6b787710b3e3bc22b7c04b1cd21d9c69882170add39a62cd825317ea35ba10bc767042e3c3c7a84d319e020a062858f50809739a4025828114560a2c6984eab8ce23a1649086d89a63012c698828114562ad415c8a0d121639646d380c90ab20b440d981bb1d562ba2698c4f91a622b4a740caf70c8a2ba25ebc61f0c3a05745eb4d318096242c41a8f41121620d44f98e8f09ee2612635c39b16c10a0648588351e820a0230bc04918fa042c05f80ee8097012c30b8c2d89f22b4a60bc1db18d52f2e2268680975f07fc341484389be3b0241ec1890fde))))) (q (q (q (ReplayFast.packedGroup 6 0x24da591c97f0c2a25da333c35b1ade1d9c3b88ee90dc21ff4376839d1ca20c4c38c84df0cce1e3a3fec7670372211c5de873f0f1d18563dc8ba285170774002828b164508d611a88f70c2a2f7a11ac35b0ece0ae46b787711dd216942d186eb0dc21f4c3f68b47103e2cac787890b12122fdc45b8861067a0cfc11a8113015a002c29784370ff91c9606480bf186231f2145c72505161abc4f389a312b62b4c72688f70caa3d12726c6af13ce268c4ad835b0ece0ae4308881b0caa211c767480586b61d9c15c8f351cfe3a64787465586b61d9c15c8bad177a0cfc78784c510090a2e357828b0d5e1d9c32a87df120635bc7748ad313ce268c4ad8f451ca2177c7414e178502242c4848bf717e614ac21a851685030c4c1cd87670f1e344c38b87190502145c06188fd1c9a385a767c0bf14192c8e0ee87251645362e3768d8a96472c8c32ac2b906b60b3c3578a0d019230b455a45178ece35bc7748e5085033d741ad876705720a0416981b5037639446b788fd1b4e22dc28b83fb0ca939462d285a31ccd362e37084de987b219c4814b2386b61d9c15c88470fbe2eb45de89030f261e3c6898d6f0ee23ba4357870d0e322bdc36e86ed12b6268c4f38e67026a362a30bc6af13cd07763b382b9000a0cc430b81dd145a26d449487b3187a174c591853f0aee15ec4f98a1d1436032451085af1d9e320c7288a251452104c32285151d972f3c45d4b238ba61ecc1988b231d962882591c7b3125226d43b382b91e0a2e8c5148a150e220e6c3c88b23121531ae18089f296471ecc49489b51e0a28a42e98b23120e289432288b6987b28643d98929136a3c145148d1312162fdc61e853f0ae227cc50f8d1d1eb130f63d982b9174628541cd84790f662e8c50a8929136a3c145148d13121634cc6358c3d05d131ae3d98ba31da228520eec617000a31ac0ee8a910ba60cc43d98e890af62a14767c5af0f021e146e082770712051c0a685950c7a131c2784ecb8b5e18ec3c08785029a15be13b838883bb1ee40ee87550af615ba0eecbef0af632345f785710f720ae4767830b1d960b941cd8bc51dee174c7808edd03ba242a767c9b1124a320c5014ecb8cae1ee42e98f0117623b2a0eecd330cae1d9c2f085df1d9e2564765839b05d2368401c80e703be07743fc87cb116d3b7632b89590e2223e4765cedd14ad31ae30b800518d62a44744857b1d953bee2e187849d131ecc3aa4c6b8c2e001463587b90ece3a244858bf70eaa14fc2b88a0f158e347477d4c6b9e3e31ac6464ef59db22fdc29688b701be194c3e64c6b8f723c8c77a8c6b121532663588a5098d71ee45f88ef705721ee43ab8d331e3e1ac417e8c9918d627f277ac7671de93c8e3dc8eef0dea040c3c04f218f1e344c38b8aee9e3f1ee478ac57b0ea9185e30b8a190c2e28b451580051e2a301a782ce510b863c1278ac7b7125226d46418a209e1f1d9c1ce8f0d8e361e425ffc6ff17fd3c0605080a513aa16bc31e49599dde2b444ac8c829ddf3bbc37a8033006a19c22c1c5831e013ade0188035128216f42924583814202942c186408c2f185c75b4f059ca2390c1c08dc49e030284052863e9def25144e88c8315753b5601e80390a5d3b3e76a89d29d5f192c43946179d5e185c35789ad0cae3b3a778c2b906b23cb2777cb9b0706241a775c35507dd3b3e7678ad29d5f00147578eb78d5e2a3a757c7b70c2f1abc57e40058c2e292c51f8eaf000939767748d31199e35562cf86ed0edd34c62d0835f0ee500160028eb70ed61efc30b8e5d149628fc50986b11aa9309627285631d46309431185a11a613ba61ae8ee78dde1dc26aacd55146d34e65fb8da71a7214b26aac7671dce1e4c4858d330d32290c6aa82fd063a3ba44fa8a3103b60afc174868701ca112451d4ee985fa0c747ad4ee78ece0e6c518831d1aab1f6c3ad8d41147227d429f8a3b0b3635543c78edb9216243c76bcda717ee22d42898f3b0a5935563a1873f0c3a35543b74eb984c21dc275bc617000a292472e87b514693abe2eb8f1514793aa63588a369d271a645214e8783c6368272ec61718ae291a6f6c6ad146d315e3578a128c2f012c30b8a2f1cba28bc62b897515d9315e62b87df120637b46b74e45838e19b26f6cad715c6166c75c4c57945e0d6c15c8c571bda28ba619cc331add37b65c281b31cc22e526c0c12f1571185e025800516022fac30b4c5790862ae260ec7e70fd92fae3da8a92972b1ac45534843817e28423e5c6510f99185e0258aff042f1abc517412f89f22b5a02dc90917e6206a025c05b000a012c0978ae106b6288c4eb89930ece0ae410b8617155a1f2c3c984c50f22210c47b8bad067e2c9e0b3861490871c4456e870d06b61d9c3b886dd0dd63d2456c480582ce3ca23e5caad06b6275c4a582b91216242472c8bf310c235bc3b8833f067a3d7c2d185a50dba1bac3e987f115b21aee40f883f0cda06cc16980c3022622dc03c861983521aea30bcf330a161d9c5ca4217800a012c02d812f0f7e2b84511839b14b20c7410b8aad0c32185c50246b989ce1d1230bc39b073e0d6c4eb894b13261d9c15c830b017e213c3ef8b9d120635bc3b885a30b4a1bbc3f687d31cce202c41285df03162af46a08a9b0aba185a30cc05b009600140978ae105720d6c5118aad1326252c4eb8313017e) (q (ReplayFast.packedGroup 6 0x15142894ef18f521e7224ac493092a144209ec141027a144a771c7190bb61e3a107c5df041d3b761fd852e9da317ac3d04ecf8f6e1e12764c35b043d3b0e0f983af05f139fe46f8e518d423b8a726c3a11c721e4270bc2490dad3816262812098c331843d0465d97e619743b7450f8a1e0b4232ecbc710e619742884dc582fe05e41a74d9b8f72308a6b1c3251ac5191e32386490f89362e114822d05220aca6b1c6a51179324e3528950990f22ec4518dca98fb1a344674be98a8e03245f48d1c98cb11c433b847498c317fc4554c3188de23625efc5fd11552f661d687af0f412f1642088f6974b23545c0c5411a3a2d7c7504b5b990e22f25a1c177078d2c9e188875096471be437b806a93ab101c2648452929310e421d8b2e924f0e141c3806a91531e0c3c08385070e2e02426c7830f0219b40aa8c64903732b43a648058d3228ba3fec54719a51fee2a380c9179214523c6c3ff08a51d662a38cc48e4b0ba435dcb5b10a9199e1a6826b06a519563468af48c430d341a882991c7d178e3a582cc8aa305cc0ca4517839e1be437b82db05be054403544bb8ec62d2c538447b93b2006400b88e088f306dc5a1445b86c21bcc3b8443386320bca1fdc03d168e13040b68b2a85130ba414482ea87bf10cc297431383ee0c7c114428b8032006c0204281806200d4292425b8ace154456241dd8c820f7c3ac41b5885219aa0b3c5af13aa25246e2405b800a0774003805b12de26cc1ad8767057206d414087931e1e1e44262870d0e2228a414588fd11ee39645d6833d067e059c12d428b86b61d9c3b886dd0dd63d245124281924e26cc1ad82b91216242472c8bf310c235bc3b88ee9067a0cfc2d185a50dba1bac3e987f10d76289212dcb2b000620e410a82d31de23cba12ac55f0192330c5b682ce846b151429642158342095411d405b92de249c4d9835b05720e6c50a8a1900b6185429f85770ae215ec4f98a1d143e286c06482150f1a177c28b88fd11fe369c72c88c3198a14541698e510dde096c22d8744842b03241ce839f06b61d9c15c831305a6083c3fc807f0a2e23f46d38bf71dea22dc28a852b0346104c1fd84370ff5083e38c84351b35016e515805b1b46083a109c2d31e5e0d02107c35b057206d410788fd1cb23caa107c96f124e26cc28b85df08f106d623d8a1c80f7068c0df405b9456368c4b7892713660d6c15c805b143a0c4c79540778a8a14b4690875080b70d6c15c805b11fa396416686a103661ab45128e611435016e1ad876705721dc436e86eb144a1cfc3c7890b1cb23a44166400783ba0ae4002861105160854107805b0a7e15dc2b8857b000e248c18587fc800f0ae41ad853f0e4a1d9c003830b12d627fc50089fd0426178411a400785720d6c29f87250ece1884109800711fa23dc72c8bad177a02fc19f879112d62c9a003c35b057235bc00385a30b4a211c05f896b14021784402405b98c2393402d828106b61d9c15c8077036a016c1408007108e01ea003cd6f0b4a1d9c77485a30fe220fc1ad87710dc20ae45d68bbd0caa0cf47878007047501ee02d8d6f0b4a1d9c77482810b461f4c454835b00ee0ae430880bf059e143403d8e7f100a178c19f803d0072218c206cbf70a5d01ee3b3816702d60cfc4318d3305d2206a03bc76700f601dc03e8f3480b70a04726805a85030ae45ef8bc480b70d6c3b382b90c22016c14081b591fa23dc72c8d33175a2ef45c28e05067a0cfc7878791036a059c388823b107e01fc01c82e91645016e3b3805b0989083e10a8611041e15dc2bd840d06161ac44fe440d85720d6c29f87250ffa1884109840d109e1f7c5ce89030a2e00e401b896b01920422206c39d073e0d6c15c80bf1d862e141678e0512d606d40618e510a2e314c20642138bbe1ac4649420f842a199c107830b0736206a107c78d073a0e6c1ad8767057230c45918c7d041e23f447f88f71cb2230c5d68bbd1d862e141678e05036a030c25d8d8b042512ee1ce839f0ece12ec6b1420f873631f45918c310a2e177c426820f150921363dc884d174613fc52a46678736199c27c884d950a185452b481b93f61ee479346679502185452944df89ee13e455d42818ece206a10ac35b0ece0ae426f853f0aee15c42bd872505021e4c48589091cb22fdc5f98861109a35bc3b88ee9067a0cfc37686e1026a1f4c40f821506163cf4500428185720d6c3928281061625ac49189ff1402385c4fe428187360ae41ad87250c221ff433388fd11ee39645de8ba5017e25ac1408a00974b2a0452988018f722ec2392c099135e272c39289c68ccf199c31047fd8052009c5ec8ba51e96248a333cd6f06b61d9c3b88ee90ffa1bb41cf87d30cce209401c803712d6262c0c5852d0216205c45246218d622a5226fc35b0ece0ae426f87931216242472c8bf310c221346b787711dd20cf419f86ed0dd61b8409a8e4d0fa61fc4667881f107e188411d8079116e044c005869910013a6630885a69c9b2fbc4e1421585720d6c5c281b5026a213410a44df98c20e741cd839f06b61d9c15c8b2318fa137c47e88f71cb22eb45de8b85059e38143c78d13036a1c64595883904760d040988ec898fb270c30a89ba89bf1d9c1ad87710dc21bb46b78ee9073630c4591839d0ffa399c38c878f1216242472c886109bd30c64978bdf8c2a) (ReplayFast.packedGroup 6 0x25c600889709b8f00446e34ddf8022377a6dec0111b79320e0088c82920f00444834bd380222f4a5a6c011169901ae008806a96a700445a94b3580222cd25aac01116a939466ca87d9814a02843ec4e1782aa05241a74e05894212226fdc1470251237e134824c915722ac3da88df0022010c02286950d0e233a455c01106fe02244558dfb06420ac413887829bf70044455837f011221c462c878319ee09c425882b100d61c1c0a981cf05c522ae1bf878500220dfc6fd83f510e222ac72180870f062ffc258870704ea0b8c0cb85bd01ad37ee191832111be1abc45e48ab990222aa6d6c14f032d34860a4812a99ef348446f86f519ed358e16e82e1064a0752690c011008621c459a83870dfa1bd4044803f1a420acc6b182db045607526b1cd63117d34861c38cf711be0c8c3da878502a60b7267bc6a1117d32160088c84834b06940f54c938bae187223cc7a90f01105620a840f08f1130629784c10a590586071852d02c2041a642c7b71e0931f618d83a71bb106de0db82bb05a12eee1d9892986360be2153c0e5020d00ce1538b84805f1cac70b40258e4e1e7a00ac17501f50046019801080271ecc78a4011805e009400a8013002224a418f8e7e92a303dc17d47238bbe1c8a017c02f002a004c00888bd00672eec649402f97762544012802f002a004c0088033045207dc63e4bdf8f6e341a5e4c70d0dad2d6e2bd875c96b3166c750496581b60e5417a495d8b3614424a6c64d0c9e1f324a2c4d90da9250639685fd0f4924e60af81610f2524d604680fa92630a74101492d8ec61dc2492c7611d5d247e2a38d1c8fe7030c3f948d78b3635ba453c82b037d1c9641881ea8e3f0a841e745a984922d6222cc0e905d10a1e3888da885071f4c45385a881bb38143c94025804a24e2049c54701921fec1678847109e2e3c5ce8458806b03242a38bc91989009600a801300220094728895d050e238c1b787b501ba00940088013002a0a1c4718e5112ba1ed4049896512621d544a687b50026004400a8035004615cc38f403586de1ed43c285970026004400a8033119a235c4928015002600441418034850f004c0088015006a39444ae82870e4a253248bc10919ee0baa392c7b91e2a005400980110e3f2ff45ad42878026004400a8033004a39444ae88cd11ae2354498809312ca166c1418023002a004c00884ff11550a0e2eb8b808503184c3b841318e3e3522080c3a305d205ac3c940e186c23b9a03ac3a301c20ba2018c7511a4214ba012c931012624d40188075004a2492076c5450ea1009600a80130022009401acf2f11e900960088013002a238c79280150026004446f88d712ca00d401980251909037668388aa804b157c184876707360afc48f8917004a330c47388e5177a2cfc5c58791098a0ba40b58e3901ba2cac785887280eb24c40088013002a00c44718f2511ae1ed403a82ff026101d60088013002a00c447189310126259403a88ab09f2250479288d7126a37ec4a68965124a1ed40098011002a3c9446b88ab07360afc08082cf06aa1e142cb8ea101da223a098cbfd125104060098011002a22ac1cd82bf108e03b659f82e901ca13fc01140758026004400a8f2511ae1ed449a839b057e3ccc03a8dad0ae2251446a88ab01ca032468382e906aa1aea03ac0150026004447a85771d6d00c649a8093126204c403a892d00623c8c4ae40319262024c03a8031125902a62d1876e806300d401880150026004401982df064222f433786a912a101d630889650ece0e6c15f891f122e0054009802500220d6c799828311be01d405482cf108e39645de8b3f175a23f44748b8b098a0ba471c833f1ebe35bc3b8816b1a92127409a8cce81530d6c3b3839b057e247c48b82811ade32ac47e88f71a662ef45d682e91716131419f80a90202058c29480ec850314fc00a80130022165c286828111e901d61ad876707360afc48f8917004a087c3a888e711ca2fcc6108861177a35bc7af88e9171613140dc849d00ea169a141cf3306b625941cd82bf002a004c0088bef0ae215dc4a2894111aa039406487248263024c4b289350ece24c41cd82bf123e245c00a80130022253414188d706b622ac5ef8d6f195623f447b8e591a662ef45d68e37098a0cfc19e82871656000c0988f3386022492098c2cf05d204c40564bdf802a004c008859b09f223d2141c09312ca24d4498876707360afc48f8917006200540098025002200cc79182df05c2237c17e835511aa15943a888e711ca2fcc4308bbd167e1dcc6988f5f067a38dc26282e70b3e333c1418d488127005400980111e66024c5ef4e69860639a2618c3f908f92fd65fa825297bf00440098015186239fc3d7879e81270ed41db8bdf01253cce6188f330f393cd61ec863a9e67004c00880150f5e39fa42ec5d910b93cc6074852c9e5f13e445543658fa621a41b24c6187c20b82618c015002600446188c611cfd3cb602681089e5710dc6e54e5d8ec63972630c3b7002a004c00887af18c13c8e01880331e4530c66188733052a0a7c00a80110026233c0178033044e3ca634c88bc9e4f21044724c318126135c2668731002a004c00888cf006a00bc00a801300221a5c6184f25806200cc1bf82e09e470c8c16f4f01852a0ac271ac767073e38d212ac30f04a93bde3d58b669deb))) (q (ReplayFast.packedGroup 6 0x1dc437686ef0b4e04fc09d810d020e012407289b5063626f265ec0c71ad22732659c793189f05a429647d581c22d222f2c75f0146028447388e517e62ef43b98cbd0f2516062d28772818f351c4f887d5136236d42a380c70b0227a465987508b03351c4f887d5010602040428e50818f1f5405280a1197e174c31e8103081e27b43ea8d4713e2239c5f98cbf0ba60294050863d0b2e35344de8db5178e26c42a3851111ca2e3c66289b9189e14bc1fb8513018e2cfc2c185270a16184404a891d13d2160422a83090bca1dcc3b7849b04c6017467788790582197420b4d4d8f420ecc4e24c4f81b6039462789bc997f23945c788e7178e351c4f887d51b6a26c42a380a50142347429689bd01b632fc31e8597198a26e4627cc4f138932fe65f8d47881e27b43af8db50faa26c42a380a50142351c4f48d2911ce23945e38bf3177a2e3c6a6878f0a561c3438b84310d0227826a6c5d30c7a165c44988910fca14426a3c40f13da1d7c6da87d50b0626c42a380a50142040c2bd863d1392174c6ce89e1138a2f842a380a30142020c04080851ea6351c4de80e51a3a0adc18088a5012632b41aa8dab16c1351e042808301023d4c3c480a30142341418e805b1aae0fca695c0db18151f563ea8897912e27a2664c50510e11f564d88cc90fa9347e63689bc8fab1d3c20789ed0faa16942cb8db51362151c293850b014a02843a888e511de2ef45c78b9d1a3e26f468e85d30c72160422a80e50982103c4f6861112ce02544e287b113e2038c47487f90fde1f9c412818b02161abc02648e98e360e844744d1f98da2712071c0e30bc214b2668c31b1bb131b6051809f0d2a1abc6b64c1b971e2ef460d4b9783920b822f2c74912ce02542f247d5881e27b45cb875f18d917960728d1d05122d84260816d0faa17925cbcb9718db27c43d889c4972f2e5c63689c91b6a26c42a380a5013e34a44f481030af63dd423a8473081610c46954cc99992351a636c081010602146ca8db51362151c20789ed0a1611546dd89dd18da1dbc47e8da70a22331420589b9199b19bc0e78db698db018c36e866b0a0a10aa5cbcdb51362151c20789ed11ce2f1c5f985110ede102c36e86eb1a3d2e3648589091b4e2fcc5cf85108fcb102c63647d989fe365220ac0d705c1103e7c587d913d2103c5c689b0881f02940508cd10c7a020c0408085082a103c7c144158fb227a47bc89f11f1e02940508cd10c7a174c2c1853f0dea27945db8d12881f33443c2840f13720dfc4e2440f8fb227a44ee8583082a103c4e685751999105629f8b96881f1f644f485830a7e1d443ec89e9014a0284668863d0ba6160c29f8b8f0a5a1e141aa86a711de2e744738c21178e14fc4b38095123a26c406f80c9198a145416a81b7081e10540dd87c902761f9468bc04d02191f667c780a50142334431e85d30b0614fc2b885770af627244d88f930fb21e1417883551392345c35189dd1f321d5a68bc9c91a9a1d5c17e8f97139a021404180811ea603244e881b30cd23e6c16a8d05108e345c4de4f9b8a123a327ccc2d71f2f19bc7cac40316f53e4e2c185710af627247c780a50142334431e8081010a183c6a689c90106021437a873b0d2e27843408f918a0a11427bcccd1010602040428f789f1f33443c04f8d810602040428d949f171edc4e24f89814a028431c85e70d3627427c1cf8313a13e1e3d487849f0b049c1a84e4198422fcc1b182d517c639027c1c5e71b293e0635689e89b731b846dc4f7f864a08aa66bccd713d93df62cd8d849ef71a344f04ccb814602846654f798fb23652728c1031ca13dde439885516c13dc61f983ad072135c6193822a9ab335d44e6469b9ae21a6a61bc4510d012e7e2058c6d0edd1a6e6ac869b173e224c7ba89e1014a027c23984311ee230dc3a84f75814a02842e985d70c7227625cfc69b13c2029404f8b9f08e611d44e6843108163ddc45188ef1ee93dde34d89e1014a028429585d30bae276431c85970a222f1c4738f758ea23dc666489b08d37149c33a80a5013e021434d8f7113913dce0f882269ee311cc3c684749edf0e9c7b6814516653db618a82dc9ed70c7c3ab4f6986ea0d2a3c5c6df0d8117963c585e492630bdc49882f49ecf007c06b4f6584961b627adc2df05b605447ad4f6386e20dcc0354f6185be0b6c336866f02a212bc7adc27700d53d664f085170cd9130e2eb878f0a56130c21e4f5584fe3c327a8c76f0ee61bb41af8cce9e9f0c940274f4d8afa3d2e027846e9e93296c3468a5c91d7141c28288ea9e7f12c40aa806a9e7b2cd41c387849e7707d4341486b86b60d841d2886b199d3ce61db87a09e6f1eac799c733076a1e7a797c7af17f93c964de8019002e006c4754f23880a1a0278cc6830d0211140fe80449e0b02e45b848d59362006400d801711a93b9e271859919253b3617982f702f603ea4eac47513aa11c206cc0b501b13a1e5608e8714d93ade16f80b51b791f663d487d891530fdc2954011802222a2493c011124d0a2e008828a97ff00445ff4b2380222c8a721c0111c8538660088e188a2f004428b484d80222132757c0111e3137de0088df698ff004463f4e7f80223b325aec01116b9353e0088d4e811300440444b7d80222df2043c011010d010600880408117004404540438022010a022c0110089) (q (ReplayFast.packedGroup 6 0xbc44e4809513ba19ac5b18427139917964f680a10dba1794336485d85e2272404a89dd018e276442e89e91b26335c4e64cdd839219ba5b1c09513ba031c4ec80a10b361b745b18dbe90e300740e48dbc8faf02f428c441b880613dc21542f1812a277467c841b08aa0bc433684f710e1106e7c089e500c2018c38487d708aa020c0428d4d0f4e1cec66e89e50106021403080630e1235343d3873b0fae115404a89dd084213dc28d84510d02106a6a6c7d70eaa146c67cc7d708aa018c201842a99bb10ac1ff868105e1333606389d90b2e36d466d8751139a239c5e38dbe8faf3e041788cf913a233346a68cdd0fad35360308063012a277433589e50e1219bc04180851d1a06ac34386830e761e9c29a8754999b025466689dc99f302544ee8ccd08aa149c34b89e1012a27743378f811a9a0184031866b13ca1c240428e8d19f2101c2284cf9810602143438681043633e439d4d4d810a00840d584510d0d21c604284fd09f6114443881ab0d0d352e2eb8d1293cb02544ee86dd0dea2792694c3bd05e5348e2988bf59726310206ac01d01a9279605089ec8b4f166c5fa8890814335d44e680c713b2166c0418081010a02844e2856913a2348c4f48d4b11fa1dbc3bb8d850ec636541aa89e51382169c6944d4b818e276404a89dd1b4e36fc2058d478d5e2c4c4da4d458ebe2e3467f4d238ad227444e280a1064635d44e680c713b215042cd89b10eae1ebc4f888910bae340647e8ed71201332e063825313b117960e48083010202142f24775816a035a050c775138a332c17e8d75139a031c4ec859b0ed6340444889f10f5e0282680cd75139a021404180811a023d4a686cc4901b61f62680c8fd1b4e3432665c085010602047a989e9061e26c2654c0a3013e32a23bacd0113d21dd44e08ccb1a45335e2ac89b09997021404180811ea635d44e680c713b2166c3b588991b4e1f7c47e8891138a27c46a28cd70f5e26f44da8ccb056e0d5405f89b09a8b35d44e680c713b2166c6b98d29912227c2691c085010602047a98d75139a343606389d90b363a844d84775810a020c0408f531aea273406389d90b361d8c1ad82b90eea23f472c8d23059d3406042808301023d4c6ba89cd018e27642ab8d01138234163b18ec89a0335d44e680c713b2155c2cd8d01018e27646ba89cd0b36020c04080850ebe1d8412989f113ca36544738bf30eee27141aa85a7875a0d2c12585a69a032ca43a84cf58ec60d6c1404cef81920c041674cd799ae1ebc19380a099af02544ee80a3013e335a66ec09513ba028c04f81c31ee5335e0e78cdc99930d6c3b84cbd839e0c8416d4b8788a22c820f4c1db03d126e612586d6812b02544d840a181460284030805f1ee20fd24b3c1ef05e5225e1d6879e812b02547bd4859803a2162449c7ab18b121660d58dbc8faf140c2808870812b343435189c91aea02544f888930e4e1f5c05e88591372195c44b89670cfe33224b3c0a5013e020c031868708de10bc01089670401225e35189c91aea195c052809f00c6225c2378403085d259e18c8954912735d435189c910b226e4449809513e2195c052809f00c61a04222842f08ea225c65e89bd12ce2e1a65ec6830cae07f478c8319016a25525c3c6810d0627346a289d1018e27642ac8083137a0804072801d0356335c6de88a50ea632b43cf839505d9225e04a89f1112e35d44e686a3139235144e888591372031c4ec85591126341419289bd0eae259c07287a719ae27b444e88a50b362fcc656876f0e920baa42cc0c713b235d44e685590d462724449809513e22e1c3938cbd13d235144e886810d4a26d468289bd12ce039415b82eb10b2335a65ec09513e22e1c3938d750d46272432b874f018e029404f80630d0230e4222857f085e11d25c3cd75139a032435189c91a1a1f5e32b80a5013e018c6a289d10fae32f423a4b4f856e0baa44bc09513e21b7437586df13da27943938b4e9127340444989bd112e3432449c89303b603945c389d09127076c44982b7137233246864cd78862112429789d0999333d4051809f1efd259e1828309138a26d479789e89127076c06389d91aea27342ac8d0d012a27c432b889300c2018c6a289d10d061a1c393843113ca1c1c2978645113a21cc3b08cd690bb031c6ad40959a1a025468040f3856e03ca04ac095139a27143ed832719e9025606389d912ce025434689e1199227b43af86eb0b36224447e88f71202369c5de88b519de27246a289d10bae15046208cff0a26187c21f885d051a34e46fc4cef818e27642aa84130a2133264e287b517fa33d2662cd610f2132fe2cd8890997b11cc1ff842e923b175c2cd852b1c56224244bcd0519e91f662a08ee48f8f06ac0ea460f818e00122f2cd950b4f141c664456b9a7a26c22b4c083010202143ec413b8bae15345b0885919f5031e09d8897018e27342b489c90aea32f405080a50c72169c042808113e23e2430785e5089215aa2f2c0c7139a15a44e485751a95169e0508cbd014a031c4e68569139215d43e386388b0707243364569827627143dc8f80881f0074094413b938a103c4f680a5014232f431e8f8d0bd627c43af80c7139a160c2b489d10aee27a42e989b10a7e34a44728bbd0f260e544778b9d11ce2fcc2ba89c90c22028c04a891d0bca0fcc1f882fd06aa) (ReplayFast.packedGroup 6 0x3d7e13582509eb7070c3374f578f6a38627a7c1c105b539ae3418e6b0d0d0ce648589091c1622dc19c86c29e9b091c00c4f4b838a0e141704f438e661e7a79fc36d06d601aa79ec37906ee01aa793cb730dae2d5413b84a50e152d465a882e680bf017c79f4f0980be3d3a781c05f1e993bfe02f8f609def017c77b4c8580be3212008c05f0021249e02f892697ff017c5ff495980be2562591c05f1645390e02f8e429c33017c70c4eef80be3bba28bc05f0a2d213602f884c9d5f017c7574df780be37da63fc05f18fd2d7602f8b5c9a9f017c6a7401980be006200bc05f002d006e02f801a9b8f017c6e34b2d80be2cb26efc05f1bbd322602f8c889907017c641490780be241a5b3c05f16cd2f4e02f8bd2969b017c5a6490580be2412027c05f009d014602f805090af017c42b406b80be01aa5a9c05f16a52cd602f8b3496ab017c5aa4ee984c60d92690c351069605dc6904ee59e4e03b276bc05f124e1e0c13a82e09d93017c00d8f429ad7017c2fe85ff1ad53b0e02f8dc70e113ace02f81cf181a19bc2578f5a81f3140c07c4e9d80be3d8a73fc59b1a4939be02f8f4a9ca3017c1bc8377068e01ac5a684830b29391e02f801b1ead277602f82f70d0e27743414e2b94ba1a545304df982fe391a2dfc6870d020a7c10045bb80be16ec2df806a9bbb15246264dd79baa141c28288e30ebe23726eacad71b731d7c56a4db7959a36d63508ad2849b1b6436a829b049936ae3468a729173017c00c8017003622e26ccc695159d35d66b48d6d1aea0dfc5424d93853209326bacd691ada2e6c56686a115a61d5c1928d738d4a28826b6c05f0b6e16e44938e429ad3017c79e87809ab7017c3da8df69ab3133c202848881eb03d417d4d57838632726a8c01f01f5353639987a49a8b1b845224d3f823e0d4269cc309146134c61db83b51ea5347e48488f89a330e6c15f8d989a1b0e6c15f82ee99b71a945094cd78ebe357a66ac9c90c3d33360f8822899971d846ae8d249993150448e4ca9863a0bca63bca33057e28c2636cbc50edd319e539868d14e926864d08a14986b01942e84c2f8dd629ca145c05f002e0a2a5f4cf091595119e231846709652f5e263849f09e52e2e0f982f296c70c7c1a981af04052c9e1e189ec93e31cb43ce49ed8e5e1e7a4f4c2a10e711aee35d8b6093cb017c00c801b002e238a217c47108e6129c21749e18d462a7a4eec17b10ad276614f808380be020a4dacf090edd1cde3528a26800f082c003405b8f12016a025c2c500951cd615b89b48b9b1cd404887368b93172403385cc93a3393c5eb486b86c621aa003c789000d27363b08db8929300f44a449c98a8e34e202dc2c500b527163b18f5e80971e2402549c18eca39ba4dec767186926d61808be8907b026441e49b198723c0a46fc9531d39227e1988ddc91271d9c6ea478b8c8a1e2a42ec7631a611a6e3b18ee88c33154c59344d189b21342307c763199117963b38b8a8ad71d9c6eb456986363b0a178c2590c31040e14b8efe818f06b446f40a380be006400b801b119d028602f8019002e006c479409f98ee025200ac0b70029025602f8017003600644b8408580be30ba041c0191cfd020655b8b010fb22b1a031c8171131017e04280830102017c7a989c500c627a404f89b1060226f45d880950f6a27b204ac9c500c627a404280830102017c7a9809f13620c044de8d7313e202544ee82f113920bf46a089d11b26273406389d90b362d8c4478da7171e23f46b78d0d1381027e04280830102017c7a9809513ba0bc44e4806313d2364c4e689c5018e2764051831d137a26c415b85590192027c4f680a10b361b74336866b0366102c7598d3c813f0214041808100be3d4c03189e9138a028c18e89bd056e26c404f809513ba0bc44e48d93139a040c3da80a5138215a41aa83d30ad61e843aa85d30ae62fa44e8456b80be183a2b4c06313d227143da81030f0902961b787848147027c03189e9138a028c0528bdd13d9029604280830102017c7a989bd056e02544ee82f1139235044e88d93139a02845b186dd113219b43ef8d3e8147271403189e905e227246a089b5010a020c040805f1ea635cc4f8800713823464624409f812a277417889c900c627a46c989cd138a031c4ec83271a8227442a080a513e2027c5d88ca90f6a27844f687170b36351204fc09513ba0bc44e4806313d2364c4e689c5064e028c04f822d03660214041808100be3d4c06389d9137a0adc5fe87b513da26c42cd8bcc814b018c4f48f2f1389018e6ac89c5010a020c040805f1ea6018c1818d1e80c7031c4ec89c5012a27742ab80850106020402f8f5318da1d444738bc71842018c0d9866f08163352031c0850106020402f8f53137a0adc2b5405f80c627a402f80a5136a0c444d840a580be0bf404a89dd0146027c6a84063812a018c4ee405f812a277402f8063938a227c2f24061862a0ecc179405f93d20bc44e4809513ba031c2b489d100be27c434d8cd7084e15fa02fc9e90ad2271404a89dd05e2272406380a5013e0184031805f08ea19ac4f287091126336c2bf405f8ad227444e2885d012a277417889c9084e273402f889313da2d8c6338cca80bf02544ee82f11392109c20580c700be018c66685d09a8f0e6c6d04cf98b3636fa66bc0951a8e27725b1c0a10dba)))) (q (q (ReplayFast.packedGroup 6 0x42cc55850f7a1722b1a859d0b315e53b463d68ed0a1eb0e1487450f396ea43c63b990efa0ba299a876c76f21d71b8454650e98a0e1052873c7671df21e3a872c0e51ce1153e2a7825b0aa62a5a871caf915ba257455950e1a1c22a3217cc08305160be2870c71d1515437e4de8d1314ed42fe28390bea1bb29dc02d8a44816f02dc02050db9fbe42a286cca7b14e2166c53550d582fa435286bcfd515fd43560ba8594a1a317b48688594a1a742ac3c750d182de18f24a2c4851289433e53885d714d9433618b82daa1970cf40b28112a1932b0468e8a08a18f2b0c68e8a0aa18b1a644f950bf85f6020c85f8042a1872ab451f8cd31409418e6f38ac5156a151c5064de7a0c6379a11dc341067e0a1411d50998ec64262860ca6d217235ba85fc1f905f542f664e9010a177393c4eb50b9957a166c55450b7857e298264dc095193625c285ac0b1008104a62f68128a167166c56d509ba1362aba858c6d505361b62857c303061e27da856ca7311f2296a855c717215329d42f28a5ca14f005c05180190d1e22fa852cab71492334c50750a3811a1cf2091c123010d4286375860e8253165431c816f0251072e0e582daa13f1a3452d509d8c1e28fa84dc68d156142661ad83408483090436c50979fea0b8263bcd7b18ed425617a82f3008207e414550938736294a2a7ca010a9e27f2848cadf141a156455a508f94f60e6c531508d8b6a216a2d5c5ab10b534965448d251519422e38b871115dd422619182dca10f296c1818a40a10b090c36c5083954e1ab457f4ef39de62afa840cac71492298c83fc0f3141d41f67fe82430dae1b6483dc4850e7941e60bd828aa0ef1b8452f5033a0662b222c2c5850daa136439e507594f235bc52350738f6a320a421ca2f1086292a838c5b100d541be6b7906d9b0a2912835c15302aa0b8282cc08f20b10b7e18b82dea0d3361453b506794da03944fc42e39ef60b8a31fc2a10f390f661ec83db0c7d41965358ab900b628e2831c55f0a8a2802830c7ab1905417e2eb8cd6a0bb0d6c51a505b9be62a3a82cc09107a12e8e3da8ba2a0af3a7417050558a0e021a829ca5b20a30c24503500f94f22bdc57e900f148d413e823904aa09b1dcc2cd8e311565412e51790498d322bd2823ce9300b6411653a90438d32285a749ce931425410653e8b01149640c4307503f8e760252491c92315713c6e78d8a4a9e6b0f6c79a503d89421004215503b95e640e634a8afca06f29e457f805b148d3a1e52a8e87143d40d653d8b0100b62922819ca6d00b628ea491caa70a862b22000c001124540c63708afa8d3f1a7c50b502f94fe1a5c545502d94d21a5c53a502b800a29f25d3cba7126540a604883c6a04f29941818a4aa04b0c544aa502387fe1142810ca730d4229e280fc555157940765868a8ea0371414283808aa0332bb43518aa6a02f405c3b3876514ed405e53e876915f540563508afe9feb02cc7fa5013992e29ec3b48af89faf2c0c7eb8afca02314142838088a01f1b8430750079352401c575500d853a402e12281b0a0130efc1e08018a00f1b7c57c50058d422bb2801caaf15621a4c50e4ffb9fb63fea800cb750ece29ea7ffc7930f221c5c7ef4ffd85420a6436b4ffb9fca2c022f3c5e715713fe60bf81770b293fde0028c669feb05140944ff3800a29ea424c2b910913fc6559864b15610b2e57e82cb14593fbe1d98f8c9fdb2f4c3c34feb9ef63fa618a82da9f9b3f345574fe78bfa16527f2c75f0eca2be27a7c3251e9d3f8e34b8a9c9fc32c0456385d715c13f3e7e78abe9fbf2b6c2eb8ac08cab19545764d2d9a5a2b9c3258ae49fbb2b8c55c854115913f667ec8ac89fb71d7c3b08afa9fb32b8c67c8ab89faf2bdc55a8fc715bd3f5656285d715bd3f4e3c3878106de1f027e8cfc315f93f3e2eb8ad89f9b166c56c4fcb9f963f344ff854d15593f362a0854714093f2e55e8aa90ab228027e4cabd15522b0c7e3c59b13993f162cd8a869f871a845754fc18d4229027dfc37900d511ae2358fbd894e10aa7ddc1e319c13ee674e8d3e9f6f05ec0ba83528723019c03483908bcf155c2a28ae30bce2b2277dc39707322caa171c1cf06420b8a483c7b71df6241a46ec01911b93ed615683af07e53ece5a683810b7216bc47d83a7024a065c1f84ccd838233327d8c7270f493ebe0648a309f5b070c5bd4fa788162c4a4a8c38d08dd14ee0ff82fb12a214ec64d4ba997521e141c18bfe9f1f0f0c1e2801a92a3254417d80f51f1e3e9c020455b8abe156c4fe4951878a25427d5c9d90d0d3ea6375876e9f4f11343454fa5874e0d3246ec017003623727d1c4d902fe0a8400c4fa18762021418a83af05160bda415c82b0fd93e7e18b8dd88047006c00b801900453e763578a269f37054c06b4f99845608a413782b297170c5c5c54f979b7a035c0eac06503a93e4e0e482de9f1f1cc4399828a9f1b1f0c3ce4f8b945e292c5898aec9f130ef43d24f8389621ed47c183f1029e01ac7c3c26d06953e0e258827100d6385c14782b09f030c9c1f683ef055e053c03541318e4204c27bfc55f19853dee1be837b00d5079669988b70c9a07927bcc6db127a040a467c5050a0e233a7bac31f009d2dfe1bb8b7e9ee716f47c34f718af2310a31bc9fb0612293a2a8c6410aa218da7b1c76914dd3d8676681ef0085) (q (ReplayFast.packedGroup 6 0x36f628385051d9a48146de524f8166051406b4b6596ca0b72926cab714d62ae46558a52a4971e9c8db8eaf0f422cf43c085050dea2ffc8f989e9028e3f9a924c7a7167a1e043668594a48f2afc3528a1ea48b1e841e282a10e5a0282921c50510b548d63d387a10f02374491a44c7828e05342048595098e18f2920ceaf236e249a91fcd070b5e32045e98b7709564344660505987ea41640b88084a47b001453a523b8d4a28ba91cc6a51445440e0029102a46f1ecc2d78d070f02249c25284ab21a2473291acff9198148ce89f87b506460dfc62c8b4d246309d416d522f95b248b63498a22a4572b945218a27151625d490482ff14b948a60e08dbca44f2b6c57a8ac11ffe1f64695c3951a55489617f830b13ed488e63b8a331a6e292a910c2ff12e9487e34690fea43b1a347f1521b8e2e2c0290cc71715d9428e04790a2a397472c507521789621c2a90ac7a10f3a40a44f451e3a3c61e92856d0ad15d9484e845870f15f548466048cbea41f42d44aa520d85162e2245fc017117d482e3468aeca4131ebc63d4e2595ce2b647e68abf1c4a352a643c2bf190d481e45188baa40b06ac0215093a12629aa901c72d23f146de37f91b68f47478c3d1520185fe291a8ffc30505d547f60e68278a3f71b3c0d846fd9a662d82120cb4d0b121bf412051f9876a0edc76451f78b3631b28fac701038e19c28f9c4d3091547c65618b6114150b7e0e782dea3df1ea42d78ef123c6141c68387a11bf627a42698594a3db1a8454451eb8d4229ca814c08f205147a652c8a5314623a844fb4df78f5637da8f3ca410c86290a8f2ca7514ee1b8460051e3811e023439c51e18f6231ea8efc7b11e71477659186cd0b6247725a2c6ed1689212e396884aa3bb04642ca51db8c9a105a8ecd0c11475475e36e8b230d9a1dbc08c85970b293b1e0e68ec69803192c6005069a0de41a249ec48512793fbe7f787a492db050c660438f890a25b2135cb5304d60e3a8eacfa91511474e5728a7521f21bac3b1876ea3a30ed41db89e4a39f0abc1f551cd80ce12c466051cb956e2b1c3ac8a48a28f29ac8a38da114a53386558914719c147267a9835b117145ce3b19172a34b1da48d25113956e151456348bf8032006c45f4e7fa2262be2692cd251f9a444c5408e7f150d471e1df8d4f011124b682e892ca38b1ddc3b8876321b11e8e1db85ff0f4527464e8852c96ab2cd42dc8b550f09470e2b2855f155947063e08780a37f2f5c27984cd0da946f6519830f13f146ee1218f84a3732d343bc82af07d939b63b38e6d1cb71d9c72d51b78b6e1e028dacb350f0d46ce27f8f60a36311fc24084529adb02f476b4d699ada35a270ec3951c393b167628ae0a35f157c5034f618a0a141c7b04cdf8606337a8d6c24b036146ae376859f112146a60a5814d05b9469e14c834ca34b0ae44204cc19982165223dc01b08f5468e00e80d6987f30fc47351a194e20ae451f519f813a0264312519d874e466e79f91848de3167c37888908de71bcc1ae8e20a3331dbc30790d8a32f047c838916d029a18f28cac4831ec9464e47a859b11c146467dc84830db13ee67dc806aa31f090c5a6518d9eca37f42418f3ea3173a748c24e47802e391a7dfd18516fe3efa8c4c9270f0d461e85d89cb0aae275a8c2c34d0696047c121806aa2bb120c259458186c616022b3c5a5027a1dca25fc4bf186105be0b7814303290ce6484833922b9156e2ad89ff0ace2a527d0cfa105e9460e2418feca30346040e88b4d04c9460613986f50392249c241824ca2ff2d343c3517d861227d28bdc08f0bda10228bcc191121945de2d285a3199d41ee83d86d6a2eb28e41818a529793218c485833d0f2208bc5e4517386b60ae419e4f11861a3c428b8c35b195545be79f8fa4a2db16543688350a2d71d7c5485169a1161e427c3c36b1f0d4516139907d228a09928b3c377169945961dd83b90031458e62e81d1169945867b2824b0362121436b829f0e79457e6158790a2bb2fcc718515b86d6383c8914ec9802e3b228acc50520a9174670b85d0a0e316b48384c3580d230d28abc34d06a20a64127515584e60e4a8a9c32312a945467e78aeca29f31d4549514d8b16199a8a5c6991445452674e8414a28f28740f18a52a257415c134912aa28b42142c68666a2872af451f87fb1409450679f834ea27f1ed463f423d86ee08f289ec6a5145944ee809904d15ba404c718513989b21cea89bc5e90bda006a89acaa5145a1aac575513394b2166c52951318d462baa889d11315b944be8978a970aba2802897c5430a8e27f284bcdfb212d33865298ce113fd4386870878e837728e40dd8a1ca25b03945a7512b9d3a0d2a894c30714310d261a486d8a24f04941a95125a01607ec00c5123847e06c2890c2b70d4a285288fd08b1ab9231e3b086e1118e38c288ec0890116021c81f511b8f961fe27e4cfc9158d446611f806aa22f092c1a95115838207c480551138b362aca888c59106a5443e09285ed0b2944365588aef21662732805d00b0031442e7b2808b22131b54858873ca20f0014882ca7322071a9450b5101a1aa03ea304c0910c1104ee15f813aa1ff016c52050fd83fe0bca87dcc7718ce34de02d8a43142627d451881e30e2e0c141cd8d3711f104ee182813aa03f1a5c54d4e739ce62a5c80f8aa8a1f3) (ReplayFast.packedGroup 6 0x423c73886bb10aa0d5c1ac8bc70eb2429424c8282812731dc0498ac1155229b452a8a3b14020d6c0648301059e211c5de8b3f238a1ee47688bfd072a3a1a049c7b91912041c0498a750d2e29a42bd875d064e410a049c0931486292c51889f524463c7460f88f90af6242c51b8bf71e55024e40887b918ee34dc1ad87b914ca32c4508840b0a8e032418080e50cd6380c0498b230b2e2a9c0c9857b0c7520465ba8ab1157228e4529909313fe1c5c5c880f2820f32245ba87b918ee195c4c08a7514d629f45198a4d14ee27e4492854701920c0407289d5208e1c74408810706aa0c9c1ca818307dd26066448b7513021ee463b8d3797fa34da4c0c7b92096260483fc32716b532263dc8ed123be1e743aa8bfd076a15ec64446bb81920c0435d471d8e3a24944848da88463053c1188a7b15e62b845638a4914c645c45808b31211e242c699907ea2e31ebc855cbfd0b431a645164231837a08c45ba85a114d629c45368c8714f9168611885a1158243dc52a8a3b15921c5c8b845a1837a08c45ba85a115622b6c6438af48b4306f41188b75243e1684643894b13ae296451f8cab8e2e0e6c3c8890910c22fcc485835b195616942d191d6990f15042cd85d7171a42ac67f45a196ea24fc4e58aad1472294c849835b16621c5c926890b121216845f988610c1e321c72e521f95c62ae4525859b1ade472647e8da7208b1d645084e9399fe23e452c423198ee053c3d787a10f3a1d543ab8bfd16ce0ed41db82fd0afa08c439691c88463013c63b90130e723a4c266846f08163384118835b2089338656087fb8d32287a118c2fd04621fec4f98699141108c65568ce104624132658cab9149629946588a10a3f7175c4e051c9a392006c69880230032005c46a9193006a23d20a7ca91037a053c5458e3123cb1a6450c51e38d322852718c3251d6531d62bd8bc293032bd457d864b1301053e0a78a6685ab03242a38da71cb2334c73d82d493ab151c53a8a771c6223f447f88f71b4e064460d8cd30d2e23c48f2414f93aa053c63a8a8b146a2a4c02d831f0eb615ec87d4c7593aa299c5ba905d15162a0449b89c3149e28d45498ef918ea224c655890b121216942d18bf310c2475e070860f199e321e40c8837190d27560a781bd1da21eb43ce87570eaa0a842bd89d5078a0c7c64449d58f5a1d542bd8ed10f3a0a8490a83c723ba19ac336903d13a93a1681e8e84829f2a440a78a8aa38b3aec564513ba07a19aa0b5c57d0eb503ae21b8e5917ee22dc1698c4d0a5e193432780c302d603aa0a7c14f21f71a5c53f50f383922dea7f1d03d1d6342c44eac0c70db1053e0de814f16ea27545408eb114e2436453e83d914da175c2a08b8d18d13ac64ea83d91f9606f40a78a8116ea2a4c7e28c75179b2e347ff49d5829e2a044fd8a870b3643cc47e8da71d4228d20a7ca67037a1d8c0a783d920ba2a042838505179a3ac49028ecd1eea06643a989d5084a19a48df884b08a611ca758cfcb0cde19b420586dd1b5e47142cd88fd1b4e430a5e6d13b11fa369c4ae840b0cde19ac13a8709094a12c48e68ff923c525767e5895d21850f6618c8dbc833349143ce414f837a0f6454081990eb63ac45e68f09029d36be6d790f0829f3f2c0a74eb1994a13cc26688f2979b11cc23a878d09ae23ce81487a4833306f454083d90a7e1d4c0a785070a0a21c4479414f8ec64174283850501fa3f8c0cc839513f61e944a0872f0142021c5e6866d16461b3408c8595029e06025e6cc770366070c51a8a870b362f349128a1883331d8c82e8fe301b2141c7588c7707160cf419f822f021e06643d289410e5e028463b8eb10ec6417419f810f01fa06040cd814f0b2a1b34335840b150e166c4ae8c5321e106663cd86db0dae1624591815702e206627f1cc77227623f479ac8b70c962a32758c76310ce240c2d5cfc521e10f660de87550eae1e843ce92150a7e0a8454083c702e205dc1ec8325040e141c2828087039247ec33643d98ec60e2c19485070a0a036404381c30cda19bc59191d70816055c47e85971d6106f60de90db0b562b945398fe30f7215ec1ec875d15da0c8c193921e8b571a340de90db0b562782658c2bf06b60c043fd45ab8f7215ec1ec875d15ea0c74191832721f50f663dc857b0eba0c9c0278ed116ce477c1da8f3507b211c4276801b0b55321e69982bf0ad622dc19e80ad05e2079c68649a18af61d6a355ca170d5629a24c0caa7159228445328437190d25d618089fa837b474c0de90db0f5e1e841ca9209244e0bf4191832718ce25d44c090f91f9a166c916498198ce31dc4c088fd1cb234cc91589a11b42078c50989f306b632c24bacaaf147225d450e5227837a2f9c86d51d395d61a3457950db95123bf63468a8a837b06f477e8a8b1dfa1a3454441bd837a3fde56c868d15b53bf619183271fed06f692c8af315622b9487c8b7523a623f46d38bf711ee2ef448088b521b6290c53a82b906b6396457a89df1336254c71a8f0f14121564064843f05a62cac0de8efc9c372bd44a98ac11fbe15048fb852b087e386a86dcb7521b61d6c2b989e0a1b72bd491390daa4b72c047f08e6ca4b3496c92c925d8d1a2baa92dc75b0ae6487292cd20b0c363f2c34692578b36486455f8a071f9e3b6e76d8cfea4ab2d6450852539cb62422928c27300d5))) (q (q (ReplayFast.packedGroup 6 0x1e7c0bf80850d16025414c86db1ffa12946ac4e4f9c9e3c5a4e8c54113a10ce63b4833897931d9c5e444c38a96130a876c06521e9429e00d90a69ea31d8c7a84129a21e04a222bc03d08ad06f618a81bca19301948cb50c39f96430a85fcc9721d93d660e78f589d1315dc7444bfb88762fea7c1c05f237114ee399853a9e4f092c793477f8efe3e0a76bc0691dad3b9e2a08ee6800f0b1400350998bda477282cc3b11941413e034912aa007141485f4e7980423eb267ac2b919e92d765ae8e78989b150c62650018e5e471a7f1c5f723bd3ed633a92129e0b0ae484c48498ec62122778c31b1f693b0e2588ec292b31edc4ac44bf8bd63bc2247c48f097d153e3a7854e9863123c6184eef8f6e3bba702c789200114e629c8f0488031004702405f84ee017a7bac2b90b361d8c5e28d6e8c4b3a8430e86250bb20622669c0cb0b3a3bd24f0c093151d08ee34c8a2a83331a5457941078d1e2a22055c0ab0475024e049810713c213fc0cc49e19ab61ecc2d792371a0e1e046e08b35028e05343aa85950c7a15ec24284f08333024c083819919062784049810703324874641c6f507b319ac7f1866c8333024c0838cd31dc2320c0cc8d5b07b2299c7e58767229e387c7ff8fdf1d9b29744858bf72191387e5408c8b0e2e224c4858bf713f6387c5274cd39906024c08390030e0b1bd43358425237e356c5338ef90dea19ac212884d0cda10742058d5b19a6141c9028ecd1eea0c7c3a9892108e61c1426b878c99a72a047e5889312162a0c6d38bf71ada334c4fd50038126041c6ad90da9e072a1c54185d71cd93b8637a91810cd9320e0cc8093020e356c54949e193c22b925c8c68d1539058e2828b7a820f13fc04981630f6a041c1ec8a6702c6024c3d98199020e2e4418f8004820f024c0b187b30332041c6418a7c820f024c0b187b51506066404981630f66405c3da914f15263ffc4858bf715023b8415f8e1f020e2822770c7b5149d387e07287d9150d38263bd8e1f124d35b651f89f5146203943ec4c839f9629c453689f9149a29dc2eb8e091a9525262528706898f074433642378d4629fa0b1c199012606740b18c0f0eae0c7c8fd419d8b5e48dc683878104ee48fc6e084c70711058e0cc809319061e043c284ff06aa1d5c3aa853f1ada41cc8db924117fe051c204809120363d7c0ce8c7705fa405c1948a670386453c540866f03622a0c20581db22862a4c84588930bae242c484890f102634cc5fb8861116a000417387d90a560cfc19e8e4f151627dc52f80df02c608dc4a44d6d81261d543ab87810f0a09dc28284ff1ba21c1c5bb84af0956330404784531ada37041928f029adb0c9c7814c83812616dc2dc8c8317fe2132641c093169a16dc2cb81991906340c9198ee11f962a2c6d590032426482c449890b1b4e35b42894c838332024c86d904f169a44fc13882750b6e2f4c19391b920b208924f4d22f15b5066604987a70eae06646b48323063248520ccc0930f4e320c6c4819901261e9c3d08b3d19060f1442b87571eea1d5427f91ef13d215f4266846f24563abc8db924b245b1dfc426522b967a134c92192349907024c3d384ff167a1e8415083951906356c1e38177249216dc2dc8e43166a0d544268c7715062a045278a350d76489e504868d140d320e04987a70eaa13fc3ab87a1167a47bc90a89e919060c9c5b383d3099a013c2be878508de141484651ffa34a211a706ce0d1551024e27f8092a3f748f40029042a19b34d473841bd839e43341f1822c829f1a5c34c8a1a8127053c04981bd208f1ee45f04d37894a19aa0dec1bd0126053c1918f6117ce34dc5798ae1158e2c047f0921b20021e3c4858bf70102036c8fd8a631762411c60551fb956e2b842a091d79a3a283a69bc1bd029e024c1918be71a6e2b0487b8ac9238a36f452a51c58e2e29b447c890917e6224436e8c0d0ff534de0a780931a6e45c61918dbc9a6f34dc0de814f01263b6c1918be705dd34de0a78093064636f469b4edb86462f9c76d8ab8a08f24c41ea8ff3839e43326f2cde515513b6e5548dbd1db53d860e48efe9d271a6c2cd85410bae22b442e89d085df2dd47e582ef14ea29c452689f90bae1c5c704878e85df3f2c1778adb14ba3f7c8648b9316610bbe7e58b750e2e3a4c485890f116a0bbc15f89f714b244cc795c5d719a90bbe4858bf71a6622dc5c68c87226628141cd80e50a5e19f41774edb94d62ab45298b310bae3a1e4858bf71bc9380e34c8a1c9bcb3f2c6f24d37837a053c049832317ce2dd457a8a7d15c62ae47ee8a6514220afc4f789ab12c6039408288551d6628bc0f191fe820b166c5e38bf310e6144c72e864d0c9e03043e24093829e024c18e8bb10f5e1ee40828f611fe504160a7809317621ee408290f71476430447e8da7157a2aa47508a0099630ae46b78b8d11fa3ffc67f87231b4e22dc4a5899313ae3d74769864d0c9e1f22082c14f01262ec43d7831d0eb614fc3dc8105147228fc52589f51e3a166c2eb8eda820b053c0498bb10f5e2dd43dc8cb114ea29ac53890d914fa27e42eb8ea10e2e0412658c14f01262ec43d787b9063a2e467b0800493ab43e44c0ca09046335bc6298758820f28148fd8a0a8127053c0de8c77046218440498a7b15e6257c4f58ab7158e29245318a0f0a8e0c0407291711602) (ReplayFast.packedGroup 6 0x21cc4518909189a2a942bd921b0f2e18548474629858a17b42f485eb0ba6016431482588e0b20447b789228c531d8c3dc85d30e0a0c9c3ae853f0c5215ec028881100460ab41f980850455204615c8c29086e3dbc55347058ec60d6c15c82c500b630144214259956e2aa43dc8bb11021016647a8a92801f084c02c800f04b22f145454457944e1ac454f4259801e2b045588a7513aa2bca007c74b0e8e174c321825908ae2f14007897b14da24cc5358a7114fa43647148d66801f09643a385d3001e2b2456387171aba4302007c74704b2115c32189650c9e19343a585d3058a00141938705001e2b8c57091b305dd003e16287051f962c9c4af89a71602486c5078d9d0f1e242c7148da717ee166485287d9082e037c0074b279f960b1490f859b0e2e32c24b2c5d315522ab455c87170f1e24245f98c128e0b2bac7e68231140d115e12c864b0c861d2c3a385d3058a2a0422b897b14da24cc5388a7d14e629dc2a087171b3a1e3c5348e290e0a436222bc4571505202637a8c27018e1b5a22bc2590e8e192c32185d308ae0b147e58a931512367453f87051519115e54086430ba62a4422b8a8684b3192c2fe85ff04b21ebc4b28b2710122f168398d5b1a592c9e53b8bc9117125965618bc9004520263d788090c9625941da879f0e5e2be473f82311415259600b801b003227948c9823111a920267f88bc90cc909662ff85fd04b21e9c325864301422a3454486f50e5e3ff43cf42599502096453344578e8e0b142a0859b21e236bc4c888fd005a0f466d38bf708ae14aa12cca9115062a1c2cd823113f5016610985d300b2266c56d8ab112a62b0453a854105722a2c12c8af50ece396c45b88bb1162242447e8bcf232e0f448598e4f15e50f466ad8d4b15dd09665458ab1101229d202cc2130ba60b1412c8b2700b229b456487670e2e1e3c4848bf323b22b1c8398c8a80b32c9c2e98bc500b229f44fc8cbb14e24364702896480b32f1459386090ba632d415c8fcb18fe356c3da901710e6227429680db00b22ec41e84cb5978a2c9c2e9817f02fa016615c8fcb18fe356c80b8873113a01647da8e6d13c131fe63f8f751ede2b8a63fd21b24b52f1659385d314d62ab455c87670e2e1e3c4848bf3178a304e63f8c130c1931fe3b38ab706b6183c82686dd1289304e0bf817d178a0b1455b906518262042593c5ff0bfa2c9c63f8a6d196a22e265dd0731b5532d63d783b50f3e1cbc16289f9196a0fc61f88c81032d32d653b901314f643643708cbb0eb131fe2fe85ff10122c9a619c68d157d2f261da89ec90131ebc2ff85fd0ba60b144048d5b190232d41f8847b0e721e7c1d98bc900450fc683987af076a1e7c14a83f307e20c9c1c081d921792f2646a83331e4920267e582b90f5e2f2455e8ac721ee008c500835b076a03246b78c330f3e23f40c182951cb220241f94bc985721ebc5e489e523a2283c3cf89d90e5e404c57c887319d62274531852d063a37825e4c2b906b61d8c439874d113a1f7c29680db1eea281423d8d1d017e29642b48a22964f1ebc5358665076a1e7c3978b27178b41cc30d4b2795661da415c8aad156e0d6c5e2904c92cb15047508b81111e29345de8b8f063a31044b2852c93c3284468e8a648ccb005c00d866484b3096453348d9863e46ca12cc25911b123d692990e691b32a4c38b8f0290cf005c00d801911b1096610982590bfe17f454085d315221e9c4338eaf06aa2a0c3d382b9150e27ec0508333149e3dac5938a19151a47fc05f48758dea2132433ca830f4e2a1c4fd8333149e3dac75e43338e6a0ccc5c04665803223d212cca6704b22a021cbc4ab09e509667ba8a868427024c578887513c2084c53c864315d2192c4ac8afd0e8e2ad44f3895b04b22bfc6558a61058a40dc18d91b284b329e48f08a6106b60ae45628ab513ce256c5069063019233bc11880e506021cd435d88470b4616941408397171e1bbc76e421393c221d4049866515d2241c04989e110ea29e415c8ac5156a2bc457e876306b621043a688b711ee211c433825917922bfc3b886dd04252f2653c82b90ec6210447b835b0f6229e43b187710dba212c8fc87a084b30b148074213921629e41ad87630572268c4f3895b058a1dc483a85810e462f242d18e671eba0e7c13082590006084a332c9e110ea024c53c86650f6e31fa401c191100531fe91f8c7e8ccb0ae457e876306b62ad45628841108e223c50680c90ffa1994169487581262ad453c8af1158a0b1458191430c86192c5748af713c203ac3b590610dea309c7a880050cd610940e68b4d1fd903ae3258af70c862ba4327864d0e8e2b7c4d189e712b62bf41ad859b0ee603ac47e89011646369c45a812d19f23b4c26ec7c5104221d4312849309ca105a075c59b06b6193c32686430e8e0ae43b9823111fa23dc4808da717ee2eb445a8cf9232e3b4c20587c50f9a1f24339882110ea20740d986250926115c20b852f01d613740568efb1091450e0498ab514f2450c4f0519781961674289514395be2bc487acf7515fa43d4895d061160d43d657f90d71edf1c5c7364f5195fa320c57440eb8a8603aa19cc6e106713c5e34d8f508d770adc35d4dbd89fe36f229dc3c30a751dfe3bf88d28fe70af43f94c9f86e63dba483c7b7120e327c5e94d598e4e1eb43ce85eb0bea)) (q (ReplayFast.packedGroup 6 0xf361908eb285df1e84901879c8567041454741dd839e3d84116822905220822082c0590126174c08281dd0e8e1d2c5e282b306460bbc56d8ab1158242cc579854117ce2bd41e68bc717e6197467c8cbf0fca2b921e6c89d12121f648548d2b0f250bbe082805905660c8c0ee8bc50e8e024c2e986430c962f941778ac7156e2b845808aeb15f2150490d878f12163d845fb84d10102183406d817f1816475c53142ef80b204140ee82b322e22f940498b83178a182432587470ba60f341778ac921ee2b0c38b8cd70dba1b5c063866c85df3b6c1f882ef15c50fc60498b830c120c8c7b08c8715f63acc4c484d11c9618347bd817f02e60faa1e6c6431fee482c55f8aaf0a82495a159c1dd178a1d1c0498a43147628e451f91e71492192c2a0859b148a2e341098a4b1e3a33fa109c5fd0bfe1ebc69889ed1ea5077604985d304262b6c5588a75148648cc579876303ba2bd48b88a7514ba397c85441dd8ec617f42ff87af014607741da8a5d0f3e0afc39791f70dc22bba109c2b324662f941098a6d14d629ec53e8dab22e20bba109d17124662f9404985d304262b1c55b8ae11602486c53185410ece0be63c7890b17ee475a109cbe52466084c56490f714aa1a348e28abe84272f9404985d305f23b6c17787631fba084a17cc7631fee482c3468a5b057e38bc598421394ca084c50841dd8f5e0c8c1d9843303ba0be2159c0930ba628cc51d8a3f0566292c3b387170f1e242c484890f17e622d41e690730f6a290488188731ed631da1e6cbf71b4e28e42a08a491d26166c66a42b3812628cc51f85fd0bfe1ebc6988f530f3e27643978a450ed20acc1f88a39149221042cd88f71b090ace6548c76820b2a2c53382b30c96190c3a587470126174c02c8105146a0f345448ee115f6438479a890a879b190c3a387bf15022a0c5448c0f150e2a4c6438a90820b28d408287a71ad249046964105812617fc2fe85d315061d2c3a38a81079a2a1c49b897f13862a44527854113f63474082889c879b0c642838505212a02141e1920c85672a2c1598a6687131db480842b380b22a041598093071218241e68437000a10cc6058203003a2dc221bc389012618241e6831f12ce28d4605817d20360a2a1c5c90b17ee1f62159d1e500b22a041c48a3507160c940498609039e3d841048225056609c4606438b80b22a041c48e1f15250e261c487a707150f4634c8a12871728d468191e48713024c2ff85fd0ba60e241c58a4913ca0f0c5c585a08717024c2e985fd0bfe0e241c58a3b00460f0c5c587fa8717024c2ff85fd0ba628d41c5847b07862e2c8a5438b86321d8c2cd854101420f0c60580db0a5a22745e38bf31a4e2d921c4ca9115062a1c2a08a4f0ec627ec109c2bf240e34720f9c7631f8a1dba0eec29f0f3d03ae18c8dbc80b30b1410985d3001e2ad4562895b13ce2bc453c82b901d617b42f485eb1d922bfc3b3805903ba190c3258ae912b22bf41ad87171956016c3c78a61055a15a418d890b121207cc06d82251cb22fdc5f9852d036641d428682d283bb2bc42f58aff0ba63dba075c00f14f22bc45628ab504262c0c0ee86430c962ba457b80590712182407586f5128a44242c2918287132ba456f8a7912b6174c162906115fa166c83a899107a223f20eec00f15be29e455a8af121ea0166547800f8426174c00785eb00b21d1c3a581dd14da29d45358a7d14ce1ee438b878f121634cc5fb8c4d14d215ec30a82d50eba293450b89f905fa3eea12cc5af0f661bd43c041dd8e8e17ac2f485ed0ba607745e2825915622b040518af515e60d6c1c48a9f0a86016c1c587711c661b743758aef221244ec572438b91fa23dc5fb8bbd0a5a42a406d856887130e2457a425984b21ee45fe805a87131ee42bd805b05ab0c9c3ae4259858a2f1412c864b0c861ee43a58ac9160223745768afb06b63c545538c4d113a308416a8b230326284442187351de2299216ac7b91e2a44ec85841dd8bd617a42e982c503ba16bc3d98d070f0209dc6e08389029a2a2c3d987470c86192c16a801309e2190429f8a8307161bd46ce8aa08717190c3a38d9d15390b5657686f515f5077654585d30bd62a043a587470bd2190c32581dd1526439c544890b17ee0b545638c4d15490b56873890917e6242c72c82c506b635bc49686dd0cd619b481e81b322120b4c5618aa10a1a36720eec6430ba617ac54082c507161d2c2f4857b1526439c02d890b121239645f981dd0c5a189c31582d515220b141ad892d0dba19ac33684250f1a10740d981cd038611cc169806b007e02f408e815685ab190c54441dd8af61d7417e8a8915062a441ad82d513f50166109800f0bd6016454587b9086e2bcc2d79073227e2f7c5728bd30d4612ac0ee8a9e886f1ee45588a7515ea1d9c15c8841108e0d6c50480c918a20b3a02cc213001e17ac2f485ed0ba6016453e8a670f7210dc2d79073227e2f7c5398bd30d2212ac0ee8a68886f29ac45c8a6d058a381430d8a69086e150c6148c77063a0ebc17981f30d3d186e702857b0e2e1e3c30a890b1af622da02cc213001e17ac2e982b900b216bc3d987810f0a18a48398d5b17a6405c255861b03ba322c45d88a3189a2e420eec57b03b918a60098a830e0a1d9c54940598572084c00785eb0ba60b1402c82590c522b1c58087671176) (ReplayFast.packedGroup 6 0xdb605e836916e246141ca83ab07523f2c80d89e511ba11ec33282f98ebe166c2eb879316ae144a0f2c8d50b362e020f1c57d0ea9037e33e80df0f5e2ff43e5874f020a19f406f81e30f5e1e8c1d6879f0f4217f44ec82ff0ba641cc17c8adb148643e40f28a5c85f319f406f87af17fa452c33e907303c6037c3d7874f020a0eb43d085d30f3e42ac2cd87a30bfa276417f8bfd05f2478c3b0864b0dc247dc15b83d085ff0c7469442f9948a2ec45058b8114bd037e0f1867d20e61d3c08282c901be0be2164cffb15b62bd45778af321f2352c3708c2a81bf19f483981e31ff6037c51f894b1326275c5718add15c20bfc1648a5885ff1b8432582b70e3a270445b8c6d07460e842ef88fd0b4616943ea42c98cfa1d3c08283a7063a0bcc283850511c207bc8a540df9ff6037c5258b012062166c8e4876e81bf150432b908b0bae1e3c48589091b4e2fdc5f98c111daa1f646ee852b0872037c2cd904d20da144c1648e2881bf150460885d70cae292457c89c10576037c50741e38cfa41cc3a781050ef2078c3d783ad0b5220444a087a11ea61fec33289e500363c9400b847b0ba6464c5d241e38e9e041433e81e315620be60238e0283c719f43a7810520e61de40f18adb14862bd452e90f91fbe07965c08a0883c719f43a7810516e23cfc8c2880506da0be433e874f020a1de41ca83ab07522e445258ae312c626ac4f78fdd14ca28bc46e859b056e0bfc0f184b505ce079442a88fd178e21cc3b7858101c23b4c326864f16892e463a781050cfa0ea41d58395100a0db43bc8bc51ffe28fc4a5899313ae2964511847b12160adc17f84b503c92dc65b88b90978b0db417c867d0e9e04145e28395179a46345cf9116979b19f417c836d178a0e543a781051722466a5e2c59b0a822f325cfc11f164520163a781050cfa2d945c88f3f230a0eac1d4880520362372402c74f020a19f45b2836d05f2201433e874f020a2e4479f918507560ea480d847a97231bdc241901b22112e2e4858bf7123e2812402c5410b362e3438b8cfe86db0be43af836d10092dc637b919496cb092c0e191610bde2c8c79f8d3e85f319f4839874f020a1de45708b011fc2486c531854105f219f48398699145a0db633e90730e9e04145b28b2306da047c1a8824b1bad2d9633681c31bad1de61d3831d0a0a141c62482f30082383c8c6836d164519f63bc8ac118661de433e8e3119c11cde3b6873715c91db6346876c8ef31de486d42c385861f325b1d23b15d92c9e89e8aea93ab175c4ea4a25a4722b624f6c76d15c927568458794932345ac3c747fb8b52006480487048f97380c55847798e9e041433e87fb0f961de47188507117b22f40e48988919f019c46749898cda19bc2579149119f019438448bd8a0e141445e8699119d1f2e2d487cb1c6226241038991138b07248d649918a0e38c42828f2893130c647b083191c62141c498850500811fee3fd874f020a19f43bc87bf181e340c54588051c062a1c7e587bf0bae3bb4485890917ee2fcc3ab83251516262468e90c49313298c83b8cbe8ff719f43a781050ff6141476047fb8392092c8b086f90dee3ee23bcd24106ea1fec4b2898913221de42dc916321d126461ba8c5d17fe1bfc380811f1f7230543108245079e05fc0478408931325941ba83191ec20b6c8b18bff023e18824b2c6f522c619b233ec67d150525662d489410e0a008a4a2c58d069d19f633e8a8a8f9716a449183c101461cb42428b73119d06a62ea85d90ff21f444438c310d8e1b040d487ca924716a44a087050145228e15d88c08cfb1d3c08288a3124619f43878a8c92473be4549434581060a2c1a28f2491472a0486d874f020a228c47e890b150e248c548859b19fe2a4c33e8d85151919f64a2862d0cf925162d489410e0a0282491ca870ff62a4c6a58a8d21f61bd43fd8c270cd610948a28f3d22fd2366333824e91472a0486d874f020a369c5fb91e5146a2a1c4fd87590b362a443fd8a930bae247c46c8a4e81bf1d643fe80df114523d665284f291771b743708add0b52212c320847a914716644604843823e0d4a408c5ff07821e823fdc7a70fcb3abc3c6d1b71e79061e2ce81870c3d1db634c8a248ebb1e048b387828e9718b42d489e50c830f0438245a98c82049c2d44705824a1a7e88b91588cfb0efc1e080a08c831cbc1249001090e1b6a316c4850e5a2dcc80d462991e23002313cc35242d186e17a8b6305f515a63c9878f072a1c346a744d18b360adc63642d5890e092c043409384761ee404985eb0ba6290c51d8a3914961d9c78e878f12162fdc6268a370af60b5430a92228477024c2f585d3047629b453a8a3314d629f463384d11c0a1c5c3c7890b17ee313453485690b0b0c644d045698ba629b438b878f12162fdc299ca4d123e27e211dca3521b6134411d8a8a89a31ecc920423b81d608ec04984d115022a0c2f58a91229e174c873890910c22fcc4858bf71a661d2c4e2864f0c9a24dc4bf89c3149e14cc07387c50f9a3c5c2d185a50fd914ce299867d1a1908ee26880930ba6439c4858bf704760c644d08de914fe3134541423b8126174c268823b149d134604985eb15250ace3b18767160108ee3b382bf1c750416159810500b208ec5234437862a36f211dcb0715e20f3411d43f18b362f1c5f98b9f19f1)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x71c08f806b09de10942364393872a1d7c1c98ffd0dba2c8c08f84ed0e950e4e3af8b71072a0f3c04785ed024a1cf41c986dd0df241c48b684ed86aa13b22a8c0df0f1a053c0b78245072a15ec54885511ff62a4c30d85970c6632c41e746338bda05c4333461ba2d224245f98a8d0dc222422a8ccb116e2037c122839502de1e3454883cf011e17b4092873d07261b7437c907122da0d545d2875f09db388447b8bbd1df21e421c9d07d20e230ca0b7d0db01be053c1c9857b188609141dc83bb072a15447fd83a32096013c8b4890917e618cc44885970c3617a427684730c72133c0b785948c67242c6d38d45014213b423a840b0dc22acc56187fd1415154628285070aa21be4838861b0bd212145a4461b81461a6472345518cda442c490907a848b091486d43938af61ecc2d7878506f23cf42778550848b037c0a7878d13d20e4c2838244872727a406f878d029e210c1c982070c66028428386688727141c3c683930af603ec30d900302de162c2c884ed0c71210e42180de93d327a4658c507011a0244282808903da070c8054cab9506293c48f89fa990f355c6a749e9829e037c2bd8c430f1a210c31980a1203627a40e188cf06da19bc7078425224601aa4f4cd9720350db6467836c8c6715ec2f681250a0e03f40c087550c6618d48bd910f084a46c423648438e0a02842f48c86848b32a4122834b06a6210c08f89e899533a3420e80888f1b16bc3c64c87890a2d242d88bcd20e119a66548cb1195610742128669190e022a655ccab0cdd32c63368cab92420d2a654cca90cde19ac467915499531074212808b108619b4643d1230e11210e490884322a9320638b8ce898ff3a741a3805f1b21319e3af879318123882628c275229130ce0928507221e45ec16a86d698571d7c6624c29980a0d4a60ac08d01220a6c4ec83530696089c08f9154974b2ae45648a65174a292a609c0211d193016283824517bf14140444bcf8a0e03ec801437b9ef60dec24186f70499024e0498a32979b090c59186d8978b1ecc0f24ba58d7628423c6c7b30f1a1e125cfc7b917f92e464ea866b094a01aa0a7c0df205e1ee45fe814e96cb1d7c8af4b55856e33ba5a4c5050a0e442c5cf8594968b0d4c00a82fa95cb453483849e986da19b24eac66f04ea19aa333c1250cce443a3aecead06a5199e31c849f22f50e4e092808d0776186c1a986670a0e0d3483885052202021c16a81af22f610cc0338392832b1ecc2d78d070eba02941bc8f3d09562ddc31e910f032925661d687a091c3493c17048d581920b4a437d11f112121ae4ab899f13c62d22402c94f132e276c5a447fb89621c223eaca4914c60adc5248a63141e1f2e1808d3c8f471a5c051477f896219aa3bcc505010d1db63da877f01491d2e8d3835081ef03dc14546e58ee6388473f86e51f991c76064810c8cfb19f454a855913f919f62aa856313fd19562cd8a90894f11cc23884a709e5184e7388a6688af020c7cc414f829e115a2d0c6a314a1134611b8a88896b0124064891688730ffc746441f8cd61e1c20f8f3c87e716e45a68bff1cad037e27f80de87a309cc0ec43a5852a08aa1b6c277072507965aa875c832f251484240df8e9e041433e80df158207943d783ad0f4220443cf85fd12b21ce414a8699143e0c9c1f983ed029a065a0f2c0df1916037c33e874f020a07944648ce083cb037c33e907321ee1d3c08281e514750bfe309877284273b2c75041e5957a2b248398ac70ebe2b044c589cf06620794561864b0dc2361447f88f703222ef46978d131ffe0a142ee85db00fe21bc1d282b7108107966708b7123362d941d583a92036008a06fc67d03ca0c8c5f381e50cfa0c8c3a7810506d20b7405e80df2466084c84d8ff70a822b9457a8af321f21bac2898c53197d084e06f867d03ca426c7fb854106461d3c082836905ba02f4109859b0a26223c5de868d15da486467f42138cfa079491980df24b9079606f867d0e9e04140f282130f5e0eb43d087a30f3e17f44ec82ff06da426c7fb90071a5a10e45218aef15e60f4452e443997ce0c9c3b643d18ec213421b6c3ad0f5e0dbc05285b705933e043bf421381be0794109900705923fdc84d836d1ff6166c3b788f7177a0f44905421381be19f43a781050f6a44fc1b780a519022d34138821313d20c9c7c183f50756065a109c0df213619f43a781050f6a029489f8b4d04e23ecc0f280df0caa15043da80a50b2e175c21c83270efe0e544ea8ecd064e175c2a089d50426242c4e490c4887315043da80a50b2e0dbc1f683f5072a060c109c5d71b1a27520f2c67d0e9e04146ad84390f5e0eb43d0862d0b521d2c40885d3042611ec33281e5068910e606f867d1ab63fdc84d836d0e9e041421c86550b3615043af84b514862b9452e82b70dd6197465f889d1162242447e8da71c3512d684f85d70ebe166c38b868d19fe253c4cb8a41056e38a221ccff706620b941d3831d1892466c06d848d0caa166c2a0875f0bae1f6444e8bf7178e2fcc459890b0272304465f87732176187c67f8c411dd224e4146886a86db474c06fc67d01be0c8c5f3867d01be1d3c08288c90f9619f4839874f020a037c46488cd03920c8c1b482dd06da0e8c7fd80bd0592452c2a0859b0a26223c6d38bbd11fa1dbc81883d18bae3c821d1c5a115e5) (q (ReplayFast.packedGroup 6 0x133e26984cf1a151df62db8b4d1e7a08fc1a846d1a03609060a7867f004209041ca800f010a0eac09287bf09fe1d543688ffb0e6e2624341845108c207c40d581af0cde0d448038b2706aa1dc447b8bbd151a33f454946d1801e021409283ab22ca092c1a886d11ff2017c36c46d186aa13fc2418e9d0da119fe2e8800e810b161404288570d0509060a7800f0ba2090439b8683010a0eac092867e8e6f0a8439d467f801e053c2e88241072a06bc1a88f3d0b6e08ec2ca847715262a2454687110eca1b7c32286c122f236a2120ce510482092c3c38351023e2cd22e8c5070a0a010a254c43303b303f40cd8180829f13fc007814f0cfe141c0ec87370ba2406c20f802110b6383c0f88f3f0952323439ec4471cdd17460488c35083e1cf43fd866d0cd606ac256824f0ba11cf63948d4f0d02112c4b8473783b21cdc39e891b001d1cf639b800f0a0e141488e473783b2003c0a7867f0e6e189c4f6473793da1bdc8cd467f8eda114e3da8bfc83b3053c00785070726076404780910e6e14147fd911d08a61c0c2a8867f088e027c20f8467128a2c8438692051c1e102c46683550e7a2ae45718fdd17891cf68038735164e3894372864511fa22dc8908cda8e6b2b745618af91cfe417a33fc3930e0610b423344f5952e2a6c6a58aa088cf107c7078f3f096613343fb44538a0a141c007841f240a383c229866f084a3cfa0ecc14f0726141c0078505126a447439a870309ea26243bf867f0e760a5485e829b18520d2c2c983691e7e0dac2338d7103b113d60a78393126a1cd438185050a0e13d4228877c8e6b003c2828507126a44740a783931ff60914333823b13121dfc39e811f08621c3439d90bd0536071c1a5806b06aa109433586dd0e6a2ae45648ae314962c0450880c912311cd67e5891d0e6a2aa45568ab719fe302471947358e6a38cc47e88f71b4e39645fb8bbd1a262dc45ef8abd21ee2804602cea114752f7e2eb8d6d16aa28125b8d13323d11cd67f08ac714c6283c39a8a48923b2acc56e8ac3123a2be2021c043008a1a1a1c9c7b50149053e27f8393001e2dc4223814f0a0e14140458b211d792f3e55c8ae3178b2bec7e38b0096e314145b84ba5964232325b8c00f0726141c0a78b4901152d6e52082b714b52d2620f81f1191925166858dd309a6440239bc5070e5214146a7808a87270e4c283814f001e2514313873713da2624222911d12371dfc2c5891b0e7527b62838705005e27a600d88bd8032011445e4737829e0e4c4a286270e6e3e444c4800e8e6f141c0a7800f0e0a00bc00d8736928b0e4c28387bf001e24d44a287571312111488e877f0e7642f46148c05023e0d2c16b915493131a1c340829f0e7525167c884f50726053c49a87030a0e14143bec00f223a10b43be873b1852301485e811f0b260d2c2599250926b141c00787050a0a22f402288dd9a9e1cac00c48bd9f56326a39bce7308a2326c395866510ce11ec46e89e5117e166c3af8dba87270e4c39b48438e222aca3c6ceb515c51cde39b814f001e141c1a48505223a1dfc39d8c05217a0d2c1bb8f6903b11dfe34181fb035e449c04a473d8e7a3c623bec68b193606bc893473d9ba624d439d473787261cda0cbc5b71e7a2d342dc8b350486065a39bc00f0c66141c1a48505223a07c4341873b011a301488a834b06aa1b465408a83150e2a4c51a8a4f13f6175c39a46698eb611a411543499f7e1bec241878706921652319c31f1bb1186e55f8aed1f9e14aa2c2c68713b21a02049c4511642024a0a7c4ff001e053c3df85070eae16140478091083e078c223901b013e2c840fe81ab0e5226241944585801e053c3df87570a0e078c2c2861b06521414333918b0c6610943bf46679312072488e4633a316109437b8ca522b9186e2838bcf1e320234382873a8b0b053c3df800f0a0e078c6818585186a0f9c30d87fb0cda19ac0e1841d2239186e28387051bfa2f7c05045858b0a08ec0928cb10141161628387050a0a02846438088848b11441228b7a829f003c0a7808f0122107c2298447013e13342c28e6f084a406c79e8e0e8b0b07c480d455189a6133c34044538a0e14149028162883f1a0c26b868683cb39e480d414f801e053c20f83a312ca07921d1c39302df08ec08f8bff0cd605bc3c341e583ca1bd461383a30efa24844a286d8883f0fcc1d1823b024a32c481f43a38dea099416ac66b02df109479e414f801e053c1c982d512ca05ba1c9d14d16990b56283823b023e2ffc336866b083e408c122d2050d0d08ee2ca8409094234da0b7c6f5184e3a14335414f801e39e42838505012711440218686801f003c06f87ad0489003e27f80df0e9e053c0b7800f0476024c14cc7b906462d6a0b7c0df02de1ee4122cf15029d05be122873702de09141c983a308a6037c5e2855105aa0a6474e870b00ca46ec62842998b5a120c887871f079e0a6436d455196e20b5437c90711f720924368910f079d0b567fe907d23220f3c838850705aa443a1d1c24507463bf44f643a3848a05bc1d1845289db192c36144538a0e037c3c688bc87472dc48c5439382de037c2c2814e848b05bc06f8c75029d05be86d816f048a0e5406f814f0af61e342a883a315261d7c1c9861b22d2165c484863317e60f3c048829921d61dc41aa8f851952008480684530e96) (ReplayFast.packedGroup 6 0x20d45e38b8f116a04e4289852b046a3b5430e861f097235826b8c69514e935b611e85a90bf613e42c88b25020923ae11e85a90bf613e42c88b0f0209164611e872f04f2163c36d43bf89f217ec11e85a9077e2c5c08243bf847a17fc2fe83bf0f86021401243bf847a1cbc1df897104f228ac36b86f513590efe11e84f90bf62c0c39783bf0ea225c4341912903fe07ec47543bf91ca2e3c11e84f90bf62c0c2ff85fd0ba61abc2c28971086214ac50f423d89f20efc11e800f0f5e3cca11ec3bf0bf6174c27c85911ada2bc4082823d11e32bdc57e8761156a2b1456f8b031fae1b847be869711fa23fc5fb81910a563004346843b11e135b62fd8d6d0b22161a6b6c5fb0b2213e458185d31ada35c463a869515b62bcc8598f7d11fa24046d38bf7116a144c11a861f01fe28226b8c3bf0b2244aa11ec7ab076a0dbc11e87849adb13e458748cd8e66328c4664d69808e3afa6b0c15d01fe20f21dfc5fb09f2164461483bf0209357687b8d85158d30a658b85918e661a0c0fd90108b0f1a5456043bf877e16422b7c7850ade1e0211ecb4d0b0e08f22c8c591185135165568235157934fe1e087a49a7337cc3a84d37958e283c5248a63061e44b2698cceb1d912f7e5ef87a49a5f2bcc5218d0514e934b68578d3913e934ae65180949a4f07243384d0b8d422b9a63fc69501451b1e63f8a748d8b1b143634185830a04da67ecaf914f646945244cef9b821e1a675c6a1117d33165228e33149132ee3208ec8996b352472e4cb18f563862655cd77170932a65ff806b1e261e1a64dc3bf0f41321e1818cb698ff290c1ad8af298eb1a5457749498d2a1ab454f456f9ba215ba3a3c27712911b163a386c498b70edc04a4c518aa2214433588cf172130ce31b8750953b1ab454e4c158f4a23cc0424b87970e021a5efc79d076a1f0a5ecd09d14e12f3e3568aa4978b2a8c3518ae896fb28649108a3496e324142c24371a0ae0dc4134835091e71cc44794b49824a076222bc5fd0bfe006a1d2c45713b20e92550d01f15b527b62fe8c3a93d3005c4f4497d8f5e17fc79c49718e563cea1c7c729071d25762288584928b2dec74681d300d210aa49ac1f7063e24764ee8dd8923729a43518a72833b1ecc0ce491994d21ac450b44058aa210142c2477f9f2e2552299ca6d0a6629aa33fccab150112a636e866b200d0f9e39586da82c7003c14d8163011e17fc1e0812510222f647d88ed10f4e141c33f834d06a613fc1f381af06e612a233fc12507820db20b1c29b02c617f4007867f00324024399877e91bb0efc7a148d9917e1a8c43348cd8e66381c04441638536003c34f850702c51a7e1df8d4c82c7003c34f829b00321cc420f809f0356058c34f8019001e0a6c398809f16911a7e14d800f0ccf010c22580851a9a006a225c73108961a021b6c08d07ad0a6e094829b024a05fc34f836c8b130c9c0b544eb8ebe35843c7436d82520a6c0bf8125011a003c1eb808d011e1cec3bf429b8252003c27585050a0e13fc14d8b7d1236183214dc00f0bd202142c288dd0bd20db414d44eb8252003c0a7903f010a09e488844878a562952233c73b0d050f5e46c835286db1cac12486db18b6121c022429b8bda44dc00b804285230a54148868284f30a5c14d8682829f135426c86808253003c0a78129038e06542c4827906d90f4e5648a4b14ca03cc50842798f720084007841f0eae1d540d581af0af6058c216870308ce0f4c1eb827906a241c408f84eb00d5119e20f81ab0aa2456c838846689d711fc275436d8b12008400e800f029e04a40e38091011e065420f81f103fa06ac1e78e0f119a199c1b6866c919b32342bd8447009e10ba2c4d01b0251088655c90451591071e48d901a8253053c00785890cfe008427f81290f7226243aa857b08a104a633f8589001e04a40e39125011a049439d8351035e1a0a0e3c1ab035a1a0c39b834a8253003c0a784ff0cfe00842c4898908a215ec3ad801d032a071c1108e9d06e60b5c78485ad09de4494094885108e908861aa822107a24494046873b0efe0e54548891d19e62a4a110c1f10d061cec14a8c9d0e6e088460a41c7829e15ec010801d032a003c333836d0cda19ac0e3915508be41c40a686388efb1c4455046d19b662bb22c4c00f029e065433f86d1049613fc04283bb075604941a883550efa1c342c488cd18fe465474e48cd801e0e54010801d119a15ec3ad82fd12322a4448eca8924761d7c3c8890917e637ba48cc1f103622a440d98a930ebe1e4448589091cb22fcc710897d059a1bac5ad48cd872a003c049913515261d7c3c8890917e638843758aaf157e290452d86bb140d162600786d1010a05c427f8021003a091484c857b1eca19b43358589035618e422f86868efb092c3688085024a0d440b884ff00422dcc34086831e4e162422881ab0cde15ec382c45f0c711b4638288dc87cf0f9c204833b80ce0cea120cae10a822b1a0a7c241029e0e54368877d12320e9c007891b1ff613fc048808f083e07c40d588cd126a3234223809f0e1a1334737840b123924d67fd84ff001e058c337809f08161c3448ecfcb179e3f2c7e487911216369c5fb90a516e2430c4ae85d71bc9246e242872916e51df636889190726162c3be4919829e1b4400782410122023c1e7885b83fa107a3fbc77d0b29))) (q (ReplayFast.packedGroup 6 0x1ab420b43378766049454e83d703fa370a119c62903ca2b1c07f82ab15f22b8427c8b0302de298c19b875d202629ec7e18bd10b2e16642ce8bcf0e1a1cc44f28bd702b20afc4d3895f13d613e43a88ee511ce2394328865310c2382c59f8b8f143608cc37186c508ee16542828507021e238c1a081c906aa23825e7c1e501fe0aac0b78bce97a313e458181e5055618a4563833714c63f0c5e88bd785fa0c1c7598a2c97a31d444738bc70a22102c58986af1459286e3f68ccf0f9a286c0738288979f1e941db809f179d1d7607f816f16de0da43988a9d13c90cde5318af915c2269c4af89eb14920c0c15b875111ce23945e38c2110c22cfc5c78cd311561d748098a7b19fa1914328865309ba166440e80e7018602bc19b8cde903b1f143e68ccf103a08cc1ab88bd82260d0226ec75111ce2f1c66988ef116a392426e85108ebb298c27c8a4906061d444738bc701fe05bc1d68b6f0a0e1cc44f281251f8608ec2cb8c350ff614443bc868f88161d72314c2ab09f207945818ab7156618a41d9868f14723e7c75f468f89f21b846b48a6b1a0a0c3c4ff462989f22adc559816f14a618a4347808f0e62027c709468f89f22adc55980ff02de19941db87a10d422abc3478597047617447b081c9249e3182347c6e10ec21dbc47e88350ea20bf41838eb3143918a63708a3922ea34146b48a6a87e71d8434b86e10c510aae5478bd1117a0aac5d783f317ae2a2c347869d15122f1450c4bd795162a1c5468a67146a192c7ba4107820e2a2a5e8c1e5055606625e2c3171d650aae0f283f302de03fc3e18c3b0f423e3c1e282aa975f13e454048bd87e6079407f83bd11792d260e78672953b04941e0834c902b293c40a89fa91d70e8c80d4667839217421f9cb1703ca13e458183f323da1abc5468a8709f22a045488a4f14ce2864734859b146a3e9c4e643f383ca1f0c07f8c3b02de204433341e583ca44ac1f948b984d2093a1f9ca8f03ca2c5a11ac2b71dc907960b780ff03ca1eac6c487a118760eb41db802323f23c9445c8019002e006c15f88db0ed208d20f2ca8f07e6079407f91ed153a254458e8c4709ae23ac4824a9d87e6141c0f280ff02de141454e901b010e199a54ec4f903fa07240d890ed04a126b604f8c4711e117f601e80390a5e262a1f9ca8f01fe05bc0f288f30bfa199c4d683f312a1286e6a487c501ce13024d6c8eb12a31abc50c47f78d5e2852333c0170032199a1f9c3f3181a1fdc11d49118d5e285a475c3f3047604645ff8cef19511fde08c8bfe8bfb47b4547436d9b4a17420f2c0ff09f205bc0f282e51f120ef439887a1068a0494622835307ae3cf43bd81ad035e374c3fb84a11a52036c33882fd16060e242fe8431151e1d444728b8f0a5e2a0a0f2c16f09f20db41e088eb0fca1e6c04a809f03ca2a3c478c6ad0d5e286a475c36d078205bc475836d07820e240b7809e874707c420f436d81fe1e94398836d0746141c07f87a502de23ac092834d06f22d2246cc9ad180e28aa1b6c5070a0a03fc3d2873109f2091407f87a50e621414228816f11b204941b68353035e1a1a475c7311a610e262ec8bc482df13e40b7800f01fe058c1c448cd9522293c15f91f6871302343998d4d07860ed460a416f82de0e2474148bd8f861e82397ca6b0aae29c22fec38d17ae11b62bf846c871313fc1c445d98d422a721c4c16f01fe0e242c3443b89fe2b020b7c27b09f2149c0b7843b0bfa2bc408285a90bab2bf457b8761156a2b7c4f389a30a4e23c47eb8f7d0dc217542ec88ff0fa206444438c31180117f627c80ff02de10ec2fe8b0f0d2a149c45e872f17bd22f6581808d012222f447e88350ea21abc17e8a2717be276414a8225039e290c7bf8a08917f1d8c15f865c917b2b6c5798f7d15dd22ae2ec8f3082df13e4293843b02de04142fe9061162d05be21d809101fe16a44558af1160e1a5c34c8aa302de28aa455c5a90876024407f85fd0d2a1ab43578a9f02de289a2fec43b160d17ee5eb895082df0fcc0b74591853a1a0a22bc6a114b510ee07f83899a9a0234048808481ff0e242fe85ff01fe006422b8017008a13e42c2800e871303fc2fe85ff0712028c34a8d6a877f3d4c5e88e46871303fc2fe85ff08ae0aae00b88bc847b020c34342358032005c27c866520c222ac45f8f530c8a0c0c77240ff8bf613e411e80ff001e0aac11a8e730a0e2332155c4f9001e1cbc5d74235847a03fc27c800f046a00943d785fb15060aac27c85d30bfa17fc11e85a901fe003c11a80250f5e23ac5338763150e293c2cd82bf0b0a10c4295889d0cba0fc4544437b807218ba155c23d01fe13e40078235004a1e9c3d78a90846b13e400785ff0bfa021207fc23d0b5217ec27c8591020a161c1df823d05560b9447585a90bf613e42c88105076a2c0c13d85d3164a0dec07f875105fa0e2207fc59b11ce23944778d61178e2e3c45a87630a2614ac11a8ed5230e187c53a89110876057407f862e86f708f427c85fb077e37dc2c885a903320412155c23d0b5217ec27c8591020a161c475823d0b5217ec27c8591020a0efc6fb83b516061cbc2e98d6d04f606642cd8d710ec635843a88e2b160e0bf4181830916223d841f88e4b06f62274458852b046a3b5430e861f01d212e40c1883d07d604b4155806a9ac3166c47388e511de) (q (ReplayFast.packedGroup 6 0x58c166c2cd15010d1603e84f9001e02544be836d1d790b368098a87151a299c5448645119908f68358414812b025411e807d09f2003c07f8c3b0109025627c807d02c605bc11e87af078e1e6c00785050a0e025442d808a847b01f427c800f02de03fc3d282258e6227a2104c4f900fa003c07f87a7167a1e8461d8727047a05dc1048eaf236e48b411d4209847a082427c807d001e03fc59e87270f4e30ec3d085050a0e021c59082250b6e42342798e6f09f201f4007823d0a0e14140438209174908f610484f900fa003c07f87a7187605bc11e420989f201f400780ff167a1c9c3d38c3b0f42241427f81770eaa14142288461041227545a6823a841313e403e816301fe3bdc3d387a1001e2cf4393890509fe0f141ca8a670412293a112c7810f0a1d1c7fc420993f608243b48a8c84132a2415f875705fa07965418a8d16c2191440d407d89fe01f20cbd1c313fe155c502407d89f201f40cb81e5020a1c9c1a4807d032e03fc27c81e5020a05bc22c8a8e83cb01f407f81e5059a1cb44a0879d04120ecc3e14209859a01f407f816f032e1cb44a0879d09f207941f9834507b60f741128aa9157a2b1c5368ac114aa1a7473486a1143e28ec1048abe844b03fc03e819703ca0b341f9872d02de1e744a083dd07b60d141ca848509f22c0c0cc846d127a212c36d86dd018e040c6c982251ec237c43a88d2f0cde239c472840b178e2fcc59f8bd919f2451a236cb07068b01f40cb82cd090a1cb41a243f3a0522502166c4f903ca065c03e816f01fe0b341f982ab0b0e2c0c587869515b62bcc87c8a7508da239c3a882fd0d5e289c7ac8981148511b63b183f087e701f40b780ff07e611642c384f9160601f40cb81e5059a11b41f944dd8d3645dc78b446d81fe05bc22c84f9161e1a5456d8af314ea29743b18e6914860fc4473875105fa0c1c7ac8a2688b33ec43938c5a87e72c5c03e81e501fe1c9c7c642cd80fa05bc07f82cd160e01f40b780ff1f621c9c04a8395076e20545414233835e08020f2c07d0466079437a884a8733425c7f34349890a0d1649e83418db6040c341423380fa03fc0b782331b120aac58b42cd960e0aae7d88727078a0252119c07d032e13e458182330e4e079483086f51dc2309c3358c77161a06cc205875111ce2f1c6108b0f0a22165c1328355059a28d2119c19700fa05bc40481e580fa37dc8f6419780fa05bc0cb862d1975065e0cb807d01fe07943968b6e83cb07941e080ff02de01f40e38c7e83cb03fc03e816f038e1a54491419781fe01f411981e50fca1e6c0cb8348846703fc03e81e50f4a1bd472886d7231e09920f2c0ff00fa05bc58381c79f621c9c1e081c7012901f627c8b0303ca0aac1198adf156a2b1457e859b00fa041453c8fd708160d0422c8a47046228321a0cafd0b362b1457b8f7d11fa240445a88f7175a2fdc37087611346256c53082bf115647dc3228ae9058e291c19bc6670cdd0b1e6d39197073101f611981e509f20b1c5788afd15ee2b1455a8adf1fae17547be807d11fe064434683f2858f079407f82ab075a08cc57e8af70ec213e455a8adf02de1e943d08fd70e621b842058ec9066e04945308b33148e0adc8fb864509ba2ba2119c2ab09f207940b780ff04660b1c1d987a50e72135c266869516062bcc886840b08da2522163c23303ca13e4163420997823d8410442c7961e06645928c7516063df447e88350ea21a54715823586122822119c1e502de0aac11a80ff18f63fbc3988337202608cc31484f916060d042cd89e908b241a416388fd147620d47478345143d116627c8436858f05642cd906911fa23dc4808da717ee20d45d688b5115a3bd42fe87510d5e0d1450b8a13058e3dd46698a290733369c769919f1db2194c40e87c509c620843124345876633421a0c16f01fe31ec19b84f9086e29c48d08a3f06b60954502433785ca0cdc1a2423589f22c0c0f28629046608d41a086a107322b0c55f8d5d11fa20d43a882fd07cb3d842e8439989f22c0c0f28629046608d41a0839920260f9422c82fd0dc61a3c52f46e385fa0c24505868f8b363df447e8da71dea02f47c985d088b32c0c3a883f111cd0f9680986a114e6296c5738997129e276c828835c8733404c4a5899313ae2af45388a5915ba1a8456c835d05fa0c1c7598a2286bb1b8415f87511dca087c47388e50ca2194c1af835d17e62cfc5c78d850b46286c1cc84588683404c1a0859b20d223f46d388350ea2166c27c91e9215e45f21a0ca7114b22b7451f835b06060f9211ac2330c5203fc15584f903ca2c0c0b78b6f0e6208d41b48a9d13d108d611a8abd14aa2b0c51d8c871ef908d607f83ad0a0e05bc27c823506821b8c52f8a4513d20c0c09287510476239c61a87fb178e1de43478cf88dc7166c4e6840b09ba04944f444dd8476105e33589d50ff50d060b780ff1696296423d8a3f024a0c0c45d823b0ea2165c5944235a00e08d4685859b0ec21dbc47e8da7106a3bd43a890871f82191416391f6846b2d2c52c8add15b228fc3228303046908ce31480ff055613e40f28b0302de2b1c570823318f63fbc39889e502b20cdc8098a7b068210dc524434195f2269c4af89eb1f86195c1a0830f141d0d0615c87511dca239c3288653178e308443084dd19a6166440e80c30a2a0b3c1ab805d10f2) (ReplayFast.packedGroup 6 0x181c011860c897f1034289446da39e01aa0fac1f518e1086610c868688b3111c228c4e908dd0b8e1718425162510365f48ad487cb2a9c1e3c6b1145d0efe3d987830f021704493438f8eb60d761938a92868f1a5457f433797ba2a4a177c16315ad0b1e0078a6e855b008c53742ab8f321e6c0c0428b9ee611e40a88bfe846b008c2fc8537131107963a881c78612283a0afc8ab159105760af815d05d103fe34a8af4812b2a0c2a28a8080fb20d46f387508047071c011807d0bd61eb43ce84f9001e27b476880ff012a276442b8686838f008c03e85eb191103fe27c8023001e01f43d689ed0bd60d140b18d591da22d0c07f807d00463b4427c81630bd61eb40078345078e27b427f85050a0e1d542bd8b87191905be5278a8913f60afc0f240ff8eaa08ec2bd85ad20e2141421589d4804703fc0b7807d0bd6008c1778a8e82df08d407fc02300fa17ac07f89f1004603fc03e85eb1a362c5c5e48fe318fd03fe01180ff00fa1ec458b80910c5a023c3968941135a0f1a07fc02301fe01f42f581c702dd08261458083077d071e7d883c3055503fe10484ff00fa1ec452784f900fa008c3d880ff0bd63ec41ca872714ce2a0431b8a8301da239459f8c4b1b4103fe03e85eb0b52071c3208c7e8047008c03e85eb01fe478454740ff8046298401180ff055a27b457b82c715fa1b843b08af10c9601f42f5833714f20afc636859706b90cde01182ad00fa17ac4ac8a8e858f27b403e85eb068e47ba07fc02301fe3b2403e8fe3151d0ab6011823580fa1ec4547402389fe08d4156840d004508d6156802313da161c16382ad066e008c1f2876b202627b434a823486bb0e3c3ce423580fa17ac8f084f912a6277c558899b14ea29742a2823506b90f96156802313da2c5a1c7c4cd09a6023c03e85eb1fce25b431e402389fe03fc03e8023071e3f8c5464023804603fc15683e4882b27e45aa8a3287cb01f42f587390f39008e07f82ad082a01f41f28022882b01f42f591e1012a0282011c0231fc62a0a1f2c4f900fa03fc20a85eb055a1e84163833707ca3f8c04243e58a8a1dac8098a67138625fc49b8a4f23da0d7417e83e5161910563328fe3150110364f68c74866f03fc156833700fa17ac4ac8b1688130ef43d043dd81da161a19bc81113da27a2156c4ff055a0cda1c7c01b002e006446d433780fa1ec454642ad80fa1ec4541807d0f622c5c07f82c7055a0cdc03e87b1071e0f7405087310d5e311c50c43dd878a0f741f9ca35061e27ea1eecf9f0733286418889fa871f0bf403e87b1161a0f948f6433789f201f43d88a810a8a1b8449b897f14ce270c3b5901301da087c1ae88e720ba293c5f990bf0b2e47b458b807d0f620e3c19b80a0871f1ec41e28f9f12a10d2634a8a08866f023c03e85eb11e6141c80d81c9099e0e62054c6ed01510ab610482ad0e62023c07f88eb013e23c2156c07d01fe17ac15687391a7e31fa156c0ff13d201f41e081250f621a841568a88858f0b1c19b819900fa17ac4f687a123a22a4219bc07d0bd60cdc8f78337069203fc3f290a7068f01f42f587a10b5e12fc2698fe7068e341a19bc34900fa16bc07f85eb13da0cdc00b8d071bf616545bb8408869301f42f587a10b5e05dc7fc8b7722f50cde4f680ff10221f9467542c780fa1ea43d88a90855b01f42f58ae5047503fe03e85eb01fe0f741a2838f09f20cdc1638c9706922bdc578805914c229e43258a47057e210447b86991c6628ac1aa8a8f055a0c841da83ec87bb0f0c3d0438f8c7e17c21a4c0ff00fa17ac1a28b17076a1e8219bc07d0bd603fc1a282c7066e40ea1a2c7330f390cde03e85eb097e1ccc8f742c781fe01f42f58c9a84ef095450440ff80fa1ec407f8a8e841301f40b7c7b1162d03fe03e87b1185102562ff8d8280fb13e407f816f00fa003c04a872704ee1a0416382ab09fe0822163c4f9001e111c1ee420989f201f400780950e4e09dc34180ff0f3a1ebc104816302de0b1c10081af03561b5c33786dd08162a045418a871522299c67c8c5303e50b1e27c807d001e0254393816301fe3ec4282816f0f3a1ebc1e3868303e2415213bc4f900fa058c0b780ff001e02547d887270f3a1ebc10482c7078e141434183371ff24154241850703e206bc0d586d70e16019413b841502c62a445338a4f16fa2a2219bcc350c4e040c36b42c79f620aac1e284850fc247341c7409589fe13e403e800f0412025407f8c5102de0d2416392091f96141c78c873107e60f142e88dd321aa165c61a87fb0cd6102c5408a91139a2a32163c34909f201f4007820901fe05bc1a283f312fa0b1c5408655150d0b1e27c807d001e082407f834902de0d141f9897d058e12a42058a8115062a1c5488a8d0a822732163c0ff00fa13e4007816f012a0d241a283f312fa05640b1820920262a04541897f126e2a1c5488a8d14ce293c466854103e60afc4e683f111fa23dc20588b1175a0cdc1638a3487e72dc404f4349812a01f41a483dd89f2003c225841f16f6141c902434989f201f400780950a0a141c122434589f2058c00789ed0f5e23ca04ac4ff00fa02544be820909f2058c07f83450f420f1480382cc868b01f404a897d041213e400783450f3617441a489351a12374c21880db248e2c9c7e58d25081a23f21a4c20900fa401c04a897d09f2)))) (q (q (ReplayFast.packedGroup 6 0x13362b98d43089230e426684a68f53008487943bf8f660efc5fa838717fd11e60078ad482cf11e41c2838717fe059a23cc7a917e9059e0b3847897eb1e0c3c2870102cd033e0678086898f1c0426345f788be3ef22fac5f50bed2f7e0ed8bd696ef493c16e44d989b2138a37dc3ff0b7d0ac6228844509e61334340429387de0fd414982b0808b1bec3c08b77095a01122fbc5f7002d2f660108e6a97af107c3438e6b2046304a5e8c021003a48143364bcf803a342478c84d70e752f063d98780976f0c7c5d2c7570eb619262bd87be8c87190c32481ea8f47023c3d14b9b8b92055a40dc2bf103636825c3c6d709a61b62441c72911052df636b86db094a1222281c5030a02021a5b8c3db06460f8432c834c866f0d7419b4633872a18ca1e7c351069605dc1e74b6f950628d45278b8113f52d7e54c8b438d2e2b3a599ca3f157a28143ac8b5f123d2ca60b18a8502c6114c2e44b0d8d462b32164cf3f0f6a0b22572c34d1f0e05240354a9d801e2b3a4f8c36f06951f2e15b87ca93db177465a46258c4a2bca101c319126202340bd8203086527a6125835093cb29642f28a70874b3e6404683a489f713f427d8087084e3d6a395c01703f63d3439582a28a9f07ec64e868284b7145c2a78a0d09fa13ec27b808704b607247308aa293b32c8c336454f8a9e145a2adc66d0cd60744214806a8a9f13f427d84f7010e153c0e48e608a2f418c28b85010a06021c2ad8b210d5e27cc2af8a1c8eeb28443888a0a8ab713fc5694197832e424228bd0630892121e2ad8a0d156a15745514275890e022c13a86f700d2019c7a787751ac509d6243821d06420b6c28b82750e151e963b78b00890f087404583210dba0df459184870a0e48a42e8448797c20f547cf836906aa0c843ad853f0f721ebc24387a51599121e6ea840d1b92121c5078ab716022b1c5708a63211e2fd448f4487933a23f447b8bf7177a14cc24384310d021c344ec84eb13c1121e29584870bca2b224eccac909d62b1a4cec98d0ee126061d58016843b0dfc190821d130226724d6c683083e1cea4cec37f06420b7410e808b1f3631624c0cc7905b6033c13a806b096231624bec50712bf1414043421d811608744af83210a063acc63c8dd101ad257e1bf8321166a257c06782db0382140467b496d9bd61e3a4afc37f06420b7210ec37f0642087416e47078d42414c3a8421d8e0e2cd406786f512be1edc045893d0afe0dfc19082db038233dc20184070d021a1c394821d09e611d41c4470792be0dfc1908eb324621c1a4afc08b00ce0c843ba8c7892831a8429b408b864213f4045837f05b60704044493d8f6a2f82381c6a11599022e04584af09fa2c4c04481f1038206c438189238d9e1a0a044c4fb010f021c04446e392162cc22f8cb8f0dc5022e1908d151ef617c2044c08b0112005a24fc49f0da92416048808f013f1ca404f48f39592008c55d48eb8f5e2ec2471cd73159923860118ad291b71ec4799426784ce0ac2466cbb70bc922ee53682bf14a921e661c84490e1a1a1c0ed8ce890cf040c36d485b85fa27ec759830f1469215e62380f503ee2c7442b817b05ed18063018601002d170e01c803b169e25da146c78f051a1e4a2e0c54b0c3d0de62e08bff0b860de43c2484d801e295a318c7db084e2e6478484750c6232bc292484b8aa61d4240ec6f50f0219ac40ac4ad109908de0098c85046d20463468ace8f4702441e7437586320b72136c31914c902ce3d183750f0a02cc13680230b6a0a6a059c3750f061e14258847b003a2044721806b0c4202cc76b481180ca054c6b1426d86ea1e0c3c284b108f634841368dc700d608f40a981ad1ac51e8e3da8a850f6a13e431544cb8996129a315c163150911ee1ba87830f0a2e6c5ff8701029241ac0e49156814739ac203868681432bd4041c023159d011637a8eaa803720f430f401780863b2400c801b002e011404186950d0e028a021c0a1008600fc5f7847a8087006c00c8017008600fc23d85770c5500fe00b801900361e8c43380430c22006400d8017008a00fc25385790c551e8e4f487a288e711cc3aa462b801e3652239c62b08e520262188cfa885f1124201842e8fcb2ae42cd8b008fc3008c54c47c3864610cc5d081fd01611e961928d410d462a623cdc4491a8630e4266898881ef013c23a40f5963a11340fb841f188e03d40218dd31aae03da3ccc7b920fd1dfe4e9802313dd1de62eb8a650ed3008c52b476195261d760118a848aa33c8c2a88c368e8f14142e881fd1cd502c64aa80b10efd1ce62828507008607c4735471f80462b2a371c99d0a5d1aae1a8834b02ee1c7a34ed14f14cd0bb66d0906705d91a3e4ce8aba8ccb2b347528a208cab1aac539463f952618fc92786550ba616546d84655932219064858bf70cfd18fe82b8a810bfe24245f98cbf152118be8a78da08c5b17fc4858d331a1a299a314c4ad00d518966ea8b0124361e3a303ccf514cd17fe4498a668bf31d9456845f1839601aa2f5c00f15ad17560e8806a85df0bbc53e45c18f061e041bb81668b53194c43945378da242b2245ca7d14da29345388a331ca627e2114c5510915002e3e8887f0a5a14ac317800b0879075e1158229055e075a274cc47163a0ec442b4451888a1074237444180d62ffc6f144198832006c220845089c7) (q (ReplayFast.packedGroup 6 0x165424286cd00461bd427c81290dee3cfc3de814d06aa14141e886dd219218ec27884650a7e11ac7ad86810cde416c16581b307ea1d7c57f8be314950fd610f8a8e87db2a4458183ed15fe409c57187510fca35f21f6c75f18ce435c0e28b0b043d0f46591811f0dee3a741d1c9e912f90b362a28c1a853715146cf80ec813f027c00b429186fe08743c14251874238e43ca41898a9614ac6df85c10c3a22a40c484b9104221ec21e42458a9623946b08bbd051908f61318e228477022c6064045878235d4022401b8bae223c5e38da7177a306c45881391b9e0a3400d4235804211342df422b82fe0212114c4491a12140a109c4351849075e5ec81d683b325d452741c594b21de452a409389f2024a06bc7550eb60c9c3df40938a0e141400780eb200e035c011829b0782021c1d181f116421a0c39d82950e6e023404981c5089203ec6e982cd064e19a20e2c023001e0e8c0f886830e760a54028822b064e1342049c4ff001e021c0f886830e1a0e8c011829b012603ec3cc857b1ba60e3c34e8791121624246998bf3210224b453340d7801e008c5e183250a0e076406b814f046a26242be8469088a333404340d78a0e035c11d85951f3610b206bc00f004608a40e2806701ae084a11dc507249e10b2109c26f010d07660078bc30af615c439c41c580461204114419d91fa242c86f88f91fc2210c65f878c81d713e40758b4d03b207141c2819c83b303ac5a684f9001e1c0472285d0838b13e40078023053607640e2893518ed071627c81c501d616bc544859707822a3454089fb150e28d4322821283b303ac2d78cf6838b03ac2db85af169a44fc3da8bd304e2071419180eb0b5e1ed427c8bfd20e610120e2c3f507da05c46d6419d8a0a141c11e81c5010d05be3588a68828f0a1c54640eb8a0e03aa0a2cd03191903ae27c800f03b2008c14d80eb20e644fc28280870f6a1e145e984ab09fe0e045fe8c5907a22ec43aa854f0a7e09440d881db028a262400b843121a200142454145811e053c8e640eb89f2003c011829b01d605145ff8ca90f0e19b43338dc0828b13e400780eb03b2008c14d816f0ba2008411d814f083e06742ca9205028a051c1708458847713fc01184f901d6003c2e88021052205bc14d82450476046400b854f039211660028a66848b076427c800f01d617440108291048a11642318fcb00460a6c1e085d309c618240b9811922722f3c0ab86830d3a2a4c54080bd240a3c1c3c9446389f2003c01181470ef616543368609035644e4341445989f2003c0ec80eb0ba205bc01192410f0a1d5c0a383290b2a18245e74291801e13fc3d98f15048905be27c800f004617440108fad03860e8c0f88b211eb61a0c231873b0522089a075c4f9001e0764011829b01d615bc3d9816f1ba21e1c0a3859509fe1414304808722723694883416f804613e414d80eb0ade1ecc0ec910709f2003c011829b09fe12942e883a303e2119a075c4f902de035c075842d84de257a0b7c0671ba24622075c95f09f2035c027800f09fe3d2c03580eb0f0a1e1c16e82e1095e12ac3a981ab08ea2f62075c4f901ae07647a5806b09f2003c011829b09fe00840b7842d095e2f047e580eb0d3a2a1c54984a508b2023c0a78cc088b30f044c4873b086211843418c030eb6076c17e8458894b008c0468609198105be27c800f00460a6c27f8021078205bc255877b181e1d543ab869d05fa0b5c2a78f5f0362076c22c84a5004613e414d869d009e0f0454384771525129678a923721a217a44ae44778a7e18446768c0288b32954779847682df13e40078023053613fc02783c1178212cc075869d08b21d6c17e816e88ef206c53644598afa119422c898883b313e40078023053612943c3913f0452019c2408dc101ae021c13784a117220762137c3251635076601184f9001e08a423f8481010e12945e08787053644fc6e084ff0b26163c0338477078203ac1e481d9002e09e40fd826f15261c342ff8a891212382c3c58a8c894b13e40078023094a08a267bc4f9080b008c14d9106845310147918228880b134c39d91f3011a1012677ca8d0eca2a4a1e0c3c10046405c572c4f902c50f065728cba868b1e8461d83450782005a675c6b1153132ee6478ad495cb312c2fc8a850f4f1e9c05288d3075a2b92657c699144117e62fc8ad6993b1a4454c429d853a081a348c6b1144115565808aa715da15546dd4535864e14d2280cc9d09fe2a6427b85010a061ac451083271f5a1a4429ac503164214d43ad4c5398a63a8264ec4ff1509326e4fa8a1100b627e2137c2a3036209bc15a4c978d2e2a62643c453190e13dc0078a8492eb25d451a4c87990e32265908502990f112427b8c7f9cf2140a2d5ca9116ea16ac540456393f2158c5384c719026042a630d0931571316e0028a6e882b293420a8a6a82df05bc5334691959a2b3c3488a9881e329f415c8a4a808303c40204c4b9ec62b4240ac8150f01225e3d78896986f1e841db801695cb12c402f8ae4986313643cf4c299b46284a60ac695144d061630f81850c39304e57680231599301e51d8a3d0bae008c525487581ca0c1468c8d1c87170e2c6a54045808a21d2600cd0300a215f43dc84a7864a073c606822d04e2129a5fac7a90a05132e20584a8894f073c6c540f98996129c29e808f01f1) (ReplayFast.packedGroup 6 0x3acc51741e18032008c57186f509f21f920e3c01900161b740e38a7103c2169c27c8a6a83c3293418489f8838f00fc0e382fd03c20c24183803f1d6627ca0f0c6af1d6628520e3c0230dea006400582b30ea2239c4728bf3177a071c52c89bb12ee24bc7718f0f1c6a32d20e3c6dd00461bd400c800b05661d444738bf311ca2cfc5de82bf0736233447c81011ce2131471c803909f2071c4a589d7155a352426e41c78b4e24fc4e589ec831b008c37a801900162c045708afd14f6298c27c8ab70aae071c46684ff1fc100fe27c81e100461bd400c800b05661b740c6803f15fa29e456f8a47156a28341ad82b90b3603241188281151e2b14185830114562984189c4e901e900fe01186f5001600fc81a86dd0dea008c005801903c20c4c15983a521b229ac51989f918a61dba1d2c023003200fc00242ed94fa2ae45088a2f14960c2c0648cf48413369c72c85191cf61f2a01fc6f50032008c06b803f02d313fc2be403f8dea008c00c81e101ae1be400582090dba0c4c4b8803f074a15cc1e8816902ab076c0aa416985662c047f0908f0f2634d4840415582aa29f43f28ab91422292c1188ac882ab0acc0b4859b21ee175c0aa41699f961dbc47e8d3302d2301c2eb81c514da28041cd830105d905a63b78901116a23dc5de88fd02aa05a466a8c9487a3078434384611eb617421d2c1f720b22eda189ca71147e2b848d08a05155a183c1ad80c911fa33d472c82fd06160c0446a875b144629640d98857163a0c4c234857c841312143948867083d06360f080230dea006400586dd031a292c5248a3f146628e400285a70d5a28dc4fa820b061228d4518890503ee25c482c8208831b008c00c86f50e9e1eec0f0800b16460e945708a7b156e40d415c855707a22c74623897109ae005c5488a0f09d2063418d8eeb04a90f4653d8b010566423c53183030ea223945de8b3f0f2207a46d043a58046006400586dd074a29f45358a71237a169a1d2c6dd0dea002c01182b30032466447e88350e9e078400281971a0a330c85786ad03ee216c4fe897120b2027a1a3c41f0749078637a801900161b740f081991ae22c4430788fd106a1a5456d8f411411078627c81e08683158c53441e18032002c27f810480b326544b38086803313e40f082fd09fe046400c800b06822bc402c8a470d323acc515434183c20bf400c86950d5e289c7ac81e796220c3c50441e189fe046400c8e1103c2161c56241e18dba1bd4591812d0046002c08c801909fe0d0401d861105661bdc1a38afd15fe256c4f38a7915e2016438b8a47151e3dec0f081e70f1e242c484890d17ee2fcc4618c4d01521a6c5a3884511160f441f384e687a31d1434c82a883cf279c4ad802315fe17842ef85051a92137447b8bbd11f2298418a840483c307840f38a2b14c2073c7f54347856603fc07688e7178e31cc4728bbd17e6151401d8c1b0d2a29d457989df1e1e02a434d88df1cce373208ec11d010d0d0600c811906822bc4558834711fa20d4076843a868f008c00c86f515e6002c08c8af105661b743b886c715161abc51383211eb10d0600c81191c22046400583d1004604641a386dd0dea008c00582b3023240e41a0871707da1e444848bf30d2a183c5478437148d0fb608c802300321bd400582b30c2240e438b8b2306821bdc1cf839d0d2a268c4f38a8f07da23dc5de878f0a0a0fd4090852700b2291c18a8f7b080b3d8406782dc87eb1bd4011811900160acc3918e8287db279c4ad89a3025a02a434d8e6709fe2b141f3d06317f50d0615983d1068e1a5453082bf07360d021e8c69514f10ace1598b7514f50d0634a8c8115fd091e3578c28803325f400c84850d9a34ac00c86cd09f225f401086f920e22c8c0c785ed0d0606ac5bd866f0d02117c2308638803325f437c800b048e0d044be872921320062123c24707cd05565358a39157231840aa416994762b2452a8a6d073605561ad8c668233141c4af811902a904a627c800e8233002c591811909f2003c2c981290e523de420f41558df241c459184f909fe003c0aa8595090a1b342a886830d02328c2bd81ab003219bc0c7870482ab17b42f4858f0253010c7a683e680172b940948b23023e002c2f685e9002e163c16590108017008c09486dd02aa13e40058adf15fe2ad465f875f11ee2ef42e9856912f9002e27c815500461bd41e881290ba62c8c36e800b02d2319c1fa85e711fa20d434a86af0ea22bd4517902718fa2a4a0b4c11f06aa27a4011891502fe406c27f860c80172c8c08f8395122a0f4409485d30dea008c0aa84f907da1b741fa88fd11ee240441a8bbd116a002c5258a3f0ebe166c2ab81690f1d0fd63b88e210eee1f945a5400b8dee0f4409485d30046055427c83ed0dba002c07f875f1c4223dc5de878f07ea169c59243f586063be48ce8e2a80170e542e983f50ebe388447e88f712022fdc5de88b50f1e1c3400543f58046179c3a88e8f05fa409c6ec8a2e80171d7c3c7828d230e1ab438c800b0b36155c0b4c7430c39002e33a8f7f13262a6c61c8b0316322af46a2830302d2002a1f6cd6915010b2e88b8fa316e5055637a8b230dee047c4be89e91e7e2a42094c3d11646047c01186f70dea1b7427c812912fa445c4f4839506aa3cfc0aa859509fe12148b283ed1646047c4be89e902aa))) (q (q (ReplayFast.packedGroup 6 0x1e72245c54b0d09113669a8b30887f00140b043af858216a205bc5e11965007e1d783b1002d00761b48c9f062a0e9c62482f3003a0d3c14b81af11721ffa00ec01f02ea007200fc0b702ea007a21bc9dd05e50d1e49c818a833f0c0c15b810082df1984287416194de067c011862f14fa05bc32a8a7b0c7a18241a38c2f0ede240445a88fd02c229340cf89f914d629c41f685590ae63cac536434794de18fc283860914f6067c0b08a4d13f205bc535863d137e25ec3c4834714e215641f6857314da0fc42eb8b8d113a22c4620828d01c610fc43643ed9aa61d521a3c62f033d0b1e18f8856833f0b1c0b08a4d086e29ba0c1c31f03ee0d1c623416194ce05841f68be082c305bc53589f9030629b42a3906705ca18f41638675137e25ec5198c7701920c043ac888f11322cfc5c788170fbe2d3c14484c1021205843e5819f0ff2083439243ed8306419c5368a6702de29ac31e87b50f5e1ee453d860914fa29c43ec889d17e60fc42c3418394ce0b941638183043315cc5ed84490f7203e460f804e8307246c53382c717e2084c0c18a7b08a624620c1c2c714ce2fc4109816f17ea0b1c226868703b61a043868a6709160c9c5f38a7d17e2084c3b5860914e229a427289f905ca05bc535863d146631dc064830119d20bfc1ca8355030619bc33684af07d9060e2ac81b304321f2c1f5884f0306361a226ca67058e122c5f882130ed6182453489f902de29ac2268b7b0366073c51987cb1cb229bc47e849b2331122e5338bf1058e2464109cd41099a0c9c02741d787e222c20b7ca670c1a05bc31e82c714f618241568a7103ae0c9c3ad8f2f0fb62fb429f8a7d14d229b410984e51926311c457870d177a33fa0ebc2c703ae0ab40278919068315e4213847108ea111c31642ad8aee2fba0ebc60914f605bc1639105064e1d6c79787db0a7e15dc2b68a7d14d201440eb81f7042505be0b7832314cd05be3ab82c70fb629a42458a7109ca0d044fc8669149a18f40b78a17178615b453682ad14fa324c2eb8a67116622bc3da8bf7177a29ec67d8ddb19fd05be3ed816e89171f6c2454669858e317c2b680890ccf0c640fe82f3171205ee0bd80fa891715dc3334213949a419c5368a710bae27e449989bf12f628cc63b8301091633fc4858909121e34cc5fb8bf3116a0a2429880e10425122e3c482c70e1a1a04341843103b6122a31ec63d14d613e453741d38356074a333cbc3123118f6285863d0c22436432aca6f0c7f0344533463d94e218f431f857b1b36299a31fc2c70c7a24641928051199a25f453740638a2a018c084463d94e218f453684ff14dd18f63178a670f722ec451989f9019229a42a18527149a31dc0728a33060229a41638bfd142e1954024c04917be245a317cf1f14cd18962ef8bf8858f189416344c988ea11c4264862d872e3152312ca75208618941938a668c4b1f6c816460d81a229ba2f3c6090bce158e2b18c4a8c1329ec15980231319179e6428a668ba316d47f691c08b832e3c45545bd83ee0bea24dc6dd08aa299c0688a7b185e1b841ec8a76885f15cc5e1804f089211c427b842e808307f4020429b81da239c5f985a30536126c448458796ea30bc3b7456f89d233422b1c023202d156e15e80c305a115462fa87a08a0f0ab453e44fd9646156a26bc60f187a45ca25fc4af0e1112e636286c90e2a1c4c88d44a58ebe393a0f9c76b03e511ae28584be88d30b9431644679fca1b92231c5d71a45117e172862e886f13fc3a3442d89fe1ce20c3c559030d0b261648392851716f41454195832a48da12cc4f91b7904ae12c80ea81a3356c075408781a2021a08dc11b010d049e0938086817702ec04340b5816a021a053c0a7010d007e00f812a803b007409540fb803a03ea1fac6951f390c1e00c86f50dba0c1c0c6842d086e0fd45af84598f322a121faca85064e2f9c3ad853f140637246ea840d08b21dbc47b8bbd15960fd455c8d67156111668e58b570c490fd66e488fd07ea369c4e48c04887715cc5af44378032063454283271a822d7a21ac7d5156d10b60c684fb00322d7a20dca3d00b629ba202c01915ad0fd648088b50c3e2b2a1f7c7b918b50fa63ad875507d20f843dc8b9a87db106c33740438f5e2f243ce87a10e5a0edc02143e7822e445a07ec3290fb502e605c80fc87a327ec50c8305149d06c60e481b0811313f4044418f8c721d4c31e41438286063c41743a5849607246fe900d079d0c1e00c8e31020907865808a7b14c62b1c5168875141d063600c8105995e2b3a00cc019020a063427c80de831b041401f8507031a0c8c7b0895e831b00fc08284f90a0e13fc01186f500322c8c37b86dd0f7e1d54607857d0a0a021c0e4906b0cde1184340870d0d9a18fc5434105807e063408285070a0a021c0e481fd124606c2082c6f52076006401f84ff12f2008c37a800b05661b74082830711ce2fcc3b781e109f207ce0f990d883c32c8c0058019007e063427f81050dba008c37a82b312f20c1c4738bf30ee20d543b788e5177a1eec18a81e123523ffc1ca83ee83e707cc54043078ea20bf43578eb31829071e3f28ae2820b13e4082418d831a008c00c800b0dba13fc4bc81c715fe29e456f8a611faa17944848bf3197e3d120e3c03f00461bd400582b30dba071c0f0876f11fa20d43a886af05fa) (ReplayFast.packedGroup 6 0x33c84443b986b60bfa1c2cd6f149503c607883e486830c64333816685eb1ee454942ed8f72001213fc6d70db2134c244427d86961aac2c883ce84430d2c1dd83b9002d06a60b18dd4820b003c08241558c12035c0aa83c7173e2a4a0aac0d7154e03c678f8a9281af2bec58086e101e2292c0aa8901116a23fc0c888c311fa369c06083c115c6088455384e50d621d1451780d70a7e04bc55c81c71da634ec2808ae313de258c4d58ac91fb237240b181a902c209f413f84d684430bb4517822104da18fa110c2ed145e03c4525815511fa369c0e3822106ba3502176c0f11496055447e8da70d4a2bb41368ab915c6495458040f185da28bc44a82ed145e2e5407885790c62182413640f185da28bc8248ad71422055447e8d3302c613fc56482f505fa0c8c18c80f10d3a2d8453242f59572284427f8ac90a8e1a1407582ed009e055447e8bf71b4e26843ab8fd90f7e102c33589d50e1212ac020846f14ca10c467142ed9c6218fa0aac1551b0109b65cc87db0f7e0c9c027838482ab2b5c0aa8ae315f63df4342415582aa1a6a078c161057e09b407841558ed6142c56b81631526411c82040c183aa03040418a930b8e0754060808302aa0b941a0870d055a1ee48238f1520321a045fe86831d161544048902282ab030404181d514ca20040aa415f8f721d5a0aac0c103aa020c54940c18b8e075447981d502be2a4c0af81d50e1a0d0430686650ed6030417690310bc6171c1e083270fb6071c3d28ab91fba23f46d38ad70a26058c04980bd0d060b8c0aa42ed976e07dc6688689088e007a0afc60d0e1a008c33281d50d910306332860d02be03042f1415f8ed60d040ea870d0dba40c43709007151a1a0433587af08c21d52060c1d50682171c30686650182057c57d88eb1519057e3b5870d0972057c54981c715723f744e6840b0dca058c02082ed18be11943404041863a39bc39e8445003e43f417982f50082005a25cc76b0af20fb40afc0230d910306332876b0c1a171c1a081d50e1a0f04380802315f62994060862f0cd10306011896313561dfc0e381630f4a2ae47ee816111fa23fc15f8da717ee064445b8a110a26057c32986bd0d7e030425c47018cca18340ea86e58e1a1b2656b8a85112e1ebc5f28161173228f45f48aab0462280a317c62f0d0519960ea86850cc91a6e56b8685804603ac58046658cca2b52334d23b0da11996306834103aa1c34340844715ae2cf41158b3a8c5f109c04481ab0cdd1836306875d0c5d19862be8c428c5f18bc0ea86090cc2171c2be80d68cc307541f2460d8b8e0754306866107ca1ebc0f14661864e171c0b5860d8c1a3cbc317463f81262b5a317c1d5025d18360ea83e50f5e1d54011874f198e008c34845e38e3e1e322e3c3410e1a13dc2818683187207c40d589b11919132e3588a2c868307542f18023159e07542f180230b8d075638881d515ba0d048238cf286830d0438881d515ba2b440b18cf30f722ff486e434189f218320eac7890e2218bc57c87190e360f0467984cb1e36075445888af17e62ef471e80e10e7e1dbc3078e2115a2167c0b0835510d638dc52f831d09fe312400a8fa483ab1c443178af90f121dd4679861121160d044218e7f0ab21954561853521161c34388862f15f21e243ba8341108615642658f1b0c2239fc32a8ac3179603246798a29061607544d4821313621a0c0d5894483ab33d40ea8ad086831e2438886611452013c1a086a50da10d063888a290c22422c1a0863e8cc31e242658f1b0eea33cc388862f15f2278c4ab899f0e321c6c845870d07820c9c27b875b0fb62b0c29f877d0bae3094070893511fa1a0452f8bf71011132e3c4877519e61c44845870d099618fc5148ad101262c4c34081cf07fe08ec5bd44cb99e60c8c3ad853f0c221c443178af90ae615e456188431cfe195445988b11b4e2fcc87184cb197d19562eb8c930c3e1d044e488fd197d18fe358877c8c5f03ac306c71115a118260758ad68beb02f48a945e39f6a2bd22e3c70f15a115c61ad8b548a472964571878d11f113c60b083c10ee642fc1aa908920dd13262b6857109fe2fa220bc3611d72178a1e2c5d70ec102ae066800901550e162138579099106565418a9312fe24dc4e185d30bae177c2f08a87032a2a445728a67070a23f44858f0f1a9213745d74385870a0c6412c438597ee34cc2eb8a8715ca299c52783850eb615ec53f89fb1b96039421883c39b1e34321c2c2fd21ca27ea1a2cdc7070a371c0e882e11b8e07442e38bff0a4619c2150cc991429089e00281d582c605820c7c1cd044d0516150907881072eac04183c30af61eb40a2416792aa3adc05a81d51ecd020e30683c31ab20d14041857b0aee15c43d6875702ce0c6419186092052021411584f1204605c420b818e8787183404187ad0c5e0f0c1e285f51876005a317c60d0ae215dc2bd87ad0c5d13c665284f0868b0d14306c0231686183231ed22513ea0c14518462f804618bc5108bfd150918be011820b0c5e10e65eb8551012202340fd895d08721612317c20b0cc9154673b8bd681071544041460d8af61f822a8c57b0046325a041c5510105182668187a90b7d15463d685508b53280c0648aaa8aa33d0c2a843458f5a0d1446e85f48b0f1e24002450f82c243fc02d8cda8a0f016c51a449b8bea)) (q (ReplayFast.packedGroup 6 0x1940cd404180820054217804f003a089c78a857b0066033c38681d50d0604140b1897d079202e40fd8f79013e0e342c9858f08ea18d40c04105802a238a067c041002a10bc00e822711c6011601981630259010600a8040803b3c7c00e4041801e2b340078810803b005449e80b10646350400e875b0a7e0104007909b244e01141d884330912302a022cdc9191600cc7a48d1d113a2fdc5e3890b08d6434c2b485f480830c8c6a0801d002a24f40198041121624246d38d3317ee2fcc022870d0e5204140678fcf1fc237240e286eb02c622440b090f70bae288c50280f9860a4392067c90b17ee0c8c3ad853f006603e40b1897d02c2216434381e10862186c29586eb019d041600f87c281f3103401980f9017a42241aa836909d6078207cc40d1216369c2898aaa808b0c8c3ad853f1a8224f43408683086221648a9897d017a3724206852b0a262aa2020c323127a02c46a080410e1a1a0c42c81668083010402240b19baa058c1594041806637240b18161068223e40e2401d8066075400a893d064600745f0804f1f9601040b18161020a174c7f080f9121223e40e286670f864094058801f07aa493c5c4844705b61f1c2fd8c350b2904167e5803303aa0f040228909164e03e67058bf3200e07541e08e2508ce1dbc1aa8e7f21ee42245b580bd066a289435282f9143901163c78032808300cc00a900703aa0f046e4840d1abe2b5200ec3c1001e3724803840d10de2b5200ac033008a046400a83c101f20c8c6a08f61020a010414c840d1f963724790890b12122fdc5f9813b040600744988d5101b642d429684f1158d04ee6e4840d15aa3f2c790890b12122fdc5f98d85218e297a020c11901f20c8c6a081051ec2011400a803303aa0f0478f875b008210347e58dc90b7e1e3c2188461121624242548bf717e614ac4488ac6820b03e408c83231ec2350402280150066075400781631e3e1d6c0b080410b7e10c423084a90e6a04145318ab7141e2b1c57080e5071504160678105199228744ff90930276294a082ca591446281415f839b033a0c1437e40cf94aa42e41cd8b6480830c8c77f81d1019e19ac02084ab0e1103e608c8155008a00540278119006604143cd8ad51e3e10340ea83c11b921e3c4848bf31b0a2b4200ac11901f200540aac163032a058200ac119002a03e61918f6101f20634336866b03a2109420e8f7b078e01aa07cc3231ec21d6c07c85bf088a1184237866a81f30c8c77f81d1208e1d6c067866b008211941cb87290d01033e1918f61084a10747bd806b019e0dd200ac11902aa09f45d8831d04521ee421f8c4901f2005437b916e84fb04640228219032a058407c850916463a342df841d08c2046c3aa875b16e20fa20cac00505da3c520aac18d01f1046608c862b0066141c0b04119809e0114019822702320754542800f02c61e6c096c1611126242c5fb800f032a19fa08cc045044e013c019815502321efc26687550eae051c2e4812d02c214242df844508c2050c05d866b0cde2c8c16b874b069a055c0b8809e825b3f2c548812d1501051e00c858312f904b63af840d1b922e3444f4119808a089c0aa804f006615ec096827d039219b42a78119013e023c15886870d02051c239853d03b61c3406d846914ad0ac60e4866d02321124284427d92fa2a120a1c2d9019e2762096c04f0af6050c022822702aa00cc0b18e9d074a16fc2818445016a02ec096414389de109423a412d9baa0cc41628e9d06e209f43a5834d00d608041ca8143025a1a0c0ab870d0d9e165c3c8866b1216102c6d382b116ca30ac37689c3126e3ba2158cab7158e283c2a38510844f303c3248c5e82ab0634336866b03a20724113842500d610743d181551d3a046c1a6415587a201140078dd5006605540b04227801e100488441558d3a28645278a8b1df239d20a3c5bf0d0e1a042c28bd12132142207cc66d0cd62484212841d04fd011607c8045150903c648788b512162fdc6d38dbf0a82304477388a91da6228c7144045828e004c07c80f100661ed43b68393103a01145d88bdb072a0ea41d5859703aa37243cb80171216243c6d38d33116a3f2c8f481550c3a136c1138a39155203cc4ff4227809e144420584750e7a11dc670415596662ab20a3c0f102c2004c00240f981e204ac11340f1816603c477080ea81e3131c220838701e21f74059866f083a0b6c19182e1019e00cc06381d502c21d9c02783bf0a12133456785ff12163cd415f91e281e3131c2208067009e07240a383bf056224f40788c5f0632080c49885731aa103c61df80b3018e013c07c80f1006503e62b9844301f1051e05984c7018e07242208387019e42241ba81c9006602cc1df850301e31a746e48641028d031e61386f51d6219ac2008425083a0244063827e80672d8c0aa803317d62072019cb6307ca0554202866d036619ac20e842501e212e45178b01038e134c525892114220c2c019816102c609fa269cb63080a19b40e4897d15ad10165b1840502a912e613686f518a9122642c80b087630c8c1d884b91aa2122225cc32305ee24c442c81ab0af21f741ea8c22891303ec90741a995722b245538ae302aa122458081c7035215541f888b11a7637241ecc16300320f620d4c1a916e912260688ad68773058415983b888df1bdc5918f7b078f) (ReplayFast.packedGroup 6 0x2ae05589af0abe13dc4e540ab8156273a124c5d70efd089e18b81f713ba3e7a0dcc1b9138508560e7813e837306e408289b30d42276c0e3c1cf05fa3bfa0dcc9b7060606744dd41a98d5a271a0cec10513661a542b789de832b13bc23a413f86fe3fa2089c00f13a5041602a805700da01bc0388053020a2584105819d0c2e044c00a41358a7e275c4f790bb233e175c26489ce825f039408541138f121dfa082c6a51009031e6138105098e1bd43358eb1018e128481e8dc7231104164b291808157154c4d740a79eaa0aa203dc30f109501e65769015006701e417a875706ba00ca03cc079071e00ca03cc12f006601ec19b81c701622c045088573157214fc571807915da029c5258b591b4e23f47d440a780660cdc0e380b116022b2455c86eb0ede23f46d38bf70a2602f413785eb126a27844be8dc880f300cc19b8b0100f238c4525407b95ae00cc216800e80f301e453282b70ed6071c55c8a1101920c040828ad680f31dac03c831f00f6215c2f5407b9ed606a43df40798ed615e42b98ab9038e2b24508823105dd00ae5018255155500a603c850b17e61d8c1ad80d70ee6183c24e80e1032a3084162807b005200ac053820b061a00140dc8e98814f01ec0148bf30c1e1bac3b1835b0ee603847198861022501ee0538c2d00f32fcc0ca80a70156256c06b8ab509ba20dc40c87630b022bfc1ad860f10c2308415c800700f60b4c061807910e6089c19f40ab97e6035c30786eb0ec603841ad8e330ee6218401480ab1572001c089c07b026a3c1410a81a1114e20ea03dc02b17e6183c3b1835b0ee612740ca82b900f621ca055c02900562fcc30786eb0ec60d6c3b9849d01c238cc0ca886118420ae42c084dd0fe2206441b882d042a01e4167830d037e00240d090ca80f32fcc3b185810c1e218415c80c310e6044c0b2807880532fcc3b1835b01ae1dcc307849d01c238cc0ca886118420ae4162852105a60bf4186830f005204fc61487d30fe21fb440f8807107e02ac061887300f20e5411389ab204e37644a68af4844f0e741cf82f1117901e68b9884900f20bc210ac76306b60ae419f8f05050a08520ddc9a312b62cba0cdc79f076a126a06bc1bb0046029c6108bf30c1e1b745668ad301ae066a101c6ad1531035e01180b9861e280a053c0b917e6183c05389a480f70984415807a819b0784053c0230172029c0dd8aec8173029c3b58203044e008c05c800f0aee035c0078307019902e61138023014e30845f9876b058a0cc4508824914ca0c045c281b301724102124c023126a00ca115c14f0455089e0538ad704062fcc3b1835b0ed6020c30787730dba0334206420398422fcc3ad82fd1956183a0fdc2c50c7a31ac50a415f860243342f240a797e64284053815f09f22b320afc0a706b630845f9860f0dba19b40d9852105fa1d6c066c51b0cd5029e6108bf306b60ae4162815f014e06ec46b8ad90c1e1b7433681b316d20b4a053c15f03c21e245f98aad21422fcc3b1835b0ee6183c36e8e3d0b3e24fc007819518420ae41628331155e19b40d9852105a6038428290650fa6070c4038935014e03341808a5282bf080c0f0800f058a1ee40af81bb155e3c7c5fe8bb117e210e20ddcbf32141057e10181e1001e30840af835b05720bf4193831d170a0b3c0dd81b30192281c3378f1f03f5080e3c48bf30ed60b1419885ab214230845f9835b06622a243078e330dba2a34335866d03663ac4290903d05fa26820fdcb7b00421bea0ddc35b05720b3c5c282c512d23a7c0dd41e198422fcc1ad82b915562a140f087b9140615c405f8a571ed628820f0c76b081a35ba03cc079022506560ca89cb033b13e44e9419b9d222e120cacbf31ade30842cd89d7032a279c0cd80c9135d066e1ad82b9059e26bc18589b3173e270a0cac35b057209544d7407b8cbe01ea0c6c023131d06063db8e1882cf24d400740cf8046033a082c0231602027c0b183b8819f1b7400c8ffb0edd027e57f86a115da033c8418c6f21062bb458080cf0dba2a4c57f8ae31572071c08288fd013e239c5e386950d5e19ac57a8a2f08163f6409dc4491911027e12986950d5e0bf457a8a2f1d66027c63e9026820b2b8c41a81050319033e5768a9315c604ec0b3818115722c0457f818d11ce2fcc067418d84a61a543578af5145e2c4c2b7902683032b5c576816702762c0457f8ae3030200647fd876f09ee23f45648835142218647a08f8a830331548414167825e071a0aac66b13aa1c2209dcaff02aa04ec0e3415588162c045498aff15c6041447e876f15ae2dd47ed801902aa2ae42ab85110d5a2f1c55386af11ce10945178751233a3034813415582762bfa082c40b020a04ee213812d8d5a2a9a082c8351b4e2b8c55c8fd90aae1ab428c82530d2a2a9c05e86af15ea28bc1718b1f204d033e3b78ad71fb6006433540b9803219b204fc38514f90116139815100d5010600e80410f7e2f6c00e8227003a005486d804500823724206801d016200540198ad5013e02e40ea90071c4a332c39a40b995aa372420680b10066142405c870d13222a24687890881731a043418445017608043a5824906e62d4a04fd1d5181231a2022c01d00821efc00a8033001e058c5ed82270792011438681d512fa1a0c05c81af03f63de436b809f0906164c2c7870b0302))))) (q (q (q (ReplayFast.packedGroup 6 0xd419986990ba62b3c61d87a116ce0edc2c24035856e2aac0418acb15aa103401a8b8106b6174c4ac8160809301245678bfd195d01263a78ad317fa1d5c3aa8be117620bf429f8a3d14ae280c0248acb000a0584059805717322f6c555840d157637245c040579baa2ff40198be117621d5c17e87550a7e01245658a0314ae28f40798d65157637243478bd703b6015c5a784311a661a044858d1081e72ff45f08bb10eae0bf43aa853f009214040f14049947a295c15b8a0314423c7c1568bf1153216a4347804881672b4c05987a711a60e4c51e803309620b241ca83a714ae08045688287121634cc079838795321ac45fe8a2081e72b4c50180f317b62aea100c39311a612c416483a90756005c1d3836f16ba3d5c7218acd1652052451089e90d26080456787290d05054e0a9838705b90e5e18290e51a6a39521c7c1ab02090e363d583b318f614e46e943858e521b6a194c7b506510dee1bf8ece86eb14946e391f501110dc6442823c86cb0d9404442718e1a311a0c7c271031d0d960f88bd886bb17547f5433d81820cf21a1c70d188e422a1a0c0910636007c49d433f9412154c560433d8e222bda19bc0fb05f50c5e3b7885d060f1ba4373813485f3238486b42f5906207ca179cdf11456480453042f184da0052177c5c51b8e2f4c74a41bb8f32010204cc245026900de01b809880a7014c0dd40f1806e03c206ec03700a60372176c03700a621b200dc0370035061601b818485c700dc0298a1a85b3014c26e42d380a60dea161c03711810a0e02982828583014c1b2412180a600dc09042b1806e191a098c03700a604c2154c0531dd10a6602983fa852b00dc0298c24851f014c753427d806e3c2a139c03700a61f3a137c03700a63d72135c053006e399a133c037107904de01b813684c300dc2524253806e1f22124c0370f99091601b87c4847b00dc0298b2a83e700dc02987f8838f014c01b8d48837300dc02987d0835300dc02987ee80ff00dc029807e833b014c3e9405d80a601720c6c0530fd905ee0298b46826b014c6674133950e0f14541412f83e61dba082c2f702f60bca05ad0b714f102b63b390d2813b3d9c85a409b8d5e2882039c28f04cd00f619e8343026602b201dce6301da3afa01cc75f048900de01e897f006e00e44cb4037806e1a844d14039816a25bc4c3809b133600ec4728b3f171e00e418980728077261c01b89a312d6157c05a896f1efe1d440e38972807300e40c689ab007625dc686897b016a25bc08288c90139041605a896f031a26ac01b89a3007600e4686830312f623244b940b5806e1aca039c0371346262c2a285fc806f00dc01ec4f9131d00de082898b006e2e3c4c385fd0a8e25aa01bc0b5130604144c580370072203c4bf803d0f320a642bd82ad12de25cc30a898712d648940648547021100f60c6899312fe02d44c189ab007a25cc1918be10fb604d44c3403d820a262c4c989ab0bae25fc01e812f130e150429588a5195a01cc5ee8bb305fa170a039c053130e223c082898b0a82465c4d585d7115e23dc0398913007a269c058859b19f233245ac8c930ee6187c249823c826b04144c585d7007a15042958bf7121625fc45787b5134e166c6648cff0e82324a097c1051316264c4d585d7016a260c01d803d173215e43da83ed12d6015c4bb40b5820a262c05a8549025d02d64b5818d135604144c580b50bae04be4c9812f055a25fa05ac105131600e401e8531114222040ce8973026a264c35180b5132d04d60978577178604d20cec03d020a262c01d8e2d12ee026c4cd86b1126a25ba097c96b08aa041409782fd0eb61d5c2be87b912fd04be082898b130e150c22a897f130e04144c5812f12e60c8c823816a826b1ac44b7412f806e00e40648109101e2e3c76a411387da0862082c4ff131d02d601b803d0d6213944b78fa708b902ae5a9824b04d5026e04d898e813b170c4b94011839e0044339409b81361a544d1409b8cea04a204cc2c10585025e4c68ad480e3301c51f406f91f207143c7406d950a058c2ff40578a9a38b202ac5a31bfd009e0298027183a0132029c9d309f2014c04d811313cd014e3bf8789020a26cc04d89e7015627ac3af81a9139e025c4db8bc3064a340c29f805313ae04d43df8249013a22bc1ca8bbd1f3e344c3c789bb13c61c341cd89bf0d020da46a78407016a0b72029c09b13ce04144d98097136e2f0c0d4807100de01b402b805300aa15ec2bb8c01025d025e08289b30136279c04b89bb063e310c0fb875701321ee42bd8051194e06747cc40998136279c08289b3012e26ec621853f0352273c3bf80ab13d61d7c4eb86330139025e0d489cf015627ac3bf8789020a26cc04d89e7012e02644e1832703720ab43ad89af0a7e04d4072830118e222ca0dcc1a9139e02ac4f5877f0136279c4e589d302c626fc1ad839b0d7626ba0d4c4ff13a502ae04d89e701562f744e1409d8132027412485f31881067614a8c46825f201435189c6815704144d9809b13ce0c9c4e1409b80aa015c036806f00e2014c0ce81a9020a26cc04d8c0d136e06e404b809918aa272c4d7855f1986032460c409b8372026c04e86dd0d2a277c35689c701561d4447688ef11862e743a2870d187204bc4e7419d8d422012097c9af033a26ec0dc8097013204ba0cec19d1385) (q (ReplayFast.packedGroup 6 0x13fc00e8fcb0b3605a406e89f7192a281c15f865d121105a652a8abf0bca1bac90840dd8b3603740eb8a5a81bb17945c9891e80371dac03a859b00361efc5ed8d03003a2dba00dc07500661dac28580b101be0c9c29f8573003a1154089801b01b9044e5dc8b13084a3dea06ec9f5147628c41f8889d123d006e32b859b003627dc52a80f107e2078467f401b8cae166c00d80c90196280407883f119fe38dc14688b10e32099c30f401b8b360374500801b0a25037615b859b17020c04104894305fe22cc485813906c20a340c240758ed601d406e8169147e06f45028b690226296415b8301150e037c14b82130a7e324400e8241171e247a089c0dd00ea142c0de80150ed63dac08987be82d306f406e80750a161dac0208d03039e0c945dc87bf0fd23dea089c56f052d0376285810f006a01d43b5802301ba15cc08940dd8ed6008c019850b02c601d455e801d04ea27945c58a5880eb142c01a8a8700ea28fc19181690eb501d638f82c5140a2a1c25d850b00660a5c01a816302c246840668855121201d452c82ad00b501d618090e5073601d478780dc855b14d433042978a16043a075c081025603aa11bcb9f055a10e2095c0d1006903ae01a812b01d608dc5444241911e211c73e4129825200d210ec1630069044e08987bf17b5059e0b38034810302040fdc4ff006902060408b79006a058c0de821d03f6010481a41fb843a1e64548408196f200d40b1800f037a2c04563821d156e0204570824104ea298c50780e503f509d60b181670082143a119c28d0479077e38d81df19d108765528081226107ee53181bd16020584159908f1662118c48584311a660f0a08cc44d1ce10176273805d11190206548803509f204645638081154a2adc00781630a8607ec5cf87b9208e28b43ab8bb114922f5c50782fd14c631dc0ed80e5096907ee04081fb14920c8c5528eb3099507ee0408119037a058c0b08b010b12016a08cc4f701022a94265808118fd043e0078034810306f4040857301be2a42040c1bd16f202c40878a63158e2c0400a8a0f01ca2a4478f8ae1010222745fb8bc71216310484788c902c610348e5410f96f207ec18f81bd021e051c08c41fb837a043c5d28147863a15bc3ed8014821f06f454880df0af211e206fcf1f183e0bc2038c0230e4e1a0c3408447088a2df414b823280872bf457b8af10c961c3c463401d8266024c02181bd003a01c4191875b1c6200542be401d812606f46e4816302c2037c00e8033043a00a44848e55038a24d40de8033012637240b1805b02c1010e0fd801d0085024e27c80348087024c7e7401d8266174c0218dc909f204cc2e98043006637240b1801d00e2037c0d58935038a174c09980431b92037c019816302c200a448488f90e1a0db200ec5d30266010c6e4816302c200cc3af8323028e3f3c375801d06aa0df47bd8771090623dc5d682751982165404790d5021e3e842b581c484eb174c09980431b921dac0a3801d1ef6120c19181630c4e3ac475b41ab8b0e0582049c7891b92024c3528274803b04cc06f802306460b6c4be81c103560074051427f907208f213aca230402287a134cae5006908b63588a1e843b2b7456182018bae07ee01981bd804600d2079cf5701e60e220c0c37f043a1e1a088d0d70d424542079ccb103023d5c37a8c270cd610a42108bd30ba209fc13282691b8d015e27c84df0aa6280a01ac03511c62a1422980f300ae10345cf8a8481e700d45668a85064e1a8c088405781e62aac02b8b99037a2a6202bc0570cc62b5202bc0f31556015c56582ad1509015e0798aab00ae240445a8a030c222a1419387af02222fb46e48ea282231d3c663875a81e7280c0798a3d02222b5449e8a84822303cc51e832502222f9c542411181e628f40de8a99178615cc55d857b1596044401a8acd006637240ebc6eb1a0222420dec035161903ce079855d0ab22a6422c8aca81e703cc56a8453150903ce06485131b4e23f402bc035159a1bac44880331e5e2a1201ac657006a2a143d787b50f7200cc6ea8ad5159603cc555840d037a015c60f8327119214fc51e81d708aa35045018abb1b921d64078878f178e0786458865483af14040eb41dd87423c3202bc035150a03cc3d78056837b00d454281e103f608041918d410f6a073c02881bd045a07741578b13181a09d425f4201950a078419181fb1a8232720fdc035150a1ed43dc80f3081a2b543d780331b92075c00e8cbd039e0d547bd84eb0bde03020ebc035150a1ebc3dc8dc915761ed4079840d15562b2c56a8dd51532075c69d41e182c200d454287b50f7203cc2068aab15962b543d78dd5006628f46b781e111fa23dc44e89091b4e07ec55d8dc90a821d643ec8b31051a306c05b8ed305a507ee51e8161150a080460f81fb0875080601a8a850f5e0fba0fdc035150a1ed456a87b901e610346b788fd1cb22aac1638a030ae2295a0f1c43108c503ce01a8a850f721ed43d7826d01e615b45af8365006a2a143da87b90f5e09b464e40f3806a2a143dc87b50f5e09b454c8c1f0d2102ce4ea866b08ea02cc6528708816719ac23a84710dee19da02bca21002a33aa024c051094d00d601a8a84804b009468d4035806a0e1a012c22b004900d6024808315962ff45108b9917b62aac5018abb17ca23ac51e8a5703f6) (ReplayFast.packedGroup 6 0xd456986af0d5a288454c80fd8642044a07bca03006a2b4c5108e9b006a2b4c06880f7159615943a888e717e60c5407e82db0ffe3fac1aa8423133a1b7433889a481fb0c5427b838f011103de18a8a2101ee0b6c01a8ad3011207246fa40f79442013c7bd80f70d622a64211819481ef00d456985751d35037e78780dd838e0b6206ac6a71531034601a8ad301a228841888a0281a300d456980d501a2295a06aca85006a2b4c2b78d9881a30c2450140cd806a2b4c05c8a3c81672b2c01a8e6515a500ae15c803515a61a543568703159e2a64022802a812f3d04501408382762a62038c0351b69018e01a8e96807f0adc3af875111ca2cfc5de8e4d11ce30845f98873082e160417582e9007e280414d8031053201da01fc75111de2e744738c21056e03243e58cb90212083401f400d808a115455c8ad709fe29945088ac901ca292c064803315fe157c15b8d2d0cea090459f8b8f07a60bac00d89e1098214bc0b681f3106221f421e800d07ee07ac108806280af0d3c13c824e808b109c4ea866f18aa13ec06884f903a62484341870d008a015c1ba85250b763b0c25885cf0e4e01c202bc4270cde13ec06889d503a61a1c02b857905e614fc21884f915a6137c3a885f111c901c636e85970b76017c0a48865000a0d4453e8cd714f5015e09c82fd008a13ec21389d50cde03440e983cb124213dc27c808918aa1b7402780570af215d4197801f05f603ec7db808d00e21bd41c68bce80e3025c07b8ad480af109c4ea83750a4a16ec059404598aa13ec21389d50cde03440e986830a3a011409c851f0d0e10c41e5892109ee13e4044804f01aa196423a815106a218b402b8e891d9e0cba02bc8cf0e4e00d417e832f206e007c81982fb01b600c42a98c9a808b147427d84270cde034449081b318aa011437f80dd009e196463282f3019a0d4c483828b18ee28d405e903705a2015c5b68d38808b147427d8427008a013c05940458a3a034427d80450106037c07e4045884e275427d866f01a2074c3418f01017a0f2c0448c550dba0bcc0668071028a1bdc591872b008a052c1f3832b206a0fac3038a34828b0344044814518a901c662a8071028b233c06a40f795a626143a8821f11ce0d545f9834b1331033628e851f09f6109c4ea866f01a2074c34183cb0456021407b817102ee05144908ca509e6011431d8351055640dc3578a2f019a285a09cc43703fa0222068c42719ba0222066c05b1425024e049876901a2298c0668a4e81bb1f6c1948b9881a3034450a80dd01a228543b5800f14a609b464c40dd8d4a296a068c13901ba296c2d0800f14a61dac04987db17320c9c06840dd801e294c06e84fb14a103760078a5301ba058c22a836482c713dc529800f0273298c2298a4e812703ac007809314a50376049884c81a31da43df40cd81a2295a060c75f116623f448581390c3a1dbc3b98261092e0aa2058cafd03ca298a036cc3118f5012617e8eb3073100fe2d285a318422f1c28a82d1059e05bc0d18361114e063200dc2b70511003e00d800f208e00fc26881fb007e003c024806d045a2a5a036c01b010601b401f800f225e142c3b5804907a202c4019803502c60f640b0869d03aa224c150890b12120afc6d38d3317e622dc3098c1123e20b64329865101ce0912036c00f0a1600d418c887112f9003e036803f191a003c2858166801f006c00787b917fa01b401f8c8c801f01b451a801b0106142c01981d9006a003c0b1816118ee1a7406688551212030417381e911f1030652d89f70dd60324303406d806a006c285800f007e0304036816302c2020c019805b1d522862060cbf1100208da036c50b02c6006c5cf90ef02c200fc1ec800f010600cc060806d121224d42ff406d8a161dac5f980cd198900fe3b5850b0036020c019857b01ba1d6c00a80df188605a401a800f02c6058401f806d1212033451a403f8e1a0754341803f043619b206ec76b0a16006c041857b02d2075c51a876b0a16006c041857b02d203740eb90ef02c206f44fd82b90192006c041876b0a1602c45448c430dd6076414041d79e3e006a0dec16100b600ca0b4cbc3008105561028207053a0a7c6a7401b837a006a091c53b0c010376285821c8037142c00d810e819f243c45a8d3b152e03c451b401b8a1600cc00d81fb019e1dac06e87bf0eaa048c2be40dd80361dac2858033019e0374091c01504ea00d206ec01b0a1607ec18e816a819f1dac18f81f70eae1efc2748ca080eb28dc06489fc8037142c00d80dd00ea00d41ec816302c2003c019859b0ed6314406081690ba6048c337866b13aa12a40aa87fb019e2d942ca88ff072a0e6c34e88c314a2214c27286b10e8a285415281cf064e0e441f541238a16006c06e8075006a0f64060816302c219f4019859b0816048c83788fd11ee369c5de851911f23ebc4fb412380ea00cc0b4801d0ba6142c00d80dd006a0f64060800f0ed631440b181610cfa02c471887a9046a16fc215889b089e12342ca8123002e09ec0eb88f90541075e2ee85db038e166c48589091b4e2fcc45688910ee6217418b826310d505a6285801b01ba01d401a83d902c6058433e80330ed602c40b441ab88161f5a0b4c59b171a26f200dc50b0066006c3b58041043a06aa00dc01b01bb1dac28580b1006601d401a816302c2))) (q (ReplayFast.packedGroup 6 0x2a2a08cc26902c202e406b800481a302e404180d701a103de2da801e81d72fdc06040d7819a2a0c00f802301ae00cc06a820104d2058412c889f12162fdc293806301aa080433f40d780660354134816105fa0c64049811901ca27ea06ac0b9150d0346134843e819b13fc00f40b981d6003c0318a80816706b445c409b84fe08e204bc0350107008c00f4071824e007a031c4f9003d01860b08a78806b00cc57f402b85ee2164498401f950a046c565803515a6018c567801f15aa0344030875111ce2fcc0158ad1191e1b84356816f136900ae0388a3d003e2b5401a8ad301a2018c567802b00c21d44473802914de025c00f8dd515aa00d408d8ad301a201843a888e717e62b2c6aa8063159e046c0418acb15ae177400f8ad500e228f401a8ad301a201843a888e717e6375407088e5177a3b8c71e802914de251c0bd823d11d2026c52b4083803e00d408d8ad301a201843a88dd515962b5c47788b511ca2ef43c7808312721d0c3114083806a046c00f8ad515a6375406880610ea223945de8ad7051a01c451e88e717e603845658e3d11de22d44a38083026e05ec2cf861c812f0eb47d84083803e00d408d8ad301a201843a888e5177a2b2c56b8dd51dc608ca036ce3f0cd500ae0318acf010600d408d8ad301a201b456b8603130a1d444728b8f0056174c0a2408382361e24302801f1b72174c01a8063159e2b4c04b88e5177a1e3c3868c39040501b608d806d0c16018c0a78ace80db018c567806d006a2b4c30087331e7630e40ae406d8236136427184d500c61a04567401f80c62b3c059806d1576033456b801f006a2b4c0388a3d029603540bf80b901ae03d452b8083119a03dc537408382362b2c01a8ad30ac2020a07bc36f1bf1035e05980d502e605fc0bc8063159e01b455d80cd006a01c408d800514de0dbc6e288fb065601ca06ac063159e02cc0368abb019a046c0a7860a819b3cdc300406d806a2b4c38180b30236149c3028063159e1eac06683950f3e13640ac803515a601c451e8acb0a9600ac52b83030ea223bc45a88e5171e239c5e3801f01ae01b45558597123e334c06a40cd80c62b3c08d80b30a4e18140158071147a295c01a8ad31596152c181875111ca2cfc3478cde8167007c0318acf006a2b4c0388a3d02362b2c030817d15ae033455d80f702460c345108c7d1bd602cc27481f712522c7406d81e28167059c4858bf700c62b3c0fb80b301b6385458e416780c62b3c63e827112d9048e01a8ad300c62b3c030875111ca03dc0668abb02fa2b5c00f8123013731f404d4123977a2e3c0318acf00e2046c5658deb083625b462081f70e1a0e543458d79125103de52b803515a605c400f803515a601c451e8063159e0184181875111ca2ef40be8ad71a262b4447788b5019a2aec08d8acb0b822e3c4738bc7119a29bc1b78aab123e334c3508acd04ca165c06ac6ad031103360318acf02fa2b5c030801f006a2b4c066875111ca2ef406a8a57119a29bc09184e081ab046c0318acf00e200d4569817d003e2b5c06a800514de0e9c1b78061019a1d444728bbd1a26059c568407380e60faa06ac063159e0c6c42b814a803f007c066c071019900f60d2803c803f018c567811b0ba605f46e484f7006a2b4c0318acf0ba6018408d817d1b922b2c56b85db0bba05d456885f9003e035456680f714ae03d404d40f7955600d45698071147a01843a888e5167e2ef44738c21178e046c56585db0bba251c15b8e4d047a03dc3298651232e09cc12980c30ab6097c16740f780e203dc51e40d5806a2b4c0388a3d0ea2239c32280d514ae03de15b887281ab00d45698063159e1aa45108b1f01a9007e2fc8ad1006a2b4c0318acf00c21d444728b3f177a239c4308ad7072a1e443868721047a07cc001883101ee0e54031803515a601c451e811b003e058c52b8c7714de337c173804b007a082c0d2417d8f563cdc61d8c3682eb174c0318acf023605d40cd8dc882eb174c0318acf00e228f408d819b15ae06540ba8a5714de05f4025419b8f56346a0cac063159e00d456980610ea2239459f8bbd15ae048c53788f903d2351a0bec1f71106007c668417582362b2c6d8812386de018c567812302cf37f4281412382c61ca407bc44f0d01035e3d582ef00d9025e01a811b00e228f4565809715a502ce1ca82fa80db1eac5d44061823602ca015c03515a600ac53783bd150a334404d402b806a2b4c08d802b024626140308ad501a21d4447380d7147a2a1401a806115aa034401581231576174c56983b31742334406d80f700ee2aaa030c03515a600ac0918a8502ce00d4569811b0f560ecc036817d1776026a015c19502ea29bc5428d8900c22b5451e835b005505d634f83bd08123e243988017032a34a417d8175188a0f845424195806a2b4c0b3c1f70135046e08d8a84817300d405c8ad2823700d45698d990236059c01a8ad300e228f435786ad0d2a1c0c5108a99159e15bc09d80451556295c068803515a6251c3478de7007d05de15b8e4c82cf059c56a417180c605c4567416f82de1c0a0b8c6a1159a1ab40b7c045153105a6255849e82cf241c0a54163875226020aece9b1441052e01a8db6828b2aec52b803515a61fd4501411b82122b5a02bc11b00ad04e60ae818a82131ec40cd88db1fc60892038c071159a) (q (ReplayFast.packedGroup 6 0x2e402580ab0046017c36e866b08160214144851100ae223a042c78902561b742cb859b01ae1e1c1bf8296809703dc05c81190eca1e2413486dd0096018413380d7019a03aa02bc765177a210435b878e8097012c134805f0f121b7413380d70cd6015c091881480af046436e826901ee06d413380d700ae0a1c4858e591b4e017c33681b30cd6102c60680ab01720a64048808d01261ff43e580d10226021407a4299817206cc08c8287121639643c480b302261f2c04940b383ee26b202bc05f1cae19b43358d970f120e5402b8299012202cc14e80610736044c0fb841e853b051c70b862885330e5402f866b0f120a641ff9023113603d40a381130736018214cc7891311015e1ca856f083a110408983830736015c03041b580e6046404080cd02ea27020a4c11f00d503de07b814881370a1404d40f7824e09a402f86dd01ee1e1c0da8bd2852f1b742cb81230f010a2e06a8045010101ce03981268513140c0ba42818cda073413dc14702a7090413d40eb858a05d4068812b006a051c6898597019e1154078407384d2017c0398113056e02ac0758153068a05220a9c073016a044c15b80ab0dba31740a440eb80e6044c15b80ab016a1b740a98c5d017204ac06b859b004603ac04941538046024c039811304d2017c05a82b701560da40a982410412468c5cb41538b2e02e406b80eb8106033401a82b7025604a4068817501d6247a039c0730293099c06b407384d2017c36e807300c20ae4055831506fe1e1c0a9822b06b901ce1b783a711f61e1c1a5814910a60a04115846d00e50a061b783a706960c5418d8f4684d3195c134427fa49e09d213dc22b00d509d61a8874b016509c63c1878104562f4a136c30b012509a608c86df00bd099e370811884c7112c47a845084c3004c509425b971e2ef42ab85d71dea306c05b828d051e08f212cc1fd086d00e62eb803880df1d9c037411d80ca2f3200fc11d003d09162d9801e848316e400f42398b1a007a08fc11f003d0496092801e846f164c00f42358b1e007a119c58b003d08b6240801e845716dc00f42298bda007a112c5e9003d08762d8801e843716bc00f42198b5a007a109c485003d084623f801e841b120c00f420992fa007a103c76b001638f2102c76b00161dca101c5590ca905de181817683bf0e840ef40ad866202b2100cd3701ad07ee6b88060805b00b416141e989ee0d920f2cec501ad078e25e812883c30cfc04041d99cc603420ebc4570225075625180b883a73f0405541bd964a04aa04ac095024d06ee3978060834b444c06b415b82b604aa0cdcb0f0171066658880aa832f0ffc2fb419598e604a20c4c595003d060e34b80d482ff020434c813682fb1d9c3c940b18332035a007c00f016105e60078d7e8223003c0884175801e0be20b9c00f11c1010e0078042813f003c04f40b5801e02d2029c00f00a505c60078e8082df003c28b416b801e121a0b3c00f04b50586007838882bf003c46c415d801e2c220acc00f2041053e00790628297003c81b4147801e3f4a0a2c00f065904de0078a2a8257003c56f4129801e256a093c00f151d048e00787c08237003c2bf4119801e2bda089c00f14c1043e00787ba81af003c57e40d5801e2a8a068c00f158902e60078ab48157003c5234093801e2832040c00f15e1017e0078ae88083003c5834033801e25e2011c00f032d00760078637151d006620186708017002c65d80231ff5002e00f80230566006428281270016007435080328017002c2c98f648067003c01a875f15f90076575875f1825006601182b30746008c019801d056600641b980ab12f900ce00e802305663cfc2418b7312f9006619d801d00460acc4be80ab1372019400c870a803b008c159801d0906121436986cd06a60d447fe839502c60d5474e801709f20eec007901d00461d2427f897d00822bf45248ab7158e444c531803301d901063af8a92806723945f18b3f16a1007601182b3003a16544be824b0db2017c4f4401d80460acc165897c802b003c7e8401383ee2472007c01f09f2007c27f80150172003c191801308aa05aa00ac0b9208e003e05c812b0106018c094801308aa09a4040800f155610b483240138172018c0098a95001e04ac04040138106018c01980130082024c00a826902c202e478f832708a63504040800f003a27fc706815f022628e2020c0b9028e043a009c0630026043c05c831d17ba0344113804081a302e418e8bdd0102003c06b8aad01a22aa401980d504d2058451c8005005207dc484885f1941035e05c857b0c29004e03180d1017209a404980130102003c06b87990376419206bc063001e2aa4019826902c200745568e871661004e05c826902c2004c229893d0009034605c80d10432043a068c57301722e8c1148081001e426a05cc0d1150627ec08c809301ca035c05c8133146a09a40b0874f02be025a06ac26902c21d3c3b3809681a313dc0688675021d034627b8a9d01a213dc08d80d70232035404181230102321c33e81d915122a0451a8a7f13f6104c0648137111e145209bc119012600cc1348161177a2cfc44981e908bd048e27b800f1501046e04184f7021e046406b826902c2024c01981d90ece1a7463b88788233046c087801f004624d408c411b823603447b890fa823703447b880510306) (ReplayFast.packedGroup 6 0x195c052876b00ae03344c2813301e6061c3a888e711ca2f1c6108e0b177a072c03785d70bba176c0e28c071586280455481f1074239543b2871101922d543e581c70372097c4138887054a06fc28c86530342123c36541cb930a015c3a888e718422f1c0998a59140a28fc55e90c3155a03245aa87cb1dea04f412f8282830f03cc05280cd130a015c00384fb0ea223945de81ca81e7001c07986f50022395c0f1815319060606144826481e71bd40088c5501e501be02b875111de22d44728b3f177a239c610801121be26f40c28046800f057c03780070d42089c58240ef80220e9c4f8400998fa057a003c06f05ca029403180230d422b645038a41155e001c539815f002231f402040079efe23bc5ce88e5177a239c6108bc7061e03244a78767000e3c3c71a8cd905723b8c11e81c703e6095469e88290fc6202c1ab81bf100a0a3c12d80090a3203bc2088f2c822300441b783a71bfa0822037c06f02bd02b6008836f1aea086c120822b00d6090c5bf835107b62dda037c06f030e029403180230e0e23945de894080df02b40c38111014a018c011870711ca2ef45c780cd04ee07140378ebb0e1a06047ef403d8ece3aec6a38e71057e0e6c01e40ad814a018c088818700461c1c4728251171e2ef413b806f015a1c340c04251830e0294031802305521c1a0c3c01102220c8403181e30539044605280630046015c3a888e5177a09644a0825900c6029401180570ea223bc45a88e5167e2ef44738c2100220cc40238b37030a033408841858266015c3b58d1314be282c52282b704a2095469e818704be0a940c2425980c6029401180570ea223945c78bbd0bb211540f18b37019a09dc787876700de38d4771871703e621f408880570ea223945c78bbd11ce2f1c12c8a53146227dc52a87fd1152130a154c8e5177a1764154876723d50aa6869878f0e1a30e214ec01106fe1ffc13f8c7883971ab427a418180220c841bf81810482072c14e4277a19e14ca12ccb8f177a179429941e383c6086e008836f05a246d20f1c011048208ac59a806b04860aa20d3c52314e102960528063019a053a052c011120e02920cbc007034e351a052d00503c602943508a41061e281a052c0a503c60044350875111ca2ef46428a41043600443db86d115ce36a41ca8259032e0c6c4b38208814b086c0088c8503c600443db805700221d444728bbd0d42029429b4259814a004211acc850021078e10d837b0021065e02d91ea8023020c008419590061b0a0a8ca530aae29620a6c91f0125048e12c820880931a340404011824e01240088123103a47b2099c1e3125503de0ca89428093049c008806323da2a0454385570092004406680f68093242c41a875100920fca07bca9319e633bc099878e81eb2ac413b8a4281d3422c3c8890b106a1d4403ec19b0abe0d22008c0cd024e0b2416c807d01d20fcc1cc82df039e3fcc0a88e0917fe0042074c12701d22a4a02ec49500b903a607b82d901d21bd403e82c900c6086c07a81ad06aa249c161814d07ba239c6108a3514ce3b7c290414d84361bd40d680f50cd6309c6548eb1029a082411a8d0908c2065c31c42c38dea018c832822d9b2e082207bc2d9059603a603e82d90592018c07b80e915022a34541809514ce03b447288ef177a2e3c1668b9d016e0a1c7878395038e1f8c58b8063012a0b4c2838209039208462a78bce81ef0b2416c807d05aa0b0c2e683dd11ca2ef407b876518e903de161821b06f245a41ca82c701ea0ddc79e84ef084a12cc116821104123ab407b42d580c6066c161c2c305a901f600e807d024d06b6277842505b501f6549806300fa0bbc16c82e70bfe1c3437a86d7041206b461342ef85b20b2c173c2d90592018c5408a9319e62a3454180ed11ca2ef42ff828706f20e5416382d480fb01f4485428389320a0a16ac2d501e909f62ad827c85a711541058f9f0b7a01344fd82d31469069e0d381ea81c703440a780e285b7083425942d9a3da049a169c0c9101903a63b385e680ef17840748076853b2cd414e42d18412047c4f442cb8dea03d414f820d1e790b2603182c901aa05843588297026d0b264788063052e0582163cbff0ef6047c1a642c38412086c1bc8bff0ef6047c1a69165044a133c0c440e381c6024a15ad1a3249e1882159c4cf07090abe09b82ad8d620352134c6ad13f905b60b68c4e820b07f408241f1850e2b0a0c7c3a703fa0cda043c0d3181a2c4c214842100d6021c0f8818e805f083436c401784d200bc0b18073002d0aae0148d1e85532e1c11cc243210a058c11c9140854b16742cc8367033a21a20e1c1c3054707c48d642a1855e0dac12191fc853f3d9410442698e5209a214ec6d5041a01aa114cbbd059a373c11e4057845234b402b80aa853303a4073805284a71fcc12942979cf2082204cc2b71a26389c48589090b4a2fdc76c8bf3075e14b407080e701310a261c1844084d3084c36a42299a5a044a0ebc1d706121a8450341f98d321a5409b417f89f605fa0dac30f069106ce0cc8cc3069103de1a9812500e2005c7ad81f9056a0a8a07ac21b0f0d03ae35881368123086410e806a811b08a41128016810b07dc4944073824a0d3202bc3010125012e093804b0dba099c06b87b704e1012e04b826900be1b7402580ab0b0609a4039811901ee)))) (q (q (ReplayFast.packedGroup 6 0xaf424c83f9005909060148bd480b329ac02c803914d903a601488e70ea22a842b08aa7153e03a45284229874e0d2a098c131038e0e840a340e98052215415586791a8d002e00580e883bb002c11440b18016077204cc00b0131001e00380b083cb001c0f2400f800e003a067c00b019d08e600583ae83bf002c0ef423580161892021c0070085027e003809e814f002c053412f801604ba119c00b0acd08ae0058e4c833f002c0cf40f1801603c205bc00b016d088e00582cc843f001c21a421b80160a3210ac0070fc9084e00386c68153002c0544201800e0802107c00b09d907ee00590d283eb001c25441f1800e233a0f7c00b07e1069600381a483c7002c2c041d580163c820e9c0071fc107360058ffe8397001c81a41bf80163b8a0dbc00b18d9069e0058ee48343002c7aa410180160402070c00b01c10656005821e830b002c107418180163b620bbc00b17f505ce00584c482e3002c45b416d801638da0adc00b1b9d054e0058c40829b002c3c7414780161e42087c007021d04fe0038a6281af001c06b411d800e2a4208bc007149104460038a0e8207001c55b40fb800e2bca079c00715c103be0038b008197001c55240c7800e2b1a056c00715d5026e00586c2812f002c360408580161dc2037c007145901660038a7a8013018c004404b94da31f452a40258e1a001c5638a63141e080460b8cfa80130024012815c809315bc0af4025804a015c004815f0ade049a012c083001200d405c80ab024e002c02f815f0092242401288fd1cb2215409480cd01a218942b78113056e04040ee88b7047a196c13e4025800e002c06b81290b024284012812700c2033463e80d10226373c31281dd04790126003800b01ae04a45f98c210052160422d80a900c2049c09a8c7d02260adc43982b10cb6156a012c00b08b602a40bd400983aa00248f64015800e0052004c08300120102010c00b068d002600381d300261a845758aed0012296c5ad801900423dfc5034021800e002c575894f11ce23945f98bbd01c202a4474817b04520082004d1af000e2bac3a888e7005200245394021819a2afa009c2fd00ae004c3f5401980160d8c2d280cb05fd00460058b8f167e2ef414d82cd016e05ec11e8177149d002e00580078022001c4838024800f008400c8025000e01ba010c04b004a012401080c68093001c024805880970094003804b003201be09b86990d620a2a025c083004a012c0038059823200d402c8113019a021202cc059004a03bc00840598106001c0128019015a052a025c00700320162012c15f0033001c04b8025019a001c008804b003204640378113120e021600380f301a101be00380190232012c05c8025019a0344008806f010213a4042890701b60e2c095406f800e006408c864b000e004401282150156006419e80cd0f12241c0ba806f1cda018200cc02500223bbc066800702ea012c05c80d10032026c0894019804a0064025c025000e13ec06a869703d20202024c00702e50096003805f004a001c0244025804a15bc0084025800e025c003804b004a0464089812b019a03446a5890b17ee03340ba80d10066347404940f3817204ac1c580e501250096031804b004a001c01a8113019a05d406880b9013705340668007025603440f18bf70dc60182025c0110ade001c08980f300ae004408480350156017c0668235009604640b8833d00c61d94068809301ca0adc05c814f019221cc3a68f77032a22743ef816d073613040db82cf04ae026a079c0110f6e0a42052c4fb03050166010814a800f020c003402580221eac0124007800e085c07d801101e6001c05280fb0206044402c902a8223040c00380110ade03fa081c007042e001c07d810301fe003414b4103800e03ec27d812c81f7001c802406f802223ec08f8bff0501008637a80110436054c115811c800f01bc0038011004203be09f80b383920822010c0a500c6008c03780070166008412380050ea223945de80ad21ba344c06690ce815b004447d811f17fe08cc0a34059802223ec077811f12422ffc336402181660294031806f000e00441a180590ade00840de81990ac607ec15c819b06920c3c7bf825501d2239c472835706b20cd41cf839d1842382c5de8d3d174e3b8c139826b03461a542488aee80b301bc05980ad00210086008831b06de0e9c47d80ef10a60d048e7824f088200840f7811700b203ec49440b3814a018c037800702220064002891080330444008831b0032309c0e681530301006637a801104e20144059826502a608ac76381cd003210aa059c01117a60e041f1802f041a040c7588222815b01444a4831b03ea02ca037c007014a01bc673806300461d444728bbd171e056c05681850342437c2eb80cd21be09dc0e2839b03e10686008837f08f60a741ed834d249e047c8278bff04f50616008837f15ba069c143847b072a0d34163924f028e413c0a940ad82b6018c00380ad018d056e0528063004601bc673875111de22d44728b3f177a239c61080050342056c0c280cd0bae07620c2cd13030a2aca0adc0a500de056a0d0c06300de0294002802319ce1d444728b8f11ce308400380110dea06840a9822b023a033413b411d8472084c08e41a184ca086c1aa8414830f0114478406f800e004403780f386fe32f2037c20b000e) (q (ReplayFast.packedGroup 6 0x4c33a80350156035c0a5806104160ae40148855121200cc787823500fe06a4419881f0ade044c0cb803d02e2218a009c0050102004c0c140258dee083414f4013800a02ac01a801301720334012815d001a035c01c8267023200b4040864b01a204a406b82b7003224940b881b71382242447e85a30bc2177c09880e1026900b6002811901ae099c22a80b901a2020438b86570c2202ac0948093029e00b40bb889d11a22424071814705da068414287450086083c1b183611196369c02e4039800a02ac01a801301720334012806101020574006800f03f1009e10c8026801f003c04880271e7e01ac01bc193023e03640ab40278dee06b2012c0d1010204a406b82b900520d6c48480331e1e08d406f88fd1cb205c4167864d0c9e030c0294013800a020400381f8801f1be4150400d8012195c002812b006a035c00780b9019a03440ba800d002633fa006c0d101ae166c01a80ab001a11540674013800a035c2cd80ab01261d646318202801f003c0048005008a03540758009001e01140f4400f800a02040fc8005006a020438b80090cae04ac05580d7019a03440ba869719fe035400684fb017100362cd80f0800f001404080a5001100160418007000a045c00980050096001c004800501de045c33a820b0ade04fc15b800d018e003c0d281030ea2069c03b88e711ca30845de8b3f044602c403f8833043e08040d181ea801f0014003804500f500360028007027601ea002c00500ae091c2b78006800b003410b800d18ae0334006800f006e00ec47388e511de2fcc5de8b3f173a00140ec8235029e00043fb819f01620092002c03b11ce23bc5ce88e5177a0024002861103b223c45f980e1029e000422a809700721abc4f98a1d02720a6c411802700421c7201ccbf306c639047008084806f003400381870011009611e81391d7d003e02d8910801b03340068a4b147627d442588e5177a08d44778b9d171e2cfc4738bf3178e154c49580070012082c00286110ade28c4058815b01ca07cc0078a3707be00dc17581db0145003e058823502b6071c41087e301ca1154022804d1472042c1198020801b001c00480cd001e2844564884b11ce00a453e8c7d001a04b2007c0cd000e15bc0128063001d00960038005001215bc105861108aa01140a781330ea2239c47288ef17e62ef45ce80e10072011c09c80a903c6208c01380210e3a27dc0128a008073053c120825914d6419c01f402581620772007c16b0ea2239c5f980e111de2e744728bbd184204cc002861104161ab452889fd152a01d415b80c5027202a4411802700420432002c083000e001402b8039013e003c4c281d30ea223945de8b3f171e00940a6400f80720014003807b03ca003c4728bbd11ce3084088809f0012045c09f82b7008a30e4224813b02061c342df868700de072c05f8147035e3872002c083007203cc08b81111e8223945c78bbd000e0794172809f037e016406381d302a6086c2b78005016e0bb202cc039000e0024189804b8d5e01ba01cc083009600e402b82fd000e1abc130404b8072004c0034039819a261404f800700121d440258a3f147600e451c80451bd9012e06689850ea223bc5ce88e5167e2ef44738bf3000e027c000804b00b2296455e88e9033e08d411e813900c62ab202cc9850ea223bc5ce800111ca2cfc5de88e717e6002404f8059008a03840df8269014223bc45a88e5177a0714528821b052901664728b3f177a239c5f980f5013d012e003809f019a00244c2875111ce00a4025804f11e2011402c811b012e339207ac0a1014f295401c8a5280970b9463e8c47009629c4386848a814323a40cf80e1040e06fc11e91ab02f501ee35680ca800f03ec34a81e716220fd434a800714ba0adc0a880a1019a2b0407a807b02d217842ef80a70292237c377836103c206520a8c01902d90526050829b02d9029e47483a1121634cc41a8cdf0a521d4203dc2b701422b04504807b11ca2cfc5b0839502a1001e1fa8007001203d434a80a1074e05440668ac102d217842ef814903c206cc4738bf301c2029c0f1816d80c62ac20a4c48d1e7e0524114823f0411029e10580a1074e054456089530c2206740bd8825108a222c0c589490d5a009c2738a0903c201ec47688e511de230c5de8b9d014e04343a280c90dba315455841698012093c4a484fb15610546386908b1a9e082209cc0e10152078c0bd40f5833203d434a8a7503c2090207ac69514ea084c15c84f701e903a60d481f3104a1f9c09c8d16806717841cf817c800f001c1fa8083033206f404f80331a5a03a40a8875111ce23945f98bbd040e03840df869514ba23a40b691ab11bd00ce0418199036a027c06681bd00661d444728bbd0482002434a8ac11fbe29d4245803903aa1c340b48cf082a300242ab804709f62522074cb1101f6027c07485cb14e20aac52c40e980ae03a41208d7081d3027c02b80090aae15840a884fb01d229a20a8c151037633c4155424383aa1a547ef4169874e377c12181490dee0914214820d02d212ca0a4c14922dd03ee34a80fa824b3c4413680aa80e30d2c1eb8f3f024a1064038405991ce00a402c8a7084b329341208a3084a332dc102424f81da2efc0a64097884a107479f916f0452047c88c8070805b192c5e38e0b124a1ff43ac80970576) (ReplayFast.packedGroup 6 0x6f404f80230b3600ac3a882510b4e239c1aa86dd178e00e40d5802480770104003804707e900ae58b82fd009a001c0188047006e339c0248f67216a00aa019c007006200f40248073009a0274624402180022ef45408a4f151a27ec5418223046601dc0988307104202140108355010e0a9a014c007005200cc01d8145009a082201dc1c3041100ce10481fd00b500a6003802900ca00cc01d8078805f082402d824b02aa07b4017804700960f3a017c6f7005d021e05e807880ff00c4104824b13d237f411b838502c5006e00d82a28053001c27b8089049607f408282b3235a00a411040039fe6000a03dc087000501e60bc8002805700ac0014005800a030203aceb3000501ce7b6800280e32e5c001406d997a000a035c23b000501a60a1800280cf2ed4001406589fa000a02ecbc50005016e4e2800280b300141604057a0ae000a029cf7b00050136438800280973a740014049993e000a023c8c90005010e5898002807f1ffc001403d862a000a01dc0d3000500e61708002806f0b74001403386e6000a018c369000500a616b8002803f0724001401d839e000a00dc1c1000500361908002800f001c00683990006001c006801d178a001c006801d0032041a006c003000e0bf4031802902be004400381d70032001c00680111e920c24913400d80062f140204007800e01ec003800d023a000c07e804a801b001c35080ac800f001c00686ad14fd005e0b38002801b003400388f100230f34001400d82c2001e041800d000e2542005c0030dba07d43368425083a07440e4801f00d5001e0018007002e00340058bc50d3a059c3a888e5151a2ef41438a92800f00344a88003001a002c00b802d0d3a03340228c0d0dba059c3a888e711ca293c5e38bf3177a006c0978a930c2205cc00888e9000e00cc06e8a80805b000c10481fd03921a0c33d81b0802f00348f6401194ce00360418003002e003407e80cd042e002c0b7875111de2e7400088e5177a239c5f981d9122200cc357823501be2872007c003062a048a006c017001600b40b7875111ca0334007861123d601e43508011001900b6024800a802f000c00b800b008a022c0af40178006004c059866c8027057c03180030642000c10481c11d6d003e005816f0ea223bc5ce800111ca2ef40ac80130ea2239c00b800f15c62bb45328ab9042a22fa007c00f014e296200cc2270005005e4c2875111ca2cfc5de88e717e62b2455e8abf14aa22ec3798e350de221741cd822b02f605cc11e4013942228144fb8b311401002e0418b1701f603fc00b80410032002c10c8067002500660018d71019a005c308802d0082018c00c8f7b1979006601d88e711ca2f1c5f98bbd167e003400d80190066088c06f400b9ae200b4031800b07362c52016c00300820c54031802990e20822009c013041a00a459191088053023c112840f031100965a48002802f03346b889850ea223945de81cd0736005c0e281fa802f000c06689850ea223945de810f00820c5400b835d04862c8c009820d0daa349c7c990a3170612b47fa8188803703dc49f4019956231848a3401780060c54032837d23523fcc149401380d22c8c106824c8023296c503800f90962d04872400d800e2952004c5a506be0812003c39b057e2ef459f85e5045605cc0808120800b0b14001c003024e00140018a34800b0014001811c800b0034001800707e6002400286ad14fe01145408019126e020c54980cd1506025407688e711ca2fcc0708010801b000c1f98009000a1ab453f804515021abc50c8007188e2c7458f8431150602544fd803104aa036c8778b2d0b79001e001800507e6002415c82b714ce293c35786ad143229fc62381f7163a011458f8b2d05f610c40a78a8301b600c2002c0050006049a002cb170007001c0018057000a04942b78136800f020c00280810306001404980ab001a000c0928137019a001c05c814f006a004c32b805705ca115400b8061001e00b200bc08101a205dc38b812901ae0ae40148231113a24242d180b7028e037c13788fd10ee369c0b891db0ff9004e002815c801b020c00640038106001400180d5003603aa001c005007202e400d8137019a03440098009006a005c19e80250662046405580d7006e17842ef803d02260adc0ef8019000500f61d3804f007a07fc13c8b44807b025c1d38bcf00da01c201bc005019a034401c80b90036004c0048035002e0cf40128331023202ac09480d71a26389c48589090b4a168c6998bf301c238cc09a818d06aa206401e8113056e00dc11c81810a1a092407380af05d2059408a403d874e025c1148073124209e40c78e3f0ce500e6002801b026e004c00480450559006e00280cd01a200340098009006a005c19e80250662046406b8267015604a463e8113056e018c05c8019003603542a18185006e178400180b10742242c4848b651a662fdc0c08bf30472168c07082e280070adc09480d7047a000c09c811511fa240c0c081710ca60a64129401b81ae0adc05c80190416034432b86750c2204a422a8093029e032407280370bc2177c01c890b102634cc00d80e8807304c446286b4806f389c2d18098804b001401a80ab01ae052c03082ab0ade044a00bc0090026003401c8063004a3cfc00b80251e7e1be45918091006d00e600280cd01a2))) (q (q (ReplayFast.packedGroup 5 0x8d40ad8131006d004600a80010026003c01a811300c2004409b80cd01a20e5c0494017800a0004009804500d60aba009c0010026049a007c001024e003c00240158012000408c400d8012000c00082668013002400a800d0dee2c8c02582d0801b0054336801f0411002604180010032044c01a8061001204dc06680d1002e035403180b90a8606140068d3301f2024a00bc001000a00540048137008a02e40498017060a21d487285df1a66003200cc005005a00560af8009810600040048011024d00260b08001006a0004093800500fe0004002800b0006006408980cd01a2024c072845500be082c0308063016a02e40b7801511f2242c4848da717ee05c45f984c10a5e0ff443d80550011005600080d10172024c072805f0e361c640068d3317ee05c468680e305ea190a006c003000e23f4485815b01bd002e33a80058002049c04180010102060c0008081006a057400281190016044c0068061008e07e2006c0030c961c5c19c8eba800b0004040815d000a009c029806d03f100160008003000e04ac04080350e2e002c089800d0172166c06680d102ea3f2c67f800509d6335c4878da717ee04f437788b5123e2742006c00102fe0572005c00102ba020402e81f880130004001800700be00243798134800f0004094400381ae00060038001002a1abc356806f019608b400e80430036008a000c083001a00041cc8003004a005c3a888ef173a23944738bf3178e00bc01580cd0072076401481ef00420094000800d000600a44788209003e0842000c00d11e200ac012804f0006001c018800100ce0424131924f00e202ea000c00d004a000c015803319ce001c018802f019a076403f800b00720a6c0004039801a085a000c00d004a000c015803319ce005c0ca8007066200bc3a888e717e62f1c11988ef173a000402c825d03de23945c78bbd11da230c4788455044602dc3578a29142a04c4388803791121ae2005c007001a23c401286dd001609d4336402f8056003475f402b804a00340c38002804b057c006c00d003a010c00d8f95001a006c003801d045a010c011c4af00ae012c20e802303e20ad2011c007003a000c1168043095e015c03a81c300d1006e003801d000608b402184af00ae0114028807a801b47b4031801b001a008a00dc003000e006c1044023800e00c401f827f006d000e04180fb00c601f402083f5003a066c4a4803b000e008c015802f0b2e086410e804b00ae0ad400180bd004a30cc2058c3e805f001c00e802f0096015c001924f0e960d3404687a303122144337402f884a010a015c041000e0174017402380820fd400e80630336) (ReplayFast.packedGroup 2 0x26c328865307fa0a640b7852e800700240008003000e005400680170172004406680d1066200d419e8e331b0a3df4054814100b2095c12e80190d8a026c328801b121a230c3a284b71672139a00dc001001e044c01a80b1046a056c1b8847c803300240008015001a003c0898035067a0644705890d11a2)) (q (ReplayFast.packedGroup 1 0x1ac4004800d002a002c00080050022033406880170062003c0898035067a000c47e88ff11ee2fdc0c88bbd016208d40ad8da903720e5443f834b045e) (ReplayFast.packedGroup 0 0x20c00081270002004c0088047026e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2474030 : (runProg 6 (evenMask 217) (s2474030,get4 s2474030 0) p2474030).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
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
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z531 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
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
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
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
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z961 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z966 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1015 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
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
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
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
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1864 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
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
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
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
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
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
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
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
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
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
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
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
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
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
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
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
  intro h32 h45 h52 h56 h58 h59 h64 h76 h105 h113 h120 h122 h123 h125
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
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
  have u41 := (R u105 Z2064 105)
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u89 := (R u121 (R u105 Z2944 105) 121)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2474030 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3403,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z945,(R Z4022 u76 76),Z945,Z945⟩,(R u65 Z1673 65),Z2425⟩,⟨⟨(R u71 Z301 71),Z3656,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u7 Z1120 7),(R Z4091 u32 32),(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1883,(R (R (R Z2641 u113 113) u116 116) u123 123)⟩,⟨⟨Z531,Z3878,Z531,Z531⟩,⟨Z1378,Z4167,Z1378,Z1378⟩,(R u121 (R u105 Z2104 105) 121),Z2797⟩,⟨⟨Z735,(R Z3954 u32 32),Z735,Z735⟩,Z1522,(R Z2273 u76 76),(R (R Z3205 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3469,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z991,(R Z4039 u45 45),Z991,Z991⟩,Z1727,(R Z2459 u64 64)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3721,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u71 Z1156 71),Z4108,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u70 Z1938 70),(R u56 (R u52 Z2658 52) 56)⟩,⟨⟨Z618,Z3902,Z618,Z618⟩,Z1412,Z2154,Z2821⟩,⟨⟨(R u1 Z798 1),Z3970,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1552,Z2345,(R (R Z3260 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3531,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1037,Z4056,Z1037,Z1037⟩,Z1773,Z2487⟩,⟨⟨Z425,Z3775,Z425,Z425⟩,⟨(R u57 Z1231 57),Z4126,(R u57 Z1231 57),(R u57 Z1231 57)⟩,(R u7 Z1976 7),Z2721⟩,⟨⟨(R u6 Z653 6),Z3918,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1453,Z2224,(R u56 Z2862 56)⟩,⟨⟨Z873,Z3988,Z873,Z873⟩,Z1576,Z2369,(R Z3315 u120 120)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3591,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R u6 Z1076 6),Z4074,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1827,Z2551⟩,⟨⟨Z480,Z3841,Z480,Z480⟩,⟨(R (R Z1320 u89 89) u122 122),Z4145,(R (R Z1320 u89 89) u122 122),(R (R Z1320 u89 89) u122 122)⟩,Z2022,(R u56 Z2755 56)⟩,⟨⟨(R u7 Z695 7),Z3936,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1499,Z2240,(R u57 Z3110 57)⟩,⟨⟨Z905,Z4004,Z905,Z905⟩,Z1626,Z2401,Z3341⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3424,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z950,(R Z4026 u76 76),Z950,Z950⟩,(R u105 (R u65 Z1684 65) 105),Z2431⟩,⟨⟨(R u71 Z309 71),Z3689,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u7 Z1127 7),(R Z4095 u32 32),(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R Z1900 u69 69),(R (R Z2645 u116 116) u123 123)⟩,⟨⟨Z551,Z3882,Z551,Z551⟩,Z1385,(R u105 Z2112 105),(R Z2803 u120 120)⟩,⟨⟨(R Z760 u32 32),Z3958,(R Z760 u32 32),(R Z760 u32 32)⟩,Z1528,(R u105 Z2307 105),Z3211⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3489,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R Z1001 u116 116),Z4043,(R Z1001 u116 116),(R Z1001 u116 116)⟩,Z1736,Z2468⟩,⟨⟨(R u1 Z370 1),Z3754,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R Z1184 u32 32),Z4113,(R Z1184 u32 32),(R Z1184 u32 32)⟩,(R u70 Z1946 70),(R u52 Z2662 52)⟩,⟨⟨(R Z627 u69 69),Z3906,(R Z627 u69 69),(R Z627 u69 69)⟩,(R Z1422 u76 76),Z2177,Z2844⟩,⟨⟨(R u1 Z811 1),Z3976,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1562,(R Z2353 u45 45),Z3293⟩⟩,⟨⟨⟨Z161,Z3564,Z161,Z161⟩,⟨Z1045,Z4061,Z1045,Z1045⟩,Z1780,(R u57 Z2497 57)⟩,⟨⟨Z437,Z3803,Z437,Z437⟩,⟨Z1275,Z4131,Z1275,Z1275⟩,(R u71 Z1991 71),Z2725⟩,⟨⟨(R u70 Z668 70),(R Z3922 u45 45),(R u70 Z668 70),(R u70 Z668 70)⟩,Z1462,Z2228,(R u57 Z2925 57)⟩,⟨⟨Z880,Z3992,Z880,Z880⟩,Z1582,Z2376,Z3319⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3602,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R u70 Z1089 70),Z4078,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1834,Z2586⟩,⟨⟨Z493,Z3860,Z493,Z493⟩,⟨(R Z1345 u59 59),Z4150,(R Z1345 u59 59),(R Z1345 u59 59)⟩,Z2038,Z2762⟩,⟨⟨(R u7 Z703 7),Z3942,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1508,Z2250,(R u57 Z3123 57)⟩,⟨⟨Z919,Z4010,Z919,Z919⟩,Z1632,Z2410,Z3372⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3433,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u52 Z961 52),(R Z4031 u76 76),(R u52 Z961 52),(R u52 Z961 52)⟩,Z1704,Z2435⟩,⟨⟨(R u71 Z313 71),Z3708,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u71 Z1142 71),(R Z4100 u32 32),(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R u6 Z1915 6),(R u52 Z2650 52)⟩,⟨⟨(R Z601 u5 5),Z3886,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1395,(R (R Z2138 u41 41) u58 58),(R u56 Z2808 56)⟩,⟨⟨Z775,(R Z3962 u45 45),Z775,Z775⟩,Z1532,(R u105 Z2315 105),(R (R Z3233 u59 59) u64 64)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3501,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z1009,Z4048,Z1009,Z1009⟩,Z1746,Z2475⟩,⟨⟨(R u65 Z396 65),Z3759,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R Z1212 u120 120),Z4117,(R Z1212 u120 120),(R Z1212 u120 120)⟩,(R u70 Z1951 70),(R u56 (R u52 Z2666 52) 56)⟩,⟨⟨(R u6 Z638 6),Z3910,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1428,(R Z2195 u59 59),Z2849⟩,⟨⟨(R (R Z840 u89 89) u113 113),(R Z3980 u76 76),(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1566,Z2359,Z3300⟩⟩,⟨⟨⟨(R Z189 u76 76),Z3570,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R Z1054 u69 69),Z4065,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1794,(R u57 Z2505 57)⟩,⟨⟨Z457,Z3827,Z457,Z457⟩,⟨(R Z1293 u58 58),(R Z4135 u45 45),(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R u71 Z1999 71),Z2736⟩,⟨⟨(R u70 Z676 70),Z3926,(R u70 Z676 70),(R u70 Z676 70)⟩,(R (R Z1479 u89 89) u125 125),Z2232,(R (R (R Z3075 u58 58) u59 59) u64 64)⟩,⟨⟨Z889,Z3996,Z889,Z889⟩,Z1586,Z2381,Z3324⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3613,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R u70 Z1099 70),Z4082,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R Z1849 u116 116),(R (R Z2592 u113 113) u122 122)⟩,⟨⟨Z512,Z3864,Z512,Z512⟩,⟨Z1353,Z4155,Z1353,Z1353⟩,(R Z2060 u120 120),Z2770⟩,⟨⟨(R u71 Z720 71),Z3946,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1512,Z2255,(R (R Z3180 u58 58) u64 64)⟩,⟨⟨Z928,Z4014,Z928,Z928⟩,Z1637,Z2414,Z3378⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3441,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z978,(R Z4035 u32 32),Z978,Z978⟩,Z1720,Z2440⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3715,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u71 Z1150 71),(R Z4104 u45 45),(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R u6 Z1923 6),(R u56 (R u52 Z2654 52) 56)⟩,⟨⟨Z610,Z3898,Z610,Z610⟩,Z1405,(R Z2143 u58 58),(R u56 Z2814 56)⟩,⟨⟨(R Z790 u76 76),Z3966,(R Z790 u76 76),(R Z790 u76 76)⟩,Z1546,Z2340,Z3245⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3519,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1025 u5 5),Z4052,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1760,Z2483⟩,⟨⟨(R u105 (R u65 Z409 65) 105),Z3765,(R u105 (R u65 Z409 65) 105),(R u105 (R u65 Z409 65) 105)⟩,⟨(R u57 Z1223 57),Z4122,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R u7 Z1965 7),Z2704⟩,⟨⟨(R u6 Z647 6),(R Z3914 u32 32),(R u6 Z647 6),(R u6 Z647 6)⟩,Z1433,(R u105 Z2209 105),(R Z2855 u120 120)⟩,⟨⟨Z856,Z3984,Z856,Z856⟩,Z1571,Z2365,Z3309⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3578,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨(R u6 Z1067 6),Z4069,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1803,(R u52 Z2544 52)⟩,⟨⟨(R Z471 u76 76),Z3835,(R Z471 u76 76),(R Z471 u76 76)⟩,⟨Z1309,Z4140,Z1309,Z1309⟩,(R u71 Z2004 71),(R (R Z2751 u113 113) u125 125)⟩,⟨⟨Z686,Z3930,Z686,Z686⟩,Z1487,Z2236,(R (R Z3101 u122 122) u123 123)⟩,⟨⟨Z897,Z4000,Z897,Z897⟩,Z1619,Z2389,Z3333⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3641,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1105,Z4087,Z1105,Z1105⟩,Z1858,(R u52 Z2601 52)⟩,⟨⟨(R Z521 u76 76),Z3874,(R Z521 u76 76),(R Z521 u76 76)⟩,⟨(R Z1373 u123 123),Z4160,(R Z1373 u123 123),(R Z1373 u123 123)⟩,(R u121 (R u105 Z2096 105) 121),Z2786⟩,⟨⟨(R u71 Z727 71),Z3950,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1517,Z2263,Z3198⟩,⟨⟨Z935,(R Z4018 u76 76),Z935,Z935⟩,(R u1 Z1647 1),Z2419,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3410,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z947,(R (R Z4023 u45 45) u76 76),Z947,Z947⟩,(R u105 (R u65 Z1675 65) 105),Z2427⟩,⟨⟨(R u71 Z302 71),Z3661,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u7 Z1122 7),(R Z4092 u32 32),(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1886,(R (R (R Z2642 u113 113) u116 116) u123 123)⟩,⟨⟨Z533,Z3879,Z533,Z533⟩,Z1379,(R u121 (R u105 Z2106 105) 121),(R Z2800 u120 120)⟩,⟨⟨Z739,Z3955,Z739,Z739⟩,Z1523,(R u105 Z2303 105),(R (R Z3206 u122 122) u125 125)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3470,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z998,Z4040,Z998,Z998⟩,Z1730,(R Z2460 u64 64)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3722,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1158,Z4110,Z1158,Z1158⟩,(R u70 Z1940 70),(R u56 (R u52 Z2659 52) 56)⟩,⟨⟨Z619,(R Z3903 u76 76),Z619,Z619⟩,Z1414,Z2161,Z2823⟩,⟨⟨(R u1 Z802 1),Z3973,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1553,Z2346,(R Z3262 u123 123)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3545,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1039,Z4057,Z1039,Z1039⟩,Z1774,(R u57 Z2490 57)⟩,⟨⟨Z431,Z3780,Z431,Z431⟩,⟨(R u57 Z1232 57),Z4127,(R u57 Z1232 57),(R u57 Z1232 57)⟩,(R u7 Z1977 7),Z2722⟩,⟨⟨(R u70 Z661 70),Z3919,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1454,Z2225,(R u56 (R u52 Z2865 52) 56)⟩,⟨⟨Z875,(R Z3989 u32 32),Z875,Z875⟩,Z1578,Z2371,(R Z3316 u120 120)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3593,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R u6 Z1077 6),Z4075,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1829,(R u52 Z2554 52)⟩,⟨⟨Z481,Z3854,Z481,Z481⟩,⟨(R Z1321 u122 122),Z4146,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u56 Z2025 56),(R u56 Z2757 56)⟩,⟨⟨(R u7 Z697 7),Z3937,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1500,Z2241,(R u57 Z3112 57)⟩,⟨⟨Z907,Z4005,Z907,Z907⟩,Z1628,(R Z2404 u45 45),Z3351⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3425,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z951,(R Z4027 u76 76),Z951,Z951⟩,Z1693,Z2432⟩,⟨⟨(R u71 Z310 71),Z3690,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u7 Z1129 7),(R Z4096 u32 32),(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R Z1901 u69 69),(R (R Z2646 u113 113) u123 123)⟩,⟨⟨Z552,Z3883,Z552,Z552⟩,Z1389,Z2117,(R Z2805 u120 120)⟩,⟨⟨(R Z763 u32 32),Z3959,(R Z763 u32 32),(R Z763 u32 32)⟩,Z1529,(R u105 Z2309 105),Z3227⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3491,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R Z1002 u116 116),Z4045,(R Z1002 u116 116),(R Z1002 u116 116)⟩,Z1741,Z2469⟩,⟨⟨(R u1 Z373 1),Z3756,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1191,(R Z4114 u45 45),Z1191,Z1191⟩,(R u70 Z1947 70),(R u52 Z2663 52)⟩,⟨⟨(R Z628 u69 69),Z3907,(R Z628 u69 69),(R Z628 u69 69)⟩,(R Z1425 u76 76),(R (R Z2191 u41 41) u59 59),Z2845⟩,⟨⟨(R u65 Z821 65),Z3977,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1563,Z2356,Z3294⟩⟩,⟨⟨⟨Z163,Z3566,Z163,Z163⟩,⟨Z1048,Z4062,Z1048,Z1048⟩,Z1784,(R u57 Z2499 57)⟩,⟨⟨Z440,Z3805,Z440,Z440⟩,⟨Z1286,(R Z4132 u45 45),Z1286,Z1286⟩,(R u71 Z1993 71),Z2726⟩,⟨⟨(R u70 Z670 70),Z3923,(R u70 Z670 70),(R u70 Z670 70)⟩,(R (R Z1476 u89 89) u125 125),Z2229,(R u57 Z2927 57)⟩,⟨⟨Z882,Z3993,Z882,Z882⟩,Z1583,Z2377,Z3320⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3606,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R u70 Z1091 70),Z4079,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1836,(R (R (R Z2588 u113 113) u116 116) u122 122)⟩,⟨⟨Z495,Z3861,Z495,Z495⟩,⟨(R Z1346 u59 59),Z4151,(R Z1346 u59 59),(R Z1346 u59 59)⟩,Z2039,(R u56 Z2764 56)⟩,⟨⟨(R u7 Z704 7),(R Z3943 u76 76),(R u7 Z704 7),(R u7 Z704 7)⟩,Z1509,Z2251,Z3158⟩,⟨⟨Z921,Z4011,Z921,Z921⟩,Z1634,Z2411,Z3373⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3434,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u52 Z964 52),Z4032,(R u52 Z964 52),(R u52 Z964 52)⟩,Z1707,Z2436⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3710,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u71 Z1144 71),(R Z4101 u32 32),(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R u6 Z1918 6),(R u52 Z2651 52)⟩,⟨⟨(R (R Z602 u5 5) u45 45),Z3895,(R (R Z602 u5 5) u45 45),(R (R Z602 u5 5) u45 45)⟩,(R Z1400 u32 32),(R (R Z2140 u41 41) u58 58),(R u56 Z2809 56)⟩,⟨⟨Z781,Z3963,Z781,Z781⟩,Z1533,(R u105 Z2320 105),(R (R Z3234 u59 59) u64 64)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3505,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z1013,Z4049,Z1013,Z1013⟩,Z1748,Z2477⟩,⟨⟨(R u65 Z399 65),Z3760,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R Z1213 u120 120),Z4118,(R Z1213 u120 120),(R Z1213 u120 120)⟩,Z1952,(R u52 Z2667 52)⟩,⟨⟨(R u6 Z641 6),Z3911,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1429,(R (R Z2196 u41 41) u59 59),Z2850⟩,⟨⟨Z845,Z3981,Z845,Z845⟩,Z1567,Z2360,Z3302⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3572,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z1057,Z4066,Z1057,Z1057⟩,Z1798,(R u57 Z2506 57)⟩,⟨⟨Z466,Z3829,Z466,Z466⟩,⟨(R Z1294 u58 58),(R Z4137 u45 45),(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R u71 Z2000 71),Z2742⟩,⟨⟨(R u70 Z677 70),Z3927,(R u70 Z677 70),(R u70 Z677 70)⟩,(R (R Z1480 u89 89) u125 125),Z2233,Z3097⟩,⟨⟨Z892,(R Z3997 u45 45),Z892,Z892⟩,Z1614,Z2382,Z3327⟩⟩,⟨⟨⟨(R u7 Z292 7),Z3620,(R u7 Z292 7),(R u7 Z292 7)⟩,⟨(R u70 Z1100 70),Z4083,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R Z1850 u116 116),(R (R Z2593 u116 116) u122 122)⟩,⟨⟨Z513,Z3866,Z513,Z513⟩,⟨(R (R Z1370 u89 89) u123 123),Z4156,(R (R Z1370 u89 89) u123 123),(R (R Z1370 u89 89) u123 123)⟩,(R Z2061 u120 120),Z2771⟩,⟨⟨(R u71 Z721 71),Z3947,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1513,Z2257,(R (R Z3181 u58 58) u64 64)⟩,⟨⟨Z929,(R Z4015 u76 76),Z929,Z929⟩,Z1638,Z2415,Z3380⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3443,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z979,Z4036,Z979,Z979⟩,Z1721,Z2446⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3716,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u71 Z1152 71),Z4105,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R u6 Z1924 6),(R u52 Z2655 52)⟩,⟨⟨Z612,Z3899,Z612,Z612⟩,Z1406,(R u105 Z2145 105),(R u56 Z2815 56)⟩,⟨⟨(R Z791 u76 76),Z3967,(R Z791 u76 76),(R Z791 u76 76)⟩,Z1547,Z2341,Z3246⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3521,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1027 u5 5),Z4053,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1763,Z2484⟩,⟨⟨(R u105 (R u65 Z412 65) 105),Z3767,(R u105 (R u65 Z412 65) 105),(R u105 (R u65 Z412 65) 105)⟩,⟨(R u57 Z1225 57),(R Z4123 u45 45),(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R u7 Z1967 7),Z2707⟩,⟨⟨(R u6 Z648 6),Z3915,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1440,Z2214,(R Z2856 u120 120)⟩,⟨⟨Z860,Z3985,Z860,Z860⟩,Z1572,Z2366,(R Z3311 u120 120)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3579,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R u6 Z1069 6),Z4070,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R u52 Z1811 52),(R u52 Z2545 52)⟩,⟨⟨Z474,Z3837,Z474,Z474⟩,⟨(R (R Z1317 u89 89) u122 122),Z4141,(R (R Z1317 u89 89) u122 122),(R (R Z1317 u89 89) u122 122)⟩,Z2011,(R (R Z2752 u113 113) u125 125)⟩,⟨⟨(R u7 Z688 7),Z3933,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1488,Z2237,(R (R (R Z3102 u116 116) u122 122) u123 123)⟩,⟨⟨Z898,Z4001,Z898,Z898⟩,Z1620,Z2390,Z3335⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3642,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1110,Z4088,Z1110,Z1110⟩,Z1864,(R u52 Z2604 52)⟩,⟨⟨(R Z522 u76 76),Z3875,(R Z522 u76 76),(R Z522 u76 76)⟩,⟨(R (R Z1374 u89 89) u123 123),Z4161,(R (R Z1374 u89 89) u123 123),(R (R Z1374 u89 89) u123 123)⟩,(R u121 (R u105 Z2098 105) 121),Z2787⟩,⟨⟨(R u71 Z729 71),Z3951,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1518,Z2266,Z3199⟩,⟨⟨Z937,(R (R Z4019 u32 32) u76 76),Z937,Z937⟩,(R u1 Z1650 1),Z2420,Z3386⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3415,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z948,(R Z4024 u76 76),Z948,Z948⟩,(R u65 Z1679 65),Z2429⟩,⟨⟨(R u71 Z303 71),Z3663,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u7 Z1124 7),(R (R Z4093 u32 32) u45 45),(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1892,(R (R Z2643 u113 113) u116 116)⟩,⟨⟨Z534,Z3880,Z534,Z534⟩,Z1383,(R u121 (R u105 Z2107 105) 121),(R Z2801 u120 120)⟩,⟨⟨Z746,Z3956,Z746,Z746⟩,Z1525,Z2304,(R (R Z3207 u122 122) u125 125)⟩⟩,⟨⟨⟨Z35,Z3472,Z35,Z35⟩,⟨(R Z999 u116 116),Z4041,(R Z999 u116 116),(R Z999 u116 116)⟩,Z1731,(R Z2461 u64 64)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3724,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1163,Z4111,Z1163,Z1163⟩,(R u70 Z1941 70),(R u56 (R u52 Z2660 52) 56)⟩,⟨⟨Z622,(R Z3904 u76 76),Z622,Z622⟩,Z1416,(R Z2169 u122 122),Z2824⟩,⟨⟨(R u1 Z804 1),Z3974,(R u1 Z804 1),(R u1 Z804 1)⟩,(R Z1555 u32 32),Z2348,(R (R Z3263 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3546,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1041,Z4058,Z1041,Z1041⟩,Z1775,(R u57 Z2493 57)⟩,⟨⟨Z433,Z3793,Z433,Z433⟩,⟨Z1269,Z4129,Z1269,Z1269⟩,(R u7 Z1978 7),Z2723⟩,⟨⟨(R u70 Z664 70),Z3920,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1456,Z2226,(R (R u56 Z2883 56) u64 64)⟩,⟨⟨Z876,(R Z3990 u32 32),Z876,Z876⟩,Z1579,Z2372,Z3317⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3595,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1079,Z4076,Z1079,Z1079⟩,Z1830,(R u52 Z2557 52)⟩,⟨⟨Z484,Z3858,Z484,Z484⟩,⟨Z1322,Z4147,Z1322,Z1322⟩,(R u56 Z2028 56),Z2758⟩,⟨⟨(R u7 Z700 7),Z3938,(R u7 Z700 7),(R u7 Z700 7)⟩,(R Z1502 u32 32),Z2242,(R u57 Z3116 57)⟩,⟨⟨Z913,Z4006,Z913,Z913⟩,Z1629,(R Z2406 u45 45),Z3352⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3427,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z954,(R Z4029 u76 76),Z954,Z954⟩,Z1698,Z2433⟩,⟨⟨(R u71 Z311 71),Z3696,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u7 Z1130 7),(R Z4097 u32 32),(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1905,(R u56 (R u52 Z2648 52) 56)⟩,⟨⟨Z553,Z3884,Z553,Z553⟩,Z1390,Z2130,Z2806⟩,⟨⟨Z768,Z3960,Z768,Z768⟩,Z1530,Z2311,Z3231⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3495,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R Z1003 u116 116),Z4046,(R Z1003 u116 116),(R Z1003 u116 116)⟩,Z1743,Z2471⟩,⟨⟨(R u1 Z379 1),Z3757,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1194,Z4115,Z1194,Z1194⟩,(R u70 Z1949 70),(R u56 (R u52 Z2664 52) 56)⟩,⟨⟨Z633,Z3908,Z633,Z633⟩,(R Z1426 u76 76),(R (R Z2193 u41 41) u59 59),Z2846⟩,⟨⟨(R u65 Z824 65),Z3978,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1564,Z2357,Z3296⟩⟩,⟨⟨⟨Z164,Z3568,Z164,Z164⟩,⟨(R Z1051 u69 69),Z4063,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1786,(R u57 Z2502 57)⟩,⟨⟨Z443,Z3806,Z443,Z443⟩,⟨(R Z1291 u58 58),(R Z4133 u45 45),(R Z1291 u58 58),(R Z1291 u58 58)⟩,(R u71 Z1994 71),Z2729⟩,⟨⟨(R u70 Z673 70),Z3924,(R u70 Z673 70),(R u70 Z673 70)⟩,(R (R Z1477 u89 89) u125 125),Z2230,(R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59)⟩,⟨⟨Z884,Z3994,Z884,Z884⟩,Z1584,Z2378,Z3321⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3610,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R u70 Z1093 70),Z4080,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R Z1846 u116 116),(R (R (R Z2589 u113 113) u116 116) u122 122)⟩,⟨⟨Z496,Z3862,Z496,Z496⟩,⟨(R Z1347 u59 59),Z4152,(R Z1347 u59 59),(R Z1347 u59 59)⟩,Z2042,(R u56 Z2767 56)⟩,⟨⟨(R u7 Z706 7),(R Z3944 u76 76),(R u7 Z706 7),(R u7 Z706 7)⟩,Z1510,Z2252,Z3178⟩,⟨⟨Z925,Z4012,Z925,Z925⟩,Z1635,Z2412,Z3375⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3437,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u52 Z966 52),Z4033,(R u52 Z966 52),(R u52 Z966 52)⟩,Z1710,Z2437⟩,⟨⟨Z315,Z3712,Z315,Z315⟩,⟨(R u71 Z1146 71),Z4102,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R u6 Z1920 6),(R u56 (R u52 Z2652 52) 56)⟩,⟨⟨(R (R Z604 u5 5) u45 45),Z3896,(R (R Z604 u5 5) u45 45),(R (R Z604 u5 5) u45 45)⟩,Z1402,(R (R Z2141 u41 41) u58 58),(R u56 Z2810 56)⟩,⟨⟨(R Z786 u76 76),Z3964,(R Z786 u76 76),(R Z786 u76 76)⟩,Z1534,(R Z2326 u125 125),(R (R Z3236 u59 59) u64 64)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3512,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z1015,(R Z4050 u32 32),Z1015,Z1015⟩,Z1751,Z2481⟩,⟨⟨(R u105 (R u65 Z403 65) 105),Z3762,(R u105 (R u65 Z403 65) 105),(R u105 (R u65 Z403 65) 105)⟩,⟨(R Z1215 u120 120),Z4120,(R Z1215 u120 120),(R Z1215 u120 120)⟩,Z1958,(R u52 Z2671 52)⟩,⟨⟨(R u6 Z642 6),Z3912,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1430,(R u105 Z2198 105),(R Z2853 u120 120)⟩,⟨⟨Z847,Z3982,Z847,Z847⟩,Z1569,Z2361,Z3303⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3574,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R u6 Z1063 6),Z4067,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1799,Z2511⟩,⟨⟨(R Z468 u76 76),Z3830,(R Z468 u76 76),(R Z468 u76 76)⟩,⟨(R Z1295 u58 58),(R Z4138 u45 45),(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R u71 Z2002 71),(R (R Z2747 u113 113) u125 125)⟩,⟨⟨(R u70 Z679 70),Z3928,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1481,Z2234,(R (R (R Z3099 u116 116) u122 122) u123 123)⟩,⟨⟨Z894,(R Z3998 u45 45),Z894,Z894⟩,Z1617,Z2387,Z3328⟩⟩,⟨⟨⟨(R u7 Z293 7),Z3632,(R u7 Z293 7),(R u7 Z293 7)⟩,⟨(R u70 Z1102 70),Z4084,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R Z1851 u116 116),Z2594⟩,⟨⟨Z516,Z3868,Z516,Z516⟩,⟨(R (R Z1371 u89 89) u123 123),Z4157,(R (R Z1371 u89 89) u123 123),(R (R Z1371 u89 89) u123 123)⟩,(R Z2062 u120 120),Z2784⟩,⟨⟨(R u71 Z723 71),Z3948,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1514,Z2260,(R Z3183 u58 58)⟩,⟨⟨Z931,(R Z4016 u76 76),Z931,Z931⟩,Z1639,Z2416,Z3382⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3445,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z980,Z4037,Z980,Z980⟩,Z1722,(R Z2456 u64 64)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3718,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u71 Z1153 71),Z4106,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u6 Z1925 6),(R u52 Z2656 52)⟩,⟨⟨Z613,Z3900,Z613,Z613⟩,Z1408,(R u105 Z2147 105),Z2817⟩,⟨⟨Z792,Z3968,Z792,Z792⟩,Z1549,Z2342,(R (R Z3258 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3522,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1032,(R Z4054 u45 45),Z1032,Z1032⟩,Z1769,Z2485⟩,⟨⟨Z421,Z3769,Z421,Z421⟩,⟨(R u57 Z1226 57),Z4124,(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R u7 Z1968 7),Z2712⟩,⟨⟨(R u6 Z650 6),Z3916,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1450,(R Z2221 u123 123),(R Z2857 u120 120)⟩,⟨⟨Z863,Z3986,Z863,Z863⟩,Z1573,Z2367,(R Z3312 u120 120)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3581,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R u6 Z1071 6),Z4071,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1821,Z2547⟩,⟨⟨Z477,Z3839,Z477,Z477⟩,⟨(R (R Z1318 u89 89) u122 122),Z4142,(R (R Z1318 u89 89) u122 122),(R (R Z1318 u89 89) u122 122)⟩,Z2016,Z2753⟩,⟨⟨(R u7 Z691 7),Z3934,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1490,Z2238,(R (R Z3104 u116 116) u122 122)⟩,⟨⟨Z900,Z4002,Z900,Z900⟩,Z1622,Z2392,Z3337⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3645,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R u7 Z1113 7),Z4089,(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R (R Z1874 u5 5) u45 45),Z2610⟩,⟨⟨(R Z524 u76 76),Z3876,(R Z524 u76 76),(R Z524 u76 76)⟩,⟨Z1375,Z4165,Z1375,Z1375⟩,(R u121 (R u105 Z2100 105) 121),Z2788⟩,⟨⟨(R u71 Z730 71),Z3952,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1519,(R Z2271 u76 76),Z3200⟩,⟨⟨Z939,(R Z4020 u76 76),Z939,Z939⟩,(R u1 Z1656 1),Z2422,Z3388⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3417,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z949,(R Z4025 u76 76),Z949,Z949⟩,(R u105 (R u65 Z1681 65) 105),Z2430⟩,⟨⟨(R u71 Z308 71),Z3670,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u7 Z1126 7),(R Z4094 u32 32),(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1895,(R (R (R Z2644 u113 113) u116 116) u123 123)⟩,⟨⟨Z550,Z3881,Z550,Z550⟩,Z1384,(R u121 (R u105 Z2109 105) 121),(R Z2802 u120 120)⟩,⟨⟨Z752,Z3957,Z752,Z752⟩,Z1526,Z2306,(R (R Z3209 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3488,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R Z1000 u116 116),Z4042,(R Z1000 u116 116),(R Z1000 u116 116)⟩,Z1733,Z2464⟩,⟨⟨Z368,Z3746,Z368,Z368⟩,⟨(R u56 Z1176 56),Z4112,(R u56 Z1176 56),(R u56 Z1176 56)⟩,(R u70 Z1944 70),(R u52 Z2661 52)⟩,⟨⟨Z625,Z3905,Z625,Z625⟩,Z1419,Z2170,Z2843⟩,⟨⟨(R u1 Z808 1),Z3975,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1561,(R Z2351 u45 45),Z3291⟩⟩,⟨⟨⟨Z141,Z3563,Z141,Z141⟩,⟨Z1043,Z4060,Z1043,Z1043⟩,Z1778,(R u57 Z2496 57)⟩,⟨⟨Z434,Z3801,Z434,Z434⟩,⟨Z1272,Z4130,Z1272,Z1272⟩,(R u71 Z1988 71),Z2724⟩,⟨⟨(R u70 Z667 70),(R Z3921 u45 45),(R u70 Z667 70),(R u70 Z667 70)⟩,Z1457,Z2227,(R u57 Z2923 57)⟩,⟨⟨Z878,Z3991,Z878,Z878⟩,Z1581,Z2374,Z3318⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3596,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R u70 Z1086 70),(R Z4077 u32 32),(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1832,(R Z2566 u58 58)⟩,⟨⟨Z490,Z3859,Z490,Z490⟩,⟨(R Z1344 u59 59),Z4148,(R Z1344 u59 59),(R Z1344 u59 59)⟩,Z2033,Z2761⟩,⟨⟨(R u7 Z701 7),Z3940,(R u7 Z701 7),(R u7 Z701 7)⟩,(R Z1505 u32 32),Z2243,(R u57 Z3118 57)⟩,⟨⟨Z916,Z4009,Z916,Z916⟩,Z1631,Z2409,Z3353⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3432,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u52 Z955 52),(R Z4030 u76 76),(R u52 Z955 52),(R u52 Z955 52)⟩,Z1701,Z2434⟩,⟨⟨(R u71 Z312 71),Z3707,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u71 Z1139 71),(R Z4099 u32 32),(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R u6 Z1912 6),(R u52 Z2649 52)⟩,⟨⟨Z580,Z3885,Z580,Z580⟩,Z1391,Z2135,(R u56 Z2807 56)⟩,⟨⟨Z769,(R Z3961 u45 45),Z769,Z769⟩,Z1531,(R u105 Z2313 105),(R (R Z3232 u59 59) u64 64)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3500,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z1004,Z4047,Z1004,Z1004⟩,Z1744,Z2473⟩,⟨⟨(R Z391 u41 41),Z3758,(R Z391 u41 41),(R Z391 u41 41)⟩,⟨Z1200,Z4116,Z1200,Z1200⟩,(R u70 Z1950 70),(R u56 (R u52 Z2665 52) 56)⟩,⟨⟨(R u6 Z635 6),Z3909,(R u6 Z635 6),(R u6 Z635 6)⟩,(R Z1427 u76 76),(R (R Z2194 u41 41) u59 59),Z2847⟩,⟨⟨(R u65 Z830 65),(R Z3979 u76 76),(R u65 Z830 65),(R u65 Z830 65)⟩,Z1565,Z2358,Z3297⟩⟩,⟨⟨⟨(R Z188 u76 76),Z3569,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R Z1053 u69 69),(R Z4064 u32 32),(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1789,(R u57 Z2503 57)⟩,⟨⟨Z453,Z3823,Z453,Z453⟩,⟨(R Z1292 u58 58),(R Z4134 u45 45),(R Z1292 u58 58),(R Z1292 u58 58)⟩,(R u71 Z1997 71),Z2730⟩,⟨⟨(R u70 Z674 70),Z3925,(R u70 Z674 70),(R u70 Z674 70)⟩,(R Z1478 u125 125),Z2231,Z3052⟩,⟨⟨Z886,Z3995,Z886,Z886⟩,Z1585,Z2379,Z3323⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3611,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R u70 Z1095 70),(R Z4081 u45 45),(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R Z1848 u116 116),(R (R (R Z2591 u113 113) u116 116) u122 122)⟩,⟨⟨Z500,Z3863,Z500,Z500⟩,⟨(R Z1348 u59 59),Z4153,(R Z1348 u59 59),(R Z1348 u59 59)⟩,Z2048,(R u56 Z2768 56)⟩,⟨⟨(R u71 Z714 71),Z3945,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1511,Z2254,(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z926,Z4013,Z926,Z926⟩,Z1636,Z2413,Z3376⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3439,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z972,Z4034,Z972,Z972⟩,Z1716,Z2439⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3713,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u71 Z1148 71),Z4103,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R u6 Z1921 6),(R u56 (R u52 Z2653 52) 56)⟩,⟨⟨Z609,Z3897,Z609,Z609⟩,Z1403,(R (R Z2142 u41 41) u58 58),(R u56 Z2811 56)⟩,⟨⟨(R Z787 u76 76),Z3965,(R Z787 u76 76),(R Z787 u76 76)⟩,Z1545,Z2329,(R Z3237 u59 59)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3517,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1019,Z4051,Z1019,Z1019⟩,Z1754,Z2482⟩,⟨⟨(R u65 Z405 65),Z3763,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u57 Z1220 57),Z4121,(R u57 Z1220 57),(R u57 Z1220 57)⟩,(R u7 Z1962 7),Z2701⟩,⟨⟨(R u6 Z644 6),(R Z3913 u32 32),(R u6 Z644 6),(R u6 Z644 6)⟩,Z1431,Z2201,(R Z2854 u120 120)⟩,⟨⟨Z854,Z3983,Z854,Z854⟩,Z1570,Z2363,Z3306⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3575,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R u6 Z1065 6),(R Z4068 u45 45),(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1800,Z2541⟩,⟨⟨(R Z469 u76 76),Z3833,(R Z469 u76 76),(R Z469 u76 76)⟩,⟨Z1306,(R Z4139 u45 45),Z1306,Z1306⟩,(R u71 Z2003 71),(R (R Z2748 u113 113) u125 125)⟩,⟨⟨Z682,Z3929,Z682,Z682⟩,Z1486,Z2235,(R (R (R Z3100 u116 116) u122 122) u123 123)⟩,⟨⟨Z896,Z3999,Z896,Z896⟩,Z1618,Z2388,Z3331⟩⟩,⟨⟨⟨(R u7 Z294 7),Z3633,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨(R u70 Z1103 70),Z4085,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1852,(R u52 Z2595 52)⟩,⟨⟨Z519,Z3873,Z519,Z519⟩,⟨(R (R Z1372 u89 89) u123 123),Z4159,(R (R Z1372 u89 89) u123 123),(R (R Z1372 u89 89) u123 123)⟩,(R u121 (R u105 Z2093 105) 121),Z2785⟩,⟨⟨(R u71 Z726 71),Z3949,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1516,Z2261,(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z933,(R Z4017 u76 76),Z933,Z933⟩,(R u1 Z1644 1),Z2418,Z3384⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3446,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z982,Z4038,Z982,Z982⟩,Z1725,(R Z2458 u64 64)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3719,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u71 Z1155 71),Z4107,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u70 Z1935 70),(R u52 Z2657 52)⟩,⟨⟨Z616,Z3901,Z616,Z616⟩,Z1410,(R u105 Z2150 105),Z2820⟩,⟨⟨(R u1 Z795 1),Z3969,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1550,Z2343,(R (R Z3259 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3524,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1035,Z4055,Z1035,Z1035⟩,Z1772,Z2486⟩,⟨⟨Z424,Z3773,Z424,Z424⟩,⟨(R u57 Z1229 57),Z4125,(R u57 Z1229 57),(R u57 Z1229 57)⟩,(R u7 Z1973 7),Z2713⟩,⟨⟨(R u6 Z651 6),Z3917,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1451,Z2223,(R u56 (R u52 Z2860 52) 56)⟩,⟨⟨Z868,Z3987,Z868,Z868⟩,Z1575,Z2368,(R Z3314 u120 120)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3589,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R u6 Z1074 6),Z4072,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1826,Z2548⟩,⟨⟨Z478,Z3840,Z478,Z478⟩,⟨(R (R Z1319 u89 89) u122 122),Z4144,(R (R Z1319 u89 89) u122 122),(R (R Z1319 u89 89) u122 122)⟩,(R u56 Z2019 56),(R u56 Z2754 56)⟩,⟨⟨(R u7 Z694 7),Z3935,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1491,Z2239,(R u57 Z3106 57)⟩,⟨⟨Z903,Z4003,Z903,Z903⟩,Z1625,Z2399,Z3339⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3651,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u7 Z1118 7),(R Z4090 u32 32),(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1880,Z2639⟩,⟨⟨Z528,Z3877,Z528,Z528⟩,⟨Z1377,Z4166,Z1377,Z1377⟩,(R u121 (R u105 Z2102 105) 121),Z2796⟩,⟨⟨(R u71 Z732 71),(R Z3953 u32 32),(R u71 Z732 71),(R u71 Z732 71)⟩,Z1520,(R Z2272 u76 76),Z3204⟩,⟨⟨Z942,(R Z4021 u76 76),Z942,Z942⟩,(R u65 Z1670 65),Z2424,Z3390⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2474030 ok2474030)
