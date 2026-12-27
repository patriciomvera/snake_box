import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1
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
private def s2176902 : Store4 := (node (node (node (node (node (node (lf 548899) (lf 125358956118106) (lf 548899) (lf 548899)) (lf 16040452263) (lf 122610379350171) (lf 3211529)) (node (lf 663569) (lf 8120639529) (lf 15369789635) (lf 3457383)) (node (lf 120409073885339) (lf 1441185969377509408) (lf 15906463915) (lf 12482723847)) (node (lf 99517413499043) (lf 14832738501) (lf 9445818464107210014928) (lf 10201579544))) (node (node (node (lf 1122437) (lf 15301853284) (lf 1122437) (lf 1122437)) (lf 12282388627) (lf 68725718556749) (lf 3227943)) (node (lf 46732801155093) (lf 103916399583387) (lf 128108474179749) (lf 3539321)) (node (lf 14832378013) (lf 11953868503918561476612) (lf 16980517101) (lf 16643981319)) (node (lf 100617059360931) (lf 16040714443) (lf 136356019617974) (lf 116560312827956))) (node (node (lf 368657) (lf 846776247694688404) (lf 139103053717709) (lf 3522871)) (node (lf 1237015) (lf 8389107765) (lf 135805324288167) (lf 12080685108)) (node (lf 14966579355) (lf 15503777987) (lf 1957999) (lf 14227767313)) (node (lf 12550774955) (lf 14295916691) (lf 1040443) (lf 131953610063926))) (node (node (lf 647215) (lf 9076626847213796245654) (lf 123160269275294) (lf 3391829)) (node (lf 2214797333) (lf 8523341883) (lf 62129454227497) (lf 16643981317)) (node (lf 11208532131) (lf 120410416439491) (lf 1974385) (lf 16912449553)) (node (lf 12684992677) (lf 6376054855) (lf 141303956250849) (lf 123159530176596)))) (node (node (node (node (lf 1597573) (lf 138553095848026) (lf 1597573) (lf 1597573)) (lf 7583703087) (lf 122610245066955) (lf 3244301)) (node (lf 1712273) (lf 136901614297269) (lf 15504007331) (lf 3285391)) (node (lf 120409073868947) (lf 1450199766641705027) (lf 130857723248842) (lf 704519)) (node (lf 810742502000967812) (lf 5436465223) (lf 9445818464106941382832) (lf 14227767336))) (node (node (node (lf 73735) (lf 15436071014) (lf 73735) (lf 73735)) (lf 1387141674337476644) (lf 139103322218715) (lf 3457321)) (node (lf 117108257235091) (lf 102816351084699) (lf 1044961022799544484) (lf 3416479)) (node (lf 8117414157133615939732) (lf 125907840311491) (lf 15906676941) (lf 1032199)) (node (lf 1035923583015338118) (lf 1712209) (lf 141303956299961) (lf 125356405981236))) (node (node (lf 1286289) (lf 1396149973103861782) (lf 9298167940976408625308) (lf 3375425)) (node (lf 47832447049751) (lf 139100906021045) (lf 9076870068535266394278) (lf 14227767301)) (node (lf 8191210140627843104918) (lf 14027382981) (lf 69826572574799) (lf 14630469649)) (node (lf 12550758563) (lf 1744981) (lf 141304224653533) (lf 116560715481146))) (node (node (lf 1695889) (lf 3825655861) (lf 6510223393) (lf 3162463)) (node (lf 101715094462601) (lf 8523341871) (lf 136904835916005) (lf 1032197)) (node (lf 11476983971) (lf 5436448837) (lf 13577312605488510992432) (lf 10200875032)) (node (lf 1433647) (lf 6510272597) (lf 141303889133792) (lf 136353669906516)))) (node (node (node (node (lf 1335443) (lf 131956428636256) (lf 1335443) (lf 1335443)) (lf 97318457409680) (lf 999920078253867210) (lf 3211535)) (node (lf 12013707411) (lf 136351858475160) (lf 59930162274341) (lf 3457393)) (node (lf 4093911069) (lf 15235326147) (lf 130857051963562) (lf 15033171975)) (node (lf 1368103) (lf 7449731143) (lf 2023603) (lf 15301640232))) (node (node (node (lf 1122439) (lf 138555109113976) (lf 1122439) (lf 1122439)) (lf 103916265447603) (lf 121510733455517) (lf 3424565)) (node (lf 99516339658901) (lf 846779546229620890) (lf 1612349146718330950) (lf 3441023)) (node (lf 6375596059) (lf 15369674949) (lf 139104396091621) (lf 327697)) (node (lf 89462576903014139050622984) (lf 15101206735) (lf 1153058410315186360) (lf 138550545711156))) (node (node (lf 1417373) (lf 105015777091751) (lf 69825498701911) (lf 3522881)) (node (lf 100615985504407) (lf 139100905971869) (lf 1908841) (lf 14630469637)) (node (lf 2214830105) (lf 114362498449544) (lf 16175194343) (lf 15301640209)) (node (lf 4094009381) (lf 121510330785941) (lf 140754468831452) (lf 125356808634426))) (node (node (lf 1433759) (lf 3825655833) (lf 1153045214564942032) (lf 3375461)) (node (lf 101715631349897) (lf 105015911309471) (lf 16712016103) (lf 10200743943)) (node (lf 8338730055520019054755) (lf 7315628109) (lf 132507192107185) (lf 116558433779736)) (node (lf 7449468967) (lf 6510272537) (lf 3227907) (lf 15033172054)))) (node (node (node (node (lf 1089541) (lf 126459138850916) (lf 1089541) (lf 1089541)) (lf 12148170915) (lf 999919527894007962) (lf 3522835)) (node (lf 14161240211) (lf 105016045559979) (lf 13134568226422339960868) (lf 3408249)) (node (lf 12684861595) (lf 1613893) (lf 62129722662957) (lf 15435874311)) (node (lf 56628540137507) (lf 14966989007) (lf 135255098540210) (lf 16912449576))) (node (node (lf 1122313) (lf 103915996881045) (lf 139103322218709) (lf 3408183)) (node (lf 6641530511650192507012) (lf 8389107771) (lf 128108608643271) (lf 1089553)) (node (lf 12819112095) (lf 56630687883331) (lf 139104396091565) (lf 12214255633)) (node (lf 89464347826477860678565896) (lf 16175079633) (lf 1040509) (lf 12214517814))) (node (node (lf 253969) (lf 135802505322647) (lf 69825364418591) (lf 3342661)) (node (lf 819742003801809030) (lf 1135011022429847708) (lf 66528037642343) (lf 15301910628)) (node (lf 123705863938201) (lf 1663051) (lf 132507192058031) (lf 16107044881)) (node (lf 15906218155) (lf 120960574963860) (lf 1720444884026638398) (lf 138550948364346))) (node (node (lf 1187857) (lf 3825639465) (lf 1153045214564843680) (lf 3539301)) (node (lf 828750302635262088) (lf 105015575691422) (lf 16712081641) (lf 12080021511)) (node (lf 29140078370853) (lf 15906480331) (lf 141303419347177) (lf 125354526933016)) (node (lf 11745452199) (lf 8120868889) (lf 3482023) (lf 16643981398))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 126458467762266) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 16040583343) (lf 121510733439179) (lf 3227913)) (node (lf 1187977) (lf 8120639513) (lf 15369789603) (lf 3506535)) (node (lf 102815008776339) (lf 1441184869865881632) (lf 16040878283) (lf 12483354682)) (node (lf 125905692565667) (lf 15906480325) (lf 9445818464107210014896) (lf 12080021544))) (node (node (node (lf 1220741) (lf 131956831289446) (lf 1220741) (lf 1220741)) (lf 12550824099) (lf 105181121531399715726917660) (lf 3309863)) (node (lf 46732801187861) (lf 105015911276715) (lf 130307497435301) (lf 3187075)) (node (lf 12684861589) (lf 14295802051) (lf 16175177933) (lf 16644104312)) (node (lf 127005338427555) (lf 14966972615) (lf 2039929) (lf 12080300084))) (node (node (lf 630801) (lf 846777897163456660) (lf 139103053717661) (lf 3195197)) (node (lf 47832447000599) (lf 95509714816837451367415836) (lf 135805726941351) (lf 12214902838)) (node (lf 12819095703) (lf 15503843527) (lf 69826572574823) (lf 14228267092)) (node (lf 102816082649251) (lf 14698569923) (lf 745531) (lf 136351656640566))) (node (node (lf 9961593105864873607174) (lf 9076653869361651826838) (lf 122610177917086) (lf 3473751)) (node (lf 88520954929301) (lf 4228309039) (lf 66527500738601) (lf 16644087928)) (node (lf 11476967587) (lf 14698537163) (lf 62129856946225) (lf 16912621692)) (node (lf 15906218149) (lf 5839052823) (lf 141304157634800) (lf 125358553464916)))) (node (node (node (node (lf 1204359) (lf 14630764634) (lf 1204359) (lf 1204359)) (lf 3288703017) (lf 122610245066907) (lf 3260685)) (node (lf 1234000593027235859) (lf 136901614297241) (lf 1859779) (lf 3375473)) (node (lf 837756402579759250) (lf 13356277955) (lf 130857723248810) (lf 1106006)) (node (lf 1026915284114751620) (lf 6376005711) (lf 9445818463007429755056) (lf 704552))) (node (node (node (lf 188423) (lf 136355548954736) (lf 188423) (lf 188423)) (lf 1387141674337476628) (lf 123709890977949) (lf 3522857)) (node (lf 99516339626131) (lf 855787295844221098) (lf 1062975421309026468) (lf 3441021)) (node (lf 2214846487) (lf 125908377182403) (lf 15906676909) (lf 1106046)) (node (lf 1035927981531652230) (lf 62128917192783) (lf 136905775456441) (lf 126455917625396))) (node (node (lf 1679505) (lf 1396146674501730326) (lf 1826911) (lf 3408193)) (node (lf 84022336846697872777953286) (lf 139100906021037) (lf 8781695141208057757862) (lf 14228168788)) (node (lf 1318945) (lf 15638077637) (lf 69826572574767) (lf 14630920282)) (node (lf 837765199746654370) (lf 5704818709) (lf 141304224653501) (lf 12482953274))) (node (node (lf 1302663) (lf 31339772813353) (lf 141302345490653) (lf 3318163)) (node (lf 88520954912905) (lf 8523341855) (lf 15638257893) (lf 1089662)) (node (lf 12013854883) (lf 6241787981) (lf 13577312605488242360368) (lf 98966247473176)) (node (lf 3288719399) (lf 8120885333) (lf 3162371) (lf 138552693194836)))) (node (node (node (node (lf 1597587) (lf 136354475212896) (lf 1597587) (lf 1597587)) (lf 131953275027600) (lf 999920078253867162) (lf 3244303)) (node (lf 10403111059) (lf 136351858458776) (lf 1603340847951945796) (lf 3482023)) (node (lf 4093878293) (lf 13624729795) (lf 1941613) (lf 15033491552)) (node (lf 30239724216359) (lf 7449862223) (lf 1859795) (lf 15435874344))) (node (node (node (lf 1237127) (lf 16644030584) (lf 1237127) (lf 1237127)) (lf 103916265447589) (lf 139103053766861) (lf 3473717)) (node (lf 117108525703317) (lf 855786745484361882) (lf 1612349146718330918) (lf 3473791)) (node (lf 6375596055) (lf 125908377247941) (lf 132507057823949) (lf 1187880)) (node (lf 89464347826477860678582308) (lf 16174948559) (lf 140754200477880) (lf 12080627764))) (node (node (lf 1679517) (lf 105015777091735) (lf 69825498701903) (lf 3547567)) (node (lf 100615985488019) (lf 851282596235411612) (lf 62129454243941) (lf 14630821978)) (node (lf 6509830173) (lf 127556637982856) (lf 16175194319) (lf 15302008932)) (node (lf 11879686315) (lf 117112149942421) (lf 140754468831420) (lf 126456320278586))) (node (node (lf 1695903) (lf 8120639543) (lf 1013431976714698912) (lf 3391845)) (node (lf 720660063086346376) (lf 105015844192430) (lf 136905372803301) (lf 10201653272)) (node (lf 1351717) (lf 14027432139) (lf 141303419363561) (lf 10201251864)) (node (lf 7449600047) (lf 8120885273) (lf 3350935) (lf 15301640278)))) (node (node (node (node (lf 73733) (lf 131956697071716) (lf 73733) (lf 73733)) (lf 12148170899) (lf 1810525) (lf 3211543)) (node (lf 7748434236364146507923) (lf 105016045559963) (lf 128108474425541) (lf 3424633)) (node (lf 14832345243) (lf 55530505150531) (lf 13429788193594314162220) (lf 15436144742)) (node (lf 56628540203047) (lf 16040730831) (lf 16712130791) (lf 1032232))) (node (node (lf 9739988966106397196292) (lf 846777897163571364) (lf 123709890928797) (lf 3424567)) (node (lf 7822122132367603810436) (lf 68723570860085) (lf 135805726957799) (lf 1187973)) (node (lf 14966595743) (lf 56630687948871) (lf 139104127590605) (lf 12215001142)) (node (lf 11745468587) (lf 8855446076609906966672) (lf 1024091) (lf 119858981978166))) (node (node (lf 385041) (lf 7010591510958326464662) (lf 105784551419033653416149022) (lf 3162439)) (node (lf 819742003734659206) (lf 1135011022027194524) (lf 62129454243881) (lf 15435874309)) (node (lf 725166411895472272) (lf 113813212455107) (lf 16040911055) (lf 16107315312)) (node (lf 11879686309) (lf 117112082825364) (lf 141304224751857) (lf 12483280954))) (node (node (lf 139273) (lf 8120639541) (lf 1153045214430625952) (lf 3359079)) (node (lf 102815008792731) (lf 4228358193) (lf 1117024664621465828) (lf 12080701492)) (node (lf 55528357437477) (lf 14027432133) (lf 132507057856721) (lf 131951596797976)) (node (lf 12819226795) (lf 8120967193) (lf 3514795) (lf 16912449622))))) (node (node (node (node (node (lf 1204357) (lf 131956025983066) (lf 1204357) (lf 1204357)) (lf 1450033) (lf 121510733439131) (lf 3178765)) (node (lf 1319057) (lf 66524279021593) (lf 1892579) (lf 3539303)) (node (lf 120407194820755) (lf 1597507) (lf 16040681643) (lf 14227767303)) (node (lf 125906229436579) (lf 15906611405) (lf 8892402629997261095088) (lf 12214255656))) (node (node (node (lf 1351813) (lf 136354877866086) (lf 1351813) (lf 1351813)) (lf 12550824083) (lf 123709890978005) (lf 3408169)) (node (lf 86321931657363) (lf 105015911276699) (lf 1062977070778040516) (lf 3219847)) (node (lf 14832345237) (lf 15369543875) (lf 16175177901) (lf 16912449543)) (node (lf 127005875298467) (lf 16040714439) (lf 206716307046456) (lf 119858847760436))) (node (node (lf 630813) (lf 1499191) (lf 8265136760400524181660) (lf 3277117)) (node (lf 30238650327059) (lf 103916399665325) (lf 131407143297191) (lf 12482723845)) (node (lf 14966579351) (lf 127007486173379) (lf 62129856897103) (lf 704529)) (node (lf 11745452195) (lf 14698569875) (lf 2072701) (lf 138550679928886))) (node (node (lf 1302673) (lf 9076653868811560468630) (lf 1843297) (lf 3490135)) (node (lf 84122774184073) (lf 4228309023) (lf 66528037642281) (lf 16912449541)) (node (lf 12013838499) (lf 14698504387) (lf 62129856913457) (lf 1032209)) (node (lf 15906349229) (lf 52232641372183) (lf 141304157634784) (lf 126458065109076)))) (node (node (node (node (lf 1335431) (lf 125359358771296) (lf 1335431) (lf 1335431)) (lf 7583703081) (lf 122610245001371) (lf 3326221)) (node (lf 10134659219) (lf 136901614280857) (lf 1859747) (lf 3408241)) (node (lf 981871590655615122) (lf 13624713411) (lf 130857723052202) (lf 14630469639)) (node (lf 1026919682161262724) (lf 7449747535) (lf 2023651) (lf 14630469672))) (node (node (node (lf 319495) (lf 138554572243056) (lf 319495) (lf 319495)) (lf 1387139475112755220) (lf 121510733455565) (lf 3375413)) (node (lf 117108525670547) (lf 855787295844221082) (lf 1062977070777794724) (lf 3359103)) (node (lf 4228128799) (lf 14295867589) (lf 16980484301) (lf 10200743953)) (node (lf 31339370061863) (lf 62128917192781) (lf 141303956185273) (lf 131953475846196))) (node (node (lf 1286277) (lf 11437260579666835849238) (lf 53332690034775) (lf 3440961)) (node (lf 87421443301523) (lf 139100906021021) (lf 9076843046387410583718) (lf 704517)) (node (lf 2214846489) (lf 15637979273) (lf 69826438291535) (lf 15033171985)) (node (lf 3288703013) (lf 1531274456545656852) (lf 141304224522429) (lf 119859250413626))) (node (node (lf 1433735) (lf 66524279136309) (lf 141302345490593) (lf 3342687)) (node (lf 101715631349909) (lf 69823216672815) (lf 136905372803303) (lf 1187847)) (node (lf 15235080355) (lf 7315529805) (lf 13577312604388730732592) (lf 100065759117336)) (node (lf 7449485359) (lf 5839167513) (lf 3195139) (lf 14228111444)))) (node (node (node (node (lf 1597603) (lf 138553498501216) (lf 1597603) (lf 1597603)) (lf 12282405043) (lf 999920078253801626) (lf 3293455)) (node (lf 14161207443) (lf 1531963) (lf 1603340847951945764) (lf 3252619)) (node (lf 10805813403) (lf 14161600707) (lf 68727060930661) (lf 15301640199)) (node (lf 56628003282983) (lf 14027448523) (lf 1859763) (lf 16107044904))) (node (node (node (lf 1368199) (lf 16912466044) (lf 1368199) (lf 1368199)) (lf 103916265447573) (lf 139103053766813) (lf 3522869)) (node (lf 117110136316053) (lf 1548349) (lf 1612345848116068390) (lf 3539327)) (node (lf 10805829787) (lf 8412670172895966150788) (lf 132507057823917) (lf 12080021521)) (node (lf 89464347826474012186542088) (lf 15101206733) (lf 136905708339384) (lf 102266795671606))) (node (node (lf 1679533) (lf 135802102669479) (lf 69825364451415) (lf 3391811)) (node (lf 711652314142883974) (lf 1135011022429913260) (lf 66527500755045) (lf 15033475168)) (node (lf 6509830169) (lf 127557309087880) (lf 16175194287) (lf 15435874321)) (node (lf 11611234469) (lf 121510330671253) (lf 140754468700348) (lf 131953878499386))) (node (node (lf 1695919) (lf 66524279136297) (lf 1153045214564941984) (lf 3424613)) (node (lf 828746454143238280) (lf 105015844192414) (lf 16175145189) (lf 327687)) (node (lf 29139809902627) (lf 13758980293) (lf 132507192074417) (lf 119856968712216)) (node (lf 12819243183) (lf 8120967253) (lf 3416479) (lf 15435874390)))) (node (node (node (node (lf 303109) (lf 136354743648356) (lf 303109) (lf 303109)) (lf 12550856883) (lf 68725718605909) (lf 3162407)) (node (lf 1220629) (lf 103916399648939) (lf 130307766132933) (lf 3449251)) (node (lf 10805813397) (lf 55531042021443) (lf 13429788191944442740780) (lf 16107044871)) (node (lf 88858040197222780681601030) (lf 13893198023) (lf 16712130743) (lf 100067638165556))) (node (node (lf 684626317392527492) (lf 846777897163571348) (lf 139103322218701) (lf 3473719)) (node (lf 7822230218758660702340) (lf 4094074925) (lf 131407277777095) (lf 10201636888)) (node (lf 10671579287) (lf 12027664488512300269574) (lf 139104127590573) (lf 12482723857)) (node (lf 102815948431523) (lf 14698586323) (lf 1024059) (lf 123157516910646))) (node (node (lf 647185) (lf 9076653869361651925158) (lf 123710025195727) (lf 3178833)) (node (lf 1253401) (lf 1564735) (lf 66527500754985) (lf 15436128358)) (node (lf 1008894837821505680) (lf 120410282221763) (lf 16040911023) (lf 16643981329)) (node (lf 12685025453) (lf 990909030104334484) (lf 141304224751841) (lf 14227783764))) (node (node (lf 270353) (lf 66524279119913) (lf 15504023779) (lf 3408231)) (node (lf 120407194837147) (lf 1441185969646010416) (lf 16040960203) (lf 12214255623)) (node (lf 55528894308389) (lf 14832771277) (lf 141303419347153) (lf 136349643374616)) (node (lf 16040452267) (lf 122610379350227) (lf 3547567) (lf 1032278))))) (node (node (node (node (node (lf 1335429) (lf 136354072559706) (lf 1335429) (lf 1335429)) (lf 3288719401) (lf 121510733373595) (lf 3195149)) (node (lf 1450129) (lf 101717107974297) (lf 15504007363) (lf 3342701)) (node (lf 120409073901723) (lf 4765294659) (lf 15235375275) (lf 14228185172)) (node (lf 125906229502117) (lf 8707854109071898132676) (lf 9445818464107209818288) (lf 12482723880))) (node (node (node (lf 1613957) (lf 138553901154406) (lf 1613957) (lf 1613957)) (lf 1482805) (lf 123709890977997) (lf 3424553)) (node (lf 99516071190675) (lf 105015911211163) (lf 1062977070778040484) (lf 3391869)) (node (lf 14832607389) (lf 117111747289283) (lf 16980484325) (lf 16912539772)) (node (lf 819750800901554310) (lf 16040845519) (lf 141303956300009) (lf 123157382692916))) (node (node (lf 9887797121271134814212) (lf 1396149973103861798) (lf 9298167940976811278492) (lf 3350935)) (node (lf 47832446984211) (lf 103916399665309) (lf 9076870068535266394310) (lf 12483338298)) (node (lf 14966841503) (lf 1035941177349128326) (lf 62129856897071) (lf 1187926)) (node (lf 12550791339) (lf 981901281160872082) (lf 1711436585126035516) (lf 12214845494))) (node (node (lf 1433745) (lf 1515577) (lf 53332689952801) (lf 3342685)) (node (lf 101715094462613) (lf 8523341879) (lf 132506789404901) (lf 16912523388)) (node (lf 15235063971) (lf 981897982156300482) (lf 13577312605488510992464) (lf 1187966)) (node (lf 8707709976289488486564) (lf 1540282755446259734) (lf 141304157569248) (lf 131955623329876)))) (node (node (node (node (lf 1597575) (lf 126458870415456) (lf 1597575) (lf 1597575)) (lf 132503030849709) (lf 120410684874907) (lf 3162383)) (node (lf 10403094675) (lf 101717040857240) (lf 1876069) (lf 3441009)) (node (lf 1286173) (lf 14161584323) (lf 129757540335786) (lf 14630838362)) (node (lf 1026919682631049348) (lf 6375989319) (lf 2023635) (lf 15033172008))) (node (node (node (lf 581639) (lf 16107159664) (lf 581639) (lf 581639)) (lf 11363464596172608667668) (lf 139103053766869) (lf 3391797)) (node (lf 117110136283283) (lf 855787295844155546) (lf 1892455) (lf 3383707)) (node (lf 6375612447) (lf 15369609413) (lf 16980484269) (lf 10201735192)) (node (lf 57727649128487) (lf 12396644407632502292496) (lf 140754200477928) (lf 136351522422836))) (node (node (lf 1679493) (lf 101717107957927) (lf 69825498701915) (lf 3473729)) (node (lf 100615582834835) (lf 139100905971885) (lf 9076870067985174806694) (lf 1089622)) (node (lf 6509830175) (lf 127557309087940) (lf 69826438291503) (lf 15033573472)) (node (lf 4094042157) (lf 121510330785989) (lf 139104127525053) (lf 123157785346106))) (node (node (lf 1695879) (lf 3825655849) (lf 141302345474257) (lf 3514795)) (node (lf 101715094446217) (lf 105015911309487) (lf 16175145191) (lf 1187975)) (node (lf 15235113123) (lf 7315497029) (lf 141303419363565) (lf 102264782405656)) (node (lf 4228243495) (lf 8120967255) (lf 3219847) (lf 14630469718)))) (node (node (node (node (lf 873787397950718084) (lf 15033417824) (lf 873787397950718084) (lf 873787397950718084)) (lf 12550840499) (lf 990912328639266970) (lf 3326223)) (node (lf 12013756563) (lf 105016045559987) (lf 1603338648727093284) (lf 3375481)) (node (lf 10537361557) (lf 8338874188302428700867) (lf 62129722662989) (lf 15301927012)) (node (lf 56628540153895) (lf 14027448519) (lf 1728691) (lf 16643981352))) (node (node (lf 1630343) (lf 101716973625493) (lf 123709890928845) (lf 3359031)) (node (lf 117110136348821) (lf 4094124085) (lf 1612349146650951718) (lf 1089543)) (node (lf 10805829783) (lf 1630279) (lf 139104396091597) (lf 12080783412)) (node (lf 89464347826477860678582280) (lf 16174948557) (lf 140754200363192) (lf 116560447045686))) (node (node (lf 918828892453732484) (lf 135802505322663) (lf 69825364418639) (lf 3178821)) (node (lf 819738705199775878) (lf 1135011022429913244) (lf 57731273498665) (lf 15301640197)) (node (lf 123705863954589) (lf 127557309071496) (lf 132507192058063) (lf 15436226662)) (node (lf 12684992683) (lf 120960574963908) (lf 139104060407996) (lf 136351925076026))) (node (node (lf 927837191354318982) (lf 66524279136281) (lf 9445746397716005126304) (lf 3457381)) (node (lf 828750302635278472) (lf 105015844126878) (lf 16712016101) (lf 1105960)) (node (lf 55528894275619) (lf 14832738507) (lf 141303419363537) (lf 123155503644696)) (node (lf 16040468655) (lf 6510256153) (lf 3449251) (lf 16107044950)))) (node (node (node (node (lf 565253) (lf 138553766936676) (lf 565253) (lf 565253)) (lf 12282388643) (lf 68725987057749) (lf 3211559)) (node (lf 46732801122323) (lf 103916399648923) (lf 130307766132901) (lf 3473785)) (node (lf 12684894365) (lf 55531042086981) (lf 16175177957) (lf 16107233392)) (node (lf 88859811084653856798556166) (lf 14966972619) (lf 16577781943) (lf 102266661453876))) (node (node (lf 237585) (lf 828761849185206420) (lf 139103322218653) (lf 3506487)) (node (lf 7822230220957683957892) (lf 4094074909) (lf 131407277777063) (lf 1089576)) (node (lf 12819095707) (lf 13893165251) (lf 9298240007367613317292) (lf 12483436602)) (node (lf 11611234467) (lf 14295916739) (lf 1040475) (lf 125356540198966))) (node (node (lf 385055) (lf 9076653869361651925142) (lf 123710025195679) (lf 3342673)) (node (lf 2214797335) (lf 4228341815) (lf 66528037642341) (lf 16107217008)) (node (lf 2617548835) (lf 14698520779) (lf 1080995317645164718) (lf 16644186232)) (node (lf 15906250925) (lf 120960574849172) (lf 141304224686305) (lf 119860995244116))) (node (node (lf 401425) (lf 3825541145) (lf 1876195) (lf 3424615)) (node (lf 120407060603027) (lf 1441185969646010400) (lf 16040960171) (lf 12214919222)) (node (lf 55528894341157) (lf 15906513101) (lf 141303419314353) (lf 138548666662936)) (node (lf 12819226791) (lf 122610379350219) (lf 3178761) (lf 123159932829786))))))
set_option maxRecDepth 524288 in
private def p2176902 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2482154c59706ca2164154841892730fac3a1493783920aca49ac17d0e6524ae0428083051a24aa447c0890106223a024c04900d20194230842508c51abe357868a9267157c28449318b721d9a497c217055924b6044808309a2138c1ab83310ea524ae05a80f892530f541a8490d866e2432434c09d10d1249e0578240924b05f424a492382fa125a490c089010e176c2768588923f12143ab491d8a26124a050c0a10459245e26887331227065c259463b8d3a18ea33fc69d0cfd036611683cb092d01263a1874712261d0c04180d9010a012407b872f07da1d1a024c0d90e8e1d0c0448085010601a437780490d762464235891707da1cbc07980bf002624742d7859b068e0d5248ec089010601a4377804b0d7613dc19a84f1068e0d4248dc17d045d245e146891692331d0c2fdc0db0e8d03663a3874301b2036e1f4874e81b31d0c3a389130e86112c23580d90e8e245c042808300921aec06d80cf051602fc07c40db81821d1c044808501060194377804b0d761cec06d8013011a03e413389190c7e17ec33283e7066e0d5427b833506a1246612482e70ecd0366042808300ca1bbc48c891b0ebe230c06c828d01f1246e1f5874692331d1c03286ef011a036c48988c38b3a230a48bc3ed0e5d2456032804901330264086491387d61d7a488c5210b0d243e1068568921b1504258490b878a042a484c85f0929241e0d284ce8ca310a42ea45fd8bfa1942482c0c312070b7c12449018a26175a428c19709691a9642882488bdb1a942f646078c0e018a47fc14f05ca0c0247ec27b056e08a2302c605008d23ee44d849485af0c341ba833485ab0b5c02882d491f30ef420948f78baa174c22188be8ab315640d184c891eb0e0419a48f388fa12a2437c43510dd23c61a184c68c53154426345f98c5217e4334c69f0b4918d631a86690b4923be2c581f70b0123b619883de91d7078402b48e9851a16ca473c28d0b61239613385b491c70ee42a8858091c3078411f48df910a19c2321c6a50c85237629085d091b711fc2cc48d98a3e129a336c3d5048119a62fe86a08c2f1a8c33445f38cda018c2f9861691af165428548d582121062469c2c90bad234608482b28a6714cc02b462b8bfa18aa313c69d0c4d114e22985d8919f0cc425248bf8a6e22fa466c5430961232e2a184d3096523263398624918f07fc03b48c589da16ba461c2890b652306325862f8d5218ba339c6a90ce522fe29c8056917b22dc2d248bb89f216ba45cc4370d370cb41eb46378c6e1abc32445f78bee1a6a45bc69b0d3a193245ac51509a61252459c365082d22c616482ac915f1a0425948ad8666015a455c5f90c5122a619383d6914f14f402b46a78d521a9a452c84f0c59224e44986289147150426448a186ca106244fc5fd0c69227634c86a90c5e08b22fac5f50ce6125a330c6a90cc1226e33b863291331a5c356c6af0d59225e4428696912b1a6c34e868e91271a4c34f46218d2a1882448c5510991223e1988356911b13a42d7488b8a4e174a42ec85d0c5d222610a859d05120982443c5e10b5d0aee15d8228910b1abc33d48838702015a431c37710c5220625484a7070614d402b487b874a21ea43fc1c90a2121f62cd859890f7080c03b487986f2105a431c3790ba10a7e2cb829f0825217e339885d8d521a62340c6930d011846308881690b705cc255461190c62054308885b038e07240e0874f0e261b542df885f0ffe0d941b1835f10ba005c03b80570212089421a8877855a051c20948578212104a308c85b03921c4c36a885710ba184233bc5f90ced21d6061824890db065c123485790b6071c0e0874f0e261b5443688170b7216fc40a87ff020e0424080807710ae212c02b850908660e9c2084873870a1422436c85b03920704308874f0e261b5420b88170b722054436843500ad21c624285988bd7000c0bf85ea90db10cc20b885d878a0f0c00b485b8e9e1b5442d885d0b261654158886d102e16e42df88150ffe0b34165841710df10cc02b486d90b621742ca82b110be205a42ec85d102d21ae166884a90bb216c3a787130daa16e42df88150ffe21741b2885f0562088c112801690bf16e440a82cd10bd2176287884b059a10d41588597082d216e3a786d510b6046440b85b910be2054425885c90c3142c28881e506f2015a42dc85b10c121a618c83da90c31b5438988610446005c308874f0daa040442c884b10cf2054431c5b9102d218636a871310ae1d3c155813f10c2142c288837910c6005c308810106c6015c03b81e310cb07fc0b8486386ca1842430c13f0e9e1c4c36a820300ee0e8440b885d0b7216fc40a87ff0202212a42fc74f0daa16e42df88150ffe0b2c1af805690bb1c4c36a850f0916123400b885b821218463ff85bf102d181e30885ef808e17bc303485989160d9428748578916123400b4855800617ae02385eb0d461812429c24710a31a5c427c6af0c6d213626f8494909714bc2968056833306640cd800300c617b4352861090931844031484786220c34284484589b21692421c4df0b49210605a83da907f09cc1408784907b0cc41eb483b84e609ec3ce48199032207441284d31055206641d881909b2206a41dc4d509be208a41cc7f307de203241bc83710721f741f787e090730fd41f587f0906f1fa43fc83e91025) (ReplayFast.packedGroup 6 0x2826115809d07b125de4b087ec85eb17542e882f50825258621785d50ba207941de896112ee281c091805710c6105c04789b8940f0ef421783d8940b149c2554a0387ee1e02452c8a508a92806221884a8a37146c02386868eab1d5438c860693ff05f443449fd8dee1c1c3c0828b0f8d21a6339862f092e21a411649fb895212940f1818893f3083417e49f782f208a24fac20d0ded27ce3f5881507d21fea4f8c81713df1ff44f6c3e90fd927ae23f85270ba2174c2528381024e11124f4c47f0a4e129c2e885d303c225d24f3c5270949279623e84e90b36131a4f1c833102e0fbc3fe49e181660f7a4efc3ef0ff527762ce828b0b651d2e3a5800f0016003430c49db841a1bba4ecc7cf0f920fa43e549d78f421e9c1f487a293ab17042e1880a93a720341f487f293a3087c0d449cf87d21fba457c197115d1c3e140827b0f05115615b870e889f17042df87cc889b113422787ff08aa1fc2227c44f08a21fba226c8170ffa113440549cd837614323b6c39907460d521d5c1c912f90a161d683ab0c0d09de13b8785050a1db213bc27704ea1da24e5c4e30f35272619984aa938f07f41008170938b068c26749c38392264428549c1932214224dfc075073e144437d81ca937b0e8c1cf831693770e8c1a349b98282042a428c79b105221443e349b7874e157c4dac07108c126ce0128023047d26c624682190b3126be037806b08c126b62b985790a1126ae2de89a98b721f6a4bcc3bf0916166247ac97911e9269e24384c6934b1384272881c8f7f1efc3c282710ed11efe13f826f0ed90aee3df82bb0f3925e64bc87f107e61dda4d1c3db024a0f5a4d0c21b0782166238dc049085a1c6a4bcc3ef07f61dca4b2c69507de1afa38bc01104361c5a47ac8130ff20fc43be48cd8f4e1e8c1f787ae8e57014c0854727806e00d426747238a121bec29f46f382c61bca38fc4e50b490aee0be82ba8e370ffc21886fb00ad1c5e0578713847e08f40f0818a8e1f09e4385c17d04511c1e16f826f05f91c0e1b283168dff13dc2da46fb8a12076428846f782aa09fc18146f383aa0622377c2df04de065c12386e78c6e0bf2369c4d712c91b1e26988cc802f1b7c00b46bf8d9e1bca35dc6cb0ddd1aa636186a88d471b9c35146958daa1a52344c6e30d1119be375866e8cd71b0433546658d7a199232ac6dd0ca9194e36c86528c8f1afc323461d8d8e187230cc6d30c3118562cf88f480ef1aec30a4031804200c201ec0210079006e03d80290035003e0078076801b003403b400b801601da00bc71f002d1bce38580168ddf1c1c00b46a98dfe005a351c727002d1a5638980168d131c8c00b466f8e56005a335c6fb002d199637980168cab1c6c00b46538e2e005a323c6f7002d187638180168c331c3c00b46158dde005a036c06d002d01ae0358016806f00dc00b4035806a005a018c031002d01be0378016806700cc00b40478c8e011a031c66b00c517c634485f080071a5400146038d2a180a306c6a30c390c2635483088117194c045460b8cde1992184c6550611022e30c808a80c7185403140478c1a011a304c609008d17c63058046800717c4001492589ba1e5243fc48d10fd0666016819891eb087c4bc48b1842e22c22acc4d712490ebe2448558819700ac065419f805a067a0cec02d03390cf6017833c8643007c190403b81020eba00dc01b00750eee01388f4868f00dc1a3421181120eea05cc023017102f601180bc8177008c05d40bf804602fa043c0870421084e043821282b702140ad403d806200f243dc03710f5035601980d481af00cc06b41ab806a06aa0d3c035034d063e012818e82bb02140ae41a9806a06a219ac0270669062e012818a831b00940c64189804a062216bc02705ad267e0938449133b015416d499b86c610424ccc3630a1d265e1b184850ab6142234ec501082d18c634e8630932b14a419784ac9327050415649918a46149402b498f9096174a4c6c1c10555183e3078062931707cc0f88246931307040f345ed8bda000a46bc8d70555261e0b58169055526162cd85b493070754155498183920aaa357c319092d19ee357867a92ff0cbc252497d85660aac08c88608a6b144c2b645338a6a14ca32dc6a30cb525ee270890e92f306941324977877a10bc2ea88f905eb10440f2811910c6015a179c3430999098e17a807105e5096e131859104b5026610e859905560ac4178809892eb110c220805692e710f421f805692e3014c02a82d292df051c17b496d847e08ec09180ba92d709bc4b4c2df048d231e01a88c692cf008c01383da92cb05f44b189248c1f1a8c3074963913608a24b0c023004e0f724aec74712ba1a4a4afc429106d257621787430852036a4a5c4f91295256e106856c92af134c2494237846e12a248cc69312aa10bc4ab891892b31d1c1f4874292af1a4c214895592621d8a33ac69d0ce9254e28384188d4b09b435246418ca619024a8c5070565247e2a1891e812f025c085494f8a4e0aa24a6c2150b31252e04480830dde01a41aa835706460d1a462c59b118924460448087122125262cd84f10b5d251e2cd894589e216d2495c72f12561cda4a1c4e90991250627b888e927f150c3ad46938ece16fc3a546918d261a4249ec4f5119d0f1e0088015078d184e309806292231504488493b8aa2)) (q (ReplayFast.packedGroup 6 0x1b2a377c515002d182618f831d10a9160e1cf84168843165c4b3441d8a5614a402b4315816a08f2184c4f906ad0c1618a8397068d081616782d100ad06d62e985d1059e0b4444140038b3616743fe85ab0b52163413387670dd6081418c8003060a06d4184882086b3174c2e884a7024e23aa184ca290a4e222c4f585d1094e07844b9430586321d9c37581b513d220820bac2cb059a25d402b83830ba102964b0842f0baa174416582cd0706015a001c58d12d220842d580030a26129c0b988350b3a1f1c113859b10521644133879b0de6065c16082290c5a213c12382dd05be1f6c15982ab03c227b2001c969104220d42ce87c70b3620a43fe85ab0b22163413387670eca1ca437586e911b220bc00186250c72192c34683090f36065c26d82c1041a092c12386ef036615a40db83030182031c06482dd05c61f6c0b981750a82151401c814b12fa129c4ca83ab109203cc0ec85ed00ae0c14052866e861325a441082050ffa1e041988ab2800718bc35388d9105e25a44108835040a0c642ce87c70b3620a43fe85ab0b1e163413387670eca1ca437586e90f360b041068583045208ac37785c70fda05cc0bc8175013e028c3ed841b083a1084253880b0c120e0c001852b06720c2402b83591413040420b458385821a9c317858314112aee1f6878091b31ff4102896910420cc43f688350b3a1f1c2cd88290b5616a42c6826705821e6c0cb88d902e608a4319862d0d02213c12583e307d2205c1dc84b70a82147c2c04969840a0c642ce859b0ffa099c0da485187720d522ffc30b068d160e20d85c6836b20a43e387650e521e6c0cb817d09ae29043388679110a213c31588510966092c0da833b1316032406185fe840b16743e382270b3620a42d585a90b2216341338969106a1e6c0cb8abb058208a4319862d11561a04427824705ba0b7c3ed8abd10421b4c26b85130a2a06cc259882f040a15042c14abd895227ec0c186f305560acc4f6c11905b525a62ce87c70b3620a42d585a90b1a099c3cd8abb13da1f6c55e851312d2222c4108abf856e1b4a4b4c197056a08a4316884f12d12af63cd8abb10521f1c0cb85d3094a0ad4410822909ae18cc4558681157d2ade55b885093db1ff42d487670dd62af42e985d1059625cc4ba89ed102d2af63cd859b1052099c3b386eb0a262af415a82cd0da6229c4104abd8b1a16ac2cd85a90b3a164413385d50a261f1c11388290ece1bac3cd819715762af441084d70ab219c433c88850c562afe4288ab703692af625488a70de6046c1584abb82e605f425488209573164415682b303ae0b6a55bc33700720d4a55ac2ad03ae0aca559c3ed0fd92ac616086d2955f0ae44ed4aad826a11ca555c20d09ca15aa554c17d15492a462c98a9109252a9e4bd86730d192a9633a8494950310e42e885d503ca2a0402b837f027711c423d813b02b52a0608f812315012a8e144828711e92a8630887ce953f1d3c006800b0d2917ae0bb85ea8c5312143144a9d85120972456c3d907b6049c4564a9b89c6169254cc00d001e00ca507c27d141d2a5e1f987f2952b008c01383de952713742d24a9186320f5a547c3b908f52a362ef85d09517177c2ea4a89887210944044a8790ba08aa3c8c4df0f212a1628a856c95070fac3824a818bba10e41ef83d908f6163c1a585ae94ff10a423a85d10baa047c0f282d294fb0ef421283d88be717cc22d488d8b36223253dc59b0b5d00a6014802d0e2a29e60be81b494ef020403f856a914f14ec4534a7383e205f43a84049809229ca53ac023004e1b2c21c83de80930214044804908f529ce042808908f117fe30785ff003529c618f8517141529be3f383eb0fed29b615b89f894d70fcc3fb4603884a180a534c3f30ff529162348a3b8b821eca4fec27f02aa0c024bbca4f07b91c1e2758a4488d311a414a89aa8c070ef441e44698b8225dc41a8a69102e1e6c2ed882f041a09e415b87650dd21c1c410817d08aa1384319862f0d2222ac32581b90dee0c0c0a984690ada006c28b85190c0618224f7c42f07ad1c1e4f7879b0bb620bc10682b713fa18bc325870693fb1e6c13c82b70456027450389d48e0f1c1c4fe8a3b0f8d29a62e089e294cf0dd420b4a6589ee129a531c59d0516298627c85b4850b02041424a5f9372105a52aca550821297628f84a494b712ac52cc6f30a1d295e1e282210b31279e19889e692030ad44804a558282105a529c21f14a312342cc4a4f822e023c05c4a4d8a4e175a4bbc295135625da429c4dd032e214c2d24a4b8572055417f4a498e6e002c007800d0cd5291e1f887fc948b11f44674a43866223ca520c4d7092d28fe0068646947b00343444a3b8b3a1bfa51cc3ef0e8928de19883da946b0ef41ec4a3386560f5a518c31f0c0d28be3d685430f5528b62ea85d30a7a21ba4bbc9770b82205a513c47f144d28ae0b481ca944b18940d9497792ee17045124a299116149c23f84f70ba2129c0f0886e944f149c2534a2587d21ff2511c2df0f8d07c603d807f037107b60f681f10365288615a85d4943f13dc2d74a1d88fe12aa50dc5270db1286629385d0942f12340df850a942b028c115497793aa0a542e0876712ee20d2509c00f001600d2273c47d0a3e139c2534a118a4e2082507c17d09c618d631a8228941b19cc505c17d0931) (q (ReplayFast.packedGroup 6 0x3c0058664925309a412348f78b2e163c12e826102860352182c357060a0d4a0dac7830f561e743d689db0f3d001600281b4814b00140524175800a05d2102c005040923160028a98914f0014453441d800a107245fc005131d0d660028358915b00144564883800a2a0217ac00505e922060028a2c90df0014509486b800a270a1d5c005075501b6002806c90c300144e0471b800a1c6a035c00500d500ce002803280df00140374035800a00d201bc005006d1c9e0028726909700144ba4533800a14ca371c00512e51b7e002897c8dbb00144c846d9800a25b236ac005117d1b3e002886e8d9700144404057800a015a361c00510c11b06002884a8d6f0014435457d824e046c157444584d62ac218ec005063a01dc4258005063a165c22283d707061b0c18c86bf07b2194c2898037006202cc05b81230cca19ac2ea857d06aa15e400b86b70cf217f41f986890bba19bc34a8647041a1b044fe46b789a2282c323457d800a0c74037857d0422177435b86888d87149c18e46b7800a165c35f8445063a01dc42583d901660fcc3324445800a0c7403b8a00863b1afc002831d088601ac21c844102ba1a5403786b7042210bc0198037006211140798ac6863b175c002866f0b2e01dc1ec83d702460cb402b82cb06391af61ba83668d7300144d746b78d6e1af435c85d08d830b9c56146bd800a1adc03b86bd000a01bc220842f06ce01dc4ba859503ae143a35ec8f70d73176c55e46b788722a32222c1251252111231ac1d5039517ae0ea824088b3046c086437184da18d20f6c12503290086002807710960b4422c868906e2149c29080170bd6194c01a80370cde0084354884303da15042a186550c3312142cf84ce8bd7099c141823d016219920f6c66f0d2e1ab40f64021800a19bc03b884b00d601b412282f90b82008430e4459800a01dc42585210a5a14bc2938371000a0b4401b803100de062c12080b7024a0cd42ea85dd04220d421b8c66f042e0c762e0861c83db001403b85c10c3a085c16485270a5e212c0f685d90b7e112c30c810105621404437841483db0b2410b82dd1162045c0cac18b0481013e22c82eb0bb1008645885bf0202186200cc2c10b8d002618f831d0bd5001e0ca81ed096500160048007000a00844f4802115961b5402780190b3a002400380050b661774441404f804200640048007000a0a2c56b40218012001c00286bb152a00843518add009e008654a8009000e001421c89650d9e1b8c00c86d507e21af41458020841712142ae8ac0826f04f406a404d841605ec0d9402388521742010c04d0046008409b42318822081e1d3850883df06a41008ad882ab07fc0d4414d83de05320a8c15f045105360f582fc81c311fc50240df877211e2013c3b908e10096164824080331b0c56d80190d961b0411882671365006636586c10462008c0048007000a009406f86390c7a18ec32086730cc21a0432686a115921b8c11f8241051a0ad4323866505fe0bf4103820d041605340aa81510dbe1b5436e85e1154a231432a80270db200644b386ba80331ae435b8019096a12cc1c888490bde0c7c249837101c20f32013c027004a13cc569496792ce163c45d40df8012001c00280df0c9a17dc55986891593002400380050c8e16942718ac90db12ace36182490d961b0411880230012001c0028025047e0a3455948558bb6231206fc6c304921b2c36082310046009412082b501bd1b7636586c10d8608c40118009000e00140128241056a191c17e8197041a1b7436f86eb8bc22312365c6cf0d961b543758009000e00142dc86a30b7e186456688548997121426549f7857a27da0e6c1cd05f9022e04f808a8d97001400480070d961afa56cc1f90a1529d610182f88d971bac0048007000a1b2c50dc5b90d451b2e0048007000a1b2c2df86188d971b2c2ee86c305ce002400380050c8e09a42148ad90ba2144c50d8247032e1b7444688c50db223ac00b4a1b8bba10a42e88ad90c7218bc114817d14351b2e53a86cb0012001c00283eb0d11285615f8a1494eb00240038005079229d43518a9515bb109456e4adf838e0aca56ec5bb0c312b6e17386ea95b300240038005056a0b0435185dd0ba92b5e33283ed0d7d2b561f486be809f01340138023009e0f6c54a83bd088d2b4e2548ad18b1a16ba567c1a7099d2b26013802509a213745644acd804e008c2178645877a0f722f8c5f10c892a96013802109a22a92565c3e90d9d2b2647986dc958f0fc433244538a92114a562c54908ae176206fc0df05fd0446180811105f9262e104898b0ad12b0e35482e1043a1872560c1c70a152af64b286889567199406186be81bf052c06080230042037c07986bc92d30b9c123412d825a181a118c009000e00142cb823112d12a961dc83569453138c4f6c17d121324242d249eb828e050415742318012001c002823113d31a244cac3eb0d7d25a64b386ba91b30fec3444231800e0014004823111071a8c2dc86ea8da7131c210c4cd0aba069a118c4210b2217742d984210bba23642ea82b50ba2144c0048007000a099c118866b11061b6432386d312921b72475c17d09c20834552864d05f923662108009000e001421486190b7e1baa441c595110504de07c80f5026e0572441c025091e286c53244218d9e1b54210885587d2) (ReplayFast.packedGroup 6 0x22194c35b06511d5613e8a288db71b6c3aa486f84f22afa3b3c27913ed1d7e2708a708eb70e9c4df4757891227123a9c48d15011d3e0fc8a2a8c6b058c31a474780920034005800f0ca91d0e478873e826f024c09b473f8092002c007800d0e4d1cde02488c68e6700344374085841a18bc32586f68097167414586fe8093012c3a980490e9e02143af894112b11cbe16086ed84d208a235ac2e7032e24a205cc011017119a610a86d90ec6004454c45fb8de6142a0e7c1d1039e06ca2f8c191114512e627489848097012c3b3444582c6062a161c5f10585036e0e4850a811319dc33440798a2a1112033c15f0929012e03c804b00ce12e2041c3090bfe0d5203bc62f045d019e2ce80490e9e1d1c1f883e90e5e1d0c14589450eae252c49f404b8096019c3af84e30e65019e03c859d0dda17ec0338742809712e4024874f01060b8439f82dd00962562032c18f02e1012e03c821d0b3a012c2cc859d043a01941de83c1077e245403b82b302d20974132806985160352033c04b00ce019403485bf0b320ef43a5408380921d3c39b8757010a1d7c3a384510bb21ac435a86750cfe17f4258833700921d1c3a780890106036c3a1894b0eb60d4418c8733092e08340be89fd12551cde3998737159924460b0818a8e6f2b1c35885f712021d7c35a85fd0d661a4448c806700ca01a439b873f12220ad41648a49127609e44fc875a922317542eb85db0a2625ec3ad490185022a6a39bc0790e6e1cee2cf828912891cde0248a448ddb012410e8215148a1cfa03cc73b0e6609bc39b81930eae01e43af8a9b0d2e1ab456946438a3218120c9c26f09ae05ee0cb84b30d0a19044b44079959a1ccc03c84e110aa1d6a03ccacd12761d6c39b873b05ce01243a780790c921ab456140798e66083439b8acd12ba171439d826f05ce01243a786ed00f2044418082fd029e0ad42eb85130ad21a3c34585c10cea18ec356849512d2114c0bd817d03260b0c32188488e6f24443ab806500ce01a42df874b159a150417c804b1202166c39b85c10e7e2a9410b81c915ad1cde56689210eb6166c4ae873b0e6609bc173806700ca0be402580691492170439f8a210e6e142c2eb81c9053a2b5e56b85988e6f166c02580670b961cdc27884c8944317442ea8513056a23aa480c73b00922b344ae873304de0b9c3af84e30b4a1a842fe89010eb617a41068a2105f9240639d873304de138c566895d00ce01940348adb149205f4514890106e12b6e2e0873f05922b6629085d692232b342a1875b1222176c25c4ad7878a0f0c03b4ad38e760b9c563c04915861d3a06dc04901b52b0e2ec84510e8d17ee02485fa92ab157c285404980922552548c28b0b69274612f89d104b524d617c8169056524c644482f890af0f0c2cc4393878a215a1c5c38b0726159a024c0490bba12e2496c2e710e9247e1b28410861f0c3c2cc48df909e21d23b1c23f011a1b622b1c5130ac6175c15a82fc8a970424158404b809612e63af80858ece152c3a3404b890a164c48c804b0e860f5c188847f0ea612e43ad83d90632019c03280690eae134c2468077015e29243b3808511be1ac433a893489731d8c3b385db1599012e044808300960f2423f891709720c243ad44b980960f2423f89170ea624643b3808509721a0435988de922f0c4419a44b98112020c1ab835109720cdc363875691bf247c2e088df0e7d0216042874691bf123424580770b2a164c033806500d217642df82dd0e9604244a88416911f042420b476388fe1d9c2c685b304ce16bc26889190b26019c03280690ea6245c3ad891f12621d8c2ea85d1056a144c242888f1492237c3a183d91522027433c889f12361cca46fc75300d2019c032858d0b5e16cc48b875b123224c43b185d10a261d9c48f804b090a223c52487570916022404183c9066a0d4439983370ab2237c36349178b1a22ea447c7530eae0a24399873b12f619ec48b4737930e069a349c3bd0b31152e349875707d60fbc3a1874f0a961d4c48c8737125a1cca2a5c4eb111d0bb6176854b0bb124e62cf8598810b0224042844b08a211cc3a7469387d60fbc3a1874f12721d4c3018692927324e4024473780d20194042808908e6118c56183eb07e61d0c39783bd158e1cdc564c0b507b12b1e0348065010a02242398463077a1a6433983d7063224d649a849695870214041806700ca01a42d2826707d60fcc561874292732b2456389389593168c5648acd8b721d8a565c3550bfe0d5a564c69f0d02022404185df0eb61b1c19b8355095e123c2ef84fa958f1354042808300ce019403485a504ce0fcc561c72f01f202d413d8a48865314a41948509074a0c5a559c217042a0ae43da4aa58592085c1554a9984c2055412f4a95802602ea540c1c90a1d280611f823b02462802516c2170476284e16282c700ad281610c8483047e08ec25384a902460e0c500c1e500ad219624684fd03c6219436f49e9838e0aac101850a93b7164415682b3024e075c02b49c3851a00f244ac20d0e3e22542b449c1870a049c02b49b3842e0c524d7c115021926464be843f0dc61b544c7c2cb0ba525f62ea85d1059a1b524bac6c105a217524b9c341099925b639d800d0016003c354401f803e007424c49678b3e13242638341034a00da2c1c3bd0b0623e2332c72f001a)))) (q (q (ReplayFast.packedGroup 6 0x2e565b683d897270b0400e4acf8b362b3a5c8c00b002d2e3e0198a98971b09ec13487c29717169c2cc4b8987860f14037472b801e002c395833496db023c5b64b8787860f140364b858fd60fd440a4b818fd62d861f587fa94bf2d8452f8b83170200325c1c147027e23e25c0c48d12892d7e12985e70b65297e5b08a5f16be120c2508b7f0392142c27584f50abd2dfe11181ff16eb070c0b84b5f96be297a13bc2770b492d6e480879a94bf00540088b5b0b26126c19a82d700a6297c2084b5b96c20d2c5ba84f7128a00345ad883696fb26ac5bdc5c10fb12de641d85a496ef1e6c41987b304fa1e6c414883310a61f1a5bacb6105ae2dc400682030a112dce5a687ec96e3051c09f841496c32d841de848d06c61424599841096df2dbc52287d896df29144d44b6d822e042a103c39f040d2d861b18b60817f03d407b811d017d2d865b684a1090629945b08b6d0906081c0398011082a042c08a834b08e620da5b6cb6100e60b5c0088015066a014c0858055082a0e9c5154b6b810e17942c342578b3205c412b85a096d3207c41387990f8a2b8c3d84b67906a1fec228881480f31e6c41088290f6601e43e34b65891221f25b1c1ab02e12d861b18752907320e440e44c1891206042cc84c102e11dde2f485d087ef0fdc3bb877107e21f823bbc3e907da1dda1fbc7f107ee1f725afc2d70ea52d76166805696b7117c09c847287f3040409182b0848f01440908125001e002c018839501e619941fc83fb0d762b8434a41998332091a5acc5b911d52d5e02b835f10c12d5610b850b0a461b7449fca13127d2d4e0a1813d05652d460ff82f8969f135425988970b492d361f587fc923f0f0c48f4b35801a2cd25a5c37b070211ea5a4c2cf0a72174a012c21700492d1e2a98555072927e62ca823e829f053c1804687850227e228ec0470d0e14725a2c221043e0c725a1c47d09d627da5a0c21f00d52cfe15f830288d711ac1eb4b3d85820bfa59dc77309992ce64348698966f07d42c34b358016003c3374b33874e051c101800c83bf16242c081df010d2cc6007800b001a1afa597c05706660f5a596cae107b12cae0c2823e930b117c4c2416f8a1a14240b781ca965302c411e4b2787d61fca2bfc57f0af2079a591cb2308252c961de88f916471044080835f00ad2c862c985110df61d3a58fc3c3078a195258ec2fd118323041144b1b851600f258cc2cb13192c5e2e985d10882081258ac3750a1d27f610689fc8a6f17542e88537040907160e2800c96271f2c2e087fc962324043c549c996220b3c16889c89623165c1208b0d07a2229c2eb4b0f856204fc0864b0d8b2e02dc12043cf8b2612ac19983cf1617175c584c2cd160f0b2c02b4b058baa174416688a69393164c02b88a713912c0e2c9887f0a161adc0f283790a7d2c0604e83de9323177c4c84aff877a1fbc2df87fc95fb07240b841d18f4609f43c541cd83a2073257dc6c10bad2be62a985550015270605483d8809301244e049c38092270a4edc04913b528060248a00945b01245164991809226424bec04912f928160248a04800b012400240a5809202920bac04902e908160248204914f0124453441d8092107245fc049117d0d660248358915b012445648838092220a17ac04905e92206024888092c301244b0486b809221aa1d5c049075521860248860801b0124006400b8092002a007c049001d212e024884a8a67012429946e380921b8a36fc0490dbd1b7602486dc8dab012436a46cf80921b3a365c0490d9521ee024887a80af012402b46c380921b0a360c0490d811ade02486b688b30ac4155813f08b12bde02487330016003c006803709952bd6290850c95e70124218842d00ad2bc605a811f02420c542cb83d895df09ec4224a3d8092003c51e4aed85ce20ba575c58d0b1e27da509c04914252ba6278834e95cf0124360850a95cb012416682cb0536015c367835f082928fe024800f147d264e0a3899295c709ac0cb84d702fa125c3388679109e18ac44f824703660bec11449a78b22165426689a70402069a570c049086e10ec02b4add85ce176256dcad3106a2b5e2dd880a95a716e4566c5bf10112b0e4168a298b7220ba2e7c04912ea2b0c29385cf0d8214bc08d81251452085c1588ac783920652484c4df121128a64ba8a2914422afa561ca2912ea28842e982c9157f113c3ed4a818a1e14240fe81ca94e30124006800b001e1872515c50914561432536c9cf0fbd28ae24681fb039528a64ba89d5144301242198435040a22fa4bac04912ea17424fbc049066220f425284a913460e140f18056938b120c0c449bf873a0c4c1b3498580920d7c02b842b01fa104a4aec01301a9231609e88c492b310644a5c2a70a1d251610181fb0a15250627584c8927f040415846058c0a262c307493b8286026a041c083007b012401e414f829e0a12432c04906ca0d7c080810900ae219403647858fa205f43c342bb85761e12496c051089124ae3ea85150fa12316049810a872b012400588c486e70e541b9821092430b5c20c841102360e04224491982460b6a48ac2b302d206a2478c455118229b2475c049001a003c00586a2918f0d4c1aa837b06691dce100873287ef0fdc3b9473380921cca194c48b0651228e138892c86b7012408b8056803b09e44754009803a) (q (ReplayFast.packedGroup 6 0x74c0ed81dd0a16165414b82410182034c522825705761f5a107c5e5041e154c5eb420f942e161c0e981db041e0774285850d0b2a0d8c120890296d729541af8071137223e40a2845f01362f445b549b981fa04145e880568e9f064c4b6450789de141c4d582568a0f13bc0aa874f065a0f6428389b90ae62f0422f8bb8978323545dccbc116dd2db64d587d893730c642688bd308be26e44e8ca450fae1f443c387850fa61c3c2d2857f90be2902283c4ef177205543a783d9118a0d8c196834b172a11845eb89b917aa0b542c6848d0a0e2db40c680570afe079c23d813b041e038c07689d097af15545be8b3497ab142c4dc81c5039606ec481c90311d5072e02b81cb015a01b24dcc0b7015e015c50b8b7d0cdd23162088a67082d1d3e19a82d700a601542088417028226e404b88c500222be4540850d0b1a1d3c1324903801628fc5388a3d1492194c15c8a0e857720ec5bc86990d2e19cc317884f05761f443c3878514821f4a15dc90305752f4e2098b9506b6023c5e8ca1700d52f0656488f49773085410f82210cd61a8c32386530c3a0ae4507868896db014c19a83d9016602dc0568293168f097c12e803303420e5259bcb731065299e0a08b6c91ab0d2c238472b82fa1ec216fc42f077509d621283ba84af1f6441887990f8a09d416f8b3682ab095c15381550e56126c2508a648e571cac1c0815509f2095c18c8335077a10bc57984f103822f3c2ca848d11aa0d8c20382b114262f044ccc2f105de23665ac8b3491ab14341018bb5074e23540374847843a16742cc475b842e23620aac25702aa0a9e188830d0786143c4a28847054e10640a3875a9273087449c48718382143a12cc3f50f1d055612c83310e56095c12c8af302aa21c41de84fb03821214105850b05f212ec2cc8225044601aa438c3bd0662087427d82538b3e21c20aac25906621cac1c084ef06960d3412c8af3085e0f542188425077a095c2f28a6717a205542d082f90286041c14b859904a62366111818c852f16542468bb884a707042cc850b0aea0a5a0aac2f1043a05741298293038226640aa8b4704c21634287850b06c62be454f88d90cc92d1e1ca8b4706c614325e8c42515e6085c509823d12960754158810715460be24a5c21712950966395825707020eec24d84a109d613d412c842b00ae2f3e4a281c1179b142c287898986c6157a12cc3bb07022f3412c83c5080625143a9850912b301bc2af4259928a2f2412c898906c625624cfc2a7083126264a2855f0a160a8c2d088da84b30bc410e88db042609644c48449133e040409284190562026c1b181c9048e1a225e6c381042e297c22485e900092f1e36782cb110126263678ae513110a5e151829703cd095e12b84f70e562f2c2128bc697370fac5cd4bcb962a2e8c1f58b1297930ffc28483a70abd2f1e12b8331106d214e13a8852978b16644d8821b00d52f0e52287da9777205c50187ec96bf10ac02b4b158f9217043f64a5f824a049c1204a1b82e201b24e6c28717311d6e1d3800e84af1cac12b83ff139a25ba12bc72b069a0d2c3ad83bd084a10c41ea842f15e60c8c12b82631436297c58a820305ed2c5650b82f70b3a25144e6806d16be2eea50dc07300e22f0c10f848d142e286c2cc4999837e0034246899884af2bcc2178425077a13e42778263162a04e45e18253037e087c2468257030229143e7876f07f61f5a5e1c143027e01ac110809a97771654203809a9773026c035475b85ae0eec00983c30eb52cde3e288271062214c3cc4b1585ee1794533c203166d277e4ef88148eb71d6c20c4a5f82ba094c47a475b823604fc085472b8eb60cc43954a1b8976157a4cdca4d05960b3414c8b1500ad1cae3ad849b128a1cac52f899b028e2eb427b8325175d266e4cd875a9297284c120475b8e561d6c1de894b0bae0b2c166829b14ce015a4a5c75b17061cac5dc894b175a297c19189c1943619ba4a5c75b077a1cac52f8319040607ec17789450416252c5ce859502120d7c15889c114260f64056805705962eec27c8bc196d22efe2dc8079105d2eee5b48bbb177b16e44194bbb8b721ff41f9878097731d6c5c1872b14be247c1c988f900da01bc14d85d711d616e43374bb784e616923adc72b14be0b5c5b8888f0eb6252c5ce83a7001e01bc5d78bb589f213c42af4b9d8a1214342c982a7082d252e101884700d91d6e20884150b26252a395c72b06621cac24d894514be2e743ad84f7028e002c0078bae973b1cac4cdc49b128a297c48f84f714562ebc1e2899b001528ae09f806b078a104a395ca2b14be1cac5c182f6972b0ef45ca84129457297c3958b83077a01d410181fb03ea25144e688470b1a16541af806d069627041ec8b6d015e02b447c84611456063409d85dd173928ae1de83d91456098a5d9c833176316e44184a2b811a02bc0ff829304c11cae16b8b71139a1cac5c484110eb60e9c48b805514551cae16b872b001e105c19a859300aa2a024e6c203139a28aa5d7c689132b265435d4bad80160e7c447c3c5111d2e5e4198b970b49249e10d892697572de45d14ba9906e1174007800b174f2cc45d2c3eb0d752e8e3eb85c110652e863ec8b9f8b8220d25cec0af015a0b540f38056973717043e5425381e6094c07c4b99842a08fa3c2c7850f3d2e5e3e3826d0f65) (ReplayFast.packedGroup 6 0xa7415981c1038e015c09189c10aea2eb214ec225053a01b44aa4bdd85be24de206875b0559195627a8655149a06d424d8231094212ec04b815505be103415687570b222f7232ac4f50ca91d6e11289c0837706ec20b46558936128425d81b5012e05541a5832f161208c416f840d0caa1d5e11189368cab08c45ee85910566070402b811f0246178c23d86b908c215d60a2809a894312840698097036a2c8c0e08413020e10441b184bb02aa0c6426884fb0caa0aac46b875b0aea079a32ac393053e07842bf848d0756271c006457f8d1219ac32986550c8e2f8c0be857e8943025c0da8b230382126c28584a10eae079c2ba81f704251d5e04b81b508220d8c20981071646070424d84a1072612ec14f84f50ead2f8e38785a48977025c0aa8997041613bc25d8223039200344c1c107056512ee2758485036a025c069815509a2260c5f184850b2212ec2eb8b190a120b341ba805697c70c645ed86890cd6191c329817d04fa16942fac5f50d312f860da809716462f7e16585d6930713ac04b8485036a034c0aa831909a2260c5ee859109762e2c285837505ae10340e0805707b2048c1564bdd93822f6e112859893070e4c344866b002e191c32986a304fa260c38f4b8b911e270258fc3a3074e133a506c48912e2068c006498d837a05c20dac09701a6055418c85930b1e165c1de83c5036a13c44c682d70ea6072c33580350066194c037806b163e191c1328ae312d9263627b81b48e571cac3cc49838a2a283434c41b5877a0f145d7809702aa1d4c2cb840f126d034e04b8155042e034c0da838107aa2bcc5098983129506d60aa809701a60ef41ec80b7042e0cb4509898d00ad034e04b8155036a034c1dd41b5812e05540da8b8a95ab1aec56a86949717223c469875313812dd6083845f08292dbe3f289f987d61fd24b8cb750019169e3a9806f05bd141e22e82df8a12072c2af42bb882a06ee150850e81a7128410b832f1426034a0dac21706ea0b5c50984a101a70aac497894b03820d6a04bc31901a62d145e882df0ba2175c2d385ad0bb6177415a809712e20cd41de8a0709e223140918507073e015c0dd81b5148a1f443c387d315c61ed20ddc9b708c2285c15d81451531025e5e88b4505be034c2eb82d1040a0dd404b82cf0ba216b40dd8b8b118a2dbc4fc41bb8b2606ea5ecc3e90fe92a1e54380d4936b01d44da4bd7904e207c41687990f8a2f562a1819297a716442d58bb903c208f2557caaf106906ee27884f9039624cc2848a810a1e0f145da807303752f465be8bc0978b26dc2844bc1935620d25dcc5910b5608fa499c1cb046224ca557c7db105220bc3cd8aaf0f8d2eae40a8b998ff60fc43bf4b95842a0a245cc859916df059c3894b4589ee034a5a0c24104760a3405d40978b2e105c52a809692bf10bc4af4aad955a1f224b5c19712d52af62cf8b450b312ab61f587ca81cf097407382648127024c0194a2394461f6a543c145027a105223bc45f082a04d423b4a1b81660f62118c3630461283e0e2875693eb09ec3d940d381a60cc45e549d186c6117420847578a161dcc50d855e82df165c2c782650e6605bc01a42558ee227d43c4416f8b2e163c0d0826481a71d5c0b780d3077a0b5c1e282df06960cd40298255106d1d5e06983bd066a015402982d7078a164c0b782df0a12143c0dd8a80820b1cfc3ab872681a705bc16f80d3020a0d2c2e885e908be2ab42094257950e1692082c0d309f605bc16f82570bae27445ca8a7d118a0d7c102845d056a0414005800d149228f451f8a0f0ca5095e069825709f5274606989d109f50236046803293a305bc16f899704ae11845ca416f82de164c1de83c507760cd41a582d700a60154284850f150206ec4e8825588be09524e8c3bd106d06ee08581c5074e10520b7c16f04ea06ec22f841306962ab20ddc0d3037613ea4dcc7a307e61daa0e5c50903fa143a0ddc16f1372117413a8257065a0414005800d13810416242855d020a142c0dd81cb07b126e60b7827508222e5416b492b8bd6150c481c5c10fa917ae2e087d28bcb16e459a458787f61dfa283c41106c60f645ca8bd3098301c42af42bb84422d020b7c0d3063213ec12b82bb07aa2bcc27d848509a213040b78abd0436268425d850b03ae17aa15dc0d309f6095c196831909a20aec260899708c212141ec8bc5015e02dc25d86b9142e015a260cba1148a2e8c3e887870f0a1e7c3ea892b093209f442f871e8577104c06984fb04ae0cb40aa831909a20f645ca8bd3011e04f403584bb0c2a26c45d58ba1148a1a6449587d10f0a19cc24c4257890a265c1dd833505ae01542878a55038a2a0212ac41508e604d4085416f843213040c081d70481034e06982df02de164c1de88dd05ae26b20b7c0d305be23742eb85730bbe05bc1968a07040a2f4c09182d3142e1ae405488f4841f0b9c3da416f85be0cd416b8055082229540b7807508c1034e0698593077a0eec19a82d700aa142428789ad1502154c0e2883708be2352082c48d038a142a069c31909a2141c1c083bb07aa2bcc13a834b09de083c0388257020a101c281850513a22f1412a859100d6026c38980d3019a0a4212ac219030205c411f82550355041614b806b020a10640a28b6f0436026a14bc48d037e143a12bc20f0bca26e450b858700d6))) (q (ReplayFast.packedGroup 6 0x2de434c869f0d2e1a9c31786910d5a106c00c8a0f0eca1ba439488350f362ddc3d987c7105e083416086ed12b60b94171856902f20e341b58606941f04042f18b6308962ea408f8a0f0b722d9a20dcb790d321a9c20d8019803216e43e282e705412eb644784170b2e0f0c1de82b103922eba5d4cb23082a165c28082b097171ec413687c496d70ef45b94b63958616e441387c50a862b7200cc83500321eca5afc51f0379195632a8832932b2bcc47c4361975a0e4a123c2a506c210620dec097048e11fc255844912be2d644ca81bd0d9e2934166805706be223c2d341bd88fe07845e781bd14992d6623f85730bf5257e5e385d08afb0b2c367457585e20bbc006454b844a152a224c8d3030e1b3a123c09709ea11fc2be8449048e265433783c512be081c2ba8945028e2cd24cac3c3160d112622482070aea25140a389ac8afb11fc111875303922b041af83630a16060c02b855f020225143ab444988920f0c1e2868888932c1c4af8688848f11fc27a80970afa085c2558187030a11245838247040e0b7c1af83ff142627a44c98bad0d72180c5d7444987860ef41e28994848f11fc583895f1646169c037806b00da24b4579835f048e11222bec47f09ea15f41038575128a051c5ac4575840e0b7c1b2840d08120ffc1af87570aea2f725a2caf3143b24b441b457d88fe13d404b8a1d0afa0f0c1e285a706c6103c5a281c90eae142c4a2855e968b0f0c1e285a706c62d122bec09709ea287423f8b0712be169c5af835f06c607240c1850b1646015c2af89450af9257e1128109147a0e4c20c8bcf128a0d7c1b1805712be002a5afc097160e01bc5a2c06d0abe17ea583c365062e14241d282de95831d4c0e4817106c6142c100855e95732bcc1ee435d8786104c208810106ba015a51ec10907262ad4156841915e624b409383770891283e496847482ab1bcc0aa818892bf050c4af49ad801628f24afc125013525562aa8ac0925b109c5af491786c6154c284475b884a0f5a1a5cab515e50c4602a892c8543209c3cc883110a61f120dac1e105b505560f082ae812f034c278809682170f0c00781070831025e0da895f01a60a840da831102aa025c00983c3061a106408d810b026a13bc191834b1242178c23c4155836a055448b8af312aa0c342038ab50b2a1d6a4aac91701a606d4579848510e1245e18881b507022ae23adc1c10eb50c4627580d381a60c4416b81b507020cd41e182a1135a106421a8013122e283c085807305be034c18882d7036a0e0419a89ad0d9e245c42c81d712a9283e069831105ae06d41c089ad141e1b3a1ddc8250f2e0eec40e49ad836a0e040698311066a0f0c150892108560b5c20c80130696245c583810b00e604d423c89ad05bd2c1e0da838101a60c4455cc33507860a84490842b00ae0b5c507c91710e128361708a2286230c441928b448cd7165c2028ab4862313dc188457f9426085c5a0431181a60a840da838102aa15fc02b8101024e15f415685970446089420c836506c6071c03583108aff13d424d81b502aa0c940de4311947a00345d3429d8f12065c3db40d3854206d40698431077a0a7404b8013061a0c4420c810b00e60b7a14ec1b501a60554579829d03822162283c94b042e075433540d389f2034a14ec42f15e606f42ca848d156a04244e041bd90e207042038363037a2ad414e82ae81a70c8c0da850702aa0c64268809701a62bcc0e0875b0b2a123455a81090afd141e0da815509360cac04b85070eb710bc579850f080e06f43ad8ab48a0f070457942a1941a0a840da83810a0e2ae44da8a0f122e13c45e44a0f957206d45798323036a10040aa8a0e9573141c0da83ff04ea0c440e589368a0f283415081b507fe126c27485071789283e04b81bd156a089435c4507854213a424d8a0d036a0ffc2834a0d89f20a821ddcae30f850a861508311036a0ffc0e58937077620da4aac9ad0ba50ff65c0883087770c8c15041bd844606f415942a1836a055404b83ff16d60a842ca82250a1e072c344806b03822bcc5d442a1870210044ed83fd05660a840e08af3077524de22e845f001d06d60da8311061a12ea46bc7a102fa1e22193c5d7064e2c1a335ca130555195617387c289770f0c52a82310396003a250c8110fee0fa43f342a1893616620ddc84716c506d60dd81b5012e12ec15083930822104c5918be1053e041c0f084f906c6025c4e0848d141a283a150c4bb0376025c0aa8b6b05420b3416585d100ae17741ba888f0d710a8615084bb02aa025c5b58b8b0942055404b8b6b037606d4069839f081a254416b84f107b20a740918ab90b3112ee0dd81b5012e05544c085d709760e4c591806d00de07045da88d68977055404b8981126e2e2a250c4f703750a8627c81bb897606d404b815509422dac32a895503762544447841700da01bc150855f0a1906ee0dd8375161215d232ac95502aa025c2508b6b0caa12ec0da80d309a20d2c3354b6b8ea610343ab466b856a2dac2c6859512a2223c344866b006a00cc323865304ca05f41b886a892a31654206895096d70c640dd837505ae2c240dd840d0eb60acc0e081c70a0a015c091857f16d62eb24aac09702aa25544c0c2231301255625d86550942025c069815509a2175c18c8b8b081a0ab4112857e8aeb06ec20687570462) (q (ReplayFast.packedGroup 6 0x203440b878f17aa1ef254eca9d0b821e6a54ecbe3153a1ff45ea87b897c717044104a9d953a065c4b5863d0d02232c4f84a9d87d21eda010c57917c208545d78593078a0f0c54e80210a5a1b042e58a01047a058405888f697c3176c5a486cf0a6d2f761068b1c8bd717ac4144bd98fca2f6440746e78dce24a205fc395001602fa5e6c903105d2f1e41685431069130603984c096b72d6c3bf4bc5870a14fa5c8c7ed15772aec3fe438d801a2e42096c47f025a16741448215129a0e341e283c3095606840c28bc18066222233dc67b12252a7610a859d0342222454e8143128a0bda474c8e913e52bd60058af4976b0fa43e74bb187d21ef2474c5b913e119a62ce8baf051223a41e283c30cd223dc0b089c0975f16745ca4bad82c200d25cac289136208545ca85991532122c046499f8a76267a14bc6cf080614bc14b4ba990e61c8a5cec53d030612aa5cdc7c112d61e525bcc8a70bae12ac0f082d296ef2d641af850896df107427e842b01fa10525afc3630df50b6615b825683af1b0c0eb82d88ddf002c00686ef0ca521ce1af88729217014c1c2890a96b71fac1f687fa8a9b0f142a64b3788fe245a29cc6cf0a72263a592c6dd122d2bd6006800f0ca50d2e200834a8977122c1b284ba92a7164c08489530a950dae028836a953f164411e470387861c0a51fc5bd0f9528d60598a3483d71a043488547096607ac2b44645918a1912510c6c1086a1adc2ea4009892a002424949ef8382152a4cfc4330ba11c2e2288adc8d3b0d7c5844667816629f232ac1010d3a0eda2bcca2112e9108e02386670845034e13682488033034c00c84fa85c716e43fd40d381a6267c217885f0af2025c32a4259877a27ba069c01904b21e6c41a882110662d6c14086990ce618bc0698a3f102e2dcc1fd878105c61ecc160870a947f0b9459b45238a4615ca51ec18b02ce058c1dd498d844626324f6cb4d1065267e12c8b36927f088c158489b892e226c376493b83f60ab2485c4111216105242fc42f11b9217603b86988f27003c54f46e58b821e7a353c151033919561de83d68b0f122c1b286fa8ae70d7c3a943cb844a28f449d800a87770edc1af850e876f085c49f805684b3096429083b686df08142ea4259876e025c12c8b5f06de10bc2eb86450246170402b82cb0fad0dbe12c86a7003209641db809716be0dbc3d783cb077608745ae814705de26b41b1855315ea2e740e086ce879709641db8019012e2d7c1b787af077608745ae858705de0bc42c9891713590eee3cb8279103a05f43f488250f8619541dd8197125218e431783cb04590dbe1028b590ba61b3c2b981c1142e21641b7458785e20bbc4d683630aa6267c28643ab891a088c1d5454d844a28f228dc54d067612c21dbc25917610dbe2a5868884b300641b782590a42161a12cc36f003209641db86e5085e21745ac8a3f0a351b9600c836f0b0f16e440f457b95e62c921b7c259077a0dbc2178521012e0f5a1b7c2590ac213442c385130a4a15e42bd86dd15e61b945b7836f0f261eac13e89ec86df2dbc268836f17c6217c0694b6f95e60ef405b83d88dcb11ec08e8a7c8b0f161c2dc88268b0f096456c80970ac20dbe2dc8a1d0dca1d843cc85870f621cac1b7458785c6161a5b1c2171426247256cc09705c90ede291835f076e0cb4216838695730fec396484180fa01fc180425996de00644c482590fc621744204a3f96122b6228dca450fa1096642e851b04b11d9e0058a3e8a372174290809716be17142b085c115721d0436487c916c61e8446b836f8eaa0a0448086990ce618bc114876714820afc1b7851a96c714841028b59042e173c367857303822d8c57a4b67871212c25b1c40705612d7e290835f076e10cc1c34b5d923a2c645ae4b59840a175a55cc3f514392a863a083eb0e89247615682ab02022472546c5b90fd5096612c8788943b1704550470389161c0a507c74107ea1d324c4c5b9170124760e0805691fb1b3c591485d8852216e2ef88dc90830fd440640d389a20c6448e80d2888b07542224769857e0bfa051c0a3057e08ba08ac135022a056a0dec28105061da200cc85b106620a400c812d108220bc23f8527037a12ac3ed817311021ecc577885d11f922064c48a0e90b7216c353812d0032149c23f84ab1082216c4404a0f830e1b3c52648818a4e22040f086cf0ba217a43018b9b162926260f0852708fe0614102835f150122062eb8881085217a242dc0190a4e06f2420c019025a14c40de884108fe12ac0c381850d9e2a04526835f0409210600c812d0a6211fc2558b590ba222040f086ce83df14c42148a8c803300640f78bc08eb716f441a46a78b821f5a2f9c9890a15127e067803288371d1438485f2871b127c2948a0085c70ef442041ef80322df20d0c1ef05c606845e6436b877a02dc55c42e5877a1d6a171c16903dd07ce42d822c82f30ef42128ac8825b1274069401989a206f4289849f16be14a420e852b021e04041718019043a0b940bc82b517661c3c5f186990d3e1a84353862f0d2217f41c687650dd21ca441488350f361ecc41785c712b60834343836b0ad20c0c3b381f30a8a04b21c6c69f0d2216e44138799105a08342a1856885cb10c450e42e38202085c5098a5f02f30ac42808bac803306f420e852b16be2ecc087851309a2) (ReplayFast.packedGroup 6 0x24bc0e081c705f20eb4039806b1456157c055887300ad081e50982c506be0eb44e083c50212112420c820705bd15e62348217031611140f181e1179e0aaa298c35f1425112629f8bc510f10eb61b283c3075a14fc5e28383123e29544de8460875b0f0c1b28933160e072c5e489208673085c15382c90af20ce4012823b051a16a408b859910ae22c41e28b8700d60be219cc2170316078c5e78b18854f167452b8857006a2f02096c4690036028c10b847f025a0ce427982d702a6147c4aa84a7030a061c1978b631426015c15382f9132601ac1e280ab07950ce600d8469042e028c0968339075a163c224851d16c60b74233853104ce18441f487e70f121dc44fe88df0c9114c65098b63042e28b411e8187022e0edc02b81c7024a02ac17c897b082d119e14684668a3b11fc294835f03960b7c4998bc90652106408485a688cf085c5098a2d047a061c058805688932ec43db43ad91b6215c1e286bb07d21a5219cc47f042e06140e48ac10a5614a41db412d88fe0a242ce894d14ae215c36c812d09e628145c7412d8b3a179c09688e6814711fc2938449014312ac04b84a68037028c3fe82e30146006c234853108fe149c050895f0b9a1b3c0e08871179e0c8620382ae8143149c52684bb01422c22051c0a30c2211a2183c59d043a097214ec3390961028e1f480a284ab0404159415389e617aa051c01b0fca054c051864d0d1e1ac412a85430fd909563f081530f12136c12a804b0f6e1c2c3f642558fc21e24106856b075a243c3d0848f04aa0af415f82c1060d028e00d87e50fda18ec3d080a30f1209e43db829d12d10c1e3a086c90a390a164cf8b0882a71f9c2988a8c8147012c1fb401b93ae054c4e98a71050a1fdc3fa87fd0a86134c3f8815311d211a400d864d0d1e1ac43c58279041a064c553856b0f72144c2ce821d10ae028c16e84670bb1028e58c8b5d0d9e02861af8573111e1afa00dc7f70fea134c3a286cd0cea189c31888950f1609e40be820d0ebe06e405185ef0c02028400d428588d218441f4815394e21f743f286c90e821c143f087e30fda1f9c26984510a861e2446b8279041a2a9c28c80070c9a1a3c358856b009e0bd41428153167d001e2a18aa70a32145c106827909a619d4313867f092e001c363851b060e0c8432b86590c1e011c17582bf16392a9e5538558818f0b9c13480c6944328842bec5d10afa174a595c7b115a316e43d9410b86ca042a54ec311178929c6234897d91d214e62ed853912f929761b1855310ae21fc0374a3b844a264c55a8919013524562ce821d122a099242bc48b10ad28c65958ad092f70d940e4806a91df16e43f6486f8b721f1233dc67b0f3e2a745b6468b8bc20ee42db89c3159519ee51d8a9d166d17ae23f8a5c88d32eb44ec41e989a619ec4bd41db8a3e178427c83b911de162c253800d03b60622010c5eb004211a422e845f10de1f2c53881e90fb61f241138b7d085217742e885d503ca0b4c087811f0a2617743ed873d0d8a1c04547847b0faa0ea42a185270fa2134c2b3868f0d1619d433f86ad0926225428d804f146121be2348b370bba10a42e885130b82149c410886f0f352d265a485ae96df16bc2db859d051d2d2600185b6966f16f45cf48ef8bc213e41dc88ee96571e4c581c3e916612b46005800f15a111a623489d895a3003435d45318bb613cc568853093370dfc108402180422e8a013c5df004d241e13c8796912b14640bf84948377088c0dd48838a4e266a302c281112914de2ee88828333167c48340c98bbe2d243718536818f092406480c70331007e00f860483772d940dd46558caa015a1e5c10907951b9e13486e6912b138444a41eb89a607aa54fc1c91605219628088648ddf003c3774a3588be2dba283c0550a0d28ae0a38a2a92e3088c4b849a7802a269a506c4311469241e2448906928311f44a0486b891a21aa4d7c295141925662418b9c921708645954135826a26ba35ec30d0d7901260f2804888cf119c180454f80fa01fc18142f585d2153c2ec42d78a3e2cda010c02117a20b5c2ee842905ea163c2d742d797ca2f44010890b0af22f9c1fb828d05ae16d436785cd0b9216342c88a9f0476029c0ea818110b2142c036895897cf11fc2938881094d0b5e2da858f08220dcc16b4be597a2176c5f088dd0852242a13ac2750f9114c64cf853106b1253623f894c940b06145024be3851a16da5ecc7a107da1daa5dac5b90ff91b2e2f083b90b5e11e4238858d0106056449686cb0a66076c2c548a5839622925d6c5c113e12e6e14686fe920b120425240df8bc216dc06f808284e309c448242d785ae0d3c189839d068d2a3654687ec84eb1f2c1f6876e81bf17841dc80df08e203c41848355061609d2041c5e1077211e4238812102b601cc04148f78a4a162a36cc215078a0f0c47b8bad0db1045e047811701752c562ce8a90914b18d4287402197a200841de842f07b223e41eb81170d82025a411c7950faa208c40d87ad114a2e6a50cc5dd08522862010c01909ee008253fc11f08e90086010801917a2242c2ee8a7e92172c545228477976a1f2a010c01917a211dc0108bd888ef177421486510ba208141bc837f08ee242a54ec5dd0af112862ee88c2804300645e88be10af216b42ee84a100422a743ed87d10f0e2f543da4a9d953a))))) (q (q (q (ReplayFast.packedGroup 6 0x178427c80ab0d162f8c22e80828157006c03484f90bc216bc2ce858d0772033c05580df08be29d40fa82f8815713e4365845f0155033e00d806909f217842d7858d0b6e26441dc86ab0156037c22e8acb16de03c454784270802276a055c2d703b501a603480d101c6006c32c80ab019e04dc509853f00a227bc2bf4137884e0d7c5ba888f14ea0be443f81fb1382122c28840cf842e033c246848b13820424188845d08be236453a81fb0a621602055c47f0156033c295892d076e071c2808b7505f1033e4a28bcf019e0eec17c892d078a25ec5ba40e381a201a410b801b01c61a541648a13084e0eb432a835f111e04dc28985b9105220bc410879b03d215041d5866f123e215c2c48936826f0d7c447857309762702071c0e300d1045626d890e81c702ac5b140d180d2006c250859d0512034437f811513320ec400d845d0512167410b8baf10ae0d8c2c983c50db22e242d381c9053608ec158823d02c2101444480e308e504562ce801b05121bfc250821704ba097c34a8a13058a109c1da89110ec608fc071847308ba045446c40cf928a2f3c17c892d08be2c8a034c01b019e04dc067806905ba006c142816f0b7220a441787c70f661e6c160820d032e1b9a0b7c827106a20b43e281f70f322f1c31e84db115d04b62c0854b044601b2067c06900360bc417781bb019e04b446c845d05e20bbc46c821d0b3a215c0b783630352164c1e28b8904a2169c0e4841f02e104b600d81bb019e00f403482ef05e2167427b86ff04a2087423f88db10ae295c1828255060e14ac49685e508ba0d8c096430788fe129c2d386f30be5095623f88eb0d460d8c0e4817109461d4a0ddc01b00d20bbc178804b13ba0a2c2ee88d908ba06a62ce816f06c6164c5c4887f0a3a150428981a10b7220a441788210f662a9c3cd41a1904e207c41687b1154e1e620b6c5b9075901a60348255003604de32c8bbf075901a600d8069022b01c403a821d0b3a071c42b82b3021204dc300806c819f177421485d5059a2c241da813a80d308742ce80690cb2034446c845d0762153406a891504ca040408a81a9130e05840b482db08e605b433581ba80d308742ce89dd0516177412e825f01a206a44c380cf00d205b408083610341034622f80d084ab006c14284f70d560c1c03a847f038e0c3410082550d6a1afe11288d084ab09544c046b593f60c94036430d838e11fc36f822506190956111825512e10c360e3847f075614444fd830d00d90c1e14286ab0d6a287c2c6858f0b220c1a142c42905090c1e50c80ab11b2247422e836313a20c1c024854d0b4d1ad62ee86ab11b211741b1812d085619a449642558de609540da46ab88be194214dca13053601241bc84148d2b085c49782ab020204242228b408b1316442c681c70dbd15fe0f1857e86bb24b41ae400380061eca0fac1f50b1119a623f81c1083a143a32cc5dd14410a162ee82850ba904b648f839308fe169c09684148caf24b4591430786ca247c496804910e101a610e82b3038605a448a8069060d05be10e88570c022704084854d08320d8c4cc41378b2e2d1c0b7828b026d12a625481e30949195643787c68ca3042c083854d0eae01aa085c07100e6042a068c10700e20874178891505662ad42a680d1125a25ec543457d8bba10a4328857d16120dfc238461180a6014429f46078dae1c543a886068b0324ec15841f7904e1ec43cc86b50f89021e2c5858103ee021a298c5310a1918061118a5086f70d541a9837b0421064e3c387d103261ed22f5c1231499171e17382488b6324ac2e0820f0bb11616134826f0f0515e613482488a4707840c7451d839206843a9850b060e0d8c101855e883f078c0c7436183ca0b6a19cc1e508910b7e0f089e8854f00cc01a8260840f0c8443840cd86c62e2420b40ab81560332096c1010839033623f852906be14745c482de815714a42b9401b81561ff400d846905c62f84051812d0672122c066412d81462f842468206819b1afc1e28232815711a400d80ab019a085c24681c90b622d542a9800d020e0ac42918a12819b006c0558469042e0a9c2c6841f062226d405584690036085c09682a70b1a164c5ca841f019a2be4188810905f2002c1b08ab5055a0e64024808709f21612066c1090b26085c06643118212164c4a9853108310a9e00d80ab08d2085c1538311042e16c42e3431188d2006c05585b1042e0a9c5f0812d083e2b542c783650af22954188818b14be2d5c2a085eb0fca1f8c3f687b703261e222f5c3e913e2203c40687bd03261e3a2e3c3c50212171c066c0cd07ed171e08482f900160d841568049122d033605380cd013516c62aa81c716a915e600782f9164a014c5b1441f90ae2974036806b146102ae234801b0156164c245848d0466219c1f48a8c8467085c164823313de2c6401a806d00d600cc49842338d9e234c2968654815704b4234801b042e02ac0e482070bce08cc0b88669035607fc10086de846711a400d812d0156081c2f38867039205cc0c08669147a0edc2898bc506f221fc4db8b23082a163c0838a7513020ad411985b109a20eb42bc85b90b8e107c3f645798d5619d42dc849510410eb65eb8834840f0724008821705922a9415881010d822d045e78a3c815711a400d8217054e0ce42bc82070476090414681170562) (q (ReplayFast.packedGroup 6 0x17cc1f58353002e1aec26f833115e90fd62d284d1001a003c00580370062211426a838d15ea0d4c1aa833107721aec1fa87928be70034007800b006e00c44b283b909de0d522f2c6030b4f1d2c2df8b348b1310e441e457f80a2070457343ff87ae0ffc18b44218b3611f421089e48afb2b2c039876d02b711c423c812102b50f761df832b07ba012425545778a2a2e4a2abc051088d07de10788170f8e20d43fe87810fb61efc0fb454d85620aac09f8a74841f288c4d7820e8a970b9c3dd4547956a246415645398e0624342c345318ba61754297884a8a4b145c321451d8baa14bc37144ed87b60d5c2c983c10aee259c18240dd81ba2e42266c5d30ba20b2c37144bd80922c5a254c32d07bd118602b88a712fd0cfe19f846085c70b8c3fe44a187360e9c23c449d877e0f04337448789ee2baa07cc0b7051a2bc407c44358bba174c2e88433887a081220fc3f10f01103610b823d145a02dc0f180568817166c4a0416b82d616442cb859505e613242ae84fd14aa0032202c47f083a12ac0c3818515020ddc02b4403976e226456e43cb830e129a1c6c00f07190ea61d4895a877712c444b8bb6876f297c5a0419b8a8e066a0a7c111029d066e0cd84b2875f0fac3844345875e20ac1a2881a875f26943c88796875b149c51382a509550d2639a8a730e610d16271879486732e3441d87ae81d70ec41ce847301d60d42190c4eb08fa12a2188c89d0b490c3609c857a860f11fc25442d7885e14bc5ef42bb903e1ec43aa8798855320b426f881e854b127404b42a38582095a14fc21712960b140ea82b0850b1e6440f87d911e21ec212fc15d023a04841ec425188fe27da0fdc7cb07e21dba0fcc04903c619b20fbc8750c6e292a052c0a504b1070e10d887c837717742d741378aba1442096c28d128d038e242825080d3008424280330042166c03484ed025a038c1d781fb0019038e010859b006601a4276812d0a7206ec09b85510c5204e45ab810101c60a141a0825083530b9c3e240e381c6097c57b412d87460e9c263406980660084034812d04462d9420581c2825b00842cd812d03ee00cc0d483c30cb21ae20d4c0210b3604b40fb8069006607e4083814700d606a445941f980661964230412d80d200cc010812d0b2e102c14f81c383f2166c00681c3056613c4071429f825a00842cd84f1037504b60108105025907ee08381f9828e1d5a096c021026e01a401981f909d207ec09688d9020e0a14035836514aa2a742848097097a1c0a0fdc02103f213a4034803303f604b6105855d038e14442068365067204b20fdc45f11b107e60fc81fa8537179c2d74285828a051c51d41f9804201a4019859b08be037c07181f904bf15740e385110d7e0d9401b41f988be24dc005825083eb07e40fe84c880d300cc010859b163e01a403a80730b2e2e2420581a5126901a60108207004200cc1d183a700ea211c567403380421214010803303ea01a2123c0f1007907d610383630ab62d7c5c4892d082101a601980210dd601a209cc1c10a4a142a034c02109e201a2082c22316c901a601080330afa01a40fa81c90446166c08280e3020e0ac415a825f0272091c14d85731425091e010859b05ba16d4133828515a20a5c2dc882f048e1e6a14bc5b910410a1641687990f62207c3958bdc827300842cd857d03ea038c09c8a350ea6129c252840302c211cc1a484cc84bf0724111859b0afa07d40718107056204e443f84c709922a7c201816111e609561a4847283eb19440fa410580d2088c5b2802080d3008427880330afa00842cd81bb00d2195c12a80e30a9a0414128852b06ca003c2ae872284ab00842cd81bb02162f6c03542478a2a0072055c053133900ce4be8021090a00cc01080ab040f0d8c2ad887e83330e841ce8198815702ac01980210b362e240fb8599048e01ba019c02109e200cc0fdc5e714f600820ddc3c3078a0942071c0df0e6e21ec26440358b020f2a019c021090a02ac010803304462d941118ae5052e07242eb82b102021b02019c59b03ee06ec071859707862e1c019803500d6288417c85ad04c1038e2cd81f70b32211c1528413086a0a8c0718ae700d629d20fbc3c517b506ee2cd825107861664103843501c502ae05585390a9a0084276859b090a06ec2ab84c7068a07da0ddc02109da166c0fd82230aa206ea0fdc539004213b42cd81fa84a300d401b84cc840f1044209810701be0c4c01b41fb8a9a194408285510dba1cfc3938101170e228209bc21710f902ae010813701561654243848900de04242a68393156a1b3a055c137015600840fd899703522a720fdc13700420e4c2ad891f03ef0eac03741378042121409b80ab0042166c0fb8a9d09e204162a686510416003c0068037020907de09b854d0042166c328891f09e2041401b81f5875615740064105967604120edc341134d06ee26481a302d2260c57b41378042121409b81a988662c2436784350d82070410341378042166c09b859716ba14b41af82bb0bad04de2cc88fd053e14bc2eb40e38d820aa206fc4cd0ee6131a068c55b0e8502ae05585e7111a0082067c3a1073a131a055c02109d211f40518a210a4e289c05585cd0de60c8428740ab8a4e2934252832f161101a602a84271645008600d85a300d2008433d40838b721dfa034c01b00d2) (ReplayFast.packedGroup 6 0x205a219c975086603d2283c2b1055604fc17c447586ee26fa1e3c3c716c910c6218802087eb0fd41ec8a3308df02b40354393923e0e4c035445980422b6a222c8290f8e1e6c4b587da887f0f0c4504421839224fa20fc34106460d3a206ca6b0ef50fde24481a3138e13221facae1165d0ede05b843b07b10e361e083bf00d60614521437f8dc625d2041c0830f01062e0f1818a863b0c74400437b8b2208ea1acc3c5078601aa18ec4df10090c3e2cb83d685ef03f420b42a7890a224214fc80109c21e3211bc7e309be1f9a119c0b505fd07b65798ac883ab2bcc32241958b1e2f8c56480b517a62b820aec4f7017e0cc42438a1f13860d5c237883d07be164c11b40f788fe149c2e884a507020d6207ac5d501c710fc45f40bb81761762037c28904790096071806f004a0b241e080af124e061c42583d880df01b403785dd07ed038e03785dd01ee009403682c901c603d2081c41f102d03de0128013002201a41de823281eb00940088217059222c404785070329038e1fb80130022085c0578927047a0654144805503c6075414f854d02060be403a83670a19009603780250bba01b41fb40bb8b7e150c40240258176234c07188a7016e009425183de81c703d405d88d3042e0b2407180f700ae02dc56340f780de01b41c1837f04b200f407b85ad06ad038e03780f50176234c2ed85dd05922a940718217056204fc14489c30b5a16a42a682f916a201d44cd81350b261324565413587ae0f641c1835a81eb02ec29788d2817701bc03682170592172408e84590176070442540bb876e058c0ea806b01760494058823d090216b42d4830f094902ee03580bb00ae08f40ca83810b5a2412037c2c90baa03d4037811d885e01a207ac2c90baa00dc10b8011117e02c602881ec80df0b242e985d5070a00dc10b845903b2212c02b83b7024a058c0ca406d842e0b2414689b3047608f403480b1014e03d40ea8057023a174c1c285d480d701bc036806b001503d610b82c901e904762ee82c9051a26cc4f885dd143a0a3416489b300d216fc53640f7842e0b2411d823d0e2e111405b80f5961e2a92071c52d0819036650380b70d8100de164888a8063149c23f8a5a802f133435b851c80170e54007800d0e66002c09a80e30cca005c2ce828b054e096c10e82f6802f2cd4005800d001e04d400b896d01c6199406c838d006e00c407a828d14921d9c27c835306320cc432985b901b20e3409a800f001a002c3518ae310aa1d1a07ac0e30cca03641c68017001e00340058031072a03dc07a85b9023a1a8c0ae80ed8bbe10e446e40e381b20e34005800d001e04d4598803700620fc4151879281b3158409a800d001e002c01b803101b2038c07685ad06f606ec46c40ed801e003400589c1002e04d405289490e8e158406c80e30ece003c006800b143e194c2d78b31166a118c2a180ed0f260fc433289dd0e9d03b621c847511aa0f7c076853681c7005c09a800d001e002c01b80310b1e16ac2d4837b11b2029421c82ff0a6e118c076847481b3003c006800b026a005c05f8653128e1d1c1ca87330ece036407186a911120a9c12d8a49063a0b742bb88ea81b3167406c896c81c7003c006800b026a005c05f8653128e1d1c3b380d997aa2cd205fc4870dfd005e09a800d001e002c01886bb16620fb43328017017e04b41fa4017801a002c0078031006e04d435d8b3107d21e4c151801707da1994071826705160a344b68a490ece083421084f709e2194c3a3817d032e06cc31286730c5e0362210c135001a003c00586bb16620fb4332828b006200dc463842107eb00842d342a389f2214209ac135001a002c00789ad16620fac35d83bd0b4d04d64d6800d0016003c598896507d60fcc35d8665054604d452442a3959205e421c85ba826b04d44b689ad16620fcc332800d001e002c1f586bb12ca0fd40718031072a169435085fd054603cc0a582ff11d62cf41738b3485ff10e41ec42a3813a02cc12b82a30be504d64d68b3107e61994006800f00160fac35d896507ea04d4071803700620bfc14387671492169434c86730bca194c0be861d0d5e0d4a30ec767001a002c00780170ca626b427d861d090a150455e86050dde23aa2ddc8eb0b761d2a30ec00d0016003c01b87330c3213ea17fc9ad16620fcc332800d001e002c1f586bb12ca0fd40718031072a1ccc07b80f504b6052c0ac80b505ba29242d286a10bfa0bfc59e85f3856a1a8c21c8afa87eb0034007800b00620e54133827b0506292433280f5166202d45d24135935a0034007800b174e26b42f98637135a003c006800b00322594006800f001600dc018813507720d4209ac1350cca0fcc598413586321d2c3a3800f001a002c01883950c8e190c1e980f301ea13d41968159026a099c329876700ae0fd4007800d00161a6434b8673109e29040be8a49050e0a7c4b6896b0c39191e21c85bb11d5190e18c800f001a002c5648a4909ea194c3b3827d02fa290433b869f07e918de4d6800d001e002c01b803106aa0ee44b240e381c61d1c006800f001618dc00b84db0c8d18de006800f001618dc07187470ca6135c3234637801a003c005803709a200c41aa83b90f260d4c1988b030d75038e006800f001618dc344859b09a2003c005800d01c518de005800d001e00dc2688b310062))) (q (ReplayFast.packedGroup 6 0x3465ac879e818b144c06886c10fa2199c26f876f0506210c34c867309260c6412c4063889e2df42e0842f08ca168c1fd8a070ede02cc3608776801b1f3c5be844f0852216c17385d9001a1e7c3e78b7d089e10a413982450faa16c4176848506d61f4418288430d3219cc0bf86a10bfa137c2a482e70d8a1cf4380819f0c3e188c0318563018a04ac3b4817686d70eb45268173056a2c742b28370833f150c17384df10861a6434b86a10ce6213c2fe89690ac6019c3aa819e801b1f3c5be844f085209cc12286c50e7a1c0406487d5041e16c456e84850a8215245bb8513001a1b043e8810f09be210c48486990d3e1a5c35086730d22213c2fe84930b8e25a40e6831900ce0dac3e48609063e031400f435b93920614086417f8a3205fc426431b813e08b20bbc495092605dc18d414f89c2083447f8111029e183c292895a860b20ec10785c10dca1f543e887b50d4a210a16ac10d0b310b4e13483ca854b0f0c1ff428989a62252131c94f044907b61de81ec804f10e4013419b89a6066a110c21d0a6d04361df8220815f087c086406b815e01aa054c0a900d5029e053806a821304240354091812201aa110c3c100d5023e047806a821b08840354095812a01aa009c01302190046008810c81ab004406a4255908a24942d24251816610ec47641f5893a190a0eac5c10f99070e293883509ee070c05f86370c85070e0258b90835306a441a41a385a61e720b5c30504a1055e4d0897900d50526293812981fa2b6a056c06b015a0f6207fc5e7129103f629580fd077a2bcc41e40fd81a200cc23440d18c06034206bc92d0bc9003601a80331796035c295892d083a11fc1de89d1001a0bdc205400d8a5624b41de89d101ae2614280800d03460f5c23f82a5094605ac0b840d78a5600cc20e80d101ae01ac0568a7c81af0ef41b2832b03a9034601a8033179502f61fe8bb511de0fac5de40358a5624b4019841d0a4e11fc01a8011078a03fc20983f50042166c0e185991292024423682d5025100d6295892d08fe00d403583c3123e0d9449b83f50042166c27481f5026d00d6019841d0a5202f401a8219030a2804146828904c6034401080b714f903460c2821908fe166c43e84e907ee102406b80d102ae052205ec52b125a00cc20e852908fe0d6c07e8a7d0042166c274816b0b32103c205855b16420bca01ac52b125a107423f80350b1e0ef401084e9081210541b184fd1286279405e8161001a23cc0ab82548813117c22e84090817002c0e28136806b14ac496841d082e27444c284fd001602f40108667006a29f205ec1a3081500d6295892d107a02f2019c033006a01a2019c033083a040429585e3125a117c22e800b038e194c1b2822507f2195c41987fd07d629f43f646578066178c22f845d083a0404295892d0016194c1b28225038e0fe429385b910621fec1f58a7d0fd5194e0928b87082d178e01a8836824b1d5c599887e806b1074080852b077a2bcc20b83650a02089415883f9115900ce20e81010a5626540198837083a040401a8421024e149c28f852b132a00cc2f18a7e806b1074080843f044a14ac29383930ca601ac0248125078a00d2329c39317120d8c20c811b0212015c194806a844b088c11240d181a2002a29dc53b066611041c340f981f2015a328c0b51399191e13584d713fd162e0cb826b09ae29e20d7ca290fee20b4036c1af0f5a01b45e641af835e089c2c587e707d220442ee85bb0062005c41146458a620b2c35b884b0ba1162e41785bf100a09642ed832d1612240a0d7c7f7129228a441685dd10220fa43f389470b160a2c3e081af103618b638383310b92278445341af8fce28a44168795105e2bb40d782b50bb616fc40245db885e281c0598afa835f09e40be86ed163a18cc3168677109e16fc4948805035e1abc12c458b825a1eb2169c2e70f6508e609181e104720b4a29ecb05109614f44c7440583fe06aa1e5c2e716390df63c085c10edd03ee07d82b2810f13e404341dd93aa1f6a043c521010d026e04d806a810f176c2e881dd00aa0df42ed808683bb0f2c2ed85d10ba6049c02b8205161207742c583b90bb610142db8461889e000a202c59b0bb6217c00d43cb8bb616ba031c73d0e02018a1bfc5dd086a0dfc0f280f4806300c4322421b89ee2e6c2c68591079611841688646819f229406786bc806f086410d806a800b00dc2938975111600140938404879714f41e54647851a2ca2322c47f0a4e222c2e8812700ae078453245fb8c8a11fc0348367074217ea322c47f14b100c629685d110c60e04018446189ee1182112c22500d5190e12887db077a275230ec47f094a129c45286f30bdb1af41d0850a893b089c00188210bda0ef424e861d0c6e284441a4637844e000c2f683bd15ad18760e4847f094a16b435e87528bdb11fc30088db13f60894195806a8aab16d42d984f90bcd154e2a98555001517964c28a548b7717744ee45678bba17422a2c4d30a8a2d9c2b3431b8bda0c6c2f7413f8a42155427f855309fa002c09f81470b76179413182b10b2e106456d45f3842e0ac22f2c2f117420bc44d545bb80922dc456d45ad8b26142c1d0850e86f3142c288837906cd16a60a3800a8b4f22d446481b28aef164c509823507b20e041ed453785de2b7a0d9c20d09c206ca28ec781148e) (q (ReplayFast.packedGroup 6 0x840f680b511c20c52081c7fd0006040a0d1c3bf07b20f5c05986c1064d067e00189f0832b02d40d14121832e09ac0be8647144903763d9882109d207d425c40058bba0012001c0dd1052048400185dd0bc205dc3d98bd1042e2b6c01083bd14fa0edc1728baf065a0c8c02b8b6300d60704202848d030205c2001c00309f220bc0908821033e1ecc21988350f36037441488c30f8e065c557826f0b4e05cc0d785ab177228b41bd8123076a11640ca8437027506be41a879b1052230c3e38197104220bc13785a702e614540f48541155e16cc22c821712f206bc0ab81c9075610140b841af842e12342bb806b0481067e06e88290242000c27c8177043202940ee41778f3609e44178821106a1454558412189ee000c06e85dd08fe05240cf845881bb037424284f10b3606ec41a812113562b6c10e824c824305dc37584f10b3606ec09087c682ef13c42cd81bb090a1ecc3ad8007042e093456d40dd81ba1ecc0ae87ed0b362e6c55d40dd890a05dc02581c30f02067c06e417789e2166c0dd883502ee16f400341778dd613c42cd81bb0f8e048424784b9093a0caa090c82f106a1e6c410817d0a2a138447d872e8163142c28783a106cd01e64ea8006800716dc05885af00f2133421a80070b82000a03cc5af0b3a2524058807907620ed42db815315b600840bb842502da04820c5ca1702b7271c2af41218b3a16442c7858d155e000c509823f13d2002a07ac5bf100503c6155854d0a0e07fc26440b182a602c42db828b17c625242d7800301e216e40b740f184320662052c0a5004102c603c83b502a602c44a485af16de16342c8859d06de0524009c53f00a2078c0ec81e5048203c4155854d0a0e0ac45bf86fb00e2023c432801281c70aac17882ef001502c601e807907620ed40a989490b5e2dbc2c685910b3a038c1a983470626052400a80490162062c02b824103b22a5421c86fb0a9a03c60038aaf0b7a2dea071c59100920ed4071814901ea0cd40fc8bc481c7012400a8325064602c40c58a95048101e603c803d0546056c03981d280f325240a981af0b6e0a2c5f180f101c605bc0a485b900f1038e2db80e308e211ec12382a281c703c402480e281e316dc18480f108e211e40908057048e0d542d781d30b1a0e741d286fa81e316dc151803d138603c423d8b1b129216dc1b581bb099a10a4230436b82a605bc2db85af0b72000a184c5b706120d5c01e80f108f610f42138ada8613014c2db8381169611c409d80f105471db40e9c9491595054e0a980870dd611620a9c15309f217842db83b91176163c0e983db01de0c220e9c5e11176163c2c684f90dd6054c2db83b906460cb41b582a301de03c453e8b2d08f2074c0efc07500e2118a0e9c1df09420d9c47b857103a6143a1b5c5ff00ea0e940ef41538772178427c803d0dd615f200fc08702a60cc400f832b80d22b6a182c5e702ed05ee01e817a84bf166c4a08b43066204340b088f281e7097c05480f285db126c1ed428395b216d213ac59d043a215c13a427b978e209a13ac3bd0b3a211c52983930212088420b8583001628ac4a84243847e16042098417073e002a11fc10710ed068e0d18187115a0f6c11e832b006d068e11f81a3048505ee19884f706ae0d4c1cb817a849b01a42cd869280df085403741a38b2a0f7401b412b90960b3c221884b114e061c09582410b2a00dc19584aa8257212c0c38443114e0f542558959025502fe05f89b90f5d030e5228069000d02fe14789470f462f643c1879d0f56065c01e828f0ed6161405f87a909ae1ecc0d187a301860fc412687a70c7a1a0425a84b3066e0a8c51742198bba005a018c219078d0016002803083331704003413d890a0874423820b021a1d4c0e481990aea002c5a9861480470a1c18a4011804604f40084023812604f4009400797a2001c01181cd8bba2522011c9d917a20734003859b09e206ec01141cd800e0734122c28b128d07365e880070fb607343168948839b1ed43c380870faa0834122879f0f0a07341694245800e04b4006802284732b841ef4211828603520fdc9b100d5073615a85db089d001e00387c9001a11da003c007029211fc0cfc4f7119d064e279888682f70cc44cd8211119e12b402a89c4803b150c26d801c82ef121c50f412b890201aa062c531097a25d2003c007003f021c5e840078fb61f544d487d9018a1f343e587d30a8604ac2ce801f077a294c4b085dd0f9e10bc1e487d10d8a1cf43808259140e1e1c5d7832308de08343cf878501522bec003876f056a193437b412b83261f4a062c5bf0fb5008e0fd87ce803f008455f401d84f205ea006cbd10fb6113c214800d0ace1f5c00f85df0039007e0068023089d003600687db089e007c3eb85dd0b76258413a401f8fb6148400ec06315590036360810f0a4e1f44290851308ca1ed400e87d7018a09cc3ea88430d3219cc24986a10bfa1a5c42786ad0d3e1a4448487b50e7a1c043ed820f00c600342e381cd0f9204cc1c5831f003d007629387d10a421f5428985dd01ea173c15a879f041e00743c340d182461b02062c4d109be13543ea87d30bbe148447140638b821f542278b7d077a10bc03187cf018a175c068847f075a08e417f40d1885e175c15a83bd0fa2137c50388c502560d7c13d80d082570274462825706be) (ReplayFast.packedGroup 6 0x1454270856d003e1d8439a80cf0eb20104021805900b6017401f80a70c0e138428a80c2814f029c00f81f7090a04a425340cf814e033c2738750819f1cd424780cf0b361d74271827d01ee224c1a440cf803e1d840fb82a70322033c16088ab0c9e09e42a740f784fa2a6a067c17d00fe01ec13c81b081872aa434740a782e6007c3b0873500fe01f4160827911820c0a036c4e500da1c7a051c5a500db224c0f8401f814e1d440fb8527000a1d74036801f11a604ac550401f944e007c051888080db07dc0538751000a03dc2428527094a289c06186f3132e142c28787650aa215741ba85c10bd2002c39e842908be098c4418b5c800b149c51384850b36021c00280cf01861bcc42c806d0069033e2cd84850a4e1294513802517ce033a053c1f7014e1d742cd88e5014e1d742cd822f0eb2138403f807d041e009439e823f06020b843b2423f83ee121403f807b0c9a193c3138691036e17c453b420f83ee029c3ae859b045e1d64270848f090a01fc04087350692189445586270c5e193c34784550a9e15b453b873d056a144c2a0857f0bae131c28486cf08e9035e1bb850e814f168c117875909c2123c0fb848500fe01ec04082811086083c34f82b50d2222ac2b68a77069207c40db85130a82174c0b981910a12142c2eb84c909960ddc2c785910b3e0dec18989bf073a09042f4829101ae029a117c08703ff1d742718765050207dc03f807b00fa169434f86a1115617f40db830103220b9c153859f0e7107de0ff828103ed086e51c874c83ef07dc0ffc4f10eb907de0ff869f115607da0ffc0410086016402d805d007e13ac54d860683ef0104021805900b6017401f84eb0c0e13441a481f102e607dc0ff8241056a13bc3ac820f908622dc2a741ff8b2e00dc3a283eb0e8207e619183da83ef134427583490e8a0fac1f98741016a1cb20e2c5bf0e19035e50b80d7038907d603583d883db2bcc5b941d981fa0ac40ec844881ff11fc07e80ff119d07a62c788b883bb015c570869a83b7040412141d38fda000c4f641c386ca08920ddc3eb0fdd06e62dc8002833f164c176419b8b1e0f620bbc0030207040c41941658006278a0a4c0031065048649689e28207168c5a687ed084a278a07fc4eb0031028623f80fd014103ce1ac812702460bdc1b2809a81631094083845f11f1025e05483da8123005424680b080f30784091805680db0ef42cc81650122281c1ed85e7012e16ba026c3590212105c34e824280732b6c0348bd0806b00c427b80030b82001c034814908fe0132018c4f7007203cc2cd829b01e601b427b847f030a129c01a803080db13dc01c80ff000e03cc036847f000601e42de8acc81ff00e419540f380721162056c1990005013605684a6807313dc01c804d018711fc5138527015b1bcc25285ed0a1d013601c8a19018500e627b802517ce009427b801f88fe289c29388a5094a1af4197832500ea18d405840038006205c01c801f007a1fb4056804d0436280a026c79b003e20bc01c84f7041a11fc02684a702e61294192832f000600f43d985fb04f2001c30e82b7163a00841078245177502b601c84f7003e11fc02684a7094a0c941978003007a20d405686f30b7a001c03480b0815b00e400f847f09ee0134252832f0206012c0968467155d01e6010835910f901360a48038807b11fc27b89e70609007e00f803980061e6c410804d0f6601e4414819f0072021c27c8835015a1674548803d178613e42ce8a910f66021c41a82c1169209e40be80f30632258c52040f3843a13b41ab8a4f0766151c11082f1001502b6160882110521e6c26b817d0f8e1cbc44d8633063222ac3408ab70b1500e60cf882100f220a43cd84d7009a1ecc0be882f02ee083407f80390cf21a142ac8a410a260c64056800701261f1c48981210a82164c06d810c8127167410e80930bae0f5c29182cd0b2604340e486c30b5a056a049c44310960b2c04940ad809a000c5224093843a07044bc80e301320ac42d6848d011e0f6a01cc79b104201343d980791052067c0bb882f041a03fc13c84d702fa000c40b862b113e17f40d981b908aa06440cb8039000e1f1c322821d0b3a25e40568443109617342e481c11632038c04c82b105ba0bc42d6848d012627f40798780815b167405682b5161208bc1968b00815b08744bc85d715f614bc0c780ad0b262bf408640ad94a602b207fc4d702fa10bc1de825902420c643e38a4104ea19e4003889f08a901e600189f100f2021c07f83bd15b503fe278859b00f218a41a08485000601345e18085844a166203cc4f10b360134001848500f2067c4a380850b3203fc52280070c0208941a086d281ff2af41278972810b067c03c8485000620bc278859b009a1ecc41088170f36165c08680ff048a06943c082f30336001c15b808508a9066e0e4813d0d6e038a07fc19f021a165c2428003009a01e44a484f10b36291400381c901e2172c58485230ea6142c196817106e613145744079800603fa026c04d000604b428e406d842a076c01b404d9042000c40b879b0eca1ba4394882909ae01e42c88215042e1f1c222820f032e09bc31e863b0d2222ac340864d009a12d448983910ffa01b43c081bb03ed01b6137828d0aaa2984036819b029d06ee04389fd105d01e608181af15b6009403c41af851a)))) (q (q (ReplayFast.packedGroup 6 0x89455a81c1007e078402482f10026020c2c6850b016205c426185a08163041c06b899511f2089455a8013085e02c40a183bd013602a45d585b913c5020e08380d711f210bc0588225132a2ad40a183bd0c02026c05480828027041c06b88f9085e26541128ab50162050c1de80130006180406140d7844a0ef40a381450696295408382ad156a0d7c3ab80f300ad033e1ac8109082d029e1de8242805300a40098ada8087191c31c4029810e004c014844d014e000c2ce859b089e16fc01288030fde1e9440285430086152c56e86b10c7619fc243857910020f8c36340438026000c2df87ef0052010c50e4029819e004c05380030b460344014803d01ae1e9400e878c81af0dfc014c029007103462df8002819f000c2cd801301e900a60098adb0b1e0bfc2ee84390ba203442ea401f803e00a40a740c7803e1492057c01f018d029600f84228013007c0148008812f007c161408f8052007c42440798052007c3094071803e00a43074047803e011a010c01f0bdd004e05780a502a6166c04b858f13a200841728a7d00e216442c68079076e004c25d893300d60d7c02b81810315004e2ce859b0b2216341c1801280f302bc05281530b36025c2c789d100420b9453e8071000616442c685c1000e02c400581c707f201e41c1805703ca076448e886504061c8a03cc59b012e163c4e880210162002c0e3815314fa01c42c8858d097624cc4a289e90a160d7c2a3807902b6023a057c59b090e0082052c59b0042164405281af01ae02bc041c86701060b8a057c42f01b22d62041c3f1010502962cd8021090e000c2ce80af085e05b42cd8021015e2bcc2178a45000e070421880030b3a16442c7858d0dba04e4052895510b2154c2a6840703562d4c0da898d0187026c05485b9175502be2cd802101ae121c001859d018605b40cc859b0042033c05740c38b1e166c01083d90b22021c52280070186154c0838b830a8d035e2c7842d0d35030e2cd80210b22163c2c6830d02721c6c5ab81010486048c0cd40a780060664001859d03721f1406180a7019f0b342c8858f023a076a061c59d03721f1406180cf014e000a067c0870b36163c2c6811d0d8224ca061c59d03721f14001859b014e00841af80af85ae015a053c5bf0f7502962c8858d0a1e144436e813f01f6154a051c3a708c5025e21280208103059c0b180d7012101fe3a98377012101f6130821104b901ce288839f06f101762d18a9b107100be3c584e50fed00b62dc87c6805700dc2cb80b503f100a6394870900561c8403e86f500561c841f986f1050200b401787151536138c34f88ab005207140bc86f8805f00b430181c4805b1c1401583af0e4100ae384805d0e3200b4015802f00fe1bf4039871107e21bc409686f904d2092c31f860b0e5211441f3407f80ba1c6427887090b362a44378807307e21c42039c05d0e320734039872880bb0174384407b8d8607240eb405d80ba1c342df872880bb0174390807b00fb0fbc388407b80ba1c845418425077a0174390802d005e180c38a84d5096a1a0434f83f30de22b2437c80f70de9017639484af00ba01cc038c5dd01490176394805d0cc61a04038871d010e01ce2dc872480e300b40178543096d0176394871108a200ac01783e680b7164c02cc4830902025a021c3e90fbd010626884a5103100fe038807301c6141a01ec805010e201a00fc01f0e6100c60578323061d007e01e875d0502007c061872c803f00f43ae805900b6010402e803f0086007c36d84dd0b4a00c403e807f0d4217f4180403180b2016c020805d007e010c00f86db00fe01ec01e875d09ba1d9405380310ec2169434f88ab036e065c39c81910d4217f4051817305ba0b842a780810e7a0ad439a8217050e0dec12e40c3807a030a053c76500b2016c020805d007e010c00f86db007a1d7426e87590a8629dc34785f704a900c60678735006203243a6403180b2016c020805d007e010c00f86db007a1d7426e85f9007a1d74067873500b2016c020805d007e010c00f86db09ba029c45e8030814f016402d804100ba00fc021801f0db601fc03d803d0eba13740db81970e7208540f88173014d033e02c805b0082017401f8043003e1b6c01e875d09ba089c067869f11560d2408b85df0435045e3b2803d0eba045c2e0873d0a7a283a08bc9910e7a07bc2e18748819f00f43ae805900b6010402e803f0086007c54986da81871d741f98744814f08ec1438ab8807b1d9406180a70ec2021c0678751007a00d2067c05900b6010402e803f0086007c36d80a70ec2021c3ac854309b629dc3478627091e033c39a82790691033e01285c10e79030e3b280a70ec2177400f80a50b7e1d22053c5b90ec90206160854e80df0c8c1eb406d89d6252412f856f0e0d00c615a854e803f07dc24280310eba0a0400f875100da1d6428f893d154101b603f808109ca01b438f81730d3e129c3488534803f00c43ae801f0ec201fc040890109c61a7c348806f150a1d62037c1ff006300c4053874d025a1cb41f887448063029c2cd81f70dd61d64472806f09c21d440ae803080df029c37587590eca166c0fb801f0ec2121411f854f10820ad415c82dd05ce1cf44c087391566055c0378b15022e24ba053c01f0ec201fc02e805b00b2010c01f80810082033c3ac80a70c0e) (q (ReplayFast.packedGroup 6 0x17043e68011090a15fc371807507561fbc49c87bb0a960bfc46f8775034602a202ec005100e1fbc1f588430fbe200402e82fe80f704340484075828e01ec03a846280f7051c16e874b12de0be41cf83a300f620144c88ada80f7001440382950022112c06b80e30ac20014403880b0da2169434c869f0d2e1a84339869111561ab42fe80bb15b616e44018619090a0644284878d0a261b04293895b0d0e043c40081cf09261d541b4809680230e9c07a80111015005e4ea87cc80230044569801700f500460028807015a2b6c2ef880b00f60e9c2a0844b01de1a6434b862f0d5a2b743dd821d014600442af800b0f1a12140a08145132622c43ab815504ca0ad42e587a5097e08a4253817d1001028e2cf84c1014503d610185a881e7080c078c147074e002a077c005100e201438f878c81cb001440384dd09c6200c01a880081c713943c640df816a12a206ec10d115201b206bc005100e02b6140878c814f16e44054011843a07f41008221055600441324093800a0094403409187d61f7a043c22315f900d6275847d13ee0cc419084eb11e611f4467838d077a1bcc01a80e307be2b841c284470b2e2b84024811b148a0ac45b6403589d611f446780350b2e13ac19888f3071a1bcc08680b9149e048c15880ad17462c4c1f9837c8103143c28584c107421dca03fc10d07ae0f64196846f00ad01b608681f4809b1914217806d044a0132036c42f00fe172c25d4059800a06ec403404b8b8a2b6a01cc8a70166038a01ac0b30839007601a850c803700e400d8029003a20542f088ba803b00745cc403586c6002a00dc01b00961cec01a404b8f3220b4106801b09e212140d487c5003a1dfc3cc827f0ff600a42da828f17a2085c08b80f111be0ad432482fc8037006c56d40478222010e01d80470cbd006e00d801d1755006e00d82e506460c642128a7d077a00a40fd8ba104ea2da200ec01b0052007414589dd0086012c02c806d0bce09ec0d08513050501b6531801c80b300142df883480970074145801b0052085405a86510e2606042aa80f90471010e122801c806b006c41a80290332087409e84850c220d8416a824d0392026200ec035003a006c41a84f917ad00d6278801d8f8a00a42da828d0f62006c13381a90f32207c41a85bf10120ef400e8827008621b200ec0290b6a0a3441a85af04ce007441685e1148a1f642df8809141a0ef408282a70dba082c0d3401d803606a42b082850bce05bc56d848500520b9421283bd00262744042830b01bd006e014801d0326006c4f9401d806a006e00d806d060a057406e401b803613dc014804b0dfe2c6c00e85ae8097006c0258baa803720d40148081173605bc0a985bf1012006c506853300b102065d58b5b0c062b6a008c119002101fe1de842f15f6040450481c3014d01ee4ea8abe80bb009402e81230b12229c2c983bd06b60f4c25284d100b61e942df87b280bb035c012405b81c602742c983d10956175c0b982b510ba169202cc33100b624f201ec441109610bc0df8090805f09f401e40258b4600941f78a1d13c500ae2c983d8804b168c47a883715fe009401788cd005602d41ed831906620cb402c87fb0f1601740b9894b147d01763f987b904e6138c2fa805c80b31fcc57f80b507b60c64102824102e61e2c58884e30be900be3dc8aff04da00bc3f9878b09c605f459c85a4807b138c0be8310805f2bfc19883db1346027402c89f709ea1e2c3fb871f0d3218bc20e81f2804b168c41b8aff11ea01fc4668025005e0cc45a184f507b62bac4fb811d0b2a120c07780e5153100be3c587f316221a643f9817d09c609f457f8868804b1fdc3c582810b4620dc47a8aff00fe233438f86990c5e00bc1ed89a307ae027401287f3083a01ec01e884a805f1fdc3c582810b4620dc47a8aff00fe233438f86990ce600bc18c833112461fca03fcac9154603ec01580b5062a273438983db024e0604196805680f70cc407f847f021612ac0408188807b2564054848103e5009648086990c5e0a042d188f5106e027405a88cd02fa08b200fc48d00f5001600287ff00062b6c10c844e800b000c3c680051002168c4e787df15b6113c01e8087004a0a7c3d2817d003e200c5ea85430f762a9c10e85130252024c18c832d092e2c2433885d70d5a212c07980ba803f113c01280870c8a0014095801f109617242e681c1041601fc109818d01e904ae10e80250052121409e82d50a5e06940e4806482531194226401f8b4600f4002829f0f761e3440086d1089e00943d2854b02fa09ac10682d3056a0af42eb8513092a19c433c86730d5a213c2fe868d08a6262c00f40058006001456d401d8bc200d427b811c800b0014012844e800b007440184e90009007609485dd0f4a021c2d1803d0f1a00743dd8035009605ea094c029143d01e603c8621033901f610f807c823b0cc40b541178052085c0e482d481f300a414685b5065a0d3407c410b80aa155a011c215004503ee05a81951216043207bc5c914361b0207ac5d703ce212a079c2dd1631038e1ef83db1096256408640dd96860ef4404848f0b7e037206cc0b70839035e21c8a4c8187123428740b1952e1de2041c2a505ca0cfa009c013077a042c1b2848b14aa2bcc0e0887103ca27aa01fc107156a0ab407982da8027041c06b88f9132a) (ReplayFast.packedGroup 6 0x2eca00ec3bd13122daa007c01d0006003c0a48bd10026013400f83650916040420084bb0a261b7456189e3126e071c2888541003718143cd400f80062f44009804d003e0f0c1b2848b002a041c08085b9106200641c984bb0a261b7456182a900361a6434f86730d02124c18c8317137a0cdc00786c7038e04dc413401b80062f44009804d1062040400c84bb0dba0aa400a83930096041c2d2801b04ce01542c383a701e61dcc5b1825b165609b432a401f852e207a00ec00300260d941e18411003216e4081401b80062f4400d835d0af620da00dc00317a2004c08080570916041c20084bb07062ecc00e85b90036020c3f5401d8916015c25d838301062dca009cbd100260d941e1806b082e16e40a481ed087e0d9402c401380062f441128013056210840e08359168a090a009c00300922f4400e85b9003e2f44024801d0b72052415a87b3007e21fc013806f06c603f40168013104205cc4e58370807f2f44024801d0156019411280690726033403982210016051c0a2803e80e7000c066839306b216e43d98149056a0894016807300ae048c04d80c1028a002c0e382b305ba15e431c86410c5e1a841148b9702e6272c050882080e700b42dc8149044a070455a81e50a160b74242882910a61e6a034c01d0b7205da032c01d0b7205244fa8003003a16e40248bd1003f0b1450982c706be007c09080ce803b01245e8801d058a284c163835f003e01a4067401d80922f441128065044201bc1ac80730136048c2a3836105320bc400e407380062f44024806f1062127c534877e80df21fc3ab83630ae901960248bd1044a06a4037807280272f443ab806500261cda039c00310622e0453e89de80df000c091854706c20a642858485054101265e8822500920d8c281850509fa0acc4a2800b0027004c036c003017901265e8806d083210541ac81c901860124210406d80062f44112806d024a033c4968025176501b60e08ab50562080c0f2850f0b2603c420c406b97a20d941e1843f082e01a402cc0590b0d01a60018831125a2bcc5c24059874e122c0e0887103ca0abc4f58203001d00665e88101080e0064084848b009a01644308ba880b3000c5e880190212013440f848b080e041c418855305520164007855d0406072c4138513070a14fc0348049123a2d8c2d2821d171501a634c869f0ce61a0424983190a7101660018bd1003204240268831020e154c154882d0a82207c24584070202156c1d288270e060c641c0805710e2144c24986710cee19cc442869f0d1a12cc2d28569035a1e6200cc003080e2f440838101106a20c411181c9091a21fc06185530a260e1402480fd105a015c48e881f0552078c4c6887b03221cdc103839b104e0064465867d0ce6124c18c834e809b041c08083c306ca122c01986690396015c194800a8097000c5e88109097603f4289810706b220c400d87eb12ba2b2415d401b80062d8441840038006066400d80588053014401e401b8096000c01483bd0c0201342dc801a80cb1234043405980d2012e0688004800f001c3eb403d909601ba017c17d0eaa00bc1148113018d009e24680da802f1b042e58b0c8023149c01e818516b20ccc0704005812601643ef801100da200c00b8005004e2012002c80b000a201c3dd8273108a1a5c42784d90a96150c20183bb04920f943f7401780da1f7c039806b0096200c03a801715c200c4037880b091a17043e688d303920204032401780a2029c4048a8915f60b2c00b4075900220142898005100e202c2a186050f1901be086806f00fd01ae0368073100a1f7c035852b0fbe01b4039880500d6144c198880315c20f7c3c6807501b21e9203ac005100e1364577869f0d22243c2a1880a80d70cc44018005100e13640358ae1107a0f7c3c68593021a027414084ab02e606143d28aef00b61a6403b880880d70cc44018005100e1e34140807500f612ac2c68595090612040cf808d00d62a6203dc005100e05cc0c18187021a1e942c48a3715de202404e869900ef0b0403b407586620c1a039c0110fbe009e013804a80db01cc00887df004e202427783b9083e01b42cf8485054e069408685bd010a1f32039c06d0fbe00d44008005100e20144058ad3087200c43c682811536083434f869100e601d40ea805d091200540188005100e00d418e88050b3e234c28985690a8201ec26783430ae901d62cf81d5090a094c08680870392148c0c78051013101ce0028807050200d44008a9b0d3e22ac0c881a5036601740be87a480db1f7c3c6806d0097012c404406d800a201c3dd8273006a20040088027100a210c34f86a10d2217f4405820d000a201c21c80e50f7609cc008854b0d0e0c0415a814b0bae11cc28983a880d702a403582928023012c008405d821a01bc03640119012202c008899103a90046405880508960014403805d1006150c26c84030f7601cc00288070fde16e4048880900ea0044544803107ae0c8c227807b87562c6403f4073800a201c02e88030fde112c402854309b2077c03a80110b26163c2cb80970fbe04341df89bb08061eec03d816900e501ee132825d028a03541ca80e907320d541a8833109f5017603d805c812f00141f5880680f701d400288070fde00442e087cd075601ea02ec0d70b7220244028005100e1fbc02e86970122))) (q (ReplayFast.packedGroup 6 0xae012800b08ca000c364807b0fc61f7400387a10e1e210c34c869f0d2e1a8433986910d021ab442785fd02fe16fc02780130fca2d3c28d829d015e001417482090ad6030c023400590861a64317867300e200bc03c8067000a0542012c00b0a8600942a185bf002627e2014c3eb03a2210a012c0030fca005e2df8012800f16fc003400b800629ba003c2c90132035c0038afb09fe02ac2f940078592085c04c80d715f614bc05580070b02264c050800a802b0bec0a84013890a026400b8015014602842bf801300160b3405581c70b0214440488224802b15742ad80150146002a011c0430ad5005e04c8485002a15fc00340158aba156c00580a900ea023427e8b0a801b170400640138d820302003c099002602340488b0900ae001c0558420802721fc068401188fe149c02880990022025c0468b08802302642eb4007810e026a002c2bf018d000e0088013000a001c0018a44800b000c0b280370006059400185bf0009004e0018024800b029c32280550a42175c584808d000a02b40548552800703b40018439002200c400985930b1e043400a833107be256400b825100722de402b83cf076a058429d80e7017a15d200bc439002a0cc41ef8013021a00442f580b8802b004c04280150b7e052200ac013010a005403185c30fb5005600984390022005401b87b300ee20bc410884309be00f434c40158026021421c80110e1e16fc3d9882f1042137c00b802280270044009806f0022004c17f809d0b12018c3d98077002a2082009c43905fe00ac00b40038872004c00185df077211ec0ac86d50ba1000e0018149006e0524009843900561704003400380260044001843900521ecc4178035104201fc4218699005a00f607180e115f60c644f0402d805a00d62c480350662094445385930082016a016c43905fe02740598afb056a01cc12b402b8c8a1a6c07b8b0a8053004c21c85bf010a0bfc34d80b30d820362009c4390026177c1dc813b08f6047c54540138022000c009804d02920124019802d0872228c31c862f0b7e021417f809d002e035411540158fb601fc16c40138022000c0098589006a0cc423f85270082016c05f40138022000c21c80150d2e213c00987b3104220bc015807f002e0f64011c3df06320382009c0150d2e16fc0094017949e005c09182cb017200f200bcafb084200a2009c84f0872004404283d705fe0c8c52780050162024c051800b0026018c0154013802608942c0401584ee020c26f840c8027021421c8b0901b6218c0ba89770009004600b82050882037c0368011042a005c102844105a20b3c19681dd03d203741ef859312f20324296823500fa06940b480808023005c16482050882004400a80230b7e20843e3802b00fe004a015c78100561f1a011c20508820b24042808d019e008a015c7db04e21ff2011c4410175005e00a80170872009200bcafb016e175c2908513149a031400a802b00aa0bfc1ef8085002e0c640b98073004616fc41040238112126200ac015059201ba00ac01508722bec0a48037076d005600a802300d900560298149002a00dc119401580a6052421c805d002a0b3c16881dd006f16fc0424015802a00dc57d80b700d5014e02980550189014e290814900a601942df80a680cb02d42548b5880a703b4032802d07e20122008c01101ba0812015c0e5004a03a4066843900a60b240758651016a00ac1ef837507062292075c1bd01c9014e21c80e900a62bea074c0e5019a081401181bc81cb0334034827f005a194405a802303c2081442584a881c310e40a480e11042210c34c867301c6175c2898a0b0f35038e31782b501c602741ef832d16121f6c22a879a81c7246c3cd40e1844e01dc0a485270662016a06dc0850176293c00280b106ea11aa05dc08507b102b605580bb10d602b205dc0910916142204bc1cb0ea6002c04380a30175014604980510ea6025a060c509011a015a04bc097010e030206ccb0b00c5034604c80d0813702b40584097812e026c02b40d78132234a06ac2b7000d01ae035823c81a3021c05d40cf8176299c0024095803200ca03ec07d012a0982066c83f009a09bc03440c38ad20db42b540c18142024c05d40bd873e03aa028c0510cd1001620b80048177104400240b188260012056c109000902ae08080048153041c00240a7885e0012051c45f0009028622e8004813710ac00240998852001204bc4270009024e1b1800481230d94002408d86be0012043c359000902161de8004810702c400f407f9396052203dc237007d01de4fa814880eb1054002400380060ce2039c00306890106001804080df000c5d1406d800623d2035c003052101a6001879680cb000c409405980061b8202ac0030bd1013600187c28097000c415404980061fe201fc0030fd100ce00187ae805b000c3be40278006209200fc0031039007600188188037000c41b40198006241a007c00f15b5004e32086a1176d003e5e88013020e003c11281090392123400c85110dbe009c43283630aea0be200ccbd10026041c2a98ac30032003c11281090b72007400f85150a82006c016401d820e04040bb80330ea6103c01f4019802600645e88107001e04241128101003a00fc27e8411166626040f2813500d900fe24685730462015c00582df138d007600e802d8006) (q (ReplayFast.packedGroup 4 0x74c0068001003e0124002800700121ac43598691002e007404a8059009219fc01380330a36012c33a82890c62000c01f8465142a008c1068068801300cc001803f003e012c2df8013003a00642df8013004e013c02c84650b8a002422b8ac50a360cec56e867d0d0619fc33986610c5e182c34783ed05120f9c0128a150042029430d80cb0636027c11583cd05f612442b4400980b216fc009802708ca002431c864b0cfa1a3425888cb053a02bc026821d00160ba4104814d02220af4011400b809e16fc03883e10bb20b7458c800b0cf2227c50a80c7022a15a400a8078801701c432e809908ca0a240058045021e00ec36080570ad60ed40468387041a0c6403c815f092d002602786730c5e0a2450a800b04120bd4011868f0cfe0022012c31f0a2e124a011c0c30045002e04780710042031c18f895680130f8425840058002012c2a18017004d00060158b27000e00ac012800b08ca137c01486990d3e1a5c35086730c5e1a4434086ad109e0fac36687a30e1e16fc50a80130fea12c45a7800100c215141c78389018e100c2ec8aab0ad6183417d86a680032d3c34084df096217f4002805f05d617640988133025e034c045830100120834063860d0cb60674000833c800b2d3c00282f503d6116c30b80c6800b137c002841b0805) (ReplayFast.packedGroup 1 0x780010006006a000c00500020522002c00316e600060068991000a05240068001029100160018b73001a000c5b98001800216fc00840018006))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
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
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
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
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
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
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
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
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1357 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1366 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1367 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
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
  have Z1471 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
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
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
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
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2638 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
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
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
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
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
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
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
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
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h32 h44 h58 h59 h61 h64 h84 h100 h107 h117 h122 h125 h127
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u96 := (R u32 Z1587 32)
  have u36 := (R u100 Z1799 100)
  have u108 := (R u44 Z2223 44)
  have u53 := (R u117 Z2700 117)
  have u57 := Z2912
  have u121 := Z2913
  have u49 := (R u61 (R u57 Z2923 57) 61)
  have u41 := (R u61 (R u57 Z2924 57) 61)
  have u25 := (R u61 (R u57 Z2925 57) 61)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2176902 := ⟨⟨⟨⟨⟨⟨(R u1 Z17 1),Z4133,(R u1 Z17 1),(R u1 Z17 1)⟩,(R u71 Z1155 71),Z2306,Z3352⟩,⟨(R u7 (R u6 Z319 6) 7),(R u32 Z1393 32),(R u121 Z2522 121),Z3789⟩,⟨Z616,(R (R u32 Z1612 32) u64 64),(R u117 Z2736 117),Z3951⟩,⟨Z876,(R u70 Z1949 70),Z2906,(R Z4031 u127 127)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R Z4152 u127 127),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R u121 Z1258 121),Z2346,Z3501⟩,⟨Z437,Z1462,Z2583,Z3864⟩,⟨(R u70 Z674 70),(R Z1715 u36 36),(R u117 Z2781 117),Z3973⟩,⟨Z935,(R u71 Z2000 71),(R (R Z3050 u107 107) u127 127),Z4052⟩⟩,⟨⟨(R u6 Z256 6),(R Z1320 u122 122),Z2372,Z3579⟩,⟨Z474,(R u32 Z1494 32),Z2629,Z3908⟩,⟨(R u71 Z727 71),(R u100 Z1775 100),Z2806,Z3993⟩,⟨(R u117 Z1039 117),(R u121 Z2100 121),(R u61 (R u57 Z3118 57) 61),Z4073⟩⟩,⟨⟨(R u7 Z297 7),Z1372,(R (R Z2433 u107 107) u127 127),Z3708⟩,⟨(R u44 Z540 44),(R u32 Z1538 32),Z2660,Z3933⟩,⟨(R u65 Z821 65),Z1889,Z2859,Z4011⟩,⟨(R u70 Z1100 70),(R u44 Z2175 44),Z3307,Z4115⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4138,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u32 Z1172 32),Z2313,Z3375⟩,⟨(R u71 (R u70 Z345 70) 71),Z1405,(R u121 Z2529 121),Z3823⟩,⟨Z625,(R (R Z1661 u41 41) u49 49),(R (R u117 Z2747 117) u125 125),(R Z3959 u107 107)⟩,⟨(R Z892 u84 84),(R u7 Z1965 7),Z2910,(R Z4037 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4157 u127 127),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R (R Z1291 u25 25) u58 58),Z2358,Z3512⟩,⟨Z451,Z1471,(R Z2591 u122 122),Z3875⟩,⟨Z682,Z1725,(R u117 Z2785 117),(R Z3977 u127 127)⟩,⟨(R Z947 u84 84),Z2011,Z3085,Z4056⟩⟩,⟨⟨(R u70 Z271 70),(R (R Z1345 u25 25) u59 59),Z2381,Z3614⟩,⟨Z493,Z1514,Z2642,Z3917⟩,⟨Z735,(R u100 Z1826 100),Z2814,Z3997⟩,⟨(R u117 Z1048 117),Z2117,Z3198,Z4079⟩⟩,⟨⟨(R u71 Z303 71),(R u32 Z1376 32),(R u44 Z2453 44),Z3750⟩,⟨Z561,(R u32 Z1543 32),Z2675,(R Z3937 u127 127)⟩,⟨(R u65 Z830 65),(R u6 Z1918 6),(R Z2881 u64 64),(R Z4015 u84 84)⟩,⟨Z1110,(R u44 Z2224 44),(R (R Z3315 u96 96) u127 127),Z4120⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4143,(R u65 Z31 65),(R u65 Z31 65)⟩,(R (R Z1210 u84 84) u96 96),(R Z2323 u125 125),Z3384⟩,⟨(R u65 Z402 65),(R (R Z1426 u84 84) u96 96),Z2560,Z3829⟩,⟨(R u6 Z647 6),(R u65 Z1676 65),(R (R u117 Z2752 117) u125 125),Z3963⟩,⟨Z898,(R u7 Z1977 7),(R u121 Z2938 121),(R Z4041 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4165,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1296,Z2362,Z3566⟩,⟨Z459,(R Z1479 u125 125),(R (R Z2615 u49 49) u59 59),Z3883⟩,⟨(R u7 Z701 7),(R u100 Z1733 100),Z2790,(R Z3981 u84 84)⟩,⟨Z972,(R u100 Z2042 100),(R Z3100 u122 122),Z4061⟩⟩,⟨⟨(R u70 Z277 70),Z1353,Z2388,Z3619⟩,⟨Z506,Z1526,Z2647,Z3921⟩,⟨(R u32 Z751 32),(R (R u100 Z1847 100) u108 108),(R u117 Z2833 117),Z4001⟩,⟨(R u6 Z1074 6),Z2150,(R (R Z3205 u122 122) u125 125),Z4083⟩⟩,⟨⟨(R u71 Z311 71),(R u32 Z1381 32),(R Z2482 u108 108),Z3775⟩,⟨Z570,Z1572,(R u100 Z2681 100),Z3943⟩,⟨Z840,(R u6 Z1925 6),Z2889,Z4021⟩,⟨(R u7 Z1129 7),(R u44 Z2230 44),Z3321,(R Z4124 u107 107)⟩⟩⟩,⟨⟨⟨⟨Z35,Z4147,Z35,Z35⟩,(R u121 Z1251 121),(R Z2328 u125 125),Z3410⟩,⟨(R u65 Z412 65),Z1456,(R Z2567 u58 58),Z3859⟩,⟨(R u70 Z667 70),Z1693,Z2766,Z3967⟩,⟨Z913,(R u71 Z1993 71),(R (R (R u121 Z2945 121) u122 122) u125 125),(R Z4046 u84 84)⟩⟩,⟨⟨Z141,Z1312,Z2367,Z3574⟩,⟨Z468,(R u32 Z1485 32),Z2623,Z3901⟩,⟨(R u71 Z720 71),Z1760,Z2794,Z3985⟩,⟨Z977,(R u100 Z2054 100),(R u61 (R u57 Z3106 57) 61),(R Z4067 u107 107)⟩⟩,⟨⟨(R u7 Z285 7),Z1367,Z2401,Z3641⟩,⟨(R Z525 u107 107),(R Z1531 u96 96),Z2652,Z3926⟩,⟨Z778,Z1852,Z2839,Z4007⟩,⟨(R u70 Z1093 70),(R (R Z2166 u108 108) u122 122),(R (R Z3236 u59 59) u64 64),Z4088⟩⟩,⟨⟨Z315,(R u32 Z1386 32),(R Z2486 u108 108),Z3783⟩,⟨(R Z579 u108 108),(R (R Z1585 u96 96) u127 127),(R u100 Z2690 100),Z3947⟩,⟨Z856,(R u70 Z1941 70),Z2896,Z4025⟩,⟨(R u71 Z1148 71),(R u44 Z2239 44),Z3335,(R Z4129 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4134,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u71 Z1156 71),Z2307,Z3353⟩,⟨(R u71 (R u70 Z342 70) 71),(R u32 Z1394 32),(R u121 Z2523 121),Z3791⟩,⟨Z618,(R (R u32 Z1613 32) u64 64),(R u117 Z2738 117),Z3952⟩,⟨Z878,(R u70 Z1950 70),Z2907,(R Z4032 u84 84)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z4154,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R u121 Z1260 121),Z2353,Z3505⟩,⟨Z440,Z1465,Z2586,Z3866⟩,⟨(R u70 Z676 70),(R u100 Z1721 100),(R u117 Z2782 117),Z3974⟩,⟨Z937,(R u71 Z2002 71),Z3052,(R Z4053 u107 107)⟩⟩,⟨⟨(R u6 Z257 6),(R Z1321 u122 122),Z2374,Z3599⟩,⟨Z484,Z1506,Z2638,Z3910⟩,⟨(R u71 Z729 71),(R u100 Z1778 100),Z2811,Z3994⟩,⟨Z1041,(R u121 Z2107 121),(R u61 (R u57 Z3124 57) 61),Z4074⟩⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z1373,(R (R Z2434 u107 107) u127 127),Z3721⟩,⟨Z554,(R u32 Z1539 32),Z2662,Z3934⟩,⟨(R u65 Z824 65),(R u117 Z1892 117),Z2863,Z4012⟩,⟨(R u70 Z1102 70),(R u44 Z2179 44),(R (R Z3312 u96 96) u127 127),Z4116⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4139 u127 127),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u32 Z1174 32),Z2315,Z3376⟩,⟨(R (R Z391 u25 25) u41 41),Z1411,(R u121 (R u117 Z2531 117) 121),Z3826⟩,⟨(R Z627 u69 69),(R u65 Z1670 65),(R (R u117 Z2748 117) u125 125),(R Z3960 u107 107)⟩,⟨(R Z894 u84 84),(R u7 Z1967 7),Z2911,(R (R Z4038 u84 84) u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4162,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R (R Z1292 u25 25) u58 58),Z2359,Z3515⟩,⟨Z453,(R Z1476 u125 125),(R Z2592 u122 122),Z3876⟩,⟨(R u7 Z691 7),Z1727,(R u117 Z2786 117),(R Z3978 u127 127)⟩,⟨(R Z949 u84 84),Z2019,Z3087,Z4057⟩⟩,⟨⟨(R u70 Z273 70),(R (R Z1346 u25 25) u59 59),Z2382,Z3615⟩,⟨Z495,Z1516,Z2643,Z3918⟩,⟨Z739,(R u100 Z1837 100),Z2815,Z3998⟩,⟨(R Z1051 u69 69),(R u44 Z2132 44),Z3199,(R Z4080 u107 107)⟩⟩,⟨⟨(R u71 Z308 71),Z1377,Z2464,Z3756⟩,⟨Z564,(R u32 Z1544 32),(R u100 Z2676 100),(R Z3938 u127 127)⟩,⟨(R u65 Z832 65),(R u6 Z1920 6),(R Z2884 u64 64),Z4016⟩,⟨(R u7 Z1116 7),(R u44 Z2226 44),Z3317,Z4121⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4144,(R u65 Z32 65),(R u65 Z32 65)⟩,(R (R Z1214 u84 84) u96 96),(R Z2325 u125 125),Z3385⟩,⟨(R u65 Z405 65),(R (R Z1427 u84 84) u96 96),(R (R Z2562 u49 49) u58 58),Z3830⟩,⟨(R u6 Z650 6),(R u65 Z1679 65),Z2753,Z3964⟩,⟨Z903,(R u7 Z1978 7),(R u121 Z2942 121),(R Z4042 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4166 u127 127),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1306,Z2363,Z3568⟩,⟨Z460,(R Z1480 u125 125),(R (R Z2616 u49 49) u59 59),Z3884⟩,⟨(R u7 Z704 7),Z1736,Z2791,(R Z3982 u84 84)⟩,⟨Z973,(R u100 Z2043 100),(R (R Z3101 u108 108) u122 122),(R Z4062 u127 127)⟩⟩,⟨⟨(R u70 Z278 70),Z1354,Z2390,Z3620⟩,⟨Z512,(R Z1528 u96 96),Z2648,Z3922⟩,⟨(R u32 Z755 32),(R (R u100 Z1849 100) u108 108),(R u117 Z2835 117),Z4002⟩,⟨(R u70 Z1086 70),Z2152,(R (R Z3206 u122 122) u125 125),Z4084⟩⟩,⟨⟨(R u71 Z312 71),(R u32 Z1382 32),(R Z2483 u108 108),Z3776⟩,⟨(R Z575 u108 108),(R (R Z1582 u96 96) u127 127),Z2684,Z3944⟩,⟨Z845,(R u70 Z1935 70),Z2890,(R Z4022 u107 107)⟩,⟨(R u7 Z1130 7),(R u44 Z2233 44),Z3328,(R Z4125 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z4149,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R u121 Z1252 121),Z2329,Z3424⟩,⟨Z417,Z1457,Z2570,Z3860⟩,⟨(R u70 Z668 70),Z1699,(R Z2777 u53 53),Z3968⟩,⟨Z916,(R u71 Z1994 71),(R u121 Z3027 121),(R (R Z4047 u84 84) u127 127)⟩⟩,⟨⟨(R Z163 u36 36),(R Z1317 u122 122),Z2368,Z3575⟩,⟨Z469,Z1488,Z2625,Z3902⟩,⟨(R u71 Z721 71),Z1763,Z2796,Z3986⟩,⟨(R u117 Z1034 117),Z2061,(R u61 (R u57 Z3111 57) 61),Z4068⟩⟩,⟨⟨(R u7 Z286 7),Z1369,Z2404,Z3642⟩,⟨(R Z526 u107 107),(R Z1533 u96 96),Z2654,Z3927⟩,⟨(R Z786 u96 96),Z1879,(R u117 Z2844 117),Z4008⟩,⟨(R u70 Z1095 70),(R (R Z2167 u108 108) u122 122),Z3301,(R Z4089 u127 127)⟩⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R u32 Z1388 32),(R Z2487 u108 108),Z3784⟩,⟨Z609,(R u32 Z1589 32),(R Z2695 u84 84),Z3948⟩,⟨Z858,(R u70 Z1944 70),Z2897,Z4028⟩,⟨(R u71 Z1150 71),(R u44 Z2242 44),Z3337,(R Z4130 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4136,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1163,Z2309,Z3372⟩,⟨(R u71 (R u70 Z343 70) 71),Z1395,(R u121 (R u117 Z2525 117) 121),Z3792⟩,⟨Z619,Z1640,(R u117 Z2742 117),Z3957⟩,⟨Z880,(R u70 Z1951 70),Z2908,(R Z4033 u84 84)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z4155,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R u121 Z1261 121),Z2356,Z3509⟩,⟨Z448,Z1466,(R Z2588 u122 122),Z3868⟩,⟨(R u70 Z677 70),(R u100 Z1722 100),(R u117 Z2783 117),Z3975⟩,⟨Z939,(R u71 Z2003 71),(R (R (R Z3074 u58 58) u59 59) u64 64),Z4054⟩⟩,⟨⟨(R u6 Z262 6),Z1322,Z2377,Z3602⟩,⟨Z486,Z1512,Z2639,Z3911⟩,⟨(R u71 Z730 71),Z1784,Z2812,(R Z3995 u107 107)⟩,⟨(R u117 Z1043 117),(R u121 Z2109 121),Z3158,Z4075⟩⟩,⟨⟨(R u71 Z301 71),Z1374,Z2435,Z3722⟩,⟨Z555,(R u32 Z1540 32),Z2665,Z3935⟩,⟨(R u65 Z826 65),(R u117 Z1895 117),Z2866,(R Z4013 u127 127)⟩,⟨(R u70 Z1103 70),Z2188,(R (R Z3313 u96 96) u127 127),Z4117⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4140,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u32 Z1181 32),Z2317,Z3380⟩,⟨(R u65 Z396 65),Z1417,(R u121 (R u117 Z2532 117) 121),Z3827⟩,⟨(R Z628 u69 69),(R u65 Z1673 65),(R (R u117 Z2750 117) u125 125),Z3961⟩,⟨(R Z895 u84 84),(R u7 Z1968 7),(R u121 Z2936 121),(R Z4039 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4163,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R (R Z1293 u25 25) u58 58),Z2360,Z3563⟩,⟨Z454,(R Z1477 u125 125),(R Z2593 u122 122),Z3880⟩,⟨(R u7 Z694 7),(R u100 Z1730 100),(R u117 Z2787 117),Z3979⟩,⟨Z956,Z2025,Z3096,Z4059⟩⟩,⟨⟨(R u70 Z274 70),(R Z1347 u59 59),Z2383,Z3616⟩,⟨Z501,Z1517,Z2644,(R Z3919 u107 107)⟩,⟨(R u32 Z745 32),(R u100 Z1841 100),Z2823,Z3999⟩,⟨(R u6 Z1069 6),(R (R Z2142 u41 41) u58 58),Z3200,Z4081⟩⟩,⟨⟨(R u71 Z309 71),Z1379,Z2471,Z3757⟩,⟨Z565,Z1552,Z2678,Z3940⟩,⟨(R u65 Z834 65),(R u6 Z1921 6),(R Z2885 u64 64),Z4017⟩,⟨(R u7 Z1120 7),(R u44 Z2227 44),Z3319,(R Z4122 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4145,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u121 Z1246 121),(R Z2326 u125 125),Z3388⟩,⟨(R u65 Z409 65),Z1428,(R (R Z2563 u49 49) u58 58),Z3854⟩,⟨(R u70 Z661 70),(R u65 Z1681 65),Z2764,Z3965⟩,⟨Z905,(R u71 Z1988 71),(R u121 Z2943 121),(R Z4044 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4167 u127 127),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1307,Z2365,Z3570⟩,⟨Z463,Z1481,(R (R Z2618 u49 49) u59 59),Z3886⟩,⟨(R u71 Z714 71),Z1744,Z2792,Z3983⟩,⟨Z975,(R u100 Z2048 100),(R (R Z3102 u108 108) u122 122),Z4063⟩⟩,⟨⟨(R u70 Z279 70),Z1357,Z2394,Z3623⟩,⟨(R Z522 u107 107),(R Z1529 u96 96),Z2649,Z3924⟩,⟨(R u32 Z758 32),(R (R u100 Z1850 100) u108 108),(R u117 Z2836 117),Z4003⟩,⟨(R u70 Z1089 70),Z2161,(R (R Z3207 u122 122) u125 125),Z4086⟩⟩,⟨⟨(R u71 Z313 71),Z1384,(R Z2484 u108 108),Z3778⟩,⟨(R Z577 u108 108),(R (R Z1583 u96 96) u127 127),(R u100 Z2685 100),(R Z3945 u84 84)⟩,⟨Z847,(R u70 Z1938 70),Z2892,Z4023⟩,⟨(R u71 Z1144 71),(R u44 Z2235 44),Z3331,(R Z4126 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z4150,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R u121 Z1255 121),Z2335,Z3498⟩,⟨Z421,Z1459,Z2579,Z3861⟩,⟨(R u70 Z670 70),Z1701,(R Z2778 u53 53),Z3971⟩,⟨Z919,(R u71 Z1997 71),(R u121 Z3029 121),Z4048⟩⟩,⟨⟨(R Z188 u84 84),(R Z1318 u122 122),Z2369,Z3577⟩,⟨Z471,(R u32 Z1492 32),Z2626,Z3904⟩,⟨(R u71 Z723 71),(R Z1768 u36 36),Z2797,Z3987⟩,⟨Z1035,(R u121 Z2096 121),(R u61 (R u57 Z3112 57) 61),Z4069⟩⟩,⟨⟨(R u7 Z287 7),Z1370,Z2410,Z3689⟩,⟨Z527,Z1534,Z2656,Z3928⟩,⟨(R Z789 u96 96),Z1883,(R u117 Z2845 117),Z4009⟩,⟨(R u70 Z1097 70),(R Z2168 u122 122),Z3302,(R Z4113 u107 107)⟩⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z1390,(R u121 Z2516 121),Z3786⟩,⟨Z610,(R (R u32 Z1609 32) u64 64),(R u117 Z2729 117),Z3949⟩,⟨Z860,(R u70 Z1946 70),Z2899,Z4029⟩,⟨(R u71 Z1152 71),Z2303,Z3339,(R (R Z4131 u107 107) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z4137,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u32 Z1168 32),Z2311,Z3373⟩,⟨(R u71 (R u70 Z344 70) 71),Z1404,(R u121 Z2528 121),Z3817⟩,⟨Z622,(R u1 Z1644 1),(R u117 Z2745 117),Z3958⟩,⟨Z889,Z1952,Z2909,(R Z4034 u84 84)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z4156,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,Z1269,Z2357,Z3510⟩,⟨Z450,Z1468,(R Z2589 u122 122),Z3874⟩,⟨(R u70 Z679 70),Z1724,(R u117 Z2784 117),Z3976⟩,⟨(R Z945 u84 84),(R u71 Z2004 71),Z3083,Z4055⟩⟩,⟨⟨(R u6 (R Z264 u5 5) 6),(R (R Z1344 u25 25) u59 59),Z2379,Z3613⟩,⟨Z490,Z1513,Z2641,Z3912⟩,⟨(R u71 Z732 71),(R Z1798 u107 107),Z2813,(R Z3996 u107 107)⟩,⟨(R u117 Z1045 117),(R Z2112 u107 107),(R (R Z3184 u58 58) u64 64),(R Z4076 u127 127)⟩⟩,⟨⟨(R u71 Z302 71),Z1375,Z2444,Z3749⟩,⟨Z556,(R u32 Z1541 32),Z2674,Z3936⟩,⟨(R u65 Z828 65),(R Z1900 u69 69),(R Z2880 u64 64),(R Z4014 u127 127)⟩,⟨Z1105,(R (R Z2196 u41 41) u59 59),(R (R Z3314 u96 96) u127 127),Z4119⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4141,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1193,Z2320,Z3382⟩,⟨(R u65 Z399 65),(R (R Z1422 u84 84) u96 96),Z2541,Z3828⟩,⟨Z633,(R u65 Z1675 65),(R (R u117 Z2751 117) u125 125),Z3962⟩,⟨(R Z897 u84 84),(R u7 Z1976 7),(R u121 Z2937 121),(R Z4040 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4164 u127 127),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R Z1295 u58 58),Z2361,Z3564⟩,⟨Z457,(R Z1478 u125 125),Z2594,Z3881⟩,⟨(R u7 Z695 7),(R u100 Z1731 100),(R u117 Z2788 117),Z3980⟩,⟨Z958,(R Z2033 u36 36),(R (R Z3099 u108 108) u122 122),Z4060⟩⟩,⟨⟨(R u70 Z276 70),Z1350,Z2385,Z3617⟩,⟨Z503,Z1525,Z2646,(R Z3920 u107 107)⟩,⟨(R u32 Z749 32),(R (R u100 Z1846 100) u108 108),Z2824,Z4000⟩,⟨(R u6 Z1071 6),Z2148,Z3204,Z4082⟩⟩,⟨⟨(R u71 Z310 71),(R u32 Z1380 32),Z2475,Z3763⟩,⟨Z567,Z1571,(R u100 Z2679 100),Z3942⟩,⟨(R u65 Z837 65),(R u6 Z1924 6),Z2887,Z4018⟩,⟨(R u7 Z1127 7),(R u44 Z2229 44),Z3320,(R Z4123 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z4146 u127 127),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u121 Z1249 121),(R Z2327 u125 125),Z3390⟩,⟨(R u65 Z411 65),Z1455,(R (R Z2565 u49 49) u58 58),Z3858⟩,⟨(R u70 Z664 70),Z1687,Z2765,Z3966⟩,⟨Z907,(R u71 Z1991 71),(R u121 Z2944 121),(R Z4045 u84 84)⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1309,Z2366,Z3572⟩,⟨Z466,(R u32 Z1482 32),(R (R Z2620 u49 49) u59 59),Z3897⟩,⟨(R u71 Z717 71),Z1746,Z2793,Z3984⟩,⟨Z976,(R u100 Z2049 100),(R (R Z3104 u108 108) u122 122),Z4066⟩⟩,⟨⟨(R u70 (R Z280 u69 69) 70),Z1366,Z2399,Z3632⟩,⟨(R Z524 u107 107),(R Z1530 u96 96),Z2651,Z3925⟩,⟨Z769,(R (R u100 Z1851 100) u108 108),Z2838,Z4004⟩,⟨(R u70 Z1091 70),(R (R Z2164 u108 108) u122 122),(R (R Z3209 u122 122) u125 125),Z4087⟩⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z1385,Z2485,Z3780⟩,⟨(R Z578 u108 108),(R (R Z1584 u96 96) u127 127),(R u100 Z2687 100),(R Z3946 u84 84)⟩,⟨Z854,(R u70 Z1940 70),Z2893,Z4024⟩,⟨(R u71 Z1146 71),(R u44 Z2236 44),Z3333,(R Z4128 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z4151,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R u121 Z1257 121),Z2341,Z3500⟩,⟨Z431,Z1460,Z2580,Z3862⟩,⟨(R u70 Z673 70),Z1710,(R u117 Z2780 117),Z3972⟩,⟨Z921,(R u71 Z1999 71),(R u121 Z3040 121),Z4049⟩⟩,⟨⟨(R u6 Z255 6),(R Z1319 u122 122),Z2371,Z3578⟩,⟨Z472,(R u32 Z1493 32),Z2627,(R Z3906 u84 84)⟩,⟨(R u71 Z726 71),(R u100 Z1773 100),Z2805,Z3988⟩,⟨(R u117 Z1037 117),(R u121 Z2098 121),(R u61 (R u57 Z3117 57) 61),Z4070⟩⟩,⟨⟨(R u7 Z295 7),Z1371,Z2412,Z3696⟩,⟨(R u44 Z534 44),(R u32 Z1535 32),Z2658,Z3932⟩,⟨(R u1 Z795 1),(R u117 Z1886 117),(R Z2857 u127 127),Z4010⟩,⟨(R u70 Z1099 70),(R (R Z2169 u108 108) u122 122),Z3304,Z4114⟩⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R u32 Z1392 32),(R u121 (R u117 Z2519 117) 121),Z3787⟩,⟨Z613,(R (R u32 Z1610 32) u64 64),(R u117 Z2730 117),Z3950⟩,⟨Z863,(R u70 Z1947 70),Z2903,Z4030⟩,⟨(R u71 Z1153 71),Z2304,Z3351,Z4132⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2176902 ok2176902)
