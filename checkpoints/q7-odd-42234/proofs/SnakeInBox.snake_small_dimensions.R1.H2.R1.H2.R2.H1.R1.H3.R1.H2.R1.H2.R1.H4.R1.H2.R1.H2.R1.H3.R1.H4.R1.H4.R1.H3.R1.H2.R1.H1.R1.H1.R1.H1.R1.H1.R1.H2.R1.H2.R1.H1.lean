import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s2440093 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 98967321215016) (lf 286739) (lf 286739)) (lf 7315234853) (lf 113813212455107) (lf 68726792429645)) (node (node (lf 47830433718291) (lf 119861129461846) (lf 47830433718291) (lf 47830433718291)) (lf 103366241058964) (lf 131955422757064) (lf 25233924152)) (node (lf 6241624093) (lf 68723570860077) (lf 12765561280206010400794) (lf 3408153)) (node (lf 1026919682362613922) (lf 117111478853827) (lf 1612345298024710182) (lf 3408215))) (node (node (node (lf 1417373) (lf 116560312827956) (lf 1417373) (lf 1417373)) (lf 7449468967) (lf 6241787981) (lf 9298240007368015970476)) (node (node (lf 118209782145171) (lf 1884262) (lf 118209782145171) (lf 118209782145171)) (lf 104465886920854) (lf 12544200348022960848916) (lf 208915598770268)) (node (lf 6375596059) (lf 9298010295745849426076) (lf 139103053766869) (lf 3162411)) (node (lf 127005875314855) (lf 47834058006599) (lf 136905372803303) (lf 3359079))) (node (node (node (lf 5570224147) (lf 131953610063926) (lf 5570224147) (lf 5570224147)) (lf 11879702697) (lf 1695823) (lf 110620845065368920025317422)) (node (node (lf 119307817394327) (lf 138554169589866) (lf 119307817394327) (lf 119307817394327)) (lf 136901614297269) (lf 1540282755446259734) (lf 3195139)) (node (lf 10805813401) (lf 12819341497) (lf 122610177982622) (lf 3211577)) (node (lf 10920724719606218129416) (lf 127008023044291) (lf 9150666052579048063144) (lf 3482023))) (node (node (node (lf 10182981046451145187346) (lf 1638472) (lf 10182981046451145187346) (lf 10182981046451145187346)) (lf 3959840787) (lf 14966972615) (lf 16175194349)) (node (lf 120407194837147) (lf 136901614182553) (lf 119311307448473) (lf 3260685)) (node (lf 55528894341157) (lf 5570617411) (lf 1603340847750594628) (lf 3408201)) (node (lf 10994736874783114616866) (lf 128107668906183) (lf 131407546245323) (lf 3416479)))) (node (node (node (node (lf 1597587) (lf 116559507521576) (lf 1597587) (lf 1597587)) (lf 15906218155) (lf 120410416439491) (lf 132507057873101)) (node (node (lf 47832446984211) (lf 128657222615126) (lf 47832446984211) (lf 47832446984211)) (lf 34638307680279) (lf 5704933395) (lf 16712016057)) (node (lf 14832345243) (lf 11658617006051033448476) (lf 14967070875) (lf 3244315)) (node (lf 56627600613411) (lf 125908377182403) (lf 131407277777063) (lf 3359067))) (node (node (node (lf 385055) (lf 126455917625396) (lf 385055) (lf 385055)) (lf 11745452199) (lf 7315628109) (lf 62129856929895)) (node (node (lf 963870386017198226) (lf 2064508) (lf 963870386017198226) (lf 963870386017198226)) (lf 66524279136309) (lf 119311307415701) (lf 2072813)) (node (lf 10805829787) (lf 4228341791) (lf 1135028616763637916) (lf 3211569)) (node (lf 819750800968704162) (lf 56630687948871) (lf 136904835915945) (lf 3359083))) (node (node (node (lf 10403111059) (lf 116560715481146) (lf 10403111059) (lf 10403111059)) (lf 132503030833321) (lf 6375989323) (lf 132507192058063)) (node (lf 119309428007061) (lf 101717107875993) (lf 122060287959238) (lf 3293443)) (node (lf 2886000675) (lf 1564833) (lf 7181475939) (lf 3440955)) (node (lf 128105521160359) (lf 1035945575865450695) (lf 9150666052578913616040) (lf 3473779))) (node (node (node (lf 117108257235091) (lf 131954818023496) (lf 117108257235091) (lf 117108257235091)) (lf 29140480991253) (lf 62127843434573) (lf 16175177905)) (node (lf 837756402579759250) (lf 34638576115755) (lf 977398781112287384) (lf 3211535)) (node (lf 95119098552483) (lf 111063963566275) (lf 130307766132933) (lf 3162443)) (node (lf 1053937981860438178) (lf 128107132035269) (lf 1941613) (lf 3383707)))) (node (node (node (node (lf 40134926082057) (lf 125355600674856) (lf 40134926082057) (lf 40134926082057)) (lf 15906349229) (lf 981897982156300482) (lf 130307900350637)) (node (node (lf 87421443301523) (lf 1785946) (lf 87421443301523) (lf 87421443301523)) (lf 11437260579116744491030) (lf 6107586627) (lf 2072795)) (node (lf 12684861589) (lf 12685107357) (lf 68725718605909) (lf 3195173)) (node (lf 56628540203047) (lf 125908377247941) (lf 130857454854310) (lf 3318163))) (node (node (node (lf 1695919) (lf 102266795671606) (lf 1695919) (lf 1695919)) (lf 16040452263) (lf 15906480331) (lf 7584211023)) (node (node (lf 10330428900450345598996) (lf 136354743648356) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 31339638497305) (lf 118761551593620) (lf 770110)) (node (lf 12819095707) (lf 12819325111) (lf 6376087631) (lf 3473717)) (node (lf 1035927981531652258) (lf 113812943986883) (lf 132506789388457) (lf 3309933))) (node (node (node (lf 46730922074131) (lf 125356808634426) (lf 46730922074131) (lf 46730922074131)) (lf 3691421747) (lf 7449862223) (lf 1080995317913796814)) (node (lf 7969822190145161576584) (lf 12416622745) (lf 122060220711062) (lf 3482023)) (node (lf 11476983971) (lf 1548449) (lf 6913024067) (lf 3277119)) (node (lf 8560118005452542083208) (lf 40136939708425) (lf 59930565173323) (lf 3424633))) (node (node (node (lf 99516339658901) (lf 119860995244116) (lf 99516339658901) (lf 99516339658901)) (lf 11363446580124630417428) (lf 1513271052884099148) (lf 8892402629997261095088)) (node (lf 1286173) (lf 11584834533905444192282) (lf 1794139) (lf 3326223)) (node (lf 125905692565667) (lf 55530236715075) (lf 129757943210180) (lf 3293521)) (node (lf 1417261) (lf 7969930299079227113608) (lf 62129722712109) (lf 116558433779736)))) (node (node (node (node (lf 13423018121) (lf 136350717116456) (lf 13423018121) (lf 13423018121)) (lf 3154468903) (lf 5167996997) (lf 139104127590605)) (node (node (lf 118208171548823) (lf 131956025983066) (lf 118208171548823) (lf 118208171548823)) (lf 104465954168998) (lf 46734814781461) (lf 1794235)) (node (lf 4228128799) (lf 12685058205) (lf 68725718556749) (lf 3309863)) (node (lf 100616656707747) (lf 1026937276964839618) (lf 132506789404901) (lf 3391845))) (node (node (node (lf 1812111379) (lf 1490998) (lf 1812111379) (lf 1812111379)) (lf 62125695688745) (lf 14832738501) (lf 7449960527)) (node (node (lf 88520954929301) (lf 136354877866086) (lf 88520954929301) (lf 88520954929301)) (lf 11511308765289750265880) (lf 52232641470487) (lf 2040049)) (node (lf 14966841503) (lf 12819292319) (lf 12913148743045081579550) (lf 3408183)) (node (lf 10920724719606218145828) (lf 127007486189767) (lf 136905372803273) (lf 3375473))) (node (node (node (lf 46731190542357) (lf 136351925076026) (lf 46731190542357) (lf 46731190542357)) (lf 3959873587) (lf 16040730831) (lf 62129856716849)) (node (lf 50031738707987) (lf 136901614280857) (lf 136903762043081) (lf 3178761)) (node (lf 55528894275619) (lf 4765294659) (lf 1876069) (lf 3342661)) (node (lf 58827831877675) (lf 1477224663142137864) (lf 13355938164705535475754) (lf 3187075))) (node (node (node (lf 810733705035423890) (lf 128657088397396) (lf 810733705035423890) (lf 810733705035423890)) (lf 103915996881045) (lf 132505178579145) (lf 203416228479026)) (node (lf 4093911069) (lf 1548349) (lf 52232909905995) (lf 3277077)) (node (lf 125906229469349) (lf 55531042054213) (lf 1062977070777794724) (lf 3424597)) (node (lf 3288703013) (lf 8560262142083443753096) (lf 68726792478765) (lf 128653061865496))))) (node (node (node (node (node (lf 548883) (lf 100066832859176) (lf 548883) (lf 548883)) (lf 7315365933) (lf 120410416455883) (lf 68726792429613)) (node (node (lf 30238650343447) (lf 1753174) (lf 30238650343447) (lf 30238650343447)) (lf 846777897163456660) (lf 5839167571) (lf 25233924152)) (node (lf 10805813403) (lf 68723570860061) (lf 14967087323) (lf 3490073)) (node (lf 1026919682631049378) (lf 125907571876035) (lf 1612349146650951718) (lf 3424599))) (node (node (node (lf 1679517) (lf 117659824472116) (lf 1679517) (lf 1679517)) (lf 7449600047) (lf 7315529805) (lf 9298226494919463764140)) (node (node (lf 118209782210711) (lf 1917034) (lf 118209782210711) (lf 118209782210711)) (lf 1515577) (lf 1531274456545656852) (lf 208915598770236)) (node (lf 4228112407) (lf 1564735) (lf 121510733455517) (lf 3195179)) (node (lf 127005338427555) (lf 56630151028807) (lf 132506789404873) (lf 3408231))) (node (node (node (lf 5570256915) (lf 136351656640566) (lf 5570256915) (lf 5570256915)) (lf 132503030849705) (lf 5436465223) (lf 132507192090855)) (node (node (lf 119307280507017) (lf 136355548954736) (lf 119307280507017) (lf 119307280507017)) (lf 12416639145) (lf 122610110881943) (lf 3219847)) (node (lf 88521290514584) (lf 1564861) (lf 122610177917086) (lf 3227961)) (node (lf 97318121824421) (lf 127008023109831) (lf 8855486620552901755048) (lf 3359091))) (node (node (node (lf 10182981059645553156114) (lf 125357748158536) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 1482805) (lf 16040714439) (lf 132507192107217)) (node (lf 102814874558611) (lf 1531963) (lf 136903762026649) (lf 3293453)) (node (lf 10773132750418941878306) (lf 13356277955) (lf 1603340847750594596) (lf 3424585)) (node (lf 102816082665643) (lf 119310502125705) (lf 15906726091) (lf 3441021)))) (node (node (node (node (lf 1597603) (lf 117659019165736) (lf 1597603) (lf 1597603)) (lf 11879686309) (lf 129206509461699) (lf 132507057873069)) (node (node (lf 10256632915856673923090) (lf 131955757547606) (lf 10256632915856673923090) (lf 10256632915856673923090)) (lf 11437260579666835947558) (lf 6107619411) (lf 136904835801273)) (node (lf 10805813397) (lf 11658900734477227884572) (lf 999920078253801626) (lf 3277083)) (node (lf 56628003282983) (lf 117111747322053) (lf 128108608413863) (lf 3391835))) (node (node (node (lf 148439304618014) (lf 128654940913716) (lf 148439304618014) (lf 148439304618014)) (lf 12819226795) (lf 14027432139) (lf 7584211051)) (node (node (lf 963870386419859607) (lf 126459138850916) (lf 963870386419859607) (lf 963870386419859607)) (lf 31339772715033) (lf 121510330671253) (lf 7449862207)) (node (lf 10805829783) (lf 4228309039) (lf 1135028616360984732) (lf 3375413)) (node (lf 1035923583082487970) (lf 12027664488512367419458) (lf 128108608430249) (lf 3391851))) (node (node (node (lf 84672462880915) (lf 117660227125306) (lf 84672462880915) (lf 84672462880915)) (lf 16174686381) (lf 7449731147) (lf 132507192058031)) (node (lf 6789122479188201341064) (lf 136901614297257) (lf 122060287959190) (lf 3350935)) (node (lf 6644129827) (lf 1548473) (lf 6778806339) (lf 3522875)) (node (lf 128104984289445) (lf 1035945575865442498) (lf 1925227) (lf 3252619))) (node (node (node (lf 99516339626131) (lf 136352864600136) (lf 99516339626131) (lf 99516339626131)) (lf 33538930286629) (lf 62127843434569) (lf 132507057660081)) (node (lf 981871590655615122) (lf 11584834534455804051498) (lf 1117012018962530456) (lf 3244303)) (node (lf 99517145063587) (lf 1613893) (lf 130307766132901) (lf 3195211)) (node (lf 1053944579064430763) (lf 128107668906181) (lf 62129722712165) (lf 92369177608216)))) (node (node (node (node (lf 145138219417609) (lf 126455112319016) (lf 145138219417609) (lf 145138219417609)) (lf 8707709976289488486564) (lf 1053955576194228418) (lf 139104396091621)) (node (node (lf 100615582834835) (lf 125358956118106) (lf 100615582834835) (lf 100615582834835)) (lf 105015777091751) (lf 6107586579) (lf 2072763)) (node (lf 14832345237) (lf 103916399665325) (lf 51133398294557) (lf 3227941)) (node (lf 10846928735012546469922) (lf 954875284611965122) (lf 1071984270166769830) (lf 3342687))) (node (node (node (lf 13825851550) (lf 109963377180726) (lf 13825851550) (lf 13825851550)) (lf 16040583343) (lf 14027432133) (lf 7584210991)) (node (node (lf 10330428896601853558792) (lf 138553766936676) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 66524279119913) (lf 120960574849172) (lf 7382745150)) (node (lf 14966579355) (lf 12819325103) (lf 6376087583) (lf 3506485)) (node (lf 1384489) (lf 118210990497987) (lf 136904835899593) (lf 3342701))) (node (node (node (lf 29139004465171) (lf 126456320278586) (lf 29139004465171) (lf 29139004465171)) (lf 3959857203) (lf 14027448523) (lf 1080995317913796782)) (node (lf 7969822190145161560200) (lf 16711622837) (lf 119311441764553) (lf 3514795)) (node (lf 93469629776035) (lf 1450145) (lf 6913024035) (lf 3309887)) (node (lf 8560118009301034123400) (lf 12101424440460528091144) (lf 59930565173291) (lf 3449251))) (node (node (node (lf 117108525703317) (lf 1736788) (lf 117108525703317) (lf 117108525703317)) (lf 11363464594523139899412) (lf 114912858317001) (lf 811091)) (node (lf 1946378261) (lf 12819325099) (lf 52233044189259) (lf 3178773)) (node (lf 125906229436579) (lf 55531042021443) (lf 129757943210148) (lf 3342673)) (node (lf 3020251173) (lf 8560226109437932765320) (lf 68726792478821) (lf 1245208)))) (node (node (node (node (lf 13423149193) (lf 138549740404776) (lf 13423149193) (lf 13423149193)) (lf 4228243499) (lf 6241755211) (lf 139104127590573)) (node (node (lf 118209782161559) (lf 136354072559706) (lf 118209782161559) (lf 118209782161559)) (lf 104465954168982) (lf 1531274456545771588) (lf 138554170359994)) (node (lf 6375612447) (lf 16980091061) (lf 68725718556701) (lf 3408169)) (node (lf 127004935774371) (lf 1026937276964864197) (lf 136904835916005) (lf 3424613))) (node (node (node (lf 3422724115) (lf 125356540198966) (lf 3422724115) (lf 3422724115)) (lf 62125695672361) (lf 15906480325) (lf 7449960495)) (node (node (lf 84122774184073) (lf 138553901154406) (lf 84122774184073) (lf 84122774184073)) (lf 12416639157) (lf 1540282755446358086) (lf 16913465584)) (node (lf 8191210140627843104918) (lf 105015911309487) (lf 122610245099727) (lf 3424567)) (node (lf 10920688686960707141640) (lf 127008023060679) (lf 132506789159081) (lf 3408241))) (node (node (node (lf 46732801155093) (lf 138550948364346) (lf 46732801155093) (lf 46732801155093)) (lf 3691405347) (lf 13893198023) (lf 1657386792662171728)) (node (lf 10404368998033204142098) (lf 12416524441) (lf 119311441666201) (lf 3178765)) (node (lf 29140078370853) (lf 5570601027) (lf 59930162520133) (lf 3227975)) (node (lf 58827831894059) (lf 119310502125765) (lf 13355938164705535279146) (lf 3219847))) (node (node (node (lf 954848893111279762) (lf 131955623329876) (lf 954848893111279762) (lf 954848893111279762)) (lf 103366442524836) (lf 114912791199944) (lf 2039929)) (node (lf 6241394717) (lf 33539064504365) (lf 12765570287955625001034) (lf 3211543)) (node (lf 125906229502117) (lf 55531042086981) (lf 1892455) (lf 3473749)) (node (lf 4094042157) (lf 1663051) (lf 68727060930661) (lf 131951596797976))))) (node (node (node (node (node (lf 141841429446674) (lf 102265856147496) (lf 141841429446674) (lf 141841429446674)) (lf 11611234469) (lf 120410282221763) (lf 110016382146554406048989228)) (node (node (lf 47830836387863) (lf 125358687682646) (lf 47830836387863) (lf 47830836387863)) (lf 1499191) (lf 6107603027) (lf 25233924152)) (node (lf 10537361557) (lf 68723570810925) (lf 14832853195) (lf 3162395)) (node (lf 1368103) (lf 117111747289283) (lf 13208364209366475784230) (lf 3473751))) (node (node (node (lf 1679533) (lf 1474612) (lf 1679533) (lf 1679533)) (lf 11879702699) (lf 6241755205) (lf 9298240007367613317292)) (node (node (lf 819742003801809042) (lf 1966192) (lf 819742003801809042) (lf 819742003801809042)) (lf 31339772813353) (lf 121510599237829) (lf 208915598639164)) (node (lf 6375596055) (lf 4228341815) (lf 139103053717709) (lf 3244331)) (node (lf 127005875298467) (lf 56630687899719) (lf 132506789404841) (lf 3424615))) (node (node (node (lf 10134659219) (lf 138550679928886) (lf 10134659219) (lf 10134659219)) (lf 16174686383) (lf 6376005711) (lf 132507192090831)) (node (node (lf 88520954912905) (lf 138554572243056) (lf 88520954912905) (lf 88520954912905)) (lf 12416639129) (lf 119311441649815) (lf 3227907)) (node (lf 2885984291) (lf 1564857) (lf 122609909481630) (lf 3359035)) (node (lf 92919941079177) (lf 963883583378350274) (lf 9150634525732254580904) (lf 3391859))) (node (node (node (lf 86321931657363) (lf 126457259802696) (lf 86321931657363) (lf 86321931657363)) (lf 33538661834789) (lf 16040845519) (lf 16175194345)) (node (lf 120407060603027) (lf 34638710399019) (lf 136903761928345) (lf 3326221)) (node (lf 10773348923201055662114) (lf 13624713411) (lf 1603336999258325028) (lf 3457353)) (node (lf 102815948431523) (lf 128106595147913) (lf 15906726059) (lf 3473789)))) (node (node (node (node (lf 13020446866) (lf 119858042454056) (lf 13020446866) (lf 13020446866)) (lf 12684992677) (lf 129207314800843) (lf 139104127639781)) (node (node (lf 10256777031044749778962) (lf 136353804124246) (lf 10256777031044749778962) (lf 10256777031044749778962)) (lf 11437260579666835947542) (lf 5839151171) (lf 136904768684216)) (node (lf 12684894365) (lf 12685107381) (lf 1810525) (lf 3211553)) (node (lf 56628540153895) (lf 125907840344261) (lf 131407143297191) (lf 3277149))) (node (node (node (lf 1433759) (lf 131953475846196) (lf 1433759) (lf 1433759)) (lf 16040452267) (lf 13758980293) (lf 7584211047)) (node (node (lf 963870386419851410) (lf 128658162139236) (lf 963870386419851410) (lf 963870386419851410)) (lf 66524279136297) (lf 120960776315076) (lf 901214)) (node (lf 12819112095) (lf 4228309023) (lf 1826911) (lf 3391797)) (node (lf 1035927981128999074) (lf 12027736546106405347394) (lf 136905372803301) (lf 3441003))) (node (node (node (lf 1220629) (lf 119859250413626) (lf 1220629) (lf 1220629)) (lf 16174686377) (lf 6375989319) (lf 131407411994831)) (node (lf 7969822190145161576596) (lf 136901614297241) (lf 118761685827734) (lf 3416479)) (node (lf 11208532131) (lf 12685025441) (lf 6778806307) (lf 3178813)) (node (lf 6789194545579406164104) (lf 1646665) (lf 61030211084363) (lf 3375481))) (node (node (node (lf 117108525670547) (lf 138551887888456) (lf 117108525670547) (lf 117108525670547)) (lf 11363464596172608782372) (lf 62127843418185) (lf 16175145137)) (node (lf 981886983952629915) (lf 11584834534455804051482) (lf 1117012018962432152) (lf 3260687)) (node (lf 125905424130211) (lf 42336097181763) (lf 128108474179749) (lf 3342667)) (node (lf 1053944578930204834) (lf 128106595131529) (lf 68727060930667) (lf 100065759117336)))) (node (node (node (node (lf 110512261243017) (lf 128654135607336) (lf 110512261243017) (lf 110512261243017)) (lf 1433647) (lf 1053962173398221003) (lf 132507057823949)) (node (node (lf 118207768879251) (lf 126458467762266) (lf 118207768879251) (lf 118207768879251)) (lf 101717107859607) (lf 1744981) (lf 1925339)) (node (lf 14832607389) (lf 103916399665309) (lf 68725718605901) (lf 3309861)) (node (lf 10847144907794660253730) (lf 1026932878649893058) (lf 127558852591782) (lf 3514795))) (node (node (node (lf 1204243) (lf 116560447045686) (lf 1204243) (lf 1204243)) (lf 8781505959783715651750) (lf 14832771277) (lf 7449960551)) (node (node (lf 10330428900450345598984) (lf 128658296356966) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 66524279119897) (lf 1761367) (lf 2072825)) (node (lf 12819095703) (lf 12819325087) (lf 6376054863) (lf 3522869)) (node (lf 31338833174565) (lf 127007083520195) (lf 136904835899561) (lf 3285391))) (node (node (node (lf 46732801122323) (lf 128655343566906) (lf 46732801122323) (lf 46732801122323)) (lf 3557187619) (lf 14027448519) (lf 1080995317913600174)) (node (lf 1269787) (lf 101716973658265) (lf 136903762043093) (lf 3547567)) (node (lf 1351717) (lf 855787295642878112) (lf 7181459523) (lf 3350935)) (node (lf 8560118009301034107016) (lf 1477220814650114056) (lf 61030076801067) (lf 3473785))) (node (node (node (lf 117110136316053) (lf 125358553464916) (lf 117110136316053) (lf 117110136316053)) (lf 11363464596172608667668) (lf 132505178595533) (lf 811059)) (node (lf 4093878299) (lf 12819325083) (lf 52233044189211) (lf 3195157)) (node (lf 99517413531813) (lf 46734412161093) (lf 127558718357668) (lf 3375445)) (node (lf 4094009387) (lf 8560262138234951729288) (lf 59930565189677) (lf 125354526933016)))) (node (node (node (node (lf 368669) (lf 100067638165556) (lf 368669) (lf 368669)) (lf 7449468971) (lf 7315497035) (lf 9298240007368016167116)) (node (node (lf 100615985488019) (lf 138553095848026) (lf 100615985488019) (lf 100615985488019)) (lf 101167352037526) (lf 1531274456545771540) (lf 2072701)) (node (lf 2080595991) (lf 139100905971885) (lf 12839352759550854397980) (lf 3424553)) (node (lf 100617059377319) (lf 1630279) (lf 128108608659657) (lf 3457381))) (node (node (node (lf 5570207763) (lf 126456051843126) (lf 5570207763) (lf 5570207763)) (lf 1369121227842879528) (lf 15906611405) (lf 7449927759)) (node (node (lf 119307280507029) (lf 131957099724906) (lf 119307280507029) (lf 119307280507029)) (lf 101717107974313) (lf 1540282755446358038) (lf 3162371)) (node (lf 158331889238044) (lf 105015911309471) (lf 122610245099679) (lf 3473719)) (node (lf 10920724715757726105608) (lf 118211393151171) (lf 136904835670185) (lf 3441009))) (node (node (node (lf 46732801187861) (lf 117661166649416) (lf 46732801187861) (lf 46732801187861)) (lf 3691405331) (lf 14966972619) (lf 1657386792662171696)) (node (lf 87421711769747) (lf 16711622825) (lf 136903762043033) (lf 3195149)) (node (lf 55528357437477) (lf 6644342851) (lf 59930162520101) (lf 3342663)) (node (lf 58827831861283) (lf 128106595147973) (lf 13355938164155175485482) (lf 3375485))) (node (node (node (lf 1237015) (lf 136353669906516) (lf 1237015) (lf 1237015)) (lf 103366442524820) (lf 131955422773452) (lf 3080313)) (node (lf 4093878293) (lf 33539064504349) (lf 12765570287955625000986) (lf 3227927)) (node (lf 810742502202319010) (lf 11953940561512800755778) (lf 1612349146651181126) (lf 3490133)) (node (lf 7315267629) (lf 12175256455500821782594) (lf 68727060930637) (lf 136349643374616))))) (node (node (node (node (node (lf 1335443) (lf 109962437656616) (lf 1335443) (lf 1335443)) (lf 12684992683) (lf 129206375243971) (lf 132507057873125)) (node (node (lf 47832447000599) (lf 126458199326806) (lf 47832447000599) (lf 47832447000599)) (lf 34638441930791) (lf 5704933443) (lf 16712016089)) (node (lf 12684861595) (lf 68723570810909) (lf 14832853147) (lf 3195163)) (node (lf 30239321546787) (lf 125907840311491) (lf 131407277777095) (lf 3490135))) (node (node (node (lf 13691617436) (lf 125356405981236) (lf 13691617436) (lf 13691617436)) (lf 12819243183) (lf 7315497029) (lf 1957999)) (node (node (lf 963857191877664914) (lf 2031736) (lf 963857191877664914) (lf 963857191877664914)) (lf 31339772813337) (lf 121510599237781) (lf 1711436585126035516)) (node (lf 6375858207) (lf 4228341807) (lf 139103053717661) (lf 3309867)) (node (lf 127005875364007) (lf 56630687883331) (lf 136904835915977) (lf 3457383))) (node (node (node (lf 10403094675) (lf 109963645616186) (lf 10403094675) (lf 10403094675)) (lf 11879686313) (lf 7449747535) (lf 132507192090799)) (node (node (lf 119307817394325) (lf 138555109113976) (lf 119307817394325) (lf 119307817394325)) (lf 16711622839) (lf 122609976533143) (lf 3260675)) (node (lf 6644080675) (lf 1564849) (lf 6913040483) (lf 3391803)) (node (lf 128104447402149) (lf 1035941177416278210) (lf 9150666052579047833768) (lf 3424627))) (node (node (node (lf 99516071190675) (lf 128656283091016) (lf 99516071190675) (lf 99516071190675)) (lf 33538661834773) (lf 8781650092566125297862) (lf 16175177961)) (node (lf 120407194820755) (lf 34638710399003) (lf 1117012018962530504) (lf 3162383)) (node (lf 10773348927599370608674) (lf 13624729795) (lf 1603340847750348836) (lf 3490121)) (node (lf 837765199746654370) (lf 119311039013061) (lf 1071986469458493610) (lf 3539325)))) (node (node (node (node (lf 1122313) (lf 1376296) (lf 1122313) (lf 1122313)) (lf 15906218149) (lf 129207314768067) (lf 130307900350669)) (node (node (lf 10256777044239291965458) (lf 138552827412566) (lf 10256777044239291965458) (lf 10256777044239291965458)) (lf 11437233557518980268054) (lf 5839151123) (lf 2072811)) (node (lf 14832378013) (lf 12685107373) (lf 51133398294605) (lf 3277089)) (node (lf 56628540137507) (lf 125908377215173) (lf 130857454854342) (lf 3342685))) (node (node (node (lf 1695903) (lf 136351522422836) (lf 1695903) (lf 1695903)) (lf 12819226791) (lf 14832738507) (lf 62129856897103)) (node (node (lf 1253401) (lf 131956697071716) (lf 1253401) (lf 1253401)) (lf 66524279136281) (lf 120960776315028) (lf 901182)) (node (lf 10671579287) (lf 11732412989545260630046) (lf 6376087639) (lf 3424565)) (node (lf 1035927981531660455) (lf 12027736550504854511682) (lf 132506789388489) (lf 3457387))) (node (node (node (lf 29138736029715) (lf 1523770) (lf 29138736029715) (lf 29138736029715)) (lf 1080961229026328744) (lf 7449731143) (lf 131407411994799)) (node (lf 7969822186296669536392) (lf 12416622761) (lf 999917878962077846) (lf 3449251)) (node (lf 11476967587) (lf 1548465) (lf 7181492323) (lf 3277117)) (node (lf 8560118009301034123428) (lf 44535120453701) (lf 61030211084331) (lf 3408249))) (node (node (node (lf 117110136283283) (lf 117661971955796) (lf 117110136283283) (lf 117110136283283)) (lf 11363464596172608782356) (lf 1513254010252525640) (lf 132506789224625)) (node (lf 981886983818403986) (lf 11584825526706189451290) (lf 1117012018828214424) (lf 3293455)) (node (lf 99517413499043) (lf 46734143692867) (lf 130307497435301) (lf 3178833)) (node (lf 1053944579064422562) (lf 8560262142083443769540) (lf 62129722712141) (lf 102264782405656)))) (node (node (node (node (lf 11275534473) (lf 131952670539816) (lf 11275534473) (lf 11275534473)) (lf 4228259887) (lf 1679437) (lf 132507057823917)) (node (node (lf 100615985504407) (lf 128657491050586) (lf 100615985504407) (lf 100615985504407)) (lf 105015642742935) (lf 51132995624981) (lf 1925307)) (node (lf 1302559) (lf 12685058221) (lf 68725718605853) (lf 3227943)) (node (lf 96218610196643) (lf 1026937276696404162) (lf 130857387475110) (lf 3375461))) (node (node (node (lf 1543675923) (lf 117659958689846) (lf 1543675923) (lf 1543675923)) (lf 1450033) (lf 15906513101) (lf 61030076833839)) (node (node (lf 10330428900450345582600) (lf 131956831289446) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 66524279021593) (lf 52232641470535) (lf 2072817)) (node (lf 14966579351) (lf 12819292335) (lf 6376054815) (lf 3359031)) (node (lf 31339370061861) (lf 118211393167559) (lf 128108474212521) (lf 3309935))) (node (node (node (lf 29139004497941) (lf 131953878499386) (lf 29139004497941) (lf 29139004497941)) (lf 3557187603) (lf 14966989007) (lf 1974385)) (node (lf 50031738740763) (lf 136901614280873) (lf 119311441764505) (lf 3383707)) (node (lf 29139809902627) (lf 1597507) (lf 7181459491) (lf 3547567)) (node (lf 1400875) (lf 1477224663142154248) (lf 13355938164705535475786) (lf 3506553))) (node (node (node (lf 117110136348821) (lf 126458065109076) (lf 117110136348821) (lf 117110136348821)) (lf 103916265447573) (lf 132505178595529) (lf 679987)) (node (lf 6241361947) (lf 855787295844155546) (lf 51133398278171) (lf 3227925)) (node (lf 125905692598437) (lf 55530505183301) (lf 129757741613220) (lf 3391829)) (node (lf 7315234859) (lf 8560262142083443769480) (lf 68726792478797) (lf 126454038577176)))) (node (node (node (node (lf 147339658756124) (lf 102266661453876) (lf 147339658756124) (lf 147339658756124)) (lf 4228243495) (lf 5436448837) (lf 9298240007368016167084)) (node (node (lf 118208171532435) (lf 1867876) (lf 118208171532435) (lf 118208171532435)) (lf 855785096552431766) (lf 1531270608053633044) (lf 68726792364093)) (node (lf 4228112411) (lf 139100905971869) (lf 121510733455565) (lf 3457321)) (node (lf 127005338443943) (lf 56629748359235) (lf 128108608659625) (lf 3506533))) (node (node (node (lf 1812127763) (lf 128655075131446) (lf 1812127763) (lf 1812127763)) (lf 11879702701) (lf 8707854109071898132676) (lf 7449927727)) (node (node (lf 88520954929289) (lf 136355146301546) (lf 88520954929289) (lf 88520954929289)) (lf 101717107974297) (lf 1540278906820018198) (lf 3187075)) (node (lf 10805829785) (lf 860289795624386718) (lf 122610177982670) (lf 3506487)) (node (lf 10920724719606218145800) (lf 127007486173379) (lf 9150666052579048063176) (lf 3457393))) (node (node (node (lf 10182836931263069331474) (lf 119860189937736) (lf 10182836931263069331474) (lf 10182836931263069331474)) (lf 3959840803) (lf 16040714443) (lf 1657386792527724592)) (node (lf 102815008792731) (lf 16711622809) (lf 136903762026697) (lf 3244301)) (node (lf 55528894308389) (lf 5033746499) (lf 55531981545509) (lf 3375433)) (node (lf 10994520702001000833058) (lf 119311039013063) (lf 16040960235) (lf 3391869))) (node (node (node (lf 30238247673875) (lf 138552693194836) (lf 30238247673875) (lf 30238247673875)) (lf 101167217803412) (lf 131955422773448) (lf 25233924152)) (node (lf 6241361941) (lf 68723570860085) (lf 12765570287955624935450) (lf 3277079)) (node (lf 1026915284316102818) (lf 112713432342723) (lf 1612349146651181094) (lf 3359063)) (node (lf 4094009381) (lf 12175328513094859710530) (lf 68727060930605) (lf 138548666662936))))))
set_option maxRecDepth 524288 in
private def p2440093 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x257c3dd461f871a15c230bc6171331187630e80250c3d2a3e0d08298951b096419282ec951706941504a8987721652543c13502722452542c32d0a6e1ac2292c5270a4a009a541c34b06860a62540c67f126e160253fc27f04f6044403d4a7d8672025c14d4a7b8f8a19e253cc37910bd29de0b68572928b25141ea47618ec20f5253ac25304a220c2539c4d5095d29c62a3854911691b9e3ec86e688270d9420949af8afa26bc2b046ff8056022c37687b50dfd29be129826c91ab17cc350479b8ac223543cd4a6d8bf629b23bcc7d30ef129b61bc849b14d723543bc4a698fa61e6a533c5fb132228ec35047638fa61d8a470c4d311c129962a7863513dd298e037827c94c319ec35d4a5f85b60d5252ec3230d5d296e25d857d0f0b23f43c24a45948a132a3e8c5fb0fa129660cd859094af0c8c14c47bf8f821efa4dcc67d1372126a52ac59d132d294e0bc859f0ae929462f58a128dd71bac01547d18fa219f2527ca49149b258433e4a4b8b3215c2524c5ed0d41291e48585d8948b01f41464a4380fa1302520c48b144128fe2f48572947b0bfc3524a3b92421f723dcc7e90f7128e603a80d2946f1f4433f4a35859a0342519c6290a9e15f2518c04d145928be0378280939b026c4e64a2d86d612c2515c6270d5928a61dd85a709b20fda513c4d90d1927be0c6857e92a3063433c857f12a21f1239dc7d30e751e963e987a48f2b026c16280d08f0f27bc341473f8f0e1e5439f48f591ea2872512c2b70d05288e3bf87cc9443021c25e4a1f8906126a50ec4830939272e4e5856294371a144818562943306942cb4a17834a165250ac62b0d59284e2a485628f3b27cc1bc879c942318d42be48d391a61e6a507c3770ac128362f986a2941706342c04a0991ce0a32503c6270b1d28162a48a038bd61582360c7db0d81280603a84e691df23bc01549ff8bba176420e83fc93fb18d42bf49fb80ae09ba36dc6db003d27e635289f792c21a023e8c8d50fa127d6241805b093927ce1bc85608d7f0ad434046bd8d7e1af24f8c3a5097527be3eb86d309391ede02d826e8c8300ac32086ef0f221eda478c09b11e127b6486858e8ed31f643b449eb86ca10b41cc4295829a0a5413f49e98586279e0d081d293cb10dc219857093c7192c0d1859093c30b0c14c49bd878626f24efc43907252776051803293b7165432581a893b321844ebc4d91105275621c839893a70ac44e8c011016d273e18d827c8e5b0ee42c7471b8e361cb24e6c4d709992436325890c9397240c33e49c982d6271e0cb81d08eef066414e46cd893e1ddc36689c58f9e19f23b2c7c10ec9270e2cb89c18c4e1aba4dfc3b7099d26f6324858e937706142cb49b992861f3a4dbc35104f926d60c285909367061414e49b189ba1a3238dc7e10e351e0e3e9878291eb23d425d477f8fd21dfa4d7c9210f2d1d46015832f0dda1ed43a849ad82f216c42b949ab8a9e26a61d2857c888f111422349a7861a09ea3c9c2cf049a0d52378c7930d9700ac36586f0934b0bfc17649a386461ac24d0c363078d267e31e86ac933b0944138499b85821a324ccc615004d1c763e9871c932f0e3c2b8499591a61cba4c9c8d30ef1264631685470af9263e2a38580931b151c316857e93170cc414d4989834216424c3c3bb0b1d261631f86ae930718b4356470192fe1c024c0c22f0065111e22386ac92ff1f8439647618ec21e663f0879892fb1f5c381c7950e0525ee29686b092f318d42c246cf8d9e1f42382c7d90e0925de35884510d5d1ba601580db0dd21c1e3ed870692eb17ec48e4973871225c6200836892df18c4356496d8a5e1ac24b5c391004d1c7e160829a8da31b4438f4969870a12b230dc61b004d259e0a781e892cb14b43564963849a1aea4b0c7cf12bf1f843ef495d89aa1a324adc14d12b30d0c13d495783420a724aac4d512a7166c34649518d9a1e8a4a7c52d0995253615d829a925f24bc0de47358a7a134236ac6d50e69252e3bb86cd12931f3c340477d857a0a72369c6d30ef91e7624f879d0f821dea4a3c77d0f2a1cca4a2c76112871f843bb494185ae1a3249fc62d0d5d24f6167830d127705e413d49398afa24de49087cc926b1f443e987bc9267151c2b247178f961c5a3a2c2eb0daf1b5c3a2444f8976113c3564931877624a2497c92f0e3d1d9e3698766925f1b443ea8684925b0eec2ca475b8f961d6a495c3a507a924a626984cc924f1a0c480c9010e592496160829c9247094c17f826c92431fa43d0491f86f2159248ec5470ac5246e14089198632245e18b8026922b135426549138aea15cc21d8617004d24462ba857308760e4a484c4631211243e2a485eb0bb12436324803292171f743d4c7e90f5124261198032920f15242ee49058c522282481c79912031f843e748ff8fe6016c41248fd8f821e9a47dc04d093923e6368879c91ef063414548f58efe1b5c3ba48f38aee15c42da817c91e3136c26648ef8dd21b7600f86c38d861b72476c6290afd1af635e800491d7001400f86bd0fb21b6a474c6830516239e3e687378fd21cda472c5811141238e19286ae91c30eec26448df86f2218246ec40906d1236e0c7819111b3001401586c10fb61ba246bc6e90055235635088d38d9e1f8a468c2c901a1233e04d84cc919b06842ca48cb80ea12c2464c1790ae9) (q (ReplayFast.packedGroup 6 0x235c59c86ae960316744c34aa3864a2c4441c4a45890a203c159825316162cdc3e78789164a27ee34788a292931e344a484210db90bf617e8aa292931aac3c6865b08521b72493c25305fa27ea3f0c2b30d02240459747cb85661f2a3d8c3010d4607dc175478d86520c9c46b474584b22c0238dc6810f9a1cdc5224701885611ea374c891114e27dc17f8253147a1a043e7874705da13d435845d5914e249c45389f705fe29bc0ab825304de2c144538b2911220c9c19482e30fc228f421485170dba1b8c46b87270f6214c44a485d516362c3c4b786048bab1d1c2ea411d823a00fc06d45d5807200f4177878904362daa079c25305fe1e3c45387010fc61f7439786d704de0bb435786b112ee03cc01c85d502421ba2380c25305fe28f435184290e8a07f407b80ff05da1476137872f0e91056e23683d681f7094c17f8a3d0d4610a40ad81fd01f603fc5528701016d07f628e86c90f19056e0ad8b0503fa1c6c0e0478f93ee0bfc1298a3d0d461e3c07f892704dd1e3e214851d0f1e1f2c00f474584a61d12045c4c1097601040454b7191a61a8a5b7c63511712db60ad827296d7174c0f04b69871e12b258dca6f160a055c4754a3f871212b23e5c9271635175612982ff0c6618fc10e88a511420bac2d087490dde1cbc3f38a6f0f961a8c0aa8a3f113d007612987e30fba1cbc33c86d705da0bac0a585d503c200740ad80db16cf01541394b5b84a60bfc37086e70e162d6c51e86a30a32146c36d8745960a07dc3a2872a96b7094c3f187dd0e5e1b5c5ad82ec96cb203c12982ff114e0acc56287cf12be1d1c35182eb0d5e173c5b1c69511452d862ea81e096bf01741394b5d89ba2c425adc253165e09bc02a80da96b309cc24e8157090d2d5e244805509392d5647e86e4889f14d42274b538a6a267a5a8c2b304a60bfc3e787cd12be25fc3a38a3d0d462c6c5378b2f04de10a40ab8055092e1b6c36f86c50dda1c14390855501b607841774b4f905618ac4164b4d8b46261a5a5c1f705dd2d262a6854b0d812d1e31a88a2968b229431588a2890f121c24486c0968705440f3494f8e720a34358807d129d2d0659d84d1167f14ec0194b3d89b60eec2664b3b878600ca1aec35d0f112ce610e82f0966f122402a878695eb0a345538af501192cd61bc8566966706144fe4b31890612f2597c25305fa0174137441d8bb210742ee4b2d8e0e1c8c0f082ef0072036a595c6070b3215ca594c15f124e29ba593c15f0acd2c962998531161e155c36088d7064e18ec3574b238c86163a590c62b11c52c7e2cd85ad163b228431688a496370acc582c2531609126613886730932159258cc62d11c52c5e24384890d792c5624986c49627135c588c09b09952c3e2aa84910f112c360c5818911b12c2e1598680961315d42b8820f02f92c1e04d829a960b0bec0ad826c9607127c138836b02aa15d2580c32505192bfe23183c495fb166c2c74afb87120da257cc45508f52bde194832711dd2bd637e86ea95e70dec24d4af195e20ab4159881c95e32004154880295df2244576c52f11052bae12c828a95d3115c23083f687cf0f9c1f5867095cf01dc18c827c95cb2b9440182b70fd92b9615782ad0fd52b8e41f85f310752b8615b801103812b7e1c8857695bb08b4118815295b7068c2cb4ad99086150442c4ad78b46163a56ac46108ba0da24fec54f13f92b4e4208a15107d2b4631485d6959f29c4566c5f30ac12b2e2a48560958f2b1c45e85f3115d150619286b08a7f1504017853e959304dc0534905920a228a563c5ed0bf622b23f0c7e1109d29ee4ca852909592656258811309591fa6050829a8fc31a8c17f88248f93001c3e447db85fe17ec3e587d9932a1a8a3e9c02301d11d560a787548f97057c49147c980de1f1e13f827d041a05fa3e1c4df0f6b169c346440f881e0da23c8c4df0f1716cc3464755840a05f200fc755003d00ae3c8802a800b1e4400247718f221dc2370c7b50dc11b263da86c88d8f1ed436346c58f961b123a1c7cb0e851c4e3e587128dfb1f2c37e46f78f961bda3b5c7db0ed51c8e3ed87228e231f6c38846f58fb61bd2390c7d90e4119e63e986788f131f8453d47578fc21e2a3a3c7e10e8d1bb63f486ec8e971fa43c446ef8eae1d2a33cc7c70cf11bb63e186788dcb1f2433c402b8dde00aa370c6ed0055007e372801e8dbf1b7c00f46c98dc2007a002c6c900091b1e36380048d8b1b1400249af8a8e26ba562c681114d2a062a38a80958718a44d549798a9e25e2544c59d151129f61628a7c958316cc5134abf85a6269a209c42d08252af62da868c9577005406847c188e60fc23d7c7c10f5d2ae60e283f2956f0cac3574ab5802a034a559c38d0ae91cbe3e9872e956305dc2b94aaf8f9e1eae3f087aa955b0e0c1b447df8d021f7c3e7460b8c12182c01346e78dce00aa555c20903d12aa618386a4954f088c110828a954b015c183826e954703fc13746e3803e1e4437147c58a5e122c25d47a78bda1a8a360c6c100091b0e11e801f0d861ca21d5c7d50f821e9c3e787e10f8a151c2be867906c30d841d54aa1802a032a3efc7e10fbe1a8a54fc18f0aa615fa54ec4310c412a6e31a86ac953316f43464a978252040c0a147b9926e19f23d0c7b90f412a562de8a269527102c1b44a91891621c24ccc65d0d46) (ReplayFast.packedGroup 6 0x1abc35086a3042e290c08081fb0db9085e31685fb043e085c4c687a10cb9251e17f851104de251c24e4a4b85a2269a522c12f0149290e226812711ad28d6146821f051d28c60d082cb03a128b6027825704dd27ee25784b1022a25aa48bcae7122d23b62a788ec93a715ac2b6843e92930e2c03f49238a62267a480c6430b211f9e266846113411f861c88a4a8fb714c435646bf80b61afc480826e8f9705140f981e0875b0eb425f47b5949a1a8a0a3c14702c91d263a482eb0b9e1aba3c7c5150a2e2bda3afc7dd0e9613ea377c6ef0fcd1cce34a889a8de30f741b183948a731bc429c473182be294237ec6ad142a18b445a461b91f21b9228ec3270a39186630c861a8dc32d243c446d58a9e1e2228ec6330d5d13d618186a488d30c041e9c5ff0d450bee2d78996843b17e435141b789b62c420c4c18d15d5055e2a981890afd04861b2842d0729007600e882481f7121424d408b871e01fe26984ac80a7135c257401d80fe1ae403f86b511520bfc4078253114a014c04588730d6225dc357863301f61fcc16f81570fc61f7439786d705da048446b801d09e21214577867909ba06dc44f8b1f0d19055e31588a3147a14440a5c695112103ee17f825305621ed439586d50dae1f9c1768a3d024214445ad40f382962daa045c2ff04a61ac4296808b05460ac415287f31072138c07d8b130d1a2bbc441853701e61f8c3ee8a690e5e1b5c17682eb0d5e18cc3158b1f11ae227c391815f0bf60bec5a4856281e70bfc047c4690d45022e358849505fe094c3ed80f3113e13c457784d5011628f44af894f0d5e20e458f82c70d19022e129850d09ea29cc176804d0a39014e03f86b5114a22a4407832510720b1c0298873011614b4355808f0fe6055c3f187e50f7e03ec1e9872f043a220a1e9c4dd15450876439821d0f1a1de417f8253090619e40db889f036a1ba443984830f1a094c4308b59093601741ba8af6843b146428d86e915ed03ee29680fa82af14b4192883905fe28f435185190a3617fc57b80fb96ba14d4441408f864a0ca417f825305621ed43ed87330daa227c38187e7147a1a8c28c851b0bfe1b7c3648af70dfa1c3c29a813d11062b040478860811721cc03f832510720c9c19483230d6a22a417f880f04a6055c3da87f301f61f8c35686270c6218b43c686eb11421bf40458b071105022e3c188730f6a120c33c808b113e06de0af8b671691022e0458afc81f70bfc07d8872836b13943c5415785fe1b543f380fb8d5a28f435186310a32146c2ff8af680a701fc35a832510720b1c19388a511520bfc4078253043a14b435580fb147a1f8c3f287dd14d21cbc3b187a50f7e1b5c1e987f309c62a8c3468aef11061ba427885350f1a014c0ab889f02be17ec37041578e46094c3c8859b10c222841d2857d0b0615442a9854f036a1b040f0827300720bba029c6e906520bfc12987db04de248c44f81570f22166c43088a1036e0e942be858300a6154458643d38d560bfc12982b1154a1f6c1378b05113e01343c8886100220f4c57b846d0bfa196a1e9c535089a111444183d309aa28b20dbc32706521e3457b815b165903ee355852d05fe094c28680fb0fe6138c55184af15de013423486a313321f8c397826f036e09ca234c5ed16c503ee35582b10fb6227c3c8886101f614c427a85170a2a1e3439886dc81f7004415886ab092a094c07d87e30fca1cbc3df8aa5160a07f44a484690852196a10ec07f0d6a0c9441c82c7114a22a4192883906460bfc40782530d5a08743f984e30d1a2c7c44f815f0bf61a8c3f18a690e5e1b863c78b26843b203c356862d11421f0c4308627056200443ed889f163e2bf42c8868d073a069426a8b0911060dac1ea875f0efe290c14d401d84a61f7436b82eb043a0bb43f1872f00561b8446b87270e160074244848701b6055c5af47b78ae615dc2d983928f6b0ac43db478f946209ca38dc38f09610bee000803905f60782374c23b0bfe1972045c39d011517be16f83aa8bab120c25d43af8b4e261a1d5c4e50f690db604d84dd14690bee12982fb16d901fe03f88a6830f181c2b8407f80fe203c159836d09e2061c4398ac516ca0ca41938b5086db17543744187892a0acc278878e80ff094c3f088a9101e229c15989fb0a5a01fc3f9818715de2c4c26b883915461c6a0c3c6911151056e23685ef0cb501fe29688a705661a444488aef0a6214cc0ad8839064a238c03f8a45114101fe45382b304a6238443080110d7e1f2c3e787d50f9a25fc3b28737124e2a9c146828b11ae01f403f81870dba1344360839d06da0f520adc52d0d22224429785330a62229c0ad88a1056619fc1d5893f075d0eae3e7897f124e1f5c3818285015e14b412983270d561bac37086fd0eb61c3c09e808f10c20eac269889f09962da41c780a10a4e01e4258408f8022274c05a804f011d056e45382b304a615ec470886100221afc3e587cf0faa25fc3b289270d1e228c587815b0d5e18ac1d7c6b71149056e193878d0dd61b743ad86b7075e056c4524b1b873a00441ea4b0b820a011c03c473184a60bec11d8b050e621cac3df86d716961972522c18d0cfe239c57542fd84a60bf23f0c8a9114e1f844fdc6b7114a28544fd47e190e6203c1298691112214c429987e10f962c2c52287cf0a1e13d43a386dd0f1a))) (q (ReplayFast.packedGroup 6 0x188263ec17914a215d421d8bc898f720e40c688a098f3245c52b4c778422083c1414c7585a209f2639c5a707e60fbc272801698e3132426884db014930d614e8595186a1642637c4cb18db01140524c6b846206a25b4c2030db91e161c78b690ae215d44ca843d041e009a260c7850981104622d8367082124b62d5892c98d302841504add82da2b72633c009014d311e0978c4698cb16642c84c638b3a1642630c635105530c62dd8c30813f027c006470185c22ad2229c4530e01317e3cd867314d93176048800c98b7007440f4c59833a27824a2c0111289315e0cd81d098ab069c2c84c5388c22602628c3a5135f18d44d74c4f834e0b1c14c4acd8a922b32626c81f04b22072625c85102be2012624c0210a55311e02480e8988b151c2b04629905a18a44144c4390e614444484c41886a14aa61fc453085611f261ec099099530ee0ce829898730f2c61bc3f507ee10cc1cc4c35826a2422619c01503a930c600a81d2985f08c401949bb84b226ea616c2631855251e24289468d7f0ad435f4acf8b962b3a509c5f51425194e08280268ca319440188652985706cc00e494784a6251a5ebc2630039286e1598a1a978715245eb47e18c2a1f82508c54f14212ef62a48bc28c97192c5de4b3785862cda079c1f701e52d0e1148b4297f7116c5fd4a4580922912614c3f508aa0fe2396c72d00652e960248ba4984f20640d088b8984b0e3c2594aeb864a2baa611c00702e629fa610c09b057e0a7260fc32312f5307653f8be9000e2f4a60dc00901d1306617f87d8982716d46094c1785fe1a8a60ac2cf04f5304e27182e10d1930460a7817e981f066414c4c0d85aa138403a8ab484db1e644bf826c9817001c0a68a7e851f09441474beb8a922faa600c63f0d5e087c60044478602111a604ca4d0d49301e1688a56980b1f3c2a387990ac1300e00480789803151c2bf4bff8be61524506856305f2055413d4bfd829a05fa5fdc367078d2fe6245852f13e12fde28b85150db92fd600380e8897b1ac4091c12309792fce24189b897e3146c3524bef8a320dd424d4ab78c662ada0fdc5ff0d4607ec32e4bed85862a3a227c77f089d2f7e0b982809327264c5c0465b97be1f3a222c44508a2196a466c59f11992fae2f589ca97d309fc0228a7e97cf0a840e4829a97cb19f448185648f731ee45614be38be6158a2e6c5150d4113ee27d85cd0d592f8624289b88f3717ec3cd4bdf92be2f7628886a097b7034c06880450159281e1ce8a070d59259e03a84ae926b0fdc49a83f8844b0cc415d802117b2041408582f706aa1a5c112896704f52f6615d827c97af17ac2eb4bd59062299442a4bd3853a2e4414d4bd1801201ea5e4c27f04f604445e44bcf84f62f361898315004d2f2e13f827b0ae615d4088843b1793084401349418b5225025e3c6a10d4a17f418186da978b08cc19f802f0ca92f0e2f589f2978313542564bbf887a04540134b1589222c52081c50b0d3204a408180e8977b16945ddc19f0b21283e3008a0e9773007c3d98604976f19fc4818a0493770c94471828b0c4e26ea314c62910550626443818910952ed61f589de976714bc3564bb18a922d465a8867c975f041c0744bad82160d525d5c693067d2ea613e828105ae05fa5d3c2c306622a3a5d2c12f014d2e8e2d289889743145c3524b9f8a661ac213ac30700ae09d25cec29b013613ba5cdc3550cda1aea5cbc48b172d2e6631a86ae936701f44d94b978a5e12f25cac6d9002528c62d48a308237120c3c44119827a046408d86b097270b1404d898a972308bc0d54b8f846206aa5c6c68905312e2e0c282a097130af413f4443888611c25c3c36f11d52e160438b30970714443524b81890a144424e4b7f8e2605925bec44d0af90e8629a83a109752dee31586ae96f304ac0564b778b521a325bac6b112ee14e25b9c62b121d2db60d48596851b18e43734125865a0a3409286b096d7109435043d3860a0f4a5b3c32d01060a325b2ca23097d2d8e2f48a3696bf1464350434184fe0d041404b5b8d921d3c1844b598cfe2d4637687cc92a318a42a78950969718c429a86b2943b040407e8a1c92df14d44b74b39833e090411a4b37833a0cdc14f4b2f86562a9c357455b92be1a844a187890ab6126a50dc15f14352cb612681d49653152c2a686bc8fb31f641374b2786f60dcc4754b258dda1f72582c54f14b5284e0b08a1295471844307802694cf0b6452bc07504f9188e01180210c450ea61d383a911b10c7e18e831f004d24d61b183ca8433196c49a867e83bf08640a481de94a305e42b9426d8ac619d4136461b8c3615824c6c179123b1844307827b04fe044401347bd8d5e061452b476f860a111e30186a2879f153412a8788842f17ec2a3862d0d5e1ab40938217079e15f44d78a670f461e94212879912be1ef448e86a30cb604040ff86db088e1b9a1e7c62d0d5e085c35685470bf60f3c3de87bb14d2257c48e85610d421a8c237c425020207fc236442185820a621e7c62d0d5a11341e786af042e049c2a385fb0cb61b9c3b7898d0ac223e43f286a1084211ba4c6c44d083e11ba1e7c62d079e1ab23d0c4d509910f3e1e7862d0a8e17ec3de87bb14d2257c48e85610d421a8c35781ff06ee040410b846d8dba290a1e7c62d0a8e17ec32d865d08da0f3c2b088f90fca) (q (ReplayFast.packedGroup 6 0x132401980a1077a003265ccb3b197213426acc3dd1aa9355e60f8d52943300bc50c4d538a1200c401684130a16354c209850b1a2612bc34386ba9aab0d8c1e2468b94e6138c345829d0092029a6a9c509005a344c2578227045e24ae1f5832306d60d14343834304fa33f42d28d0d0cfa1f543b286af16de05540e6800f0032135c450863510ce24ac4444cfd803a2154428885b10b2201440f85f319f9354646086351175353642a885110b22edc42b4d1587d210cc23d45098d3214220c0c18104252db62d48b6c8b7f063447645098b7e352468b89eb1a2a04c428487d307d60fb401984670a121324098833f1aa219442c48345053a01240818d4c9aa300cc33284669a2b27ac68a4d318b4634c2689c0471a25353e12c848312a1353602480a71a26034a2dfc22f0466345c19186910b2e16fc6858d4791522b6e45282171141280e45988c114062312563cac70d4516fe35c8d17045e08cc2cb822706d6351c2df85c107da2b6c0aa83450399352e10b88c29a8f345c11782330b2e00b41918d4712f627ac2858d310fa70e5c1cd80090fa535261f484330735351e68b822f0466165c6a2c36b064634341a18a71068a09ec685815517c9345e1ee8363072d05a634c81688d6705bc109416982d22864019822b13021acc2b68152943304e40988d450a151ace34a802d0d6605a400384131a2e0fac60f8a190a15345e0b48413005a002c0038d170729325e5638c9711651ace34c86b2992f23042f588c48d6705a4359856d192e351634a84129a332c7435746b382d234641ee800b06d60e644f58ca30046325c00380e90a161a543594adb86462dba359c52d006608cc1918adb1a8a16e437e86b29a8b00cc56d8d4382aa2dba6a0c8ad153622aa68cc00b072e0e4c2b6842d192f325c651c1390262142a64bc033130208ac0a941698d32346464b83eb07da0f741c7838b0d2a00bc018833f064605a250ccd13095d05a6018802f000e12bc6898a191902328c29d81691a65328e2578c810d2213240b48ca30b7234fe69d8cbd803a2144429821710ad328e69885c082d3001c0cc82c3053a32f40b48ca3014d34c62dd8d329903349403b816f004d286650c8c8108be142a689c10501d1325e017869900620cfc68c8d130ada0e446928695005e00c419f8d311a6e325c69ec5b51a7300744274c978b8e325c69c82c3053a006405d80c3095d34ee00e885a9a73171c64b82c3197b054c65e81cc9a6f0c8c69ac5b11a6700744298b9910a934c6018802f000e1a540d28153190207ac01080e90a1634be22d845f1431344e01786990016001c1918395004610b40748d129a37094c4d24d1980160c8c68c8d1b080610341c9859d0b5e33fa696c54f0afd34ae24188829a5321e42a788769a4f31ec4074d1d90f22a6c43b4d1b8d3234640178031067e34741918d1b0d2a33fa692c9191a470aec13d4d219096120c4244d1f87d60f742644d1d8ada00c400586950b3a06941c98153004a07aa68dc6991a32002c2d78393005e001c68b4d198d3200bc4f5800700160e6468bc02301d234561918d1392f6142a688c8ad110a22ac43183a514212bc6578867e9a1f23045cc88ba9a1b22fc5cc88b89a1734243574b6f94e21abc6848be516de22fa684c8ad0c6a22aa683c8bf153622e24d7c2d7193521a656388b7117a22bc4458869135d1ace45b88bd0c6a1aca682c8a1042e227a582c88b116e22f443486351609340e45b8a9b117921a645b83a510d129c653888ad0a9e22aa680c8c1153622ea67fc8a5120a1aba67ec549143533ee13d828105aa01ea67cc54917c933de442888b140a222267ac25112a133ce10188ee8c3717ac2a4861a8643008c012832099e3034c55e801a99df05e416782828c6f062c31b857e99db09342d281d28c8f1914323803299d70dfc1f9842b06d1329e0138919194d315e0b58c5699d310e448c4ce789ae259a672c1750505321e03a8c8699c7167c2c84ce1845e06a266fc9eb07e533761ea80110ffd336e01981a718d1336614b85968ddf0bfc60b86ef05d9335e04d82c5053d335617f87a699a712c44ca807899a309040e64ccf834224b2666c097053d332e1e0800c9993167c2ca4cc781460ce41504cc586720cdc59d4cc38586255a660c1a10586169465fcc3517d932f612381ea99770ce419b803299730a5c65bc90d0b2d32d6327864d006532ce38986de99630af45474caf834e2cec2684a7f8802119c219836888870f5422183d892fb0af461d468594fe01ec010817e81670adc008868512fa02ca497c2b7002224ba396c591034e1cb2656c20b049d32ae0b9827e93a709fc13e87c713a62462654c17b179215da146c63b05192d962418b650cf9329e038827c8a0314442804ca58cda199c1094ca380e6009a650c1990019327e0d38298993b05b42ba4c9b82d609ea57fc59115fe16525fbc1730aed1e3e3e7895f0a3a2fdc3c78c998c621f6a3c7c32908d21e3c3738bc697ef14743e7895f08d21ac44bb85330dce235c5fb8bc696b3153c5ac4c97834a06642e3430f86220c3c0134c958b3a1cb2649c3310531324635789770c81323e1018b5a991b120c5ac48e9831a23a2645c5a30c920ee42c94c898a46147c0134c8789ae12c2642c10d14ad2f8e2a48be299070b245834c8188c2119450c4c7f8a4a) (ReplayFast.packedGroup 6 0x32e64e0852a99470a0413d82bf00f5287e1f481690d2204b41c4856d08720c8c2d88599143d31861a0891900f60b4413d4bb590fe2fcc4474a1f8a5634cc4e0c113022a0a021f4c12d02d20fa44e08323143e3462517c02f1945287e255856d0646167c1a08c60938305a41f484ab025a15b419185b10b320d046994651923233ba1f4c12d0ada05a44ef8bb507ba0fa42ce85b70b5e19424a5ca21003a20064248d211371194621c865109920d14400866f923209ea328c651066e0ce42828467006512064a58a1e87db0afc13f412d8d2a04b2098c1310097012c006418189920fac21c839b094a1322096c1690a0605a40968521095610e4286832306d612040c085bd0b4e19bc16981ef923209f20c0c48119aa05a421c86f1025a148464484ab0a1a0c8c1b5839500161ae41f681ef0b5206045e28b6c830324a41a38343030119be00e885510a2216c2f98a2e890333540b48439025a3224255832306d612041c0866f1a32213c2d5801d1232270419f813502620d040258b6f82de00324e0ccb904f919be096848102d210e429084ab0b7633f448c834504f912060b484390de204b41b5852119aa3224255850d064604841ca800b03de270468a8481005e19bc19f8b4f0b4a34345b788a10cfa05543e7821312be0be45cc86a511812d3e4948cfc938307bc28689c1114a22a444f8a038fa2229a4e0c323049627045a7846700661694501859699ab05a421c86f1025a1484644850d06460dac119822f0456089c2cb8b4f0d720fb25a7c32316de05545a74ca380620cfa377c97b138a325c377497b9162231c3cd88c2825b1a44096495990ea2fcc45846d38f3e23e436987d50cfa21f450f888c825b0c8c4bd812c87db22a464b8a2e825b0dac0b4843913d6345c6a489d507360fac1f6850d12b204b42dc85a7194622a2096c4c90a1a2f340058323025a325c51785ab0d5e189c23385970066280e19c81a8825b168c2dd866508ce00cc096813514e20c8c6868a2f06720d146858ae301a217cc572885510f2222412c8c8c92b305a421c839b1a2e0dac2868233045e165c53889590b7216f46518a030f2e248419b88229947325c1918a2f94e228ba4acc16908720e6c1f58d1709920dac2868959179b21fc4478bf3118d25660b482331a2e08bc2cb8a7106d614341918959192e28be35087e314d21584685495982d210e41198d17045e165c1cd83231a8a34c2377c79912be1a8450141698d2a05a22e4cbcd05010b1645888c71a9622e20b4c6990d220b142b681690dde0e241c885c9001a28bc69e45c9864625ec2e4462990b222fc46388c319aa20ba2e4c2c50ada1bbc1c88169071217244ac8629067e00340188413044e08ac28580e5169e009a314c56d0722328c1918d0f1a1a33e433e87cf0d9e1abc4af86290e9222d431688bc9a1f15b41c88ca30646167c630c01d10aa2dec42b4959858a1bbc2b683230b6216644ac897b18c128be48c8a2e98c3172419f803108260c8c495850b095203541a08c6092b30c8c4bd895899470aec48b827a969f0d0c1094959858a166465147499732214c12982ff0e92305a4a8c5cf05d51bbe162856d0dde16d469c82d312b1208e46088451176299440d480192a22004411495194ea2f5c42a8d211062214c402895110ad2006416881f103a20ac41088011a9e20a2377cb4f058a0c8c4bd85c9067e00c4209856d0646142c68983410ddd31866868af10f9e1f543a388fd0d5e318453a8bd5134a343a5eac85317aa20125a7c2c50ada2d3c69e8d4d858e25625a7c32312f61724162856d0646307c377c6ef169e34d61918cfe969f34d4377c5990b3a167c69b850b01aa34ec37786af0cfa1f3c3a38b4f1a36215431588569a6f10b41b2839299f322ec49f88c48ddf216445f88c3105e094c2f686ee9987026c050800d09de0d8c2644ca3858a15b42e48c1f1a6d312e623850a983f349415d842d04fe344c28549c389a20a5c4e14a2190b22f5c4174189906e062440545bf914a228445188390b7e203a50ccd21109628843f745c9805e104c651450997ae213a162c6990d22142450c8169058a17246ab833e8b93307c2e4468b9896207a2e4c3231a320cdc50c83230b92169c090850b1256344c34580330b1616242338433090117264278cf90a1624ac1f585c90342330c024800d06c6270a67cc36b06ca048400685ab19721f2400e4cb985460aec00e8d4c925724ac2854c6198c220a2628c8b1117e231c435888d117217cc628492b9a2612ba494c2bb0f8d0b162848a1902d20b1419f822f044e354c1a286b9125212a4495492994320cfc0188545045e08cc65c84af19f20f741c089291a8701140064cf9844e08bc018832306d626842e284cd18da02ec6a181cc99731694257859706c600340378cfc858b14240b4832312f61ae450c832306d632e467c8d0d1ab612bc1f584ed0cfa2dbc09082c50f9e0554285874701aa1abc13f88a10c6a21544608d1b1055356e689850b06ca0484006806f1a6133e650c8cb906d6168c2d281210a16344c25784ed058a1f1c00e885510a2216440f8c4b19f132e619b836b162632e46ad83eb0952171400c824d058629c41918d0d0cfa1f3c3ea874711fa2dbc0aa81cd030a00cc14b84d104fe0e741de800d0b02012c42988bb1052035468d4d5b8996)))) (q (q (ReplayFast.packedGroup 6 0x1edc285466f8dfa0e4403c856d05a619ba582cd1d0f6f14f429d8c6d078e133237ec0790ada030c3db86951a7a008c2d98d3713be16d42cd85ad0ada0b4c13d827f0dfa1a1c5828d0f1a3b312c2654b0580362c1403d8047196f343c28546fd85a62e2c60e8a7d183e1bf42968d2b1a392c16169835117b6313406846fd94fa307c29686fd16090e4e3dd865c80f31a441c9843900f215b435d85af0b62277c255891b1a71241604b803287271a4403c86950d7616642d8839312092bc600e8cb715e124164828cdb8cfa1f5447e88a119b623a26a7c0870e8923a642a881511d220fa6a5cd4b0cfa1f5447e8cdd99ba228a6a5c859117e206445c887d1086223412c8a650a9e120c5aa4d49803a215454d885297172c1c60e439380f21aec2d8856d07260e446928d38926f18d449b89a8872701e435d85990b5e1a540618d370726008c6a2852d114e2284285867d188e1f5447e8b8b114535163568d33914618d44504b8b8c6a153c5c5857e9a6311841e34d21916e32863578ca11071345e2f6865c9a1f14b45694d0d90aa27f44294d0390ae2f5c4164cf990aa2f5c4154cf780920032515c1a7145533764508cdb9a4e27f265bc93717a92b3633e87d511fa2f542a086ad159a18d441f4c4d826e31323dccd190f723286192884e989b04bc2854b3f967e1ab2474c259055a23a25e2c2bd04f52106175811f01b5078617782ed043607823dcc833108220f441f87b9106d2e6e45188ed114101e6348807882c732cc0b14a198d9a03fc4dc4831943220c2569c6b115a60c9442a8a1510ad2de6167827e969f2144471883a967f2b3431688410a82215a566c8530a8220f2073c0e700192b262fd8c1680f301e435d4a7582ea09ea515ca2b0b2d27865f389e1008a328251dc6fd1a051ace5f382bd0532071c0cc800d008a2e2203cc69500f11a2e03b806f1232009c359800c8987007442c8851100a1a2c40f88530566130a499c2ff05dd23a619288e8898719fc48189328973344c14043dd94ea313214ac325106901e6348807883131f3c3cc876080f3062429680c306d601e41f583dd0b4616ec26185030a5a0dac25c88f119fa259c15f829b0532024c0068d1d052a0134683867d0d9a1f3c2418799110a223c56788888973140c5e2852d06d633f44538a710d5a34245f281550576307203cc52d06d60e541cb80230972169403c84c3920a19f43e7879919aa1d8435840798a5a28ec5f38c830a5a28ec261850300f212ba51dcc510cfa1f3c3cc86ad1a1233746a840798a7614f41e384cd014200cc4be807889730dac29685c509722b6433e87cf0d621e643b0882390b60c94422476198c20c9456644b9872e12e4254876109da33f415f83ed053205343e347618a7614f42618cdb0ec112e628184af097233f44b3806f15921d86545800c897314ec29e8cdb001a069454584c7196d0fa606987c916f2033a0c4c36b031210e44ea84ab072a0fa42d18a7119fa246448d827d02aa0aec4828be5113d072667e8b4f02de246a0c4c0c306d62cfc51d81c907d6168c2dd8d1f14e2241467e896715ca19f43e787d50f9a1e6447e873717aa208c6308259064a15043a28789097206220e4ca3b167e0dac09083950a16008c20b8c470ec2169448281c90cfa1f3c3ea87cd0f32257c3a388fd0e6e33545cd84d71a22337656788a29737035454b8b9a99ab216c45d88c1108a320631a88e29737093420b8a0506420d541518cd4940b31843c982cf05f22814546885083932414538850b0046311c06a8025095e24ac2658047005a04a4006867d03d61f3c3ea879912be1d1c47e8d1117ca05540a981c917360be41908a0510b62a344224a0598c22ffc50247618242142c06a836b003632042548cfd19ee13b4268839d19ba22c445f886b1032231c3fe85f300221d845654cdd8cfa1f3c3ea87cd0f32257c3a387650e6e337267bc2d10f92040c0654cdd89a2135c1ce8ae519aa21b466e881a99ab318466a8acd959a2142630cc611075335612c8325151a238c09287b112ee0c0c55388ee99031714090836b1256132c0178d5919fa259c4ddc8a70cfa2b943e787cd0f321cdc66a8c8110b626ec4224cd590a226ec41d4c8198c226ec566cacd10a9318641f8ae3159528ee59f8a3b07d616ec5e2c38b095e33f46408bb580de003259fc36b07320e5c4f580230b4616ec2858c4719fa2534482867d0f9e1f543cc88fd1046228c567889e947704841ca850b004610cc62382a1053607242e28a8b0b1616240d3800d08ce039c0194a05951a2152482c85910860c9468640c38d32030a45bc905116e18d445e495985a609f2113cb3f0f41084e115822704251b4e369895910ea21ec502887892b31b4c67b895917e622fc50288c292f722c445f854912f5287e64b86d319ee15844ac494b90760aa441343e98b6216ec1ca4169917e21ac45c88c3111a231c5248a3b1585030e34a81690a06030a096c87f0906223a061c12d0ada05a421c83e90012002c1b183830712287c06185b51a72270463040c38d2215b421c850d06460dac65c894b0b8e2ed426484d119aa04d451780a5067e260406182db044e07325dacd0d149a20045da89c3947a20b4524882a929714341b5859f1296134409a89c3178a28bc4c0859693870dac286894b0646270a66accc309a1) (q (ReplayFast.packedGroup 6 0x1dac3c643fb8cfa1f3c3ea87cd11fa1cdc5ea83fb091220f412c82ad064a0a2c63d83fa891323a45328635142227f45cc883313560e8c1cf8329106e2c3413086d5091200f402084c10166321c3f640798ad201e21fdc813102a320440143eb98b619f4578801d0faa23f43e7895f0d9e211c429880510aa343431a874914221ab44d5839d089a0e7c296812710962c3412b84d10daa01f404d803d01661fba190c3fb0bb9093e64484b2843b0b4465341c9860a08720c0c4ad096601d427641698c6a296a090c0251891038645c8a11117d030e070843900f2030c2cd85a70b520fac1ca84ab00161a6469c80e985a61f1a061c69100f203a407084390a1a030c1b586950d32048400483630642060412784ab191205a42d28cfd0ec224640e48c0701510c862cc83890b3e15b421c850d1972288469d8d03149e33e2127c36b0736168c36941698dde19d4339897b114a227c30d87d1118101e6348807901c210e40b4824f06420f72127c07902d2038421c839b01d214341b586951a3e29c450f807901c210e40b4839b0b761a54538869906d614ac67e824f02aa27020b4c69102d2038421c80790d3215b429589c11a7905a634886990cde0e0c1b1800b0ada01e407480e1087214341b586950986140c0b48bcd10021ee433e8d250f9e257c4e1450389a2330c69044c380f21a642b680e10b6210e465c8d38898320240c68834894b34b42c183a510cd01e603c80e10a4203a421c836b094a130437887a10d2a1a6409083810b7d129635c8078872f151c4d4407981c21294074843900f2130437884c880f30384290850d06d6130434a869900f20e0462883970cfa1f3c3ea895f11fa1a8468885f3114513061c4868a87d7166c2d3839a864316b42dc839a854326ac1d284c0844f1a241aa4189905e231c42c82ff064103a628180e181861a2c005836506c603a434a86910312142c34c86b9044e038415085a707b90a863e9802f005a313432a82a10b520f766a3889e8543170c69c871f16d90386004856d070e038469e42278d720d94005869906c60dac1c483810f420f742e18227005e00b4626865516da0b1c14d42278d0e24aa0c4c699031214b4345869501d2030c1138031005a0a842a284c307d6169c51d43eb87d6170c6278ad2898715b42cd85b51a7a2b4c1608b8a8543089c296836307120e041f585c314562b4a113c52d0972089c15083eb8b5228ea150c3eb1152002c00482a10986169c0d584211979130e1b588a9192e0e6c69c8023004a05fc65182f90d461f8c53488a3142a2b2c45743eb801616d42cd81ab0542108469e422786c60d94005800906d60e241c0822707ba089c25c85c316da0b1c14d868707d6259c69c42278a7a089a25cc4650ca90f762d485be85430d8c0058b6d1475062635c80e981d21a4435d40e1923212e4140827b01c20b4403d40e98d16062434a869901860dac07485af06fe168c2dd8a710986093c0aa88a71a4a336a074c3650d22002c34a86990a160024081836306d60a841ee85a5003603a40178c4d1a2a1cd467e894d13760b444e98a0101a11d864a68919180e26ea074c0e9004205fc25c8cfc87bb0dac348850b01aa040c2e2882d189a1cd45f38c51072e19f43e788a10f32257c3a38761140a2e641ee8855134a20aa416cbaf1a261f4c257882d09a2135c05288d3849a0b0c1aa482d89da093452f42a186ca002c34a86990a160d8c004856d071216642d88d39097200b462681ab0e6a0a846a544b9975e12e20c4c6910d761a2c34c869511a60dac34a852d105a169467e86b1126e2b6441181890cf924de44f82bb126e19f445349378f9e1e644af88a317fe22a2416c6951059234e296856d070e16642d88d07159a34946a44869890627c2190c8bf118e0c84458482d8a5a35123e4c46108ca165a37ec1e502a51b5e2f68a470f4d1a2e34c81208b430c3460340c98502032413d4397918e22ec44788c110da19f42a7893686432b3c4698a0c849f227c5f288a68347300447741218d2219bc03c80c306d60e5c19085a70b4216a40908395004a10e40d18687095e1a5434586d705be01a464b801d15a6093c42d46d7961632da345c2c705360a640d28d428347169c0908395004610e401285a10b520dac34384af00de1a2c68e853d0a76003429680330346108434a8ad28d1712bc34a8c9700de259c16983eb0e3e1a2c359c85b118a211459088c08d172b4c127c52d114a142c495810301aa00b4127835505f21a8c3f187dd14d21b5c63087610d5e2a34315885487d73134053432180f21ae403c83970cde030c1b583eb02420e5401184390d160c8435984d50d2a16fa359c5c305ba12bc34a89e10b7e1bf468e853d0a7600cc1e38241099a02e41aa468b82420e54011843906d61a1c2e184af12ce1a543598b050b7f22a4682886887d719bc03c85bd1a7e0e5c1c580790b7a19bc16989190f920fac2558c8916de0a0a1f5c3970716246403c82d307d612bc03b802704f60814105868a872f19bc03c83970b7216f42d38d3f00f219bc1cb85a70b7a16e41cc89d501860dac012882d0d2a325c538889f0ac21e5c49085be983f20ec1928d0a905b27ac38f8421189a2ff460f88298a5a1a5451d481d90b622ec4628b1910891ede5eb882d10522c6440e466f80f219bc69e46fd9616) (ReplayFast.packedGroup 6 0x1ee290877300f21a3456084dd0032076445786b90d2a01ec45d88c119aa23a43ad87b905421314006817b120e1b5e2b88a9d06d101ee45087730a422b0403c86b90d2a0764457868d09ba006436b88a5114623a43dc82a102f6186c3b087a70a1a0be413e850500f6142c0118d370c4215c2483cd37070e2464013827d020a044c28548e982f22f14394c34f03a91b5e35c8d20847b22bc0bc81db83aa074412081b083b322a435c8695116e21cc412884f1142062445288a305fe17b42a787a70dae30ac4cc87e303ba076c0ec823d0cf2121c394452191521484441482f91c6212a290c82f0d7223a434a88b7114a228c42788a10a9e148468c48e98d7220f2457c173179520f642788a1114a18b44014833887215c2417c8a91106209442786b910e61a5445088a509060bfc12988a30a9e2c943d3470189ca1c021d3c3a712f11fb60bc82d717951f4e033827c8f7b05cc48847a385c206d23b9c6b907b91c8e56d889e8ddf1bbc43a420d841a009a282c047020a01ea252c67711f609f203cc69100f10a860508bd280f3228407087231a7a0384150850500f220bc0708505054201e464482d309491416070850505ae16f415087ed0d2a187406187a31782147c3b98c888f4729c444f88a3115222dc43087d30931141615080e10fda170c26f87bd0d2a187406184ad096201bc1698cd50a3e24646448a710a0a09ec0aa816f001a0da41ce88a5116e15f43d1879912ea2d3a3dec2a101c20b043de8079094a3224417c68709591ef607087ed0f7920b60168339035610823dec69511521ef444f42a191521a543f682a11a41204e45b880391c620e23b0c61b14910a863f680e10e4616cc2da869505820a844528b5d18462f4c05088a30bda186c35186a105f2143413e807b020a142c5fd868709910a86454869501c21c8c2da85b30fda0a84451854f10c21d84427452196a60c8c29084210f462cca150c8a511461d6c03e88610542213a3adc71f06462e62150c54f116e220c3ad82a10f4614d42908b988f730b043dc48019a861f1a391c8a90fda1c8c44f47bd8582085c3de88bc87d301d416c84e307d11fbe0a6800c8ec3203c441887310720e9424187608fdb1ae407047d393520ba43d147bd85d21e8c4fe8b99030a0c8c21047b996ba30723d7c00901490a5614a88488ee7245c53a476184b22d54505456182f615da212c17917110826212856083d708240f5475b914a218444188a11586228a281c2cf0a051d4e2a78ad083df0b3c0f7474f859e09f208dc25902350c4e123835483cb0c4c0f2424f8042093a3a4c0950019038634880e08e6b31dc64440e181c21aea134c2690ac91c8e10b88a48de3321c2448ce9180d065e0cb8cd08217042c086827c8ddf21ec10b887e8933222c10b888e891313844b341e583ca05bc65243eb84a61bb21bbc48310690dc63cc897f09321e221afc00700f50c26167817503990a1e13486cc81c31a4407041df8586062e60787e90019062642782531049038607086951a0e1a5407083eb1a82038434a8d0107d6062c2dd80e10d2a1a6453881df10ca22d442985f30cfa1f3c3cc895f141e06245068c1706060c220efc0e10d2a2d1c35641898c06272c0ff86a2829309a424f40e187d6062c2dd84f1029222e4458886b118e151c34a88bf0be618d40ef882f0d3221640c48c1706ee0dc43f187e50f4a1ebc07085d70d5e113424483fc83bf22e431a88c70d32216416782e90f4627f435788e3030a0c8c14c884282930fac0c585bb036613c434a8a7106be22ac6848863115a22cc33e87cf0faa1eac47e89fd14222e6410f844d14860e7c09386eb0e461dac38b89ff0292064c192828703be17e40fa87de86bf1a541f58a71031616ec0d984f106be22ec460886d1aa219f43e787d50f321eac47e89fd14222e6410f844d14860e7c09386eb0e461dac38b89ff0292064c19281df0bea07cc2b1435f8d2a0d7c33e46d3862629d21afc8a106be228a367c76f0db51a2e4278a3d1049062e0c588a68d130aec14c44f58a3613d2058c07d0161158621485608c73257c3cc860116d631120c5c6950315171621386a0896f0c1c5f8446f840a30420c5c18b11450dee28d8a1d0d490d861bd86010ac1062e0c588a086131b243a786ad0d6218e457b830883170fac2e286350d12062c35686b7103619f41afc7cf0faa1e644af88fd17c62b3c46a8a0d142230042378b9883172a6c4e28a71079a19f43ea88fd13fa062c508432f938a0ba63cc895f17fd062e5cc8635024e11343d5818d031600ac37587530eb60cbc1af82e90f110d7e22684b706c10ba613082e9161a0d7c483468987d6227a337c1270a71186e31a87e30f4a1ef469643fb876600321f5c8a70d221aec03c85b10b5e0fac45086950cfa2d1c1fd45bf99760a6a252c02519510fee34a869907f60aec35686af0a5a0c8c4a684a515ce185c623857702f605cc64480270ad6142c202800c894b1abc3ea88fd06461ab44508299030a14b434a89fd0b0612941ce8889173a13221f5c6910d321a541f58d3a8b73214c31a88548ad701bc25945698a36146436d452192be1eac20e87a68a0705e44c685768987024c00644c18ad62472127c077049d0f56365877307a911c617f825305d50f561ea83d7083e11c220ec30106060b9420e8af68913))) (q (q (ReplayFast.packedGroup 6 0x16f407085bb0b6e1ee43e849c980922722048c0490122272603a84b1091210e40f74091818208c42de80e10b7616dc02482db002a02445ed80b9139e1f424e3c6ef058a1264577867d14462cc2048c2310b7a16ec02482db012204fc55a8071026a1aec18d8355039633ea4c3c485090622023e8c8a7114a22a444f8c430fa10c4e0b5831b19f508c6060804905b60054189802f0132025c09f823d181a08c40058c3884630c4c02482db027e2ad46a18015018201c411883f506ce00bc04c8935012e076c0ba8027086a313409a82790f2608f41ee86518d260f2e57783998d1e2b4a189c0c100920b6c00a8313156a27241cc8033076e0ec45e38007012606c41a981d2873301244e480c105b60054120876103a605ac0ce83cb012a0fea189c0c100920b6c00a807500ce01c405c83131a8608c41fa83b1076600cc0568241141d0c4e005816b115e271c0198bc7076e30da118cd4306fe246401382471799030602482db002a16ac60280c100660ee44e483f700ce11644c48987015903062d582db002a315c0248091026a04fc0068ab5076a01c41fb83f5086602f648c8313004d012616d8015046216ac62b8049005e03045f889188093005416d82310b56301405e84db09c2139401983b9009224641cc8a8f05050e662d58c0500660ee432889e9015a00244e7839907e611dc35d4049846216ac00a8049140530160cf824103a52fc604888d50019030605e82310b560b6c00a8c5701820a0c5b28033012204d40068355076a2a3e0e1859494070ee44f5c47307e5012605e82310ca216ac16d801518ae1384272837f087610e40068a8f0092273c13e89eb0b560be450186bb121a0f9a501c24d0482280c0198ad10a151946328838d14a5280e5f88a0317ff19f44634a039886227c50188a497e31f3c4af88a9069b310c3524231802a0b6c05e842504620d34141831b07b9109621285b704790d3616d80bd046205e44e783dc8463030416d8015049a16ec6188761029a2f3448c816b02f202f4118800d17e20dfc1a683dc97e302f45f3c2db139d0d3600a85bb08f20d341f9423182f202f416d80150126273c1ee85bb08f20d340b5817907e610ec4e783dd049a19c40e9823103612f365b281d306aa0a5c0d84b65806200b412081d313020d524e4c2db002a2ad41fb83f5028210cc380c91919ca009a1a6c2db002a0d3404a83b70766026400689c900650d3616d8015069a074c3b0814d079629f4049819d00660ec45e343cb836200c401683ca869b0e7403e83530e02093416d89cf05aa0b1424c8b650dde301c1a68c0c978f0034056816b033207421e5c3cb001202b219fc135067d2a3e048813f154123561da8cea860f2a3c0d08c3484cb1e645f181591426257c2a488d5141a082413283070f121b7c58a81fc978b16742b84bc185a62b9a5c6c07705b2138c64280d296bf15543c44a178b3e29424dac5fd16bd0a2e4da828a92eb06945c68a16852301f414849398b32163a2b4c9390cf911a6234856912e92efe0a881a8938b1d840a681b0823721cc451811b13892e2e1548b8a977b036c1774bbb840a07a208dc8a10a9e046a5d7c1a119c517c62f8823b0cb9046e441884f023620e25cec3790d992e2e1288c8c91bf21cc46f889e971300241d98c7096df244c0bb802696db30fc66f45938b56164a398c8a3113e2094398880e90d32284439886110d2220a4f8c9f110e52dae23b867096bb168c0704b558c2e0bea5a3c2c9002a090a5a0c5b719392aee2ce8a4292170b6c55d45d78bae242c5634b33876a0da21a5c34b06a22f6a1cbc883072e227a388c71111ad0926124817503a92c9600d80ca961b05c42b94b05980a19f216ac2d518f9104e22d84130ae2270c5234af191ba00ca52fc13f14bd2b6e45f88b10be6231a2c9c19f0b25232e03484b08e6b138c4b3807505b21cd427182d91196030c346464f8c9e2eea1e2c3c515852b660d082cb197d278e22d836715851a1634287c687570b641d544bb93c600ca1bbc83706ee12ea568c46108ca163a116c229045a1642567cac3130224242c84acd877231ca46ec3bf11b92b2e2ca858f04621952561c595185e163a22dc45f08b6163a54ec59108c6165254cc6470c16179a52dc54f0bb110fe202843e949f002c5844a47948615c4218802686ef0ddc41b44998932221a521c575041e15c251ecc3f06d101ee35c869900f528ae02d8272944310f43104a1f8362074a4eac09b059a275458342438486283e0ce81d2905717cc4154a0b8d46281645185f3113d280612181d288fb0fdc1fa843308f927fe17089b093fb16d416b823c93e3227c4528861177a228a4f0c2cb15310cee19d8c3a8eef026c3bb49d593020a720dac2df0369274e12e86c491eb120c47a46ef8dde21da4e5c6150c3d270e01180210c412706010817b12251fb62da87ec937715dc06185728933126444249a98b6a2942414c5b718f901ee414807a9117260c44549a5886e11f24bdc05d093925d62348bc68543001c1504501890a1402112c315044923a615d88e8926f06d467846378a9e18da499c253183124ae0d38b408613091c184491d84a624ca48bc43d18fd241e0d38b3a91830cdc62c47b98576273a3b9c211177d1d8616d8c328eb700e40f0452182f615ca03dc69100f6076616e82d31a71) (ReplayFast.packedGroup 6 0x1a16258843914e519461e084cb012b026404a84bb0019187e2638137158518161698421129a069402245d185f22e0a2adccad06a9140635a861e875f0b5c2d4868d152a1ae426a885f11321ad44388379113a065c62f437d877628a41d784591595099e57e811b98d61652081cb3d169a0264486403b919a0f040d0859f153a2ebc634800d15162b744ee401f859e1b4a001c95f128612145c186a10936080c07e84270db61b2400f86f90eb21ecc280800300be099c081811b0f11000e001803b0ab60df2280c943090a126c213875706f20dbc302810300be00ec01c87890ba21402081c9430936109c5ab81030d7918be53984b1072214a230fc4e3171a1cd46438967087214a22eac0210a5101163e380450d0916f60058afe8b6f21cc46f849a884b220c241887287f714bc2ea43998732261c43743e195c621121e5c893113a17cc44b43a39702127c1cfc86d06f222ca1ccc98715210db61c183b514a60db21bfc4b30ee609f21b6c9db12710c5618a82f686cf06341d1862f0b0501b6036800c8697215c428899110a50c4e53a8026861313543f3891485ab00bc09b82c593421e8214fc4b119a601140048249922a34c4266424189c6232a118c36d06922c1a0edc17b004d072e0a68afe838f0e7c1d188d8836322944c188a0832f310c454411b965215543024103879e095430280ef8aae1e22064c5a915b1031e0e981d1048e060a060c989119a0ce44844091804e186430f404980920b6c048806715420d4416d87d30123024416d80150b56315c00683090182009c00a80910b562352060c0910b560d2a048c3090122136c27084e50092005406086b702060b6c4e780e106360b6c06380c904822cdc1aa8333079503260338313018e038418d82db023606c4064853f032e269c0e680ef068e04ea0cbc0e115de072c1aa833507310326063831b05b603240e58bab06a9046e65181c70ef9040e06086b706360c2404884db09c2012416d80150236091c120802717ce019c189800d020603240e1819706720a7a0cbc6910ca1046e06082db139e0c243b08175004e05ac16d801503a6030418d809100ce031c3f78b650236040e1bf8033076227aa060c09109ca0b6c00a80c1073a040c21283dd049a30c40c288a70cfa1f5447e889f131e2282081c09101820f6c1f084e505b6005403380c703b62324081816b04f200341d880330236258c0e9411b838609240d8410384621d82060c0c10b6e0b52060c0910206019c18484e109ca0b6c00a81970462074c3b0814d01821aea081c309058a040c018809109c2139402482db002a109455081970462046c1a4894c8613012416d807102822a82162c2db1052012400a82db027e032c016809109c213940cb82310ec2046c13c82498672297a118c24d07b9046e16d8015138a074a081c09109b61384272804905b600540818067006610943808241166e046c0cbc5bb01c21f4208dc1d3185e046c23c867108760fca08dc7d10d320b1434a811a820702442728103032e038401981db8092005416d80cb04822d9413c8760832f024427084e50462005416d819701221384272804901821f4411e8b370065030616d8015049203040134103802a0b6c0cb809109c2139406384250e02040c3e885bb0181040e26d854509c2139400a80e101822db4006837f020610d41f940c1802a11e41f9837f0019024602482db002a033c4e4890b00ea019c09f809101820c240cb83fb03b61bbc2de807b01c20d9a377c3090092242c09f801505b616ac60280328b7b16f41b3c93507ea11f42198249004d076e024801505b6033c03380c1121604fc184819707f6024403a89c9001a0ed41b386ef03b616f62de823083b70124485801505b6033c03389c901220304184813f032e0fec00683b500662cdc49a81db047a05d4013847907b91bbe03d80e10206310449a43fb87f6133a184c0c1009226fc37780c1002a0b6c02480cf00ce01d448589c9061201ec07087c1048e009c239840307f210e408147c18dde012400a82db019e01d403d80e100ce27240e98761029a00340ba83b119d6009a377c9c9002a16ac1dc83f708e6009c1a5c175048e1d82184c0310092242c09f82db002a0c242de89e106960d4c4d78a1e86130244024801505b6033c033807504620c2416a87d086130b6c00a824d08ee074c3b083f7029a0ec400642318b6e16ec3e840c18122012400a82db019e01d402680c115d2118422b85b70b7616ac2de80e107e20dac16286ef0d9a121444e88951126085c44c40c18092242c09f801505b6033c0338545032e0fec024890b027e03020cbc16b032e00ca060c4cd0a89024604886910d6e0124485801505b6033c033807513920c4c006813f076200cc59b83b30ca1024600a82db0092033c033807513920c4c006831b0122009c0ba8cfa81230dfc1fa83f10b7628f2024c04901221bc404a809b013227243e08313001a0ecc6388049018208c42de80e101221bc44e487c1012a0c4c00683b30132026c00a85430062115c0d883f106120dfc01349c985b601c44e3c14115691f0611885bd0b761aea048c23100920b6c00a80910126272450180710172271c18d83131946350c0ba81cb004e0d541bf8cbb07621f024e3c9c9018208c42de80e10b7616dc03e89c6940702444e480c10462)) (q (ReplayFast.packedGroup 6 0x131c545434f82722b3a0f8c68d0b5a28ec29681c38d3201e20c1c4d505ba1a32063c8950d2216a4170889d09be006406386b905ae315c64b861d180a060c0e181d502aa05d464481f105f20c3413c84b306d61acc44f8b710acd07c65318175001a09f464480770952009c46e847f087d070e1a785e5038609ea0c1c9e7068e32c2063c5a9112a227426a84df05c2006416e80c703361ae40d9839303aa05540c181f10d22325c45484df10c22294451889f0c562f8c3cb88f90f321ea43f287bb0d5e2dcc56386a11a2e056c10d81010d850e4e44a86910d7208dc45488250d22325c24a8b45114a228c44f82650725031e2de80c6913b0b745bb42e189c60b845bb48958d7201ec34c80c910fd224e5bd88a2911f2d14471487f968a3282438caf1001921ae1e0858e90b320e440788a319ea2292418c89f114617ac45242a18b6a27fc4fe82d7054120b644a848510ed203640684851011208e4438a9b1111027604e800c8f7b2c94274478f9842026c53e892a8efb16bc4e5475f869e19c23a7c8150be6204208dc11b0b1d11f63be84c888b313642d98a2907762c0422c847c8e77002c3de472980e20afc13e471180d6003214ac3230c0a0a52369c1db04f5197e15e8c35196102d61648ccc80c7137c3c24037816a02dc01b80628bc72a742ca8aff1aaa293a2c1c75f0d41103e161898a8817138c16c8075019d0f461e18ad10f410d9e27182df0d190a8654a80188463042401341bb8ae20b044578179105a2f4c0bd899b014e003426283690d52178c35c86d68373264c5ee41678d0e059a0a1c10b0285059e2cd83cd0366006c3d28b1f05a6059c41c82310372061414e8299150632ec13d827d02e615b46a183bd15aa13220dcc59b05a60a844508b1f1736160c260839d037205cc2b6882d001a0da420784c90816150a0dccc1d15be34920b3c8a10f4a055c1318559079a06cc00d873b0e3a06341b389ef0ce619d40dc8239047606ec3f98011055606f45b3871102cd06ee35a87790a0201ec0cb887311f60b4c4db8936837322843d2818d0b0627bc33a86730d6a0f340d9801b0e3a1de40dc82ab0fe6140403d819710e6197c0aa81bb07a2126a32fca4b0c7f238c42741b9831a1cec38e81bf11ee06e4008832502aa1fcc525884e8c4b12145c0849b17de01640288b8688d718fc19386ae875f1a5420885e687330e3c5a04377899a187c264420f8ae615c40bd896a83e72b4456141638b3e31f206bc0d70d2a1aa403781630c1e00944d785e91752013443981971122121424e87790fc61a84454416381ae1aa4167827b131a083c31240d781ae1aa403785e906322a8c34a85a9068632c418682f9059e1a340cb816309b200643948155113e218443983af06f2121424d877b11f22cd20b1caef11521a8c3f187831062281c0b140d78d5201bc2f4839905f20c3406b85a913fe0d0c658869515de0364313858f073a1ac441186a30fc61e0c42781638a820dda06ccaef0d59035e1cc806f0d521b4c55185e90d2a0c3448c841705f2012413181b30e9e1e3c33e87cf0faa1e644af87470f7e1a8c462886d116622741cf885b13e62cd42428a190cea152c2a6816303e607e417582ef0cba197c06b80d9044611ac46c478f918e226c242886a8e9f21f43da887e87330b3c3a780670732326c006439990e21d3c026806f00921aa43698aa30bd20f041df8c150bbe055434b86950f1e16a41cc478f8c9e164401981c314be0c8c57786b087330e6442c878f10d619f436687cf12862e0444748718d52177c2c785a90d751e3e43d887d10e221243c7867c911f29e4449486b918622c44848a6d10d5223619a803290b3231c43688b310fe19f44818b348da7008c010831900e233bc31245e58b222a7432a456b89a2132c1dd84ee80df0b3c189843b086210f42b5806f063609ec0b5800d16660da466586b5030101be189843b087a15ac52982cf00de066c0b5815303de179430e41ef8b4a09340e7406f80de0c3417c83130876294c21882cf001a2ccc1b481ef077e332c03a82790032216439486d30b4a2cb2369c5e90c3a1a543694729859e16a43944859997632c2369c8590cfa1f3c3e6895f0efe1a8c46288b3108a2274447882316961b4a037c313087610f421882cf04fa09ec52b806f02d600345998369111a12b466585a909d92236167827b02d609f40378a57062610ec529843d08622ccc1b484ad1996223430e896315b21a5c34a899195de262641c89878a82213a4b1c31308760b3c52b8431166610f4256827d00de09ec0b58369199613b2446c6b909d90c4e1678ae712320c4a42cc89b10862164446852f0a8107be167827d03de1dcc21d84b29203190c01286090ce210ac34b85e71686240249ac1a10b4a2402484c87d0a22226a465c18d15011b4e542848b0a5e25b45cb87e70da6235a464c3b915ad164e2c98032912f0afc583486f8c4e238a328c9bd0ca2132227dc7cf0eae13ea42fc14d035120a66448488890f259c643843918f10d66360848706b2127a3f7cbaf007606844668909026a0a723f3c6ad04461ac20b4c52f02d11f4e5d988368fa310ec25647c1858209f23d9cb7712a611ba3becae908f91d6628c85f70d411cfe156818d15d51bbe4a6801c8dc314bc4c1428f8e7e0a3a369c08905121b8235ec48d16bd) (ReplayFast.packedGroup 6 0x166c2b8443f914a10fc2f688a30296229421f85ed1146203c26e87f309aa21cc26c882511fe1a5c1588947109d136626a88a5087e17b445185fb113e17f42ff85e909ba13641608c230d2e213c280862d11422f4c60e80a102f61a1c2b8838712461abc01380f115ed18b634b82c10b362f2c2b8817b1a6e11fc210871f1686028c463450185822294313862d163e2284435858f01420f0c2df443f914a203c26a84b513b220ac26e84d9087e14045a2443f89aa20ac45284b513b2203c26e84d9087e14060a586a10fc61de443984850372126c2db804d11fe0dac3e081670ae20c64551443f914a135441586a10fca1efc32e82370fc629a426e88730d3a13644f8843f112206e447f84a30d3510fe16384dd09aa01ec34c859b0a0222bc23f8bcb10ea1c7c0bd8a21014602842b88143070e10fc2954875858e21d401780a30b7d21d6163807b028621d465d8c9f006521d61638699006214ec1e184d117d232b443a8cd908be142c2828c4706321f0243ac2c70d32181421f859b0826312a415c4d50d72229441588a30c5622146218699109e21d4163807b09e212d400e851d16f6285419183290e3e327c0518033088214e2442cc430d323282415c4d5105521d635c8c430d32213c03d80c910720c94452889310571a54621482785f21f023adc62b178518664e68b1308c232ec583452584fe05ec4fd827c89570184000875a87eb0e3c2d984df07f20fd422a88c4863b149418e84aa8a4f02cc4d9892e895714940bd82810a4a05ec2938619095615da3d7c01d0f2b1a64427478f98da1ebc1ca84b08e9f145c36f462586c62c222c0c5110c49033e03384c3019d08862c082210af91b6615f8a568be701a4067448989b600545a38795027e2c445748032883b17e454d8b9908da28421f0c51715510f2e32488c8868f006467640038a22000a077c25b01dd07ce0b581ee81870b2406140cb899a132404c81f2812b0f041e180948187026c4ab4093992e17a415186d911521d3c413882b15b60ab41f0841d14fa24340658897129a327c14c888500fa00cc0d284c3077e163c33e87cd0efe2e5c1e580c30125032e454874f10562b6c15683e1104e107465d8c970db229f448682a30bd20d0c1a4834714ae032c24485a316d5122643a88850906006c27380d3009a237c36640cb91521b6441382a30e9e20ac56d82ad07c20d0c52b88750692107465d8a7d1842026c3c781a50796121459e8caf0036032c02680670d9a0dac56a441d904e22a43a7882b15b60ab41f086d905460e4c454888510562b6c538882704c619f43e787d50f9a250c3d588fd0efe122443a848307d212f4444869f143a2fcc2f98427115a22ac6848c8f083a2e62444c95f14151226454882b15b60a8c36c88270e9e0ab41f083ed14ae055417c807514e219f43e787d512be23f4352850d091212cc688836b17c917ce2f98603034622d225ec5370979221644485f31109209e454874f192e23ec413487590f217cc43a48fb856623ea40dccbb112d1b6640d86d90e9e0adc56d882b8d72325a413c82b104d206e64b881b0ffe0adc47dc6b915b51b663fc85f30fe918f6125802689470c3411282bb0662262c14c812f05ee08a40a88bbb134d04be251812f000d128e67b812f0011108e21c839487b3267c31e8b7c82c330d414c401386f219cc5f289f302be05840ac8b170db21b6c214842309460f6402d8012913b19f44b084b68fdf0aa4128812485970b2c3f7484d909a215223ec4d9077611f444e801688b32b0422c82dd002d213634a884c85c30b841d5c3ab015923de16087c305c2138c533801b06a228e2468c2c10532249409a8c66919f0b040d28299124a233609a80a6918f32d42f3417d829a05f2462c9a5132d22ce18484b086e305641b883ce9133146c438c0590f0d20b6026804a8b8b069404e44818d021f3c4af85190b8a12020d1c639034503062cf80c117d9000e4a1800317011c6612b805504e10dc6339867706e1065638c8194903b2a8c107480d89a61e123a9c43b0c41175e04e84f381ba012a183c2c3060d0db63a984f30d4105a62e585d681d7153c0b440e380160db206bc6b901ad0036071800c81bb037400640a181420032032c065001901a6034800c80cf019c0064047808e003201ac0350019002600480ea800f001c07540a5800e0292053c007014d02a600380a88fd30edc26d84ce8e5f0b3c21f46c3802a2342359c8a10c3b1b8444146118d2e2cfa2cac04d170101ae03584c1803a06ee34b884e80c716cc031415382e6054a035c69715462f0430686950c222a8c30786070bd21fb416984c1179215bc48c821d04fa013403581bb103a065c35087e30f4a1de44398839093a2e04339880d105a226431689ee8a03213c41288a903121fcc4398c1705fe016c3f189330e5e0a8c15882a71456254c407883902aa1fbc4668a3107c613a2072c0e50019102e457871104f90fa6241844e8127025c0498870848301bc50b420d85be26c2056c07505b2006c5c680ad0a020fa41c88a57041a09fa056c40b05b2138c51c812b0482321c05643ed80ea0fb22b3c14d03590e4e04d8c21160e256c5e9437787820dda166c2cd09ba2c4446785670fd20e4a2b3c4dd119e0f0c588813913a911fe66283390b2a07cc14b8cae887f0c641aa43939996))))) (q (q (q (ReplayFast.packedGroup 6 0x29ba079c5d308e101864bf825305fe09cc4af86a501fe305c537874703ee1ec4177811f007201842888a2b01b61c243a180f3064a086a079c97f04a60bfc139895f0d4a03fc3a38c1703ee0bbc01c87b1023e018428880db0e0e28ac2fc83d314de0acc40780d50fe60c8c45189350f1a22846418b5311050356154883880c325fc12982ff04e61d1c4af8c1703ee0bbc01c80d50f62047c02786a501fe17a41e9804d14de1a7407982b305520ad440780610de61c1406d84f11072065c2d885730ae205b41c4804b09861fca079c97f04a60bfc139874712be305c0fb82ef00721ec435280ff14de0d3443e832501e6018437a8741043730b415c40f387a6257c60b85e9009e0d342fc88bf05f6094c3a387b1064a210c193897f05fe09cc0fb82ef0072035408f803d009a29bc15180af0562006440c86110b6224d40b68571048622e41c487890aa6154446c804b08820274019403d92fe094c17f827312be1a9407f8c1714de0d343a38497007a03cc2fc81f70f620bbc08f84f701b61c2437b8061056a1ccc45f40f3807a125c07f84290d921be410d404f92fe094c17f827312be1a9407f8a6f069a013c24b803d01e6086e10d806081e7257c17f86a5182e10a43a382530de61be438286c903ee1ec4177832909ee036a027c97f04a60bfc139895f0d4a03fc60b842914de0d343c480f3056a013c458846996521b3a079c2530f12257c60b8a050b9625fc17f82730d4a03fc21483d314de051c1a6874704c611a44588bb90566252c0fb87b1101e24d417788ab0072154c2a886c7000a1c2c37c872701e612ae5c1806088d3257c17f86a501fe305c214874704a61dbc1e786c90dc61c2c37c872709560784288858e87a722940a3c34d0e8e25fc4af82ff04a6305c35287a707a610a423484950c52145c0a38a6f04e61b2437186f90e4e12ac10dc2b5114d051e314874712be0bfc3d383d30d4a305c21485170dc61c9c10d84f70e2a094c3c48c2d028d18a61318c2b0c521f2c4af8c170bf60bfc35283d30f4e1d1c392462985c6098c34e895f069a195c44d86950c5111a64af834d108221f423487210e0a12dc38882ff0d4a305c3a3897f04a630b441b87c104e52106388895f182e17ec1e982ff0f4e1a943a387cb185a1c9641b80f7123a086c0a28b7f0e4920de4af8c170bf60bfc352842907a61e9c3a382530d921b8c2e2870b0e2a1c9c3c481650436010c0a288408b1f257c25b82ff0d4a305c3a38253092e01543c480db023e163a3e5c95f05fe1a9460b842907a61e9c3a3897f04a629bc13982b501fe1b24371870b0df21c9c25587c1892e01543c4858f01e70c9c19480f31779163e2388d1b0b1e03ca388c95f05fe0d343528c1708520f4c3d3874712fe094c2788b830a2e242436486e30dbe1be43938c2d0c0a29bc13982b5095518164af82ff0d4a145c60b84290e8e094c30287108f1f1f2c238421b85fe094c176891d04361f2a388c5c50f11188636a88b88c2316c412682c303a9181627b8b15028a24722e2c2011966051a1a7cad1069d164616e8abc869b1ae44af834d159222922c7c02901b50d364af82ff0d4a305c21485e9011e12544bf8253069a228444f88a507a62f5c2da81830ae6220c0aa827301fe1b840fe434d811e257c60b85e912fe0bfc44f859b0ae60d9c0aa87f314de0ac4153880f019220e2047c95f05fe0d3435c808f11490d364af82ff06990d764af8c170d2a28120a3c55d028d0d6e1ad835c89cb145c4fc44c198422e4458344a18a1a2d8a21bc5a501c1107626d83f107f20eec070441989a6321c03f84b1132a005c5da80270766224a1ffccab0e910f7e2b88a430c410f6e2a6825f0dd903e664f8905053502de07c80fd016d0a562fb841c814f01ac05385a7036b1ad41ee40e989fa17ec35087e30ef21ab435887e70c62047c46b876b01d210641b983fe81d31e6c2508039169103660168cac814f01ac1698a2701b21a3427280e900f606d4053842111121c7a0dacaef0c2103a61698a2701b201ac169868d09ca1ad451381b50c4e163c2c8839d07b60f7c60585c501d21a540268aef032e1a5c358884f052a0c9447a8836836b221435640d9968a01ac35a82d3036a17bc00b80d90d32213c1be852d11c620e446786051252011465d83430a0a24941dc827b17fa2db4090850a86fb2d1435641b580f61302035c1b505a62b041be806b01b10df60da86b500d601ec34c884f0a0216cc1698bcb02f61c445e285c5086e18820dac7af00d606d400b878f06fa03665a280d88f1f01ac2608ac1058e21cc4128891090a18b2260caef147501ae26085b305a622bc3e0806b0ae615c40bd838d070624643c780268f8316cc16988af12a61f0413383b507b621645e247c18b660b4c5e5817b12a61c445e285c507be26943268afc8e2316cc16988af071a0e0c48c80270e221f021bec5b306f922d61c683f889e7027c2794893886a0fc2444cc0b0089029e16983391112319c053488985a60a745e9814d1a99029e0538800910b1a54577487580ea149242cc60f154624643c7c71112b11a1e26a87a1099a04dc3c7462d90b22282042c1b501090fd616b8abc810b1e4416e801707e90206042808111b117161638c73159a0ed465d8c9f05320a6c2e2803286971f5447e88e306951406447883889b3) (q (ReplayFast.packedGroup 6 0x5bc02f80bf01a2136c04c854315d202ec63a416f82060a2402f410380be02fc068821909b620e4139804905a219ec1ce83bb07660edc08181e30282009c26580b90e9205bc14141e38cf612d416880af05da22bc01f84cb013200cc1998355048a1aea081c2d10a86131c09f8139019a0d54038863d0d7503460688141004e086433d86bb0496168c139805f0cfe1f5447e80bf027e050426d883900920b4405786670692199408182b10a5a150c22e81e3040a179c2a081ad17a9078e15c8282835b0bdc09784cc820719942d785a3096a0e741db803f006607940f181ad0469034610c805f09b60b4433d810307660edc1f282ed01a2034c04c80710066009c11f816f06aa084c33386ba8207086402f84db09920b4429680e194c2268c3368354817f0b4405f82c11232017c26d80e105e20bf40198699096a20e41398049015e090c081824506aa0c8c34a84cd05de01f433f825b14110bf626d853b09910bc604c853d099d0bbe33f87cd0e6e1f5447e87cf00562f52070c05f09b612d441c827300920b44057867b073a0eec1d980e105da22bc34c803e858302fc10c867b05821aea176c06705d71d2406642c18d32017c08184790cf62d7402f84db096a20e4139804905a202bc16080cd05d60fbc1ce83b307fe00fa175c4790cf62d7413982d106d610ec1c6869514e209f433f827f0ebe1f3c0aa86270f3215945a742c188f219ec5ae84db096a02bc3be803f073a0fdc062c0bb099900fe33f87cf0f9a1cdc01f825911c61504192802b024a1144020c00115e900fe429885111962012015c74704b2238c2a083250e8a2cbc092845115ea00ac020803f0e4e1e2454682f103ea2d8205fc67b00be20e4139804905a2050409f824316ba1a6405f83bb07660edc019824505820314033867f0faa23f41758479083a10ec34a867110de2f52175c919004e05bc13d42c185a226da05fcb5d09b60b0423c83f7017e1332160c2d1123209f426d82b981721332158c4db099e02e413e428989b61322121ca6104331a4435b82430636017c26d804905a219ec4e7827b018a02e41448031076e1fa442f8ae908ae11941f8856d04310a2612182d1139e02e418d827b027e012402f84db107209cc2a18033099e0e741dd83b306920d4c2b3806702e6053c34982350cfe189c1a542438092017c18d84db107209cc16886930d1e09f413d8243051200b461e8cad02720d52144c4db0a862e242648067073a0eec0b9867f116e0d2a121c031145e156a10cc5970b8105b6033827c823b1a944da8b5a80bf047402f8829062e301a02fc11d107209cc16883cd05621a043e787cd12861a5415c88831146017c35e88730e6e2cbc542877f191a0fa424185570a9e1b2c375875d05d61b1202fc8a311061dfc33b844f10e622a412e825b0cee2a1405782630a3605b419582890dce235c25f86f300be0d620b6c25d0cee19ec05782630d5e090c31d828d16ba1bcc10c805f02da127a15cc6810f9e257c43982b904b20b0417c830d0d4a216a0b6c6eb02da0dcc44f42eb81120eb2160c6810f9e250c25282b98d021f3439b87cf12be250c0928b2f110622a41f484810d4a1a841bd8cf285631a4408e424396f6229208ec273023a090c32b80af0d6e1a043e788a910e6000c448411d94c21a4c4c840f585d60bc407a811c84e709cc156c2ad107103a628884850bf6160c35087dd0e96285407442738092203a121c4e100ea301c48c838b0961086e53e890d0e5908663be89c10439032e2d583bb09b6032a100c5a70bde11f20fbc2c90eed0786167893b0b6205e418c891282db096c4e941658c5a20920a3c1a10cbd05162ba8363122103fe3e287811286257c5c18bdd136a28745b440f78a322bca079c31d09660e4418f828081b717ac10c40d582f2018618d8d22809f14b4589404385822f2a01ec607030e190c34a85e7085a104459140398d5e1ab409388d70a6a14c44404029859e269a007c04f00c200e40aa8147069a1d1c4bf895f05fe094c60b86a50bd2080421483d30052145c07b82fd185a0bb448e82a3101e0c8c0a2824d01aa224421b8b0703aa1d84441800f10c203cc33e889f02ca1f542bc87150eca0dac3b884428053257c60b82ff0d4a10a401c82010e8e094c364870b17ae06cc2e28789007a00a4000814505d60bbc19480da805300e44af8c1704020bfc35284290dc61c9c36f87130d921c2c3a3825302ca28340f0804301b600a408f878e81e708043a3895f141a15740f087890e4e123c246800480c300e40a3834d12fe257c17f825300c2230c3fd8c2d182e1a9401e82b50d7e2a94100842903f901865eb81b300c200f44484061869a2f5c4af8c170bd200e40aa84370ae60d72027c34d114d00f601c895f182e080417f86a5085218143a7403992fe094c17f827314de051c3a3895f182e1a9421480ff009e156401e80610d922ee438586f901e60ad43c485d305d60bbc08f80390956036a079c14712be0bfc3528c17085225fc1298273009e156407f8061177200f41a6874702da210c3c4832501e505b6129834d007a051c4af82ff0d4a305c214897f04e6013c2ac80ff00c22ee4310857b0bd20f4c53782a302da1ff402d82b110fa20646138a55068d05b6057828512be0bfc3528c17085225fc129827301fe018436e87410436) (ReplayFast.packedGroup 6 0x228430e801d109e2e4c34b816481ff1444242820d1106021430e896f11422ecc4b687e70c4e2bf41ce83fb01fe1e0446b8757023d055e288848511fe12740dc87790bda1f8c45186970d15047628886a10bf6227c2f486a505f2121432b8861092a26a4169880f023a1fcc0708c230b36254c26c84e9087e0dac1338959073a0134114411d85a6144435085fb113e17a435282f9092a047426e861d1142166c26c873b0a4205b41c3821c823b218434689530d66125403d8891090a22846218657163a1ab429881570ef61f945c08bef09361a8435286af0bfe03f4144811d16b609542a986e482af125403d8891188612140ab81bb0939055e45085b5101e195c58e88fd02ae1efc374849500f6224462184850d5a14c4357811d093606ee3bc81ba823b16d4407836f06ea017441281670fc61a9407e82890239038624a8657163a0a6403585b301c2021435640e1896a125403d889113fe164407089d88563218424a82b1101e0b2c03d80e111210ac632b81b305320b1c21f89528533125403d889110c20386242851114da227c45087f30cae2c74370888303761de424e88ff05a6035c40780e102ce20e421f868c8377228432b8b1d0a221f8c5ee8b83149226d449186af0bfe228c0dd828986062bda141c7750e562c0a140c7a90dda13e43ad427b8d3209ec0538d3884f71a5444a42278b52060a09cc2c709aa04e4051814304f61324113833719b232ec32684b8844f1354051827b09922f04163895d193e25d401980a115aa0e146928919004e082c113427b998a241c210427792ca2c42114c945093d065e35c8591032d085e1148bbe838705340d5416986ca15c20adc615106504860138919022609f2042c69d0a5a221404286b902b62bbc03d86990b36104c0b4882505a622bc34687ed00d613a409084d90aea0f7c4e1843d0a16311c0e18c4711ba306c2df802d10be1792090c07b0b360b4c34684e9115e1a6410b812113be10e41b18919004e1ca4133421789d222bc2858bcb02f608740118387188e070e023816d06a21ef20b4c08515de1a64427807b110a1ae445288a3164220e40648aef0d3214220adc6b902b5021635c8169110a1a742968aef02b6021434c82d303861a3445781e30e6a2f041078217176a129c2548a43148e1b5c2858ba51a2600bc01685bf079206a42f2421785a6256413f87730ade12ca0e1c59b0385056e442815a82d32bbc412888511461ebc16e86b9114a17b434c884f182e2c8441c80c90c3622820adc89f15de1e54452821711422bbc06388a30a922d142fd801d02d20b4c13b82e9046e1eec222880316f61e34191876b08421c7c0d2880102b610920b4c8a5042e228457780c7114615245a285fb003a147444782d304ee0ba441c8b7b046e1eec1918127088a108438f86cb034a1db43e38801009a056c05388730f3a21820adc357114a11141698aef09e21cd43e18c6710c204ac0ad835507fa0be40b44277914a0b4c4518b450cba0ba43dd42738bda1eb43f1836c80bb015402e88ea832b114c2f34005800a065212dc861072e2282123c3bd1525074e03981d2847b2edc45241d385b6271a0e8c185173506761dc847707ed005600a82c903a600cc0ce81d1004e0e2c1fc84350959025e04b86c283a70054164823d004e30a41c081d10332130c2f941d183a2082c0e9423d871611cc1fc40d785a62b0435c86b50b6a05e44ff801911d2075411e824714a6294406b875280731b7401c41938dd61c5c0c941cb839615ca01ec5990079092e2818391062509165a185e70b122e3a121cb4d11c224c42d186490c3d03ae1d280ea847f04ac1aa42358a5a142c57741398996249438f84cd0272314a115c0a117a5086616a8308842723cc27182d910e908463b486da840f150c162411f823e13f2102c0250ba907e65da84ae83d700c401683c483cb0f0457d41078722041a0f1cc1305ba1e4400c81e311d227f20f1c17912820b5c52984a904fd076e0ed8d24837f01dc2b0802682a726f44868c55006504c63138baf116d041e30a8578805305ac01440f3940a1a82076c5f90bee1b6a06ec3c3078203745da8077037e05cc08385750aee00b42c58aa302a60bcc0f540dd87860f040f18131159e037426284b1072215b448d40dd8782078c098804b05ea037425981090a0e03b206ec1e307860f041c880dd01e504c604f813083c705cc1a041bf976a12a408381350272132a083c033130208ac0a940f3804e05ec14085c901e6081c108820f1376161c1d7869a81bb012c08380dd050215b45674197810a01aa0c6c27904ee0752081c7b7109d03860c6801105561de438e87a5037a06fc54f81f90b0103462d68617041d03165028a36817f0a744668298817716ec1f740b9859e31f202fcbd11a8500fe02f86f104e6086405f803f05f2065c4fc88a8807f0b4413d80d1004a017c26d804905a200fc0bf838d02da0ecc1b4842b07e2031413e403f80be1bc410c80bf096a20e4139804905a202bc0058173029e05340818c7503c602e41ce83b7007e150c19a813305ed02e629684db099a02e405d80e1186d078e26d83bb099a1f2404c854282df04fc04c80cc8207053c0b980d1004602fc02f84db096a20e41398049015e132c61e84c9025e0e741dd83b7007e00cc19982f681a3040c02f84db099a))) (q (ReplayFast.packedGroup 6 0xb142f185e5153a00b40478543122906ae0a6823703ae166c084883905621a4c454869911220d9c1628825101e0a940c281ab010e2c2c006862e829b08dc0eb859b021220e434b82b10d2622a434c86b9168a22441b382c5104a203c1528217030a021c35784d50646053210bc23703ae166c08486970d321ae404883670b7a179454e802d0a86029448a414d846e075c2cd810910721a5c158869311521a6435c889106ce0b14412880f054a061410b814d010e0bdc2b98b0b138618ba043c7f31106021c14782c083af1ae41648697058a0ac4084883911462294412889f0e6209440eb42c98d322242162c109056208dc1d58697157e0c3416986b9168a1a6435686af0a5a2bbc191891509aa29143d982f68583021415cca4111050ac62d482370d6a0b7435c895d05071a5c454808506f901b603684f2850313540a784b1072a0d8c3434237850621ca0ebca150a920a043cb41ad8d6a22a20d5c21719c20bda0a8c43d0fa1053e26a868482131a6413d8299035a0b1c1988c931316053c0eb86b90f221a5c0d58151056208dc26a80a3053e0e4418782f7000e0416082810914e50ac65c98237810a28ea0d5c2c70532075c3c881ad0d72262c6498697168a08dc0a7869d035600c401682b109c62e4c26183c9071228fc1b4842f14f50ac644882b109aa081c14f42b1810a2ecc411423791222af426a8bb3010a222c44341d78d721c8c0d6c891035a0a6434b82c70d722d144aa82a6835b224414c829d029e2e9c163833119261ae434b8b450562162c452889f11461cc43cb88f90f321ea43f287bb17662dcc3508ac70cba220c0eb850d10560be411b81ad175a12ba158c89112ba0a9e5d98882853b1a5c50242998d6a22a4149c06b10e50a0e035827b8d2622a2139c29d18162f4a020c2bf063e1ca4369402b92ee0964020802a84d7134c38d424f8ce6157c366422d876e00ca114c2570d89088610f8750843b0cac4c242118bf20c043ef420d8a1a03ca100c3a50dce2e541ea41d384a22cba0e0c6370a9e0f645328b991536049c3a841b98bb2176c2aa841b089208441fe4197866622320bec00d015105b630086dc82cb113429c414f8d2e128a0a1c3b112e504ee15d8cbb06aa050c09585be822325a40fc410d8982026c40d8897198a2b5426840978a8e0f640d1401589c2074c00a813f012d03f610f819281bf158c13586a2815703f45ad40918b3a265c04886070c1a05f2054c1bb05ed0246054859d132e0e3c55d80ab122e30941cc80910046270c036869101be2cca048c59d0f0a0e3c55d80ab09be024435d40ab8b3a265c054861701560e3c30987e107322aec0dd864b021a044409d83b500da3094291869a827702a42ce838f0aea265c49c8cc90cc62ae2088c69901be2ccc036800d009604d417b410d921a325206fc45b082902ae0888773184902a62ce878509c220341c78575132e065c30b8165015605cc0a7814d0152322c69c869902da12ec29f80df05ee043409d40e38d322bba055c165032e1674406878509c20e3c58489970c2e01dc2598109049e181c3098abb0376038c025869b01560cd418a41658b3a265c0cb86070c2e184c1c78abb02ca06e45848077049e12cc34d810903760c54149833d121a31920ddc22d03d106e62ce8997032e06943308c64832f16744cb86a90b3a05f63c284df0d7505b6544859d18c608cc4cb85df0cc219520b3c8af176a0dfa0b2c59d02c20e3c55d859d0aea265c0d081a502fa1e14270801706fe01dc5da88d5004d055e3218670823f0934480831281ff151c4c78221032503a61288a3481c319a41aa40c78a9e14b4299853104e613243d28679073a1614248849311b5029e3fa8d4f1075023e522809f16762b3c11682f680d7125404786b9114a031c2d980a7104a01ac3d187f311fe03a441c8251054e065c070845913ae021421282830efe2e12074c0c7011e1ae424a806b0f4603a445240a7818e023c2d986b9092a029c0bc82d712762acc48c40e981820382063c6b90d3a0f7406388910d72229444f80ff010a03a207fc6b90402023a063c6b9092a09ec047c08f0d72229407f814a811f023c04288a30d722854452408f8d72031c452808f0d3a03fc1ee8891059a1a6443f40c7811e137416f849512a61a3403d85ad023e2242047c4950d7222940ab88910d32213c0b284250d2a2d1404782b11005023e35c808f104a055c448849500f605942128695018e203c4518673114a1fcc430889f11be27c43cd8a150f3e20ac296876716361322063c0d7018d05960ab88910d2a1ae44528165113e17ec430849502ae224434c884f011e209445189f10a9223e43ce87e5009a140441386a282cb12540ab88910d32213c35c807b114a023c41282d312a613a415886950a01055e35c811f81fe2292047c6b9114a098c3f9849501fe0a644488699109e06240478739023e20e40648bd6823f0a9c6a7832516ce047628e8b7481ff14442428861092a047c169811d0fc61de438e876301fe1fcc14c85b712a6166c5c0849b184613a4026836b0562035c2ba883904ce203c0aa82ab073a00444ac81c107ae0c3432c863e81ff047c08e87e310c2055c07f85b50b36203c45081670c39055e288848502ae218208fc511090a218408f815794da227a08fc157090a195c07f85b50b36) (q (ReplayFast.packedGroup 6 0x46c56180a301ad081e349884e840b06842f241e383b60e440d38bf70966078c11541f18b3207c408b8a7702f907e61c4857083e3167c558407f89a60e3c03f8bf7132a0c7420c8025036107ae23c88b483c71df41c38bd1030628fc05287e106d213145e941818302059c01941d9962a1b7a0ebc65b0cf9074e15a884f001e1ffa0b0c1a502c1072e610822f112d0436005810c836b12141d141b189e214a20d7c4f10d3506b62788542801313c400441ab89e21052073c0e71121039607288908353102444841a78a3e22420cec5231121060e2028890830314f44484171881a22420b3c53b112105462018890829f002c1e0811a821b0afc086414d8552074a09cc301051103ae24580ea825f168c10d411d89ae121a08bc5b116dd045615b89d0821f0afc26041098b76122205ec2cf017904162d1819c820716ac18340d7857616fa068c2cf0e0103264868ba2818f142c44840ad85f60e3c27089950c2d00be3a4802e800f001c2b540a5800e0602047c00709cd021e00388a6810b001c2754081800e1aea03dc00709d901e600384ee80d7001c5624065800e171a031cb37066e1bba02ccbb503f2108c258404786f226e201cc43307ce11ea018c00717fd00be032804a805b126c24e8059164d001e03d8063053200b4035804700f2233c16980c900620f3401c87c7176a0d5c04288910d7222943f98883113e18c431980070f06021c5cb854d0101001e35c802d0532229435a88a900d600c41e68007008e01e40648039113e17ec031863111060214448884f0fc61a8422386a3005e25b2043c06b053200b4003804700f2233c44180851122122c01887f300c61ae445286330c620f34064803905a61f1c5da8357109e1e0c33c8b9704be0202031c0630d59021634a86b900c60df203dc00700c62622035c06b114101e603588a1005a0a6403186b9000e213c02381390149018e14c852d00c6245403e8007109e00b403588a1008e01e435c84d5128204e441c880f0fe60aac3a2873d0f7e00c41e6828118da045c1928259114a227c35a88a90bf612d428e894f12be111c3508445023a145428b88ee80f300b414c82d312aa018a035c6b9005a0a641698031079a001c427857b00d606cc04385c30d6a22a403d852d010a1e8403c84d5114a2c745fd852500ee2c6435788390646076c210869b004a0e443078bf70489021e2bd86b9005a0a6416986b512ba22a404281b080d715ec35c808700d6260c40b406b805a15ec03586b5011e1ae406b83dc814b150441c408f8d720a64016880b093216d40f140878d6a1ae401682991152021426a83dd07ea203a03dc6b913062292035c4b50d7222944c18063810a06b2016c6b511520a4c031802d000e213c113801c80c71ad4454802d000e213c031883901920072031c085000e261a016c6b9005a1a5451d802d0d6a22a403d80070a5a021403c895d03060b1c08140438f3225fc1368a13145a249c0ac88ea805b00b4021887309aa001c42786b50d720f742c8801c8087224435c88a111061b8445240318d6a22a41498861000e00c40ec87c28063137c35c804305ba0b4c01840438f1606d201cc2c715ce1ae42cd803903b6010c10781a7072232b41bf843102ce09e457d83bf0275015e3488890808f23dc17040398b362bfc46885e28063001c69c402f8a2a0a22003c6b9000e1ad414140078d721ad4003803907b9001e003802d80d606b2003c87309aa001c0058389147e265401680310d2600ba018c02502a2084a017c0390d2e14a416f81f0805b135400383890962265434b8109180603445a2802d12ca31ba016c007071213544ca84b118061a643498a3f00161a5c0168a8700622454099802e806300b434c89950d2612c434b8109148a00be294820502a207a42bb827905ed001e01c8109000e018c01882a1015a011c052802f026e0f1c3d0404789aa0922018c00700c6135401c810900620a7c1848219014900c6003804702e21bf434c806309aa00e40848c13035e00c401683c70a861322023c0470d32224434988a90072042426a86971072009c1c881510ae216b45a288a5104a094435688a3018e2282023c0070072042403184d5132a0c2410c80a5182601cc00d84af021e0b7c0694007800e135401c8697008e350c04f826b096212bc02b80210a460454103803103d20bdc1918087068a2572043c6970b5a2d143574057808e350c34c84d50d2618ba023c4d500722454266846100c60f1a003c4d50072001c0238cf704d622ca003c1050d3204bc0038133122900e6084823705620b1401c85e900ae075c048859b09b215cc1c883890eaa021c26a814d05ee023c5868653046212ba047c05705620b1401c85e903ae08dc2cd85730eaa042404884d90712021c0a682f70d261a64006808e829b0f445438ace811f1354023862e810f072c2f181eb0351015e01c869700ae281413d4057807217a411b84d907220c3a01cc2c5056208dc34b81091072075c2cd86990d722d1434988a9114a20944078251054a0d9c3f9808705f20c3c3ec8999082e013402b82390476053c01c408783ae166c16282b1021205341338625046e075c2cd810910720ac434988a90d3222441b382c5104a203c152808f030a06ac26a8086811f075c2cd81090562053413382370d2e1a6435c809106ce) (ReplayFast.packedGroup 6 0x554350850d096601344ce883882bf03540a2815f0b620e3c0c380e282bf16c4406414981aa05140a4815b8d2e038e0718d4482b30cc416185b1047229dc0fc84c300d2012c2b8800d0722045a0a4c331058616c45c9818b0676303c34b81f91556185c18888d3152e0bda0a2c67f02871f3c007884e81ab03540434005800a06d2098c005035d04b600281b0824700140e94093800a024a088c0050c4504360028844821300143ff4103800a14aa07fc60302d9035644f808d104a004c33f87cf001e125413280d5109d03f630186a303fe158a07bc67f0faa23f43e780eb06061392075c95f088e151c1ec863903462bdc5cf40e992fe1b5455281d881b317f428a8a3681ab1a5c45140d38bd2071c50240c98efe122c064812312d9032e1928125044100de0088036819302041468bb2818704042b1820903fe07f201bc7d70e061b7436f870d0dee046401b40818efe122c4b68bb3097a0e84111864080b71f3c02d800280270014009808080ab0014040403182962812009c08710e6227c02a822f00622094113808d00ba0ad4009867d0f9e003c05ac7f31726213a02ec057003206840648339016900c644f808d00ba08bc412822702060ad43f988a10212151c2128031110501764398055913e209434087cf1286257c4bf808d0ede015402e80c30d01015634087cf0cea19dc02a405d8ce615342a580f700b9023600288a880ab1e644a1895f06e21e243b784b704ae2c9c134849e808f0ea407f40318cfa1f5447e87cd18020f643e7895f0ede1dfc4bf8b51079e12f412882570752068c25f80ff0dfe057c1598274802700c402385470cfa22743e787d50f32250c3b2808d079e120c009885c808f221c432848306f219f444e8047173a1f3c28c805512be11a40a44031800a04b4436839f1176151c0a487cf0061030e3e78371011b19f43e7895f0ede1e6444e83610db62c5c5a88257164e0a1c5f240618cfa000c3e74057849a16944f4404f82b60482021c883114622840758860800b1adc00240418586030c00c89e6800b0014043403b85a2050403880d2800b010c01d8005042a03543dc8061008205cc0338387021a1a3c02b8b45054d001602b88a501fa00ec021868f000a04c4451867d0faa23f45bd82a70646030c0e88cd6800b08bc34781b3009e00ec05780431072228c5a2882510e60944153848501d212d4065859f0cfe1f3c3e68005128625fc58780ef0e6e32641198ab7024a0232027c0fd0076010c347821502621ab402782a68077229402b8215007603643dc86930086013406a868f11461fcc5a28873101e213c24282b7144a1e1c35687d50a1e1efc2f8828f16f5036606c80fd803a081a06cc68f00760854021813101b2030434988a30fe6209443988a10312213c15a854f130624fc6468329064e05942b440d98086085434781b300760a14060869301fa051424288a30fe620944508189056a2d6201dc215008600ec18d80d50f72018415d831d15ce05cc02b86a9041e076c5da811102b22f4c032807f0286319c06c813a82b3024403d81e5080232ec10c403b80ae1a3c10a8043104a00ec5eb820680772d143f98825056a0a9c451828503660b0c01d868111421f3c3ea8c990d5a153c49f87ab11fa049c1918b9b1466062c10f8193073a2bec3a881dd0641010e452889f0d1e0854021806102aa2fac451413f8396070c61040f9997603e2021c68f0086085444f88a3168a20c441285491436203c349884f031204fc061827709ae136c118413f91062fac5d88159091a123c360896f0f1a1aba06dc09b11e204fc59b822c8087227c349868f11461fcc5a28831109e20941278189056a19fc0e780db0f9e0d6c20f804305ca2dea127c8a30fe62d14412890f056a0a0a046c08d0dce1d34127425390720ae43f9423191be09b2015c4b50a82238c192852d00550856347869310fd051645b887910ee34a4410867d1306094c3e787d50a6214cc5a887ab11fa13e4476851d0bba07740c940fd90ae207c42a88531092153c4c184850cfa2d4429885330faa095447e88ed01fa33fa002c325090a15ec3e787cd12fe2c3c077873715d60a2c11881450caa055410a8004849f1a7402a871904de07fc185408981122e5a074c873114212145ac408d8d821bec46b808d01d1017602e824f04e10a463218c6482bb15242fa815d0ac500ae3e787cd0e6e1d14015807d015e001a119c4850a2625ea110cb2f1921001638c8004840b120c35784bd171608820a4c79912861e240a4891e8077167c5d7803b046608120a2c59f04620514565428f890a14c457b82898a2621c2141caaf0cfd08a612a822885032fe4441427b92da220a136c89f160a228211ec29b12fa028c0198c0f02222ed425484c512e102fe03d8111033202fa091c1270245073e451823d113d05a65238169004617840d541b58a2229ac0da41cd839a073c2dd801884cf326c5da410b8216185a124c5b1049108de12685a5038f2c8c4808af902ad04fe09f823683232a7c2bf857d0322071a12fc2c9109d09260fc8a7700d20baa06fc79912be037a11cc61702820c4407042378132136c485423187862a74568818505221342117c08710720aa441242278566203a10dc2b50fe5086664f89dd0535054e2cc8152842f1df44e08ca684270afc457810e8237)))) (q (q (ReplayFast.packedGroup 6 0x76c1c881a705f60292011c0550046019433f884f01c600040f087cd0e6e1f3c4af8943025a000415d81e100da308c115807d06322f642ca887280fb00045e888730ba22f62036c00105760e4a011c05500020194071884f0046016e0f0814b19b5008e450800101160aec0f0867f0faa23f402d86150016308c11583870306052c1b4839d1422228a005c0010046072c40d813f021e29f40c081510aee002c5fa89df018d016e000867f08d60aec3ea88fd0f9e1eac4af891903b62f640788729009a09cc03e814b00b601b431a8a9b1732084414a81b905ca1a8a02dc05b1029022e00082bb03c216bc10988af002e08ac1c183b301661df42b883f30352246403fc66b0275019633f812301c6049c41e800105762b9c0ed813d00fe019440e813080ff0004045843d00fd04f609e8130824f000407187cd0e6e213c0f08127025b20e46938aea824f00040f082bb15ce076c30b802507222fdc11581f90262101c123824519761a22091c0e30246213c093812d00ca20f400082bb15ce22bc0ed822b17a6069c51f8183098a2bea096c12d102604f61258000825b0004167817904fe349412581a71a6a08f2093c67f0f9a12d409280531071049600081e1024a0aec573861703c5049600082d109ae21d2091c001071e022c1358123094206fa055c68111ce353a029c32504b21cdc029405180d22e0c0558b80805b12142888b8107b6014401640e982e2119a071c0e9011a038c427867f0f9a1cdc4508117901e1cfc41c40e3909e038c08b4123834e252208bc001059e03a433f80ad8f9e052c0568c1e81ef000403a8ce7033a069c06840e9811a19fc3e780c9109e038e44f80f71141037e000813f07d9032600082bb029602b444f407380e600044af82bd0626105c0a58a0514e202b435188ab115a0c0c18083d901d102b600082e9114501ce00082bd10a20ba4426406984c6000202ec5ff04761a8c0ff8ae0805f189c4b240218d4200762888872802b326406c88ee801f14dc19486b0800301540438001001e08bc66082271049003e043882500020ad400787f28027220c4508861114634cc1d2854f0ad1003e0468001044e08bc007802f002a004c071802f1142220c42788a3084a21cc5a982ff0a9e2e641f587dd096e072402e8af6802b023434b81430cf9004e0ac80ad0026023400e867c802702b40ac85b1049a181c0c381f90ae600841c884c300d205dc08b8b3703ce175c32381950191003e0008227056a00bc1178013001e005408487f70fea19f42a387cf01be0a74091400f8cfa1f5447e87cf011a003c6888a0514e2037a007c5cb0cfa1f343e78657001e01cc429888710ca020416440738cfa1f343bf8073109d044e1408860802b16ec00a40ef86062e82017c02f010d035603184d3099223040c0402f904a0004017821a8193181c323867080c70ecc1db8cbb03bd00be4128001045e2e4c04d8063019202bc06a82a30cae089c017808d00c221ca017c1f7049a16c404d818109a22c1c65d8463077a1154338861701ca00ba06ac8250002004c10d80c9800208bc151861880c708bc59b8063044e207a05ac5af09a609ac1c7808b02260fe423c812c81670ecc55640898fa62ecc417406d8cfe28dc4fc87d5060623f4235829480d7067c500405d8a3217dc3534035901200d443c405b90ce02cc3fc405391c604945538b74804316c453b401d8f9e1f5400788fd10a6211c42585b913562152000c0870002035432b8825011a04f4010801d109e014c451805b10e601740358883024e1f3a02ec68110e6121404685110f9e1f344af873717ba0f8407684fb00da14b441c81531726028c003405b81aa000409e8021003a014c451880f011a20942cc857b0cae024443086810f9e1f543e6895f0da21cdc1f081c900ba01b406488391106016c4de81e510d60e240b4406d829a1fbc14687db0dcd017607685cd0db5016e04888610b32054c05a8cc7002206140d281bd00da05544894021811a209432b802110e61444242868100b61e1a010c08d104a03542bd86570122218402e88390d0209443e787cd001e1cdc3bf884f029a1fbc01088830102122c22780890d7a03bc46c40218fc20c3c2cc89bd0d2e06ac0cb81e5004219840f8413d811a209434087cf001e097a010c7e1022e00842cc886b0d2e29640be4053807a1d545954001810e000402940b183821faa000c08700020514171887301621a043e787d50f9a257c47e877f114220940468883084a12dc24083e90d2e34cc451854f03921b5410286df074e08a2093c9430a2227d400140b1828a00044398697114634cc04688251142351435781270d021f3c3ea87d712be23f438184b70eb2072436486db0e1e04f4058883904a2087436a846d162e063c4bc40b185c62e4c20780b511fe02c20a2c825028a0232074caf717310006000808680e7218414082c880030004029c01d109e1a5c45088a3101e00d633f87d511fa0702000c825011a05140ad815f01aa05240a2869702ca0e4402986810f9e257c1c48145006a17a435087df060a0b24039851511421fcc45188390002097407440358b6229dc01a82c900e71f5447e88a11a6635144518861107214cc2a7819080a70b6c26b811700e6050402984a10491059606a85b102921a043e7897f12be03542b885750bd2) (q (ReplayFast.packedGroup 6 0x3e005800f002600ac03f867d0f9a1dfc08988a0805719f43e787d511fa257c44f8053109d004e000800b050a003c0f081b31142227c42788830a8e19f4245852f16a21f543e686b116a60f6c13088fd06520c9c023400f8016003c009867d01921f3a007c0010016007415181e11142227c42788830cfa1f3c3ea895f11fa111c007809709ea21cc01580010626069c05f80010626069c12685bb071612cc256803104f206340e683e303322ed4039c18306d100c60008313034e0e2c2598267030623041b483b101ae32ec11f80328057000436c82f900621a8a005c01d001600ac01bc2ad101d00ae0058657003a018c057802b00c200dc439406390720abc3f9402b80020784005884f003a0a8c056867c8017195c00e802b001619f43e7802d015e037c001c00310e5002e015801d001600b640782b70fe5002e000802b01be072c610809b103604fc0428181030a134433e839d0faa23f40a5802d1a4a1854005402b8002213c0f0867d0f9e1f544af88fd0056227c029c0ef01d6228201bc00109ae0c4c4b38439190d00ae00081e1003a213c015867d0faa23f43e788c100a60934151818100e600dc03c84c909960ef40c580a1052e05ac0e64037800223040c08c2101360614268839d029600b653888e4805700040f0806301b600ac01b87f310e6227c33e87cf0f9a250c4af84470059014e00089dd01ad00de00084d3062611e41c580ba8057000406d80630b76078446082a301aa060426880a30066110423b802b140a00dc313845f00a61f7407986a30a1a0be4063850504f9014e25a89211142227c6a28c010cde1aba01bc001005609343388467022210c40d480d106be350a015c64501d1007600e808c804700042cf80b8803b015433f87cf12be014c0158021004600dc015859900a617a42b8836b003a2f84439402b8cfe014c03e80370056008c3e687370f9e257c427808110722bac47181850c4e3192040c00110c21a8c17c859900ca0aec03d8bd917961fcc02681550a4e203a03ec67f0f9a1cdc3e7874700a6008c0158037007a17a4427808113f20c0c02788a31072200c07683250e8a09642e7870501e9013e000859901060aec027807c810317a428688a30d3e01f441c832511c609644a8407d800216642b88d370e7601ec03e808117b214140638ad10a8a04dc06b4081800216642b8891913ca0e1c3af8649013a243203ec001057626f423f821880f7000415d80650036166403e80f9137a023a032c0010b3202e2029c023005600dc029803d0261014e00087e112321664041802700ee2f7c120819d096609f4257838905a2039403d804b137a131408d403d8b32020c01e8b43052101161898000806f015401b802b00a603145028045140a19fc3e7895f0d461e6444f8861114615244f980c280a7014c01b813080af00042d282cf09ae01d4328816f15a206b2029c65700ae00ac01b8a050d061f3c3cc87cd0e6e257c24a87df00ca0be404080c1006e281451b80230af602ac02980b3014d030660380008103000436c808080af000401b8a050cfe1f3c4af86a305f2301c02b4053806e281433f87cd0e6e008c2bd80ab0166014c41d40b38cfe1f3c3cc8549018502ae055883e8103000415d8d2317b20554026808117c6218c40885270fe9020643387f90a4e2052032ca0501e61a8c080885510a21524104806480af0004015801900460b3c2d2824d00ae33b40ea818502aa1a043e787cd0f321cdc01b808115d620fc5f1883a810321545f18850806f015401b802b0046195c0a585cb0af619fc3e6888301022182045c0010b4a047a01bc0370cae052c33f80450f9e1f34427894312be0074352820310e60184016889e806f000432b85cb006e1824305891900ee2f64045403793ee052c011802b016600dc32b85cb011719fc3e68737004615ec41c80ab109d00de000808b0056125415d867f109e227c01b86a50d420be418180ff04fa1c3402687d70e06046440787f3022a218201bc0690a2e145440787f310c2111c01b40b38b4a09344de8157120211ea055c259019500ae0158054810b059c0db408393820002022c0b30d0100ae000802301c6011401f802b109e1fcc44180ab107100ae00080e30046011401f86810f9a1cdc011884f10721d143f98083005501160878045018201b2022c001025e043c04285a3057605841838017020a011406b409d813a035a087c0010b460aec0b083bb199e03c600089bd0235038e000802301c600fc121884f0fe6220c05580231072038e00080910b46038c17c89190fbe11e42f48a050c861d7a071c001025e168c15d81610122051c69183cb02fe082c09d407f80fe01b2067c00110a20ba442a40b38f9e257c010408b80020b4408e406580d2214407e8b5a8047008c046405b824a0192011c05501c6213c011805b0d021f343bf827b054e0c943558839011600040f0806d10d1022e0008681054e09ec35587cf0eae0aec57381db082e0e4403f80a50a1a27e417384ff089604e203fc00105762b9c5aa405b800201fc02d80e280ff000407181e10046004e032806d0296004a03ec001057622bc01d861703b615c41c380ce80db16bc0368085002e07ac000806d002e16bc15d891903b6102c1c183f9185201fc2b8406d80020aec2d7821680cb000415d8ae70c2e) (ReplayFast.packedGroup 5 0x15200cc7d511fa0014171880710ca070443340139286257c028400f8d2e0012001c001000a1684057867d0f9e195c001800b85920012003c809056e1fc2002c055000a004c0154005803a004c031800b000e00741518013000a003c047801900ca0004046801d0546228c197889e8033000412685a5046e182c03881410e5e0334327833e801f000400980050016001c00e82a3005e09342d2806f001e19c4313890d0032000400d8385014a02240d3401b800201d462e804b0112039a00cc0011232297452f400f800201d400780d108f60504517872e801f000421a84330149001e0008013003a00fc0314005803a004c01b801d0026006c01d800b00ca0a8c017824d0b4a008400c80d319da01ac01c8079001e26f4019800506ee027a002c079000e13340c083c116760014099882c807300f4000808b00de093403285a5062600c401c80330b1a027c1c2813100e500f6000808b00de093403285a5062600e42c684d10262060201cc001006221ac3388bb500b210d401c84b28063192423a86708043006c0058243000200741dd82a3005e09342d280310796008409a809f02561cbc49680bd17a233ac0e28b78806300c4003403b821a0abc08440318a5a1ab43138b4c804324342c9401b8016006c2d28021013202544f64021803a0a8c0178021011900be000819b03e500860008065049a01242d280d3006200741518021121a00cc435864f033e019c0f7827d02ea0d0c0f68b38804300841e0886b005e1342010c00100ce012c0738a4d004100c62d289bc8037015c07b40138016004c660801d054600c400d806d007a04c4000807b0b32020c02786170c2a042c18c812108162f64070850506720d3c4f180c6803702340058cc1003a00b4018800b0026195c00e82a3015e04bc33e87cf12be000c02086b100023304097801b011e00ec07c864914fa011c6978bf5046a052c1064047800200ec53e80f91252000429680671a260efc0d48a7f020608d2020c001003a0a8c07c83230d1225340d284c3077e257c220801d054606a41b4839b0296105c0678139141500c6000800b003a0a8c57380310fc2076a018c00b003a0234660802d000233041518ae701f229f403a86d907da24a417c846f0cfa34bc3e7895f1532024c35140138016004c00e82a3005a00045838a7d1842026c19186b10a5a32ba009c5a5199e0934020400b80160232007c835055e1fc2005c00f0016004a015c0370039004e33e87cd11421cdc08b884e80170004007800b0cae06cc0f08013000200fc33e87d511fa1d9405788a1113e20e44c4888310c2096c6008a8508a20802009c0630039))) (q (q (ReplayFast.packedGroup 4 0x19fc3e7895f128600141718511090a2e0c0308a3701f622642138040800f001433f87cd0efe001c164806d000a004c01d800f000e0b2403f8042800f19fc00980050076003c00387d511fa3374002803b0052000c00b802b00b6014c01b8059101e02d40aa804d0a4e0062014c7d511fa000c00282e30fee02c43fc401f890a0a22009c08d00aa007c009800a803f00d4007801f140a0014171867d0f6a1f3c3cc895f01e604041648515101e227c451815d0095007e002802b000616940148045003e09340288031032e00e405440358016003c5388a05000a0b8c33e87b50f9e1e644af87ab01e6145428b806a800f000c00282e3000e00d443b4013802621ca036c00315da094a009c67d0f9e257c28880130d4101ae02580fd03ea22ac4568d0914b5004e2428511000a0b8c33e8c0913721f3c1018427002500e654b803880d314cc19686b0800326b4000406784e60002032c163000100a6014800080c70374000405997b2000202bcbdf0001014e691800080a301bc000401f803e0002027c3150001012e0348b5a80931724000404798460002020c069191d00fe1128000807b2f3c000403b927a000201cc793000100de15d8000806701dc000402f84fa0002015c30d000100860bd8000803b05cc000401b82f20002001c08d0006) (ReplayFast.packedGroup 3 0x21e406c801a801b00140158003006e00fc02c804700be262a004c0070016195c00b8872800f004c0038091000a002c007867f0f9a1dfc00680090016000c33f87d70e06004c0038023001e1f5436887cf12be20e44078861114a228c3f98069002201743d38ab7016e0052004c023005600dc198803f00b2014c00c898b193e00746568d4303d20d5417b81290011003600285990fc2020c013803f00da00ac2cc80830fc2009c0198057007e008c078814f0376018c006804e803f07ec025401b9706075c00f8040800f001c02a4019804a008401e4001803616c400081070c2e00cc0244007800a001c32b82c9002f)) (q (ReplayFast.packedGroup 2 0xc00382a300020014032800d15c90016000800700260a8c0018047000a00ac01d802f15ca00fc5e88d4300cd000602a80070026000c00280010059001e005800f000e002400a80d90cfe1f543df87cf12be001417180110f4e29243158101003d005600b887a802319fc3e7895f0006001417188bd0ff2) (ReplayFast.packedGroup 0 0x43808d0026))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2440093 : (runProg 6 (evenMask 217) (s2440093,get4 s2440093 0) p2440093).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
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
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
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
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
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
  have Z686 := (m.sepC 14 (by decide))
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
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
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
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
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
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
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
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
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
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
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
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1694 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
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
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2312 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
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
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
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
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2728 := (m.upC 52 1 [53, 54, 60] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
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
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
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
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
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
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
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
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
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
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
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
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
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
  intro h32 h44 h48 h52 h58 h59 h61 h63 h112 h122 h125 h128 h191
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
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
  have u2 := (R (R Z3923 u48 48) u112 112)
  have u66 := (R (R Z3924 u48 48) u112 112)
  have u3 := (R (R Z3963 u48 48) u112 112)
  have u67 := (R (R Z3964 u48 48) u112 112)
  have u8 := (R (R Z3999 u48 48) u112 112)
  have u72 := (R (R Z4000 u48 48) u112 112)
  have u96 := (R (R (R Z4094 u32 32) u48 48) u112 112)
  have good : Claims4 f s2440093 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z4032,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u6 Z1076 6),Z1879,Z2770⟩,⟨⟨Z478,Z4123,Z478,Z478⟩,(R (R Z1320 u89 89) u122 122),(R (R Z2063 u72 72) u112 112),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩,⟨(R u6 Z653 6),Z1490,(R Z2301 u61 61),Z3433⟩,⟨(R Z895 u66 66),Z1721,(R (R Z2618 u52 52) u59 59),Z3718⟩⟩,⟨⟨⟨(R u70 Z277 70),Z4052,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u7 Z1129 7),(R u6 Z1920 6),Z2803⟩,⟨⟨Z516,(R (R Z4141 u48 48) u112 112),Z516,Z516⟩,(R (R Z1374 u89 89) u123 123),(R Z2142 u58 58),(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨(R u7 Z701 7),Z1532,Z2361,Z3517⟩,⟨Z933,Z1751,Z2678,Z3784⟩⟩,⟨⟨⟨(R u1 Z383 1),Z4073,(R u1 Z383 1),(R u1 Z383 1)⟩,(R u96 Z1194 96),Z1958,Z2829⟩,⟨⟨Z560,Z4160,Z560,Z560⟩,Z1405,(R (R Z2195 u44 44) u59 59),Z3319⟩,⟨(R u96 Z777 96),(R u96 Z1614 96),(R (R Z2431 u112 112) u127 127),Z3582⟩,⟨(R Z977 u52 52),Z1786,Z2695,Z3830⟩⟩,⟨⟨⟨(R Z443 u2 2),(R (R Z4105 u48 48) u112 112),(R Z443 u2 2),(R Z443 u2 2)⟩,(R u57 Z1235 57),(R u71 Z2002 71),(R u128 Z2887 128)⟩,⟨Z610,Z1421,Z2264,Z3376⟩,⟨Z863,(R u1 Z1655 1),(R (R Z2562 u52 52) u58 58),Z3653⟩,⟨(R Z1027 u5 5),Z1833,Z2729,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4037,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u70 Z1093 70),Z1889,Z2782⟩,⟨⟨Z490,Z4127,Z490,Z490⟩,Z1334,(R u57 Z2074 57),(R u128 Z3096 128)⟩,⟨(R u70 Z668 70),(R Z1502 u32 32),(R u125 Z2318 125),Z3445⟩,⟨Z902,Z1727,Z2627,Z3733⟩⟩,⟨⟨⟨(R u7 Z295 7),Z4057,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u71 Z1148 71),(R u6 Z1925 6),Z2807⟩,⟨⟨(R Z524 u67 67),(R (R Z4145 u48 48) u112 112),(R Z524 u67 67),(R Z524 u67 67)⟩,Z1379,Z2158,(R u128 (R u125 Z3186 125) 128)⟩,⟨(R u71 Z714 71),(R u63 Z1550 63),(R Z2379 u112 112),Z3546⟩,⟨(R Z945 u67 67),Z1763,Z2682,Z3801⟩⟩,⟨⟨⟨(R u65 Z405 65),Z4079,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1202,(R u7 Z1973 7),Z2838⟩,⟨Z569,Z1409,(R (R Z2217 u105 105) u123 123),Z3325⟩,⟨(R u1 Z804 1),(R u128 (R u96 Z1623 96) 128),(R u57 Z2493 57),Z3593⟩,⟨Z986,(R Z1797 u67 67),Z2699,Z3839⟩⟩,⟨⟨⟨Z451,Z4109,Z451,Z451⟩,Z1277,Z2014,(R u128 Z2900 128)⟩,⟨(R Z627 u69 69),Z1439,(R Z2271 u112 112),Z3384⟩,⟨Z872,(R (R Z1687 u105 105) u113 113),Z2579,Z3661⟩,⟨(R Z1053 u69 69),Z1837,Z2753,Z3881⟩⟩⟩,⟨⟨⟨⟨Z161,Z4041,Z161,Z161⟩,(R u70 Z1103 70),(R Z1900 u69 69),Z2786⟩,⟨⟨Z501,(R (R Z4132 u48 48) u112 112),Z501,Z501⟩,(R Z1348 u59 59),(R u57 Z2081 57),(R u125 (R u121 Z3137 121) 125)⟩,⟨(R u70 Z676 70),(R u96 Z1510 96),Z2335,Z3489⟩,⟨Z916,Z1736,(R (R Z2642 u113 113) u123 123),Z3756⟩⟩,⟨⟨⟨(R u71 Z313 71),Z4063,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u71 Z1155 71),(R u70 Z1941 70),(R u63 Z2814 63)⟩,⟨⟨(R Z550 u44 44),Z4150,(R Z550 u44 44),(R Z550 u44 44)⟩,Z1389,(R (R Z2167 u105 105) u122 122),(R (R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64) u191 191)⟩,⟨(R u71 Z726 71),(R u96 Z1561 96),(R u63 Z2396 63),Z3568⟩,⟨(R Z950 u67 67),Z1773,Z2686,Z3816⟩⟩,⟨⟨⟨Z425,Z4083,Z425,Z425⟩,(R u57 Z1220 57),(R u7 Z1978 7),(R Z2853 u127 127)⟩,⟨Z578,(R u96 Z1413 96),(R (R Z2222 u105 105) u123 123),Z3335⟩,⟨(R u65 Z830 65),(R u128 (R u96 Z1629 96) 128),(R u57 Z2502 57),Z3610⟩,⟨Z1001,Z1803,Z2706,Z3860⟩⟩,⟨⟨⟨Z459,Z4114,Z459,Z459⟩,(R Z1293 u58 58),(R (R Z2035 u8 8) u48 48),Z2908⟩,⟨Z633,(R Z1454 u61 61),Z2276,Z3390⟩,⟨Z878,Z1696,(R (R Z2588 u113 113) u122 122),Z3694⟩,⟨Z1057,Z1847,Z2757,Z4021⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z4045,(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,(R u7 Z1122 7),(R u6 Z1912 6),Z2796⟩,⟨⟨Z507,Z4136,Z507,Z507⟩,(R (R Z1370 u89 89) u123 123),Z2126,(R u125 (R u121 Z3150 121) 125)⟩,⟨(R u7 Z694 7),(R u96 Z1519 96),Z2346,Z3505⟩,⟨Z926,(R Z1744 u66 66),Z2674,Z3776⟩⟩,⟨⟨⟨(R u1 Z373 1),(R (R Z4069 u48 48) u112 112),(R u1 Z373 1),(R u1 Z373 1)⟩,Z1170,(R u70 Z1949 70),(R u63 Z2820 63)⟩,⟨⟨Z554,Z4155,Z554,Z554⟩,(R Z1400 u32 32),Z2183,(R u128 (R u96 Z3308 96) 128)⟩,⟨(R u71 Z732 71),(R u96 Z1566 96),(R Z2404 u48 48),Z3574⟩,⟨(R Z973 u52 52),Z1778,Z2690,Z3826⟩⟩,⟨⟨⟨Z434,Z4087,Z434,Z434⟩,(R u57 Z1229 57),(R u71 Z1994 71),Z2869⟩,⟨Z599,Z1417,Z2257,Z3351⟩,⟨Z854,(R u1 Z1644 1),Z2541,Z3641⟩,⟨Z1013,(R (R Z1825 u44 44) u52 52),(R Z2722 u61 61),Z3866⟩⟩,⟨⟨⟨(R Z468 u66 66),Z4118,(R Z468 u66 66),(R Z468 u66 66)⟩,Z1312,Z2049,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨(R u6 Z647 6),Z1481,Z2287,Z3417⟩,⟨Z886,Z1707,(R Z2593 u122 122),Z3710⟩,⟨(R u6 Z1069 6),Z1851,Z2762,Z4027⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z4033,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u6 Z1077 6),Z1880,Z2771⟩,⟨⟨Z480,(R (R Z4124 u48 48) u112 112),Z480,Z480⟩,(R Z1321 u122 122),(R u57 Z2067 57),(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59)⟩,⟨(R u70 Z661 70),Z1491,(R u125 Z2305 125),Z3437⟩,⟨(R Z896 u66 66),Z1722,(R (R Z2619 u52 52) u59 59),Z3719⟩⟩,⟨⟨⟨(R u70 Z278 70),Z4053,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u7 Z1130 7),(R u6 Z1921 6),Z2804⟩,⟨⟨Z519,(R (R Z4142 u48 48) u112 112),Z519,Z519⟩,Z1375,(R (R Z2143 u44 44) u58 58),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨(R u7 Z703 7),Z1534,Z2362,Z3519⟩,⟨Z937,Z1752,Z2679,Z3786⟩⟩,⟨⟨⟨(R u1 Z386 1),Z4074,(R u1 Z386 1),(R u1 Z386 1)⟩,Z1196,(R u7 Z1965 7),Z2833⟩,⟨⟨Z562,Z4162,Z562,Z562⟩,(R u96 Z1406 96),Z2203,Z3320⟩,⟨(R (R Z787 u72 72) u112 112),(R u128 (R u96 Z1617 96) 128),(R (R Z2432 u112 112) u127 127),Z3583⟩,⟨Z978,Z1789,Z2696,Z3833⟩⟩,⟨⟨⟨(R Z446 u2 2),Z4106,(R Z446 u2 2),(R Z446 u2 2)⟩,Z1269,(R u71 Z2003 71),Z2888⟩,⟨Z612,Z1428,Z2265,Z3378⟩,⟨(R Z866 u2 2),(R u65 Z1670 65),(R (R Z2563 u52 52) u58 58),Z3654⟩,⟨Z1032,Z1834,(R u125 Z2734 125),Z3876⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4038,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u70 Z1095 70),Z1890,Z2783⟩,⟨⟨(R Z495 u3 3),Z4128,(R Z495 u3 3),(R Z495 u3 3)⟩,(R Z1344 u59 59),(R u57 Z2076 57),Z3098⟩,⟨(R u70 Z670 70),(R Z1505 u32 32),(R Z2324 u105 105),Z3446⟩,⟨Z905,Z1730,Z2630,Z3735⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z4058,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,(R u71 Z1150 71),(R u70 Z1935 70),(R u63 Z2808 63)⟩,⟨⟨(R Z525 u67 67),Z4147,(R Z525 u67 67),(R Z525 u67 67)⟩,Z1383,Z2161,(R u63 Z3231 63)⟩,⟨(R u71 Z717 71),(R u63 Z1552 63),(R Z2381 u112 112),Z3563⟩,⟨(R Z947 u67 67),(R Z1768 u3 3),Z2683,Z3803⟩⟩,⟨⟨⟨(R (R Z417 u89 89) u105 105),Z4080,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,(R u96 Z1204 96),(R u7 Z1974 7),Z2839⟩,⟨Z574,Z1410,(R (R Z2219 u105 105) u123 123),Z3328⟩,⟨(R u1 Z811 1),(R u128 (R u96 Z1626 96) 128),(R u57 Z2496 57),Z3596⟩,⟨Z990,(R Z1798 u67 67),Z2700,Z3854⟩⟩,⟨⟨⟨Z453,Z4110,Z453,Z453⟩,Z1280,Z2017,Z2901⟩,⟨(R Z628 u69 69),(R Z1450 u61 61),(R Z2272 u112 112),Z3385⟩,⟨Z873,Z1693,Z2580,Z3663⟩,⟨(R Z1054 u69 69),Z1839,Z2754,Z4015⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),Z4042,(R (R (R Z162 u2 2) u3 3) u8 8),(R (R (R Z162 u2 2) u3 3) u8 8)⟩,Z1105,(R Z1901 u69 69),Z2790⟩,⟨⟨Z503,Z4133,Z503,Z503⟩,Z1353,(R u57 Z2083 57),(R u125 (R u121 Z3138 121) 125)⟩,⟨(R u70 Z677 70),Z1512,Z2336,Z3491⟩,⟨(R Z919 u3 3),(R Z1741 u66 66),(R Z2643 u113 113),Z3757⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z4065,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,(R u71 Z1156 71),(R u70 Z1944 70),(R u63 Z2815 63)⟩,⟨⟨(R Z551 u44 44),Z4151,(R Z551 u44 44),(R Z551 u44 44)⟩,Z1390,(R (R Z2168 u105 105) u122 122),(R (R (R u63 (R Z3236 u59 59) 63) u64 64) u191 191)⟩,⟨(R u71 Z727 71),(R u96 Z1562 96),(R u63 Z2398 63),Z3569⟩,⟨Z951,Z1774,Z2687,Z3817⟩⟩,⟨⟨⟨Z427,Z4084,Z427,Z427⟩,(R u57 Z1223 57),(R u71 Z1988 71),(R Z2854 u127 127)⟩,⟨Z579,(R u96 Z1414 96),Z2251,Z3337⟩,⟨(R (R Z840 u89 89) u113 113),(R u128 (R u96 Z1633 96) 128),(R u57 Z2503 57),Z3611⟩,⟨Z1002,(R Z1822 u52 52),Z2707,Z3861⟩⟩,⟨⟨⟨Z460,(R (R Z4115 u48 48) u112 112),Z460,Z460⟩,(R Z1294 u58 58),Z2038,(R u57 Z2926 57)⟩,⟨(R u6 Z638 6),(R u125 Z1469 125),Z2278,Z3412⟩,⟨Z880,Z1701,(R (R Z2589 u113 113) u122 122),Z3696⟩,⟨(R u6 Z1063 6),Z1848,Z2758,(R (R Z4024 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z4046,(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,(R u7 Z1124 7),(R u6 Z1914 6),Z2797⟩,⟨⟨Z510,Z4137,Z510,Z510⟩,(R (R Z1371 u89 89) u123 123),(R (R Z2138 u44 44) u58 58),(R (R u125 Z3155 125) u127 127)⟩,⟨(R u7 Z695 7),(R u96 Z1520 96),Z2348,Z3509⟩,⟨Z928,(R Z1745 u66 66),Z2675,Z3778⟩⟩,⟨⟨⟨(R u1 Z376 1),Z4070,(R u1 Z376 1),(R u1 Z376 1)⟩,Z1176,(R u70 Z1950 70),(R u63 Z2821 63)⟩,⟨⟨Z555,Z4156,Z555,Z555⟩,(R u96 Z1402 96),(R (R Z2191 u44 44) u59 59),(R u128 (R (R Z3311 u112 112) u127 127) 128)⟩,⟨Z735,Z1571,Z2419,Z3575⟩,⟨(R Z974 u52 52),Z1780,Z2692,Z3827⟩⟩,⟨⟨⟨Z437,Z4088,Z437,Z437⟩,(R u57 Z1231 57),(R u71 Z1997 71),(R (R Z2880 u52 52) u64 64)⟩,⟨(R Z602 u5 5),(R u96 Z1418 96),Z2258,Z3372⟩,⟨Z856,(R u1 Z1649 1),Z2547,Z3645⟩,⟨Z1019,Z1827,(R Z2724 u61 61),Z3868⟩⟩,⟨⟨⟨(R Z469 u66 66),Z4119,(R Z469 u66 66),(R Z469 u66 66)⟩,(R (R Z1317 u89 89) u122 122),(R (R Z2059 u72 72) u112 112),Z3052⟩,⟨(R u6 Z648 6),Z1486,(R Z2297 u61 61),Z3424⟩,⟨Z889,Z1710,Z2594,Z3712⟩,⟨(R u6 Z1071 6),Z1852,Z2764,Z4028⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z4034,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,(R u70 Z1089 70),Z1883,Z2776⟩,⟨⟨Z481,Z4125,Z481,Z481⟩,Z1322,(R u57 Z2070 57),(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64)⟩,⟨(R u70 Z664 70),Z1499,(R u125 Z2310 125),Z3441⟩,⟨Z898,Z1724,(R Z2620 u59 59),Z3721⟩⟩,⟨⟨⟨(R u70 Z279 70),(R (R Z4055 u48 48) u112 112),(R u70 Z279 70),(R u70 Z279 70)⟩,(R u71 Z1139 71),(R u6 Z1923 6),Z2805⟩,⟨⟨(R Z521 u67 67),(R (R Z4143 u48 48) u112 112),(R Z521 u67 67),(R Z521 u67 67)⟩,Z1377,Z2154,(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨(R u7 Z704 7),(R u63 Z1547 63),Z2372,Z3521⟩,⟨Z939,Z1754,Z2680,Z3787⟩⟩,⟨⟨⟨(R u65 Z396 65),Z4075,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u96 Z1198 96),(R u7 Z1967 7),Z2835⟩,⟨⟨Z564,Z4163,Z564,Z564⟩,(R u96 Z1407 96),Z2205,Z3321⟩,⟨(R u1 Z798 1),(R u128 (R u96 Z1620 96) 128),(R (R Z2433 u112 112) u127 127),Z3589⟩,⟨Z980,(R Z1794 u67 67),Z2697,Z3835⟩⟩,⟨⟨⟨Z448,Z4107,Z448,Z448⟩,Z1274,(R u71 Z2004 71),(R u128 Z2890 128)⟩,⟨Z613,Z1430,Z2269,Z3380⟩,⟨(R Z868 u2 2),(R u65 Z1673 65),(R (R Z2565 u52 52) u58 58),Z3656⟩,⟨Z1035,Z1835,(R u125 Z2735 125),Z3877⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z4039,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,(R u70 Z1100 70),Z1892,Z2784⟩,⟨⟨(R Z496 u3 3),Z4129,(R Z496 u3 3),(R Z496 u3 3)⟩,(R Z1345 u59 59),(R u57 Z2078 57),(R (R Z3102 u122 122) u123 123)⟩,⟨(R u70 Z673 70),(R u96 Z1508 96),Z2329,Z3470⟩,⟨Z907,Z1731,Z2639,Z3746⟩⟩,⟨⟨⟨(R u71 Z311 71),Z4059,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u71 Z1152 71),(R u70 Z1938 70),(R u63 Z2811 63)⟩,⟨⟨(R Z526 u67 67),Z4148,(R Z526 u67 67),(R Z526 u67 67)⟩,Z1384,(R (R Z2164 u105 105) u122 122),(R (R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64) u191 191)⟩,⟨(R u71 Z720 71),(R u63 Z1553 63),Z2382,Z3564⟩,⟨(R Z948 u67 67),(R Z1769 u3 3),Z2684,Z3805⟩⟩,⟨⟨⟨Z421,Z4081,Z421,Z421⟩,(R u96 Z1207 96),(R u7 Z1976 7),Z2844⟩,⟨Z576,Z1411,(R (R Z2220 u105 105) u123 123),Z3331⟩,⟨(R u65 Z821 65),(R u96 Z1627 96),(R u57 Z2497 57),Z3598⟩,⟨Z998,Z1799,Z2703,Z3858⟩⟩,⟨⟨⟨Z454,Z4111,Z454,Z454⟩,(R Z1291 u58 58),Z2023,(R u128 Z2903 128)⟩,⟨(R Z630 u69 69),(R Z1451 u61 61),(R Z2274 u112 112),Z3386⟩,⟨Z875,Z1694,Z2583,Z3670⟩,⟨(R Z1055 u69 69),Z1841,Z2755,Z4017⟩⟩⟩,⟨⟨⟨⟨Z187,Z4043,Z187,Z187⟩,Z1110,(R Z1902 u69 69),Z2791⟩,⟨⟨Z504,Z4134,Z504,Z504⟩,Z1356,Z2117,(R u125 (R u121 Z3148 121) 125)⟩,⟨(R u70 Z679 70),Z1513,Z2337,Z3495⟩,⟨(R Z921 u3 3),(R Z1742 u66 66),(R (R Z2644 u113 113) u123 123),Z3763⟩⟩,⟨⟨⟨Z368,Z4066,Z368,Z368⟩,Z1158,(R u70 Z1946 70),(R u63 Z2817 63)⟩,⟨⟨(R Z552 u44 44),Z4153,(R Z552 u44 44),(R Z552 u44 44)⟩,Z1391,Z2170,(R u128 (R u96 Z3303 96) 128)⟩,⟨(R u71 Z729 71),(R u96 Z1563 96),(R u63 Z2399 63),Z3570⟩,⟨Z953,Z1775,Z2688,Z3823⟩⟩,⟨⟨⟨Z431,Z4085,Z431,Z431⟩,(R u57 Z1225 57),(R u71 Z1991 71),(R Z2856 u127 127)⟩,⟨Z580,Z1415,Z2252,Z3339⟩,⟨Z845,(R u96 Z1634 96),(R u57 Z2505 57),Z3613⟩,⟨Z1003,(R (R Z1823 u44 44) u52 52),Z2713,Z3862⟩⟩,⟨⟨⟨Z463,Z4116,Z463,Z463⟩,(R Z1295 u58 58),Z2040,(R u57 Z2927 57)⟩,⟨(R u6 Z641 6),(R u125 Z1470 125),Z2280,Z3413⟩,⟨Z882,Z1704,(R (R Z2591 u113 113) u122 122),Z3707⟩,⟨(R u6 Z1065 6),Z1849,Z2760,Z4025⟩⟩⟩,⟨⟨⟨⟨(R u6 Z261 6),Z4048,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u7 Z1126 7),(R u6 Z1915 6),Z2800⟩,⟨⟨Z512,Z4138,Z512,Z512⟩,(R (R Z1372 u89 89) u123 123),(R (R Z2140 u44 44) u58 58),Z3158⟩,⟨(R u7 Z697 7),Z1525,(R Z2351 u48 48),Z3510⟩,⟨Z929,Z1746,Z2676,Z3780⟩⟩,⟨⟨⟨(R u1 Z377 1),Z4071,(R u1 Z377 1),(R u1 Z377 1)⟩,(R (R Z1184 u8 8) u32 32),(R u70 Z1951 70),(R u63 Z2823 63)⟩,⟨⟨Z557,Z4158,Z557,Z557⟩,Z1403,(R (R Z2193 u44 44) u59 59),Z3317⟩,⟨(R (R (R Z763 u8 8) u32 32) u48 48),Z1572,Z2421,Z3577⟩,⟨(R Z975 u52 52),Z1783,Z2693,Z3828⟩⟩,⟨⟨⟨Z440,Z4103,Z440,Z440⟩,(R u57 Z1232 57),(R u71 Z1999 71),(R (R Z2881 u52 52) u64 64)⟩,⟨Z607,(R u96 Z1419 96),Z2259,Z3373⟩,⟨Z858,(R u1 Z1650 1),Z2548,Z3651⟩,⟨Z1022,Z1828,(R Z2726 u61 61),Z3873⟩⟩,⟨⟨⟨Z474,Z4120,Z474,Z474⟩,(R (R Z1318 u89 89) u122 122),(R (R Z2061 u72 72) u112 112),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩,⟨(R u6 Z650 6),Z1487,(R Z2299 u61 61),Z3425⟩,⟨(R Z892 u66 66),(R Z1716 u2 2),(R (R Z2615 u52 52) u59 59),Z3713⟩,⟨(R u6 Z1073 6),(R Z1874 u5 5),Z2767,Z4029⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z4036,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u70 Z1091 70),Z1884,Z2780⟩,⟨⟨Z484,Z4126,Z484,Z484⟩,Z1327,(R u57 Z2072 57),(R u128 Z3095 128)⟩,⟨(R u70 Z667 70),Z1500,(R u125 Z2312 125),Z3443⟩,⟨Z900,Z1725,Z2626,Z3722⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z4056,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,(R u71 Z1144 71),(R u6 Z1924 6),Z2806⟩,⟨⟨(R Z522 u67 67),(R (R Z4144 u48 48) u112 112),(R Z522 u67 67),(R Z522 u67 67)⟩,Z1378,Z2156,(R (R Z3183 u58 58) u61 61)⟩,⟨(R u7 Z706 7),(R u63 Z1549 63),Z2374,Z3524⟩,⟨Z942,Z1760,Z2681,Z3789⟩⟩,⟨⟨⟨(R u65 Z399 65),Z4078,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u96 Z1200 96),(R u7 Z1968 7),Z2836⟩,⟨⟨Z566,Z4165,Z566,Z566⟩,(R u96 Z1408 96),Z2214,Z3323⟩,⟨(R u1 Z802 1),(R u128 (R u96 Z1622 96) 128),(R u57 Z2490 57),Z3591⟩,⟨Z981,(R Z1795 u67 67),Z2698,Z3837⟩⟩,⟨⟨⟨Z450,Z4108,Z450,Z450⟩,Z1275,Z2005,(R u128 Z2896 128)⟩,⟨Z619,Z1431,(R Z2270 u112 112),Z3382⟩,⟨(R Z870 u2 2),(R u65 Z1679 65),(R (R Z2567 u52 52) u58 58),Z3658⟩,⟨(R Z1051 u69 69),Z1836,(R Z2749 u113 113),Z3879⟩⟩⟩,⟨⟨⟨⟨Z141,(R (R Z4040 u48 48) u112 112),Z141,Z141⟩,(R u70 Z1102 70),Z1895,Z2785⟩,⟨⟨(R Z500 u3 3),Z4130,(R Z500 u3 3),(R Z500 u3 3)⟩,(R Z1346 u59 59),(R u57 Z2080 57),(R u125 (R u121 Z3136 121) 125)⟩,⟨(R u70 Z674 70),(R u96 Z1509 96),Z2334,Z3472⟩,⟨Z913,Z1733,(R (R Z2641 u113 113) u123 123),Z3749⟩⟩,⟨⟨⟨(R u71 Z312 71),Z4060,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u71 Z1153 71),(R u70 Z1940 70),Z2812⟩,⟨⟨Z527,Z4149,Z527,Z527⟩,Z1385,(R (R Z2166 u105 105) u122 122),(R (R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64) u191 191)⟩,⟨(R u71 Z723 71),(R Z1555 u32 32),(R u63 Z2394 63),Z3566⟩,⟨(R Z949 u67 67),(R Z1772 u3 3),Z2685,Z3806⟩⟩,⟨⟨⟨Z424,(R (R Z4082 u48 48) u112 112),Z424,Z424⟩,(R Z1212 u72 72),(R u7 Z1977 7),Z2845⟩,⟨Z577,(R u96 Z1412 96),(R Z2221 u123 123),Z3333⟩,⟨(R u65 Z824 65),(R u128 (R u96 Z1628 96) 128),(R u57 Z2499 57),Z3602⟩,⟨Z999,Z1800,Z2704,Z3859⟩⟩,⟨⟨⟨Z457,Z4113,Z457,Z457⟩,(R Z1292 u58 58),(R (R Z2033 u8 8) u48 48),Z2904⟩,⟨(R Z631 u69 69),(R Z1453 u61 61),(R Z2275 u112 112),Z3388⟩,⟨Z876,Z1695,Z2586,Z3689⟩,⟨(R Z1056 u69 69),Z1846,Z2756,Z4018⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z4044,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,(R u7 Z1118 7),Z1905,Z2792⟩,⟨⟨Z506,Z4135,Z506,Z506⟩,Z1365,Z2124,(R u125 (R u121 Z3149 121) 125)⟩,⟨Z686,(R u96 Z1518 96),Z2339,Z3501⟩,⟨Z925,(R Z1743 u66 66),(R (R Z2646 u113 113) u123 123),Z3775⟩⟩,⟨⟨⟨(R u1 Z370 1),Z4067,(R u1 Z370 1),(R u1 Z370 1)⟩,Z1163,(R u70 Z1947 70),Z2819⟩,⟨⟨(R Z553 u44 44),Z4154,(R Z553 u44 44),(R Z553 u44 44)⟩,Z1395,Z2181,(R u128 (R u96 Z3305 96) 128)⟩,⟨(R u71 Z730 71),(R u96 Z1565 96),(R u63 Z2401 63),Z3572⟩,⟨Z962,Z1777,Z2689,Z3824⟩⟩,⟨⟨⟨Z433,Z4086,Z433,Z433⟩,(R u57 Z1226 57),(R u71 Z1993 71),Z2859⟩,⟨Z596,Z1416,Z2253,Z3341⟩,⟨Z847,Z1640,(R u57 Z2506 57),Z3620⟩,⟨Z1004,(R (R Z1824 u44 44) u52 52),(R Z2721 u61 61),Z3863⟩⟩,⟨⟨⟨Z466,Z4117,Z466,Z466⟩,Z1307,Z2043,(R u57 Z2928 57)⟩,⟨(R u6 Z642 6),(R Z1475 u89 89),Z2283,Z3415⟩,⟨Z884,Z1705,(R (R Z2592 u113 113) u122 122),Z3708⟩,⟨(R u6 Z1067 6),Z1850,Z2761,Z4026⟩⟩⟩,⟨⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z4049,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,(R u7 Z1127 7),(R u6 Z1918 6),Z2801⟩,⟨⟨Z513,(R (R Z4140 u48 48) u112 112),Z513,Z513⟩,(R Z1373 u123 123),(R (R Z2141 u44 44) u58 58),Z3178⟩,⟨(R u7 Z700 7),Z1526,Z2360,Z3512⟩,⟨Z931,Z1749,Z2677,Z3782⟩⟩,⟨⟨⟨(R u1 Z379 1),Z4072,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u96 Z1191 96),Z1952,(R u63 Z2824 63)⟩,⟨⟨Z558,Z4159,Z558,Z558⟩,Z1404,(R (R Z2194 u44 44) u59 59),Z3318⟩,⟨(R u96 Z771 96),(R Z1586 u127 127),(R (R Z2429 u112 112) u127 127),Z3578⟩,⟨(R Z976 u52 52),Z1784,Z2694,Z3829⟩⟩,⟨⟨⟨(R Z442 u2 2),Z4104,(R Z442 u2 2),(R Z442 u2 2)⟩,(R u57 Z1234 57),(R u71 Z2000 71),(R (R Z2885 u52 52) u64 64)⟩,⟨Z609,(R u96 Z1420 96),Z2263,Z3375⟩,⟨Z860,(R u1 Z1653 1),Z2551,Z3652⟩,⟨(R Z1025 u5 5),Z1830,(R u125 Z2728 125),Z3874⟩⟩,⟨⟨⟨Z477,Z4121,Z477,Z477⟩,(R (R Z1319 u89 89) u122 122),(R (R Z2062 u72 72) u112 112),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩,⟨(R u6 Z651 6),Z1488,(R Z2300 u61 61),Z3427⟩,⟨(R Z894 u66 66),Z1720,(R (R Z2616 u52 52) u59 59),Z3716⟩,⟨(R u6 Z1074 6),(R Z1875 u5 5),Z2768,Z4030⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2440093 ok2440093)
