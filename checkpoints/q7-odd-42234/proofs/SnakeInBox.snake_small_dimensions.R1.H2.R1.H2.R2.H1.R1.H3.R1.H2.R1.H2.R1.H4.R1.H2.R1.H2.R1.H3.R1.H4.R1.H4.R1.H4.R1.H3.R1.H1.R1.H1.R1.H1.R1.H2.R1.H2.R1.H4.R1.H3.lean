import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1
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
private def s2471399 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 141304224522429) (lf 155653) (lf 155653)) (node (lf 55528894341157) (lf 123159664394326) (lf 55528894341157) (lf 55528894341157)) (lf 6644359235) (lf 139103322218715)) (node (node (lf 1433745) (lf 3195205) (lf 1433745) (lf 1433745)) (lf 8560118009301034123428) (lf 468414498119122952) (lf 141302345441489)) (node (node (lf 118207768879251) (lf 11274616839) (lf 118207768879251) (lf 118207768879251)) (lf 7583703081) (lf 14966972615) (lf 66528037642313)) (node (node (lf 10805813397) (lf 119856968712216) (lf 10805813397) (lf 10805813397)) (lf 136901614182553) (lf 122060287959190) (lf 61030076833839))) (node (node (node (lf 1089541) (lf 3293443) (lf 1089541) (lf 1089541)) (node (lf 8412526040113556504708) (lf 128657893703776) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 97926681079912863791333380) (lf 1826911)) (node (node (lf 1450129) (lf 3309933) (lf 1450129) (lf 1450129)) (lf 129204361715875) (lf 8560262142083443769540) (lf 7181459491)) (node (node (lf 252215324504653832) (lf 15301640199) (lf 252215324504653832) (lf 252215324504653832)) (lf 31339638579221) (lf 123709085573321) (lf 132506789388457)) (node (node (lf 12819112095) (lf 126455112319016) (lf 12819112095) (lf 12819112095)) (lf 8389107771) (lf 123709622493337) (lf 1974385))) (node (node (node (lf 1368199) (lf 3178773) (lf 1368199) (lf 1368199)) (node (lf 15503581351) (lf 136355548954736) (lf 15503581351) (lf 15503581351)) (lf 43435608825923) (lf 123710025195727)) (node (node (lf 84672462880915) (lf 12080021509) (lf 84672462880915) (lf 84672462880915)) (lf 11611234469) (lf 1053955576194228418) (lf 57731273252903)) (node (node (lf 7969822190145161560200) (lf 12080021521) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 103366241058964) (lf 6107586627) (lf 7181459531)) (node (node (lf 6509830169) (lf 138550545711156) (lf 6509830169) (lf 6509830169)) (lf 139100906021021) (lf 51133398278171) (lf 811059))) (node (node (node (lf 1679505) (lf 3162407) (lf 1679505) (lf 1679505)) (lf 97318121824421) (lf 118211393151171) (lf 436900847076114464)) (node (node (lf 117108525670547) (lf 15435874309) (lf 117108525670547) (lf 117108525670547)) (lf 11879702695) (lf 14832738501) (lf 62129454243941)) (node (node (lf 120409073868947) (lf 15435874321) (lf 120409073868947) (lf 120409073868947)) (lf 66524279119913) (lf 120960776315076) (lf 7584129069)) (node (node (lf 3422871587) (lf 125357748158536) (lf 3422871587) (lf 3422871587)) (lf 12819325103) (lf 53332555816989) (lf 136904768684216)))) (node (node (node (node (lf 548899) (lf 141304224686305) (lf 548899) (lf 548899)) (node (lf 99517145063587) (lf 131955757547606) (lf 99517145063587) (lf 99517145063587)) (lf 13624713411) (lf 121510733455517)) (node (node (lf 1695879) (lf 3211591) (lf 1695879) (lf 1695879)) (lf 8560118009301034107016) (lf 119310502125765) (lf 9445746397716005191840)) (node (node (lf 10671546515) (lf 12482723847) (lf 10671546515) (lf 10671546515)) (lf 132503030833321) (lf 1712209) (lf 132506789404901)) (node (node (lf 14832345237) (lf 128653061865496) (lf 14832345237) (lf 14832345237)) (lf 32439015923739) (lf 123709622509781) (lf 7449927727))) (node (node (node (lf 565253) (lf 3326217) (lf 565253) (lf 565253)) (node (lf 56628003282983) (lf 126459138850916) (lf 56628003282983) (lf 56628003282983)) (lf 125907840311491) (lf 6510338135)) (node (node (lf 1812111379) (lf 3187075) (lf 1812111379) (lf 1812111379)) (lf 1053944578930204834) (lf 8560262142083443769480) (lf 55531981545509)) (node (node (lf 119307280507029) (lf 15704342535) (lf 119307280507029) (lf 119307280507029)) (lf 270246767524986916) (lf 132506252353741) (lf 136905372803273)) (node (node (lf 14966579355) (lf 138549740404776) (lf 14966579355) (lf 14966579355)) (lf 68723570860077) (lf 136904298930377) (lf 132507192074449))) (node (node (node (lf 79791760533807327459983364) (lf 3326229) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 31338833174565) (lf 56630151028807) (lf 122610245099727)) (node (node (lf 46732801122323) (lf 13422362629) (lf 46732801122323) (lf 46732801122323)) (lf 12684992677) (lf 5167996997) (lf 495453140528185382)) (node (node (lf 50031738724379) (lf 13422362641) (lf 50031738724379) (lf 50031738724379)) (lf 12416508055) (lf 51132995625029) (lf 130857655943338)) (node (node (lf 123705863954585) (lf 119859250413626) (lf 123705863954585) (lf 123705863954585)) (lf 1135011022429913260) (lf 423388948615282714) (lf 991336))) (node (node (node (lf 1417373) (lf 3162411) (lf 1417373) (lf 1417373)) (lf 101716705222823) (lf 7896134315035445444742) (lf 123710025212113)) (node (node (lf 117110136316053) (lf 16107044869) (lf 117110136316053) (lf 117110136316053)) (lf 12819226795) (lf 5436465223) (lf 66528037642343)) (node (node (lf 2214830107) (lf 16107044881) (lf 2214830107) (lf 2214830107)) (lf 8120639513) (lf 990910679573102740) (lf 8389435437)) (node (node (lf 11208532131) (lf 136352864600136) (lf 11208532131) (lf 11208532131)) (lf 4094042145) (lf 68725718605901) (lf 2072795)))) (node (node (node (node (lf 1597573) (lf 141304157569248) (lf 1597573) (lf 1597573)) (node (lf 125906229436579) (lf 125358956118106) (lf 125906229436579) (lf 125906229436579)) (lf 46734143692867) (lf 139103322218701)) (node (node (lf 927837191354318982) (lf 3342667) (lf 927837191354318982) (lf 927837191354318982)) (lf 58827831877675) (lf 114912455614601) (lf 6913040483)) (node (node (lf 7895918115861830975622) (lf 14227767303) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 3959857203) (lf 53331750395977) (lf 136905372803303)) (node (node (lf 2214846491) (lf 98967321215016) (lf 2214846491) (lf 2214846491)) (lf 270248416591036442) (lf 123709622509769) (lf 132507192058063))) (node (node (node (lf 1613957) (lf 3260685) (lf 1613957) (lf 1613957)) (node (lf 96218610196643) (lf 138553766936676) (lf 96218610196643) (lf 96218610196643)) (lf 125908377215173) (lf 52232909938767)) (node (node (lf 3422740499) (lf 1089543) (lf 3422740499) (lf 3422740499)) (lf 368683) (lf 50033081278531) (lf 468429893160960036)) (node (node (lf 119309428007061) (lf 16643981319) (lf 119309428007061) (lf 119309428007061)) (lf 270246767524872212) (lf 8855446076609906966672) (lf 9150666052579048063176)) (node (node (lf 8191210140627843104918) (lf 117659824472116) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 8389107765) (lf 9150593986187843240136) (lf 141303419314353))) (node (node (node (lf 7379382255801213173892) (lf 3162395) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 57727649128485) (lf 56630687948871) (lf 1008928926708908190)) (node (node (lf 46732801187861) (lf 14362001413) (lf 46732801187861) (lf 46732801187861)) (lf 3288719399) (lf 663629) (lf 128108608413863)) (node (node (lf 50031738707987) (lf 14362001425) (lf 50031738707987) (lf 50031738707987)) (lf 12349390998) (lf 50583239802900) (lf 7584178221)) (node (node (lf 1008894837821472912) (lf 128655343566906) (lf 1008894837821472912) (lf 1008894837821472912)) (lf 1564735) (lf 14967087323) (lf 8121024568))) (node (node (node (lf 253969) (lf 3260721) (lf 253969) (lf 253969)) (lf 128104447402121) (lf 1646665) (lf 123710025179297)) (node (node (lf 7822230220957683957892) (lf 16912449541) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 16040583343) (lf 6375989319) (lf 66527500754985)) (node (node (lf 4093878293) (lf 16912449553) (lf 4093878293) (lf 4093878293)) (lf 12416622745) (lf 51682885648406) (lf 1957999)) (node (node (lf 1351717) (lf 123159530176596) (lf 1351717) (lf 1351717)) (lf 34088887386144) (lf 53332555767837) (lf 1794235)))) (node (node (node (node (lf 1335443) (lf 3195139) (lf 1335443) (lf 1335443)) (node (lf 125906229502117) (lf 136354072559706) (lf 125906229502117) (lf 125906229502117)) (lf 55530505183301) (lf 8265136760400524181660)) (node (node (lf 401425) (lf 3162451) (lf 401425) (lf 401425)) (lf 96218878664867) (lf 128107132035269) (lf 7181492323)) (node (node (lf 31338296188951) (lf 14630469639) (lf 31338296188951) (lf 31338296188951)) (lf 3959840787) (lf 101553310987325458780586000) (lf 136904835915945)) (node (node (lf 6375596059) (lf 117659019165736) (lf 6375596059) (lf 6375596059)) (lf 1548349) (lf 119311441666201) (lf 1080995317913796814))) (node (node (node (lf 319495) (lf 3211535) (lf 319495) (lf 319495)) (node (lf 15503532199) (lf 138553901154406) (lf 15503532199) (lf 15503532199)) (lf 8412670170696942895236) (lf 6376087583)) (node (node (lf 3025491222364862709779) (lf 10200743941) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 4094009381) (lf 12175328513094859710530) (lf 127558718357668)) (node (node (lf 7969714099905612644488) (lf 10200743953) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 103915996881045) (lf 5704933395) (lf 9150666052578913616040)) (node (node (lf 53328528793625) (lf 126455917625396) (lf 53328528793625) (lf 53328528793625)) (lf 103916399665325) (lf 9150593986187843141784) (lf 1153054011731607728))) (node (node (node (lf 630801) (lf 3211553) (lf 630801) (lf 630801)) (lf 3837138962656239321096) (lf 127007083520195) (lf 53332690051105)) (node (node (lf 86321931657363) (lf 15033171973) (lf 86321931657363) (lf 86321931657363)) (lf 4228243495) (lf 13758980293) (lf 127558852591782)) (node (node (lf 120407194837147) (lf 15033171985) (lf 120407194837147) (lf 120407194837147)) (lf 3825639465) (lf 121510599237829) (lf 8389484621)) (node (node (lf 2885984291) (lf 116561655005256) (lf 2885984291) (lf 2885984291)) (lf 516143) (lf 1810525) (lf 136904835801273))) (node (node (node (lf 647199) (lf 3178809) (lf 647199) (lf 647199)) (lf 128104447385737) (lf 44535120453641) (lf 123709890961617)) (node (node (lf 47830836371475) (lf 1105937) (lf 47830836371475) (lf 47830836371475)) (lf 62125695688745) (lf 16040730831) (lf 62129454227497)) (node (node (lf 10805813403) (lf 102264782405656) (lf 10805813403) (lf 10805813403)) (lf 16711622809) (lf 122610110881991) (lf 62129856897071)) (node (node (lf 55528894275619) (lf 131955623329876) (lf 55528894275619) (lf 55528894275619)) (lf 4765294659) (lf 68725718556701) (lf 8389361724))))) (node (node (node (node (node (lf 286727) (lf 140754468700348) (lf 286727) (lf 286727)) (node (lf 88253503491431971867082756) (lf 125358687682646) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 6644392003) (lf 123709890977949)) (node (node (lf 1695889) (lf 3227973) (lf 1695889) (lf 1695889)) (lf 8560081976655523119240) (lf 468418346611163144) (lf 123709622460577)) (node (node (lf 10671562903) (lf 11275395112) (lf 10671562903) (lf 10671562903)) (lf 91882494582086001678942224) (lf 16040714439) (lf 66528037642281)) (node (node (lf 12684894365) (lf 123155503644696) (lf 12684894365) (lf 12684894365)) (lf 1116994424494424216) (lf 118761685827734) (lf 7449960527))) (node (node (node (lf 73733) (lf 3326211) (lf 73733) (lf 73733)) (node (lf 8412526040113757855876) (lf 131956428636256) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 117111478853827) (lf 53332690034775)) (node (node (lf 1712273) (lf 3342701) (lf 1712273) (lf 1712273)) (lf 837765199746654370) (lf 7969930299079227113608) (lf 1876069)) (node (node (lf 252219172996694024) (lf 15301927012) (lf 252219172996694024) (lf 252219172996694024)) (lf 33538661834789) (lf 132505178595529) (lf 136904835899593)) (node (node (lf 14966595743) (lf 128654135607336) (lf 14966595743) (lf 14966595743)) (lf 33539064504365) (lf 136903762026697) (lf 7584161841))) (node (node (node (lf 1630343) (lf 3227925) (lf 1630343) (lf 1630343)) (node (lf 8486285992611741450374) (lf 138554572243056) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 47833655337027) (lf 123710025195679)) (node (node (lf 1220629) (lf 12080685108) (lf 1220629) (lf 1220629)) (lf 12684992683) (lf 1053962173398221003) (lf 495453140528414790)) (node (node (lf 1269787) (lf 12080783412) (lf 1269787) (lf 1269787)) (lf 846777897163456660) (lf 6107586579) (lf 7181459499)) (node (node (lf 87046200935750735069642768) (lf 109963645616186) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 139100905971885) (lf 51133398212635) (lf 679987))) (node (node (node (lf 1286277) (lf 3211559) (lf 1286277) (lf 1286277)) (lf 101716168335525) (lf 127007486173379) (lf 53332622835744)) (node (node (lf 117110136283283) (lf 15436128358) (lf 117110136283283) (lf 117110136283283)) (lf 12819243183) (lf 990906280989769924) (lf 66527500755045)) (node (node (lf 837756402579759250) (lf 15436226662) (lf 837756402579759250) (lf 837756402579759250)) (lf 66524279119897) (lf 120960776315028) (lf 8389533773)) (node (node (lf 3422904355) (lf 126457259802696) (lf 3422904355) (lf 3422904355)) (lf 12819325087) (lf 51133398294605) (lf 1153058409375531192)))) (node (node (node (node (lf 9518817198302440767492) (lf 141303956250849) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 125905424130211) (lf 136353804124246) (lf 125905424130211) (lf 125905424130211)) (lf 13624729795) (lf 123709890928845)) (node (node (lf 1433759) (lf 3342663) (lf 1433759) (lf 1433759)) (lf 1400875) (lf 128106595147973) (lf 9445746397716005126304)) (node (node (lf 118208171532435) (lf 12483354682) (lf 118208171532435) (lf 118208171532435)) (lf 797232803100295312) (lf 53331750412361) (lf 136904835916005)) (node (node (lf 14832607389) (lf 131951596797976) (lf 14832607389) (lf 14832607389)) (lf 279256166205636650) (lf 119311441764553) (lf 132507192090855))) (node (node (node (lf 1122437) (lf 3178765) (lf 1122437) (lf 1122437)) (node (lf 56628003266595) (lf 128658162139236) (lf 56628003266595) (lf 56628003266595)) (lf 125908377182403) (lf 53332690001951)) (node (node (lf 3422724115) (lf 3219847) (lf 3422724115) (lf 3422724115)) (lf 1053944579064422562) (lf 8560262142083443753096) (lf 7047258149)) (node (node (lf 119307817394327) (lf 15704580202) (lf 119307817394327) (lf 119307817394327)) (lf 270246767524986900) (lf 132506252353737) (lf 136905372803241)) (node (node (lf 12819095703) (lf 102266661453876) (lf 12819095703) (lf 12819095703)) (lf 68723570860061) (lf 123709622395033) (lf 132507192074417))) (node (node (node (lf 79791760605864921497911300) (lf 3162391) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 57727649128487) (lf 56630687899719) (lf 122610245099679)) (node (node (lf 29139004497941) (lf 13422862408) (lf 29139004497941) (lf 29139004497941)) (lf 846773498580123812) (lf 630859) (lf 495452590436827174)) (node (node (lf 32437673615379) (lf 13422960712) (lf 32437673615379) (lf 32437673615379)) (lf 12819161239) (lf 51132995624981) (lf 7584178277)) (node (node (lf 123705863938201) (lf 123157785346106) (lf 123705863938201) (lf 123705863938201)) (lf 1135011022429913244) (lf 423388948615217178) (lf 8121024568))) (node (node (node (lf 1679517) (lf 3244331) (lf 1679517) (lf 1679517)) (lf 97318121824393) (lf 8486430125394151096454) (lf 141302345490653)) (node (node (lf 117110136348821) (lf 16107217008) (lf 117110136348821) (lf 117110136348821)) (lf 16040452267) (lf 6376005711) (lf 62129454243913)) (node (node (lf 1946378261) (lf 16107315312) (lf 1946378261) (lf 1946378261)) (lf 66524279021593) (lf 1761367) (lf 13429734147099646853164)) (node (node (lf 11476967587) (lf 138551887888456) (lf 11476967587) (lf 11476967587)) (lf 279256166004293664) (lf 68725718605853) (lf 2072763)))) (node (node (node (node (lf 1204359) (lf 141303889133792) (lf 1204359) (lf 1204359)) (node (lf 99517413531813) (lf 126458467762266) (lf 99517413531813) (lf 99517413531813)) (lf 55530236715075) (lf 139103322218653)) (node (node (lf 1187857) (lf 3178833) (lf 1187857) (lf 1187857)) (lf 58827831894059) (lf 119310502125705) (lf 7181475939)) (node (node (lf 1253401) (lf 14228185172) (lf 1253401) (lf 1253401)) (lf 3557187619) (lf 62127843418185) (lf 132506789404873)) (node (node (lf 2214846487) (lf 102265856147496) (lf 2214846487) (lf 2214846487)) (lf 279255615845777434) (lf 136904298930391) (lf 132507192058031))) (node (node (node (lf 1105927) (lf 3293453) (lf 1105927) (lf 1105927)) (node (lf 11342766243) (lf 128658296356966) (lf 11342766243) (lf 11342766243)) (lf 125908377247941) (lf 6376087639)) (node (node (lf 5570224147) (lf 1187845) (lf 5570224147) (lf 5570224147)) (lf 3288703013) (lf 58829979639883) (lf 128108474179749)) (node (node (lf 101715631349897) (lf 16644104312) (lf 101715631349897) (lf 101715631349897)) (lf 103916265447589) (lf 5839167571) (lf 8855486620552901755048)) (node (node (lf 1318945) (lf 119858847760436) (lf 1318945) (lf 1318945)) (lf 8389107741) (lf 8265118743802991411352) (lf 1153054011731804368))) (node (node (node (lf 7379454313395251101828) (lf 3195163) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 57727649128457) (lf 98530627489893313900199942) (lf 1008928926440472734)) (node (node (lf 83417800140907063963435012) (lf 14362386518) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 4228259887) (lf 630853) (lf 131407143297191)) (node (node (lf 10404224882845128286226) (lf 14362484822) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 104465954029718) (lf 46734747664404) (lf 8389484645)) (node (node (lf 1008894837687255184) (lf 131953878499386) (lf 1008894837687255184) (lf 1008894837687255184)) (lf 4228341807) (lf 14967070923) (lf 141303956185305))) (node (node (node (lf 385041) (lf 3309873) (lf 385041) (lf 385041)) (lf 101716705222821) (lf 44535120453701) (lf 141302345490641)) (node (node (lf 1237015) (lf 16912523388) (lf 1237015) (lf 1237015)) (lf 8781505959783715651750) (lf 14027448523) (lf 57731273269289)) (node (node (lf 6241361941) (lf 16912621692) (lf 6241361941) (lf 6241361941)) (lf 16711622837) (lf 47834259308566) (lf 62129856929895)) (node (node (lf 24741763391523) (lf 125358553464916) (lf 24741763391523) (lf 24741763391523)) (lf 34088618950688) (lf 68725987057741) (lf 138554170359994)))) (node (node (node (node (lf 1597587) (lf 3219847) (lf 1597587) (lf 1597587)) (node (lf 6641602578041397330052) (lf 138553095848026) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 55531042054213) (lf 9298167940976811278492)) (node (node (lf 663569) (lf 3277149) (lf 663569) (lf 663569)) (lf 102815948431523) (lf 128107668906181) (lf 6913024067)) (node (node (lf 2066179465188917542920) (lf 14630838362) (lf 2066179465188917542920) (lf 2066179465188917542920)) (lf 11289668610479358230546) (lf 101553901283135817486237712) (lf 128108608430249)) (node (node (lf 3468267126628559306774) (lf 119858042454056) (lf 3468267126628559306774) (lf 3468267126628559306774)) (lf 4094124085) (lf 136903762043033) (lf 1080995317913796782))) (node (node (node (lf 581639) (lf 3244303) (lf 581639) (lf 581639)) (node (lf 11745419427) (lf 131957099724906) (lf 11745419427) (lf 11745419427)) (lf 8412670172895966150788) (lf 6376054863)) (node (node (lf 10134659219) (lf 10201636888) (lf 10134659219) (lf 10134659219)) (lf 368677) (lf 120410282221763) (lf 15369535652)) (node (node (lf 7969822190145161576596) (lf 10201735192) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 103366442524836) (lf 6107619411) (lf 1925227)) (node (node (lf 6509830175) (lf 128654940913716) (lf 6509830175) (lf 6509830175)) (lf 103916399665309) (lf 9150593986187708924056) (lf 9445818464106941382832))) (node (node (node (lf 9887797121271134814212) (lf 3277089) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 3837174991453258285064) (lf 118211393167559) (lf 53332689952801)) (node (node (lf 99516071190675) (lf 15033475168) (lf 99516071190675) (lf 99516071190675)) (lf 7449468967) (lf 14832738507) (lf 1071984270166769830)) (node (node (lf 120407060603027) (lf 15033573472) (lf 120407060603027) (lf 120407060603027)) (lf 3825639449) (lf 121510599237781) (lf 8389484589)) (node (node (lf 3422855203) (lf 117661166649416) (lf 3422855203) (lf 3422855203)) (lf 516127) (lf 53332555817045) (lf 140754200363224))) (node (node (node (lf 647215) (lf 3277117) (lf 647215) (lf 647215)) (lf 101716705222793) (lf 57729796874309) (lf 141302345474265)) (node (node (lf 10256524826167014998022) (lf 1187975) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 7583703087) (lf 13893198023) (lf 66527500738633)) (node (node (lf 10537361557) (lf 109961363914776) (lf 10537361557) (lf 10537361557)) (lf 101716973658265) (lf 122610110881943) (lf 7584211023)) (node (node (lf 29140078370853) (lf 136353669906516) (lf 29140078370853) (lf 29140078370853)) (lf 5033730115) (lf 105180088500219139439820828) (lf 17249050845))))) (node (node (node (node (node (lf 286739) (lf 141304224751857) (lf 286739) (lf 286739)) (node (lf 88255274378863047984037892) (lf 126458199326806) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 3615931174303144902723) (lf 121510733455565)) (node (node (lf 1302663) (lf 3342661) (lf 1302663) (lf 1302663)) (lf 8560118005452542083208) (lf 468418346611146760) (lf 9445746397716005191888)) (node (node (lf 118208171548823) (lf 12080021511) (lf 118208171548823) (lf 118208171548823)) (lf 132503030849709) (lf 16040845519) (lf 62129453998121)) (node (node (lf 14832378013) (lf 125354526933016) (lf 14832378013) (lf 14832378013)) (lf 1531963) (lf 999917878962077846) (lf 7449960495))) (node (node (node (lf 172037) (lf 3211529) (lf 172037) (lf 172037)) (node (lf 1368103) (lf 136354475212896) (lf 1368103) (lf 1368103)) (lf 125907571876035) (lf 6510338139)) (node (node (lf 1204243) (lf 3285391) (lf 1204243) (lf 1204243)) (lf 1053937981860438178) (lf 8560226109437932765320) (lf 6778806341)) (node (node (lf 252219172996677640) (lf 15435874311) (lf 252219172996677640) (lf 252219172996677640)) (lf 33538661834773) (lf 132506252353743) (lf 136904835899561)) (node (node (lf 10671579287) (lf 131952670539816) (lf 10671579287) (lf 10671579287)) (lf 33539064504349) (lf 119311307448473) (lf 508967238012370992))) (node (node (node (lf 1122313) (lf 3277077) (lf 1122313) (lf 1122313)) (node (lf 1384489) (lf 138555109113976) (lf 1384489) (lf 1384489)) (lf 56629748359235) (lf 123710025162959)) (node (node (lf 29138736029715) (lf 12482723845) (lf 29138736029715) (lf 29138736029715)) (lf 11879686309) (lf 1679437) (lf 495453140528414758)) (node (node (lf 50029859676187) (lf 12482723857) (lf 50029859676187) (lf 50029859676187)) (lf 12819308711) (lf 102157552558725185994768402) (lf 7181262891)) (node (node (lf 88521357631641) (lf 116560715481146) (lf 88521357631641) (lf 88521357631641)) (lf 139100905971869) (lf 50033349713947) (lf 6577340466))) (node (node (node (lf 1417349) (lf 3227943) (lf 1417349) (lf 1417349)) (lf 92919941079177) (lf 127008023044291) (lf 53332488618016)) (node (node (lf 99516339658901) (lf 15704342533) (lf 99516339658901) (lf 99516339658901)) (lf 16040468655) (lf 1695823) (lf 57731273498697)) (node (node (lf 981871590655615122) (lf 15704342545) (lf 981871590655615122) (lf 981871590655615122)) (lf 3825541145) (lf 118761551593620) (lf 8389533741)) (node (node (lf 6644129827) (lf 128656283091016) (lf 6644129827) (lf 6644129827)) (lf 105015844126878) (lf 68725718605909) (lf 1153058409375531192)))) (node (node (node (node (lf 1204357) (lf 141304157634800) (lf 1204357) (lf 1204357)) (node (lf 99517413499043) (lf 138552827412566) (lf 99517413499043) (lf 99517413499043)) (lf 111063963566275) (lf 139103322218709)) (node (node (lf 1695903) (lf 3162443) (lf 1695903) (lf 1695903)) (lf 32438747504683) (lf 110514274869385) (lf 9445746397715736690848)) (node (node (lf 14429642899) (lf 13422362631) (lf 14429642899) (lf 14429642899)) (lf 1080961229026328720) (lf 62127843434569) (lf 128108608659657)) (node (node (lf 8117414157133615939732) (lf 136349643374616) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 279256166205636634) (lf 136903762043093) (lf 132507192090831))) (node (node (node (lf 1220741) (lf 3195149) (lf 1220741) (lf 1220741)) (node (lf 10846892702916925472774) (lf 131956697071716) (lf 10846892702916925472774) (lf 10846892702916925472774)) (lf 117111747322053) (lf 6510338127)) (node (node (lf 5570207763) (lf 57349) (lf 5570207763) (lf 5570207763)) (lf 1417261) (lf 1663051) (lf 57731139018789)) (node (node (lf 101715631349909) (lf 16107044871) (lf 101715631349909) (lf 101715631349909)) (lf 252230719546621972) (lf 8265082710607389065360) (lf 132506789159081)) (node (node (lf 14966579351) (lf 109963242962996) (lf 14966579351) (lf 14966579351)) (lf 4094074925) (lf 136904298930329) (lf 141303419363537))) (node (node (node (lf 110512261243017) (lf 3211543) (lf 110512261243017) (lf 110512261243017)) (lf 57728185999399) (lf 56630151012419) (lf 1008928926708973774)) (node (node (lf 46731190542357) (lf 14227767301) (lf 46731190542357) (lf 46731190542357)) (lf 1433647) (lf 5436448837) (lf 131407277777095)) (node (node (lf 50029859659795) (lf 14227767313) (lf 50029859659795) (lf 50029859659795)) (lf 12752191654) (lf 46734814781461) (lf 8389533803)) (node (node (lf 725166411895472272) (lf 125356808634426) (lf 725166411895472272) (lf 725166411895472272)) (lf 1135011022429847708) (lf 414381199000682522) (lf 991288))) (node (node (node (lf 1679533) (lf 3260715) (lf 1679533) (lf 1679533)) (lf 128104984289447) (lf 8486466154191170060422) (lf 123710025179345)) (node (node (lf 6641530511650192507012) (lf 16643981317) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 12819226791) (lf 5302214727) (lf 62129454243881)) (node (node (lf 6241361947) (lf 16643981329) (lf 6241361947) (lf 6241361947)) (lf 11511308765289616048152) (lf 51682885648454) (lf 13429788190295175299116)) (node (node (lf 11476983971) (lf 117661971955796) (lf 11476983971) (lf 11476983971)) (lf 34088887451696) (lf 53332555767885) (lf 1925339)))) (node (node (node (node (lf 1335431) (lf 3162371) (lf 1335431) (lf 1335431)) (node (lf 125905692598437) (lf 128657491050586) (lf 125905692598437) (lf 125905692598437)) (lf 55531042021443) (lf 139103053717709)) (node (node (lf 139273) (lf 3211601) (lf 139273) (lf 139273)) (lf 58827831861283) (lf 128106595147913) (lf 6778806339)) (node (node (lf 18143619768341) (lf 14362001415) (lf 18143619768341) (lf 18143619768341)) (lf 3557187603) (lf 62128917192781) (lf 132506789404841)) (node (node (lf 2080595991) (lf 109962437656616) (lf 2080595991) (lf 2080595991)) (lf 12819341499) (lf 123709622509721) (lf 131407411994831))) (node (node (node (lf 73735) (lf 3326221) (lf 73735) (lf 73735)) (node (lf 11745435815) (lf 131956831289446) (lf 11745435815) (lf 11745435815)) (lf 7822338331541218279556) (lf 52232909938719)) (node (node (lf 3422773267) (lf 1089553) (lf 3422773267) (lf 3422773267)) (lf 4094042157) (lf 58829979607107) (lf 15571132612)) (node (node (lf 119309428072601) (lf 16912449543) (lf 119309428072601) (lf 119309428072601)) (lf 103916265447573) (lf 6107603027) (lf 9150634525732254580904)) (node (node (lf 2214846493) (lf 123157382692916) (lf 2214846493) (lf 2214846493)) (lf 68723570810909) (lf 9150593986187843240088) (lf 1153054011731804336))) (node (node (node (lf 237585) (lf 3244315) (lf 237585) (lf 237585)) (lf 2066251531580122365960) (lf 98531217785703672605851654) (lf 1004422578034032798)) (node (node (lf 83418980732527781374738436) (lf 14630469637) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 7449485359) (lf 761933) (lf 130857454854342)) (node (node (lf 10404368998033204142098) (lf 14630469649) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 12752044182) (lf 414377900465750036) (lf 7181475917)) (node (node (lf 1335331) (lf 136351925076026) (lf 1335331) (lf 1335331)) (lf 4228341791) (lf 14967070875) (lf 141303956185273))) (node (node (node (lf 647185) (lf 3162419) (lf 647185) (lf 647185)) (lf 128104984289445) (lf 57729259987013) (lf 123710025113761)) (node (node (lf 47830433718291) (lf 139271) (lf 47830433718291) (lf 47830433718291)) (lf 1450033) (lf 14027448519) (lf 66528037642341)) (node (node (lf 6241624093) (lf 92369177608216) (lf 6241624093) (lf 6241624093)) (lf 12416524441) (lf 51682885550102) (lf 7584211051)) (node (node (lf 29139809902627) (lf 126458065109076) (lf 29139809902627) (lf 29139809902627)) (lf 32989107322912) (lf 68725987057693) (lf 2072701)))) (node (node (node (node (lf 1597603) (lf 3227907) (lf 1597603) (lf 1597603)) (node (lf 8412490009117514285188) (lf 125359358771296) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 55531042086981) (lf 9298154428528259072156)) (node (node (lf 1187977) (lf 3342685) (lf 1187977) (lf 1187977)) (lf 129204227498147) (lf 119310502109321) (lf 6913024035)) (node (node (lf 144128933447761928) (lf 15033171975) (lf 144128933447761928) (lf 144128933447761928)) (lf 1482805) (lf 101553901350691461298487312) (lf 136905372803301)) (node (node (lf 10805829787) (lf 123156577386536) (lf 10805829787) (lf 10805829787)) (lf 4094124077) (lf 123709622493385) (lf 1080995317913600174))) (node (node (node (lf 1122439) (lf 3260687) (lf 1122439) (lf 1122439)) (node (lf 127005338427555) (lf 136355146301546) (lf 127005338427555) (lf 127005338427555)) (lf 8412670172896167501956) (lf 6376054815)) (node (node (lf 10403094675) (lf 11274616837) (lf 10403094675) (lf 10403094675)) (lf 499757) (lf 120410416439491) (lf 127558718357668)) (node (node (lf 7969822186296669536392) (lf 11274616849) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 103366442524820) (lf 5839151171) (lf 7449960523)) (node (node (lf 2214830105) (lf 131953475846196) (lf 2214830105) (lf 2214830105)) (lf 139100906021045) (lf 1794139) (lf 1153054011328954544))) (node (node (node (lf 1286289) (lf 3227941) (lf 1286289) (lf 1286289)) (lf 3837174995301750325256) (lf 127007486189767) (lf 53332622934096)) (node (node (lf 117108257235091) (lf 15301640197) (lf 117108257235091) (lf 117108257235091)) (lf 4058562945784431853606) (lf 14027432133) (lf 130857387475110)) (node (node (lf 102815008776339) (lf 15301640209) (lf 102815008776339) (lf 102815008776339)) (lf 8120639541) (lf 119311307415701) (lf 8389533797)) (node (node (lf 6644080675) (lf 119860189937736) (lf 6644080675) (lf 6644080675)) (lf 4228341807) (lf 53332555817037) (lf 140754200363192))) (node (node (node (lf 9961593105864873607174) (lf 3350935) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 128105521225897) (lf 468418346611163204) (lf 141302345474257)) (node (node (lf 10256777027746147745798) (lf 10200743943) (lf 10256777027746147745798) (lf 10256777027746147745798)) (lf 3288703017) (lf 14966972619) (lf 66527500738601)) (node (node (lf 12684861595) (lf 116558433779736) (lf 12684861595) (lf 12684861595)) (lf 136901614280873) (lf 122609976533143) (lf 7584210991)) (node (node (lf 55528357437477) (lf 138552693194836) (lf 55528357437477) (lf 55528357437477)) (lf 6644342851) (lf 123709890978005) (lf 17249050813))))) (node (node (node (node (node (lf 548883) (lf 141304224751841) (lf 548883) (lf 548883)) (node (lf 88255274414894044026257412) (lf 128657222615126) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 13356277955) (lf 139103053766869)) (node (node (lf 1433735) (lf 3162439) (lf 1433735) (lf 1433735)) (lf 8560118009301034123400) (lf 114912455614661) (lf 8302034753247350751392)) (node (node (lf 14429659287) (lf 12080701492) (lf 14429659287) (lf 14429659287)) (lf 132503030849705) (lf 8781650092566125297862) (lf 66527500509225)) (node (node (lf 12684861589) (lf 126454038577176) (lf 12684861589) (lf 12684861589)) (lf 33539064422427) (lf 122060220711062) (lf 7449927759))) (node (node (node (lf 303109) (lf 3227913) (lf 303109) (lf 303109)) (node (lf 56627600613411) (lf 138553498501216) (lf 56627600613411) (lf 56627600613411)) (lf 117111747289283) (lf 53332690001999)) (node (node (lf 1543675923) (lf 3252619) (lf 1543675923) (lf 1543675923)) (lf 1053944579064430763) (lf 8560262138234951729288) (lf 6778806309)) (node (node (lf 101715094462613) (lf 15436144742) (lf 101715094462613) (lf 101715094462613)) (lf 33538661720085) (lf 132505178579145) (lf 128108474212521)) (node (node (lf 12819095707) (lf 136350717116456) (lf 12819095707) (lf 12819095707)) (lf 68723570860085) (lf 136903762026649) (lf 141303419363561))) (node (node (node (lf 40134926082057) (lf 3293461) (lf 40134926082057) (lf 40134926082057)) (lf 26940786663461) (lf 47834058006599) (lf 123710025162911)) (node (node (lf 46730922074131) (lf 12483338298) (lf 46730922074131) (lf 46730922074131)) (lf 12685025453) (lf 5436448843) (lf 468430992672604198)) (node (node (lf 32437539397651) (lf 12483436602) (lf 32437539397651) (lf 32437539397651)) (lf 12819308695) (lf 1744981) (lf 495454789460115498)) (node (node (lf 123705863954589) (lf 117660227125306) (lf 123705863954589) (lf 123705863954589)) (lf 851282596235411612) (lf 423388948615282762) (lf 2039929))) (node (node (node (lf 1679493) (lf 3309863) (lf 1679493) (lf 1679493)) (lf 128104447402149) (lf 127008023109831) (lf 123710025212121)) (node (node (lf 117108525703317) (lf 15704563818) (lf 117108525703317) (lf 117108525703317)) (lf 11745452199) (lf 5436465227) (lf 57731273498665)) (node (node (lf 1286173) (lf 15704662122) (lf 1286173) (lf 1286173)) (lf 8120639529) (lf 120960574849172) (lf 8389435469)) (node (node (lf 3615787041520735256611) (lf 131954818023496) (lf 3615787041520735256611) (lf 3615787041520735256611)) (lf 4094107681) (lf 51133398294557) (lf 2072811)))) (node (node (node (node (lf 1335429) (lf 141304157634784) (lf 1335429) (lf 1335429)) (node (lf 125905692565667) (lf 123159932829786) (lf 125905692565667) (lf 125905692565667)) (lf 1613893) (lf 123709890928797)) (node (node (lf 1695919) (lf 3244363) (lf 1695919) (lf 1695919)) (lf 58826892337187) (lf 119311039013063) (lf 9445746396616225063072)) (node (node (lf 14429708439) (lf 13422878792) (lf 14429708439) (lf 14429708439)) (lf 1080961229026295952) (lf 62128917192783) (lf 128108608659625)) (node (node (lf 1302559) (lf 138548666662936) (lf 1302559) (lf 1302559)) (lf 279256166205571098) (lf 119311441764505) (lf 132507192090799))) (node (node (node (lf 1351813) (lf 3244301) (lf 1351813) (lf 1351813)) (node (lf 10847144907794593103878) (lf 136354743648356) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 125907840344261) (lf 6510338079)) (node (node (lf 1812127763) (lf 1105925) (lf 1812127763) (lf 1812127763)) (lf 3020251173) (lf 58829979623499) (lf 6778560549)) (node (node (lf 101715094446217) (lf 16107233392) (lf 101715094446217) (lf 101715094446217)) (lf 270245118056103956) (lf 8855378520966094717072) (lf 136904835670185)) (node (node (lf 14966841503) (lf 116560312827956) (lf 14966841503) (lf 14966841503)) (lf 4094074909) (lf 136903761928345) (lf 141303419314385))) (node (node (node (lf 6198790635083801870468) (lf 3277079) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 26940786647049) (lf 56630687883331) (lf 1008928926708973726)) (node (node (lf 46732801155093) (lf 14228168788) (lf 46732801155093) (lf 46732801155093)) (lf 3288719403) (lf 6241787981) (lf 131407277777063)) (node (node (lf 50031738740763) (lf 14228267092) (lf 50031738740763) (lf 50031738740763)) (lf 12752191638) (lf 50583239802948) (lf 7584178253)) (node (node (lf 1008894837821505680) (lf 126456320278586) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 1135011022027194524) (lf 423388398255423514) (lf 8121024568))) (node (node (node (lf 918828892453732484) (lf 3309867) (lf 918828892453732484) (lf 918828892453732484)) (lf 128105521160359) (lf 8486466157489704943750) (lf 141302345490649)) (node (node (lf 7822122132367603810436) (lf 16644087928) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 16040452263) (lf 6375989323) (lf 66527500755017)) (node (node (lf 4093911069) (lf 16644186232) (lf 4093911069) (lf 4093911069)) (lf 12416622761) (lf 423386199232135190) (lf 13429788193593710182444)) (node (node (lf 93469629776035) (lf 119860995244116) (lf 93469629776035) (lf 93469629776035)) (lf 34088887451680) (lf 68725987057749) (lf 1925307)))) (node (node (node (node (lf 1597575) (lf 3187075) (lf 1597575) (lf 1597575)) (node (lf 125906229469349) (lf 131956025983066) (lf 125906229469349) (lf 125906229469349)) (lf 46734412161093) (lf 139103053717661)) (node (node (lf 270353) (lf 3342673) (lf 270353) (lf 270353)) (lf 10994736874783114616866) (lf 119311039013061) (lf 6778806307)) (node (node (lf 31337759301653) (lf 14362402902) (lf 31337759301653) (lf 31337759301653)) (lf 3959840803) (lf 62128917192777) (lf 136904835915977)) (node (node (lf 4228112411) (lf 116559507521576) (lf 4228112411) (lf 4228112411)) (lf 855787295844155546) (lf 136903762043081) (lf 131407411994799))) (node (node (node (lf 188423) (lf 3162383) (lf 188423) (lf 188423)) (node (lf 127005338443943) (lf 136354877866086) (lf 127005338443943) (lf 127005338443943)) (lf 8412634141899923931268) (lf 6376087631)) (node (node (lf 5570256915) (lf 1187973) (lf 5570256915) (lf 5570256915)) (lf 401453) (lf 12175256455500821782594) (lf 15571132580)) (node (node (lf 6789122479188201341064) (lf 16912539772) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 101716973625493) (lf 5704933443) (lf 9150666052579047833768)) (node (node (lf 2214846489) (lf 125356405981236) (lf 2214846489) (lf 2214846489)) (lf 95509714816837451367415836) (lf 9150562459341049888920) (lf 1085498367650955440))) (node (node (node (lf 368657) (lf 3277083) (lf 368657) (lf 368657)) (lf 3837174995301750325284) (lf 118210990497987) (lf 1843297)) (node (node (lf 83418980840616371454885892) (lf 14630821978) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 4228243499) (lf 14027432139) (lf 130857454854310)) (node (node (lf 87421711769747) (lf 14630920282) (lf 87421711769747) (lf 87421711769747)) (lf 1515577) (lf 50583239688212) (lf 7181475885)) (node (node (lf 2617548835) (lf 138550948364346) (lf 2617548835) (lf 2617548835)) (lf 516155) (lf 999920078253801626) (lf 141303956054201))) (node (node (node (lf 385055) (lf 3277107) (lf 385055) (lf 385055)) (lf 128105521160357) (lf 57729796874311) (lf 141302345490593)) (node (node (lf 47830836387863) (lf 1187847) (lf 47830836387863) (lf 47830836387863)) (lf 3288719401) (lf 14966989007) (lf 62129454227529)) (node (node (lf 3394471143134332141588) (lf 98966247473176) (lf 3394471143134332141588) (lf 3394471143134332141588)) (lf 16711622825) (lf 423386199232135190) (lf 7584211047)) (node (node (lf 55528088969251) (lf 128657088397396) (lf 55528088969251) (lf 55528088969251)) (lf 1597507) (lf 68725718556749) (lf 8389369917)))) (node (node (node (node (lf 873787397950718084) (lf 3260675) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 8412526037914533249156) (lf 126458870415456) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 97926090784102505085681668) (lf 9298167940976408625308)) (node (node (lf 1319057) (lf 3318163) (lf 1319057) (lf 1319057)) (lf 102816082649251) (lf 128106595131529) (lf 7181459523)) (node (node (lf 252219172996694036) (lf 15033491552) (lf 252219172996694036) (lf 252219172996694036)) (lf 31339638579237) (lf 123709085573325) (lf 132506789388489)) (node (node (lf 10805829783) (lf 125355600674856) (lf 10805829783) (lf 10805829783)) (lf 4094124061) (lf 136904298930389) (lf 1076488969238724782))) (node (node (node (lf 1237127) (lf 3293455) (lf 1237127) (lf 1237127)) (node (lf 15503515811) (lf 138554169589866) (lf 15503515811) (lf 15503515811)) (lf 1630279) (lf 123710025195735)) (node (node (lf 10403111059) (lf 11275378728) (lf 10403111059) (lf 10403111059)) (lf 11879686315) (lf 981897982156300482) (lf 1892455)) (node (node (lf 7969822190145161576584) (lf 11275477032) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 101167217803412) (lf 5839151123) (lf 7449960491)) (node (node (lf 6509830173) (lf 136351522422836) (lf 6509830173) (lf 6509830173)) (lf 139100906021037) (lf 52233044189211) (lf 811091))) (node (node (node (lf 1417361) (lf 3309861) (lf 1417361) (lf 1417361)) (lf 3837174995301750308872) (lf 127008023060679) (lf 53332622934048)) (node (node (lf 99516339626131) (lf 15301910628) (lf 99516339626131) (lf 99516339626131)) (lf 11879702699) (lf 14832771277) (lf 1908841)) (node (node (lf 120407194820755) (lf 15302008932) (lf 120407194820755) (lf 120407194820755)) (lf 31339638497305) (lf 121510330671253) (lf 7584129101)) (node (node (lf 2886000675) (lf 123158724870216) (lf 2886000675) (lf 2886000675)) (lf 4228341791) (lf 68725987057755) (lf 140754200232120))) (node (node (node (lf 1302673) (lf 3178821) (lf 1302673) (lf 1302673)) (lf 6789194545579406164104) (lf 360328107062231048) (lf 141302345474209)) (node (node (lf 10268893331) (lf 10201653272) (lf 10268893331) (lf 10268893331)) (lf 7583703085) (lf 16040714443) (lf 57731139051561)) (node (node (lf 14832345243) (lf 117657945423896) (lf 14832345243) (lf 14832345243)) (lf 136901614280857) (lf 122060287959238) (lf 7449960551)) (node (node (lf 55528894308389) (lf 119861129461846) (lf 55528894308389) (lf 55528894308389)) (lf 5033746499) (lf 123709890977997) (lf 16980353213))))))
set_option maxRecDepth 524288 in
private def p2471399 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2ce45a189950df227825a1c7050dee267a5a0c09f0146254c4ad85930d192ce659c8a2c967f1b7c017803111961bfc35c88de967b0d7c59dc04702492ce64f386ff13492cde59b89e30dfe268259bc6e50dce265259ac7e90c4a2862599c5ab0d192cc622e86d4965f163c2c14b2d83420d3a595c431165316945264b2788be160a592c35d0f992c8e3de82e50f652c8610586b6963b068c2c04b1584660d42587c64508b61612585c7910da92bd638087ce95c3188c32f4adf88561ad256ec2110d6d2b6e58588e4915b0de43ef487986fe1f7a08cc37f0fb903f64768adf01fa046445c8b070b4e166c4668ad711a1212e1ab87dc81fb2b7c47680fd10961b7c1ac8add1179212e1ab81191172212c58788d09097046445c836d8b361f8207ec8c115be23b407e835715c21b7c079802700462b3c542822506da23a456d8b1511790db63958af481fb23b456f835711822b8436f811901e6009c0118001115a03f45678a851096089440b887906da091457a88e9162b0c0412c4a998dbe1c8c38b8a9895eb1f4c08c88b901e622cc457802110161ca4029813f027a06040d081ce95c3046445c87e10b362c544684adf91da2bd408c88b915c22c743f086df01e6009c0118351044a2b7a57ac8ed023222e407988d10b362c7401480230b061f8421f86df15ea12044644af595ea2c7e1128350963b04641bc88b8962b046445c837f161f1f84570c5a7161d2b7e5708ade95cb06cc09f4ae18dbe2b7639287191533237454f88e082330464476836915312a6e22586c2953304643e688ec87d3085c5584119953203cc1f4811915362c5255fc3a707192a6e54d8adc9577145c3314a9b95762b3c542835702260d9445e823911c22afc54d88f1100a23a457288c90b462c3a54dc3d10fa622cc4578021153623141d08ad7119a168c02888c9089600a401183f109020bd43728289042e237254dc6290cbe177c54d4abb95762b761ad88c095770d5c3f08a8515b60d9445e43e981e62a6455d83e915fe070455fc8d90b3e2c3a1f4caff15f2230401380230fbe1f6c1bb86df117a097c013802507d20cc255dcabb11b2201c4788ae111822a141b9822515b92a6646880f315322afc1ab8365117a2b143ee88e10dbe1c9454f88dc960f0d5c3ef4abf957e164c46c858d119a165c4648365117a2b144708029004a2b94474880511e217bc2ab4ae58052008c28b86eb09092afe45988af06b60d9446088bd159e2a1411a85830b0214040d780909533234454c859311b216344668029004a2b942ab4a9981e6234454c8abe95cb17bc2ed8ae511e12afe3ed86df0b0610fc014802309022c1c4644aa5880e11aa54cc8d1004a008c54c8593154a236254cc8d101e62a644668abb157e236255ec3730fc12aee0128023154b07040924a9991a203cc4578025004629ec2c18501154a04940e088d90cd61584203846b15762a6455e88c4954b0094011812503822364403880b0cd623c4474856108622a9255dc8b3115e090455d8090963706bc17683e49633159419b86bc962f01bc21986ba953f00a40138a9e962b0d5c1ad8365118222f45428adb0fb92c4e3bb8b118d221b0a56dc6df044a2b6a587cad711992c3634887770dc21b12585c75311b92c2611c86d6960f009c01187df0fb60ddc36f8729117a23a4582c30104bd2c0e22f86d4960308e45564aff804a008c0924afd85da024257dc7110fb52be61b987de95ef08945424af5804e008c36f872f15bd2bce37787ce957f2afc46a8af18c7e1602577c52b0e5a1ef2576c7290fb52bae3bf86ca95d310b42b0485191522142573c72f15552b963f488d490a722ac4294ae386721aea570c027004a0ec41984add804e008c56b88cd0b3e1f8436f8add15bf096c45e4add8dbe2b6e11c87250e5e238446e88c908962b6634886c695af00a40128ad095ab085c39386b695a710cc0374ad18a66154a567c373069d2b361d087f89597109c2b04ac988ca161a563c58d0fc12b161bb8ac0957b0e1401380250382236455e88c106220cb255ec593150a0dcc1a7824115792b0e2c687de958308e41a84abf805200945444abd87ca2aee32385809573165c3ed4ab78c96161a55ac2170d6d2ace1bb835095631c8435b4aaf8b262a02556c36f06a12aae1be87e0955310c435e4aa7842e0cea552c75d11b92a8e2ef87f8954311243614a9f8d221ac254ec07d045e20ec432c8a710c92a6654c835495371fc446a4a99916622bc1f183e101212a5e013802506592a5622f8a86952710c42554a918e161f6a547c5a30fb52a3634c87c4951710fc36c4a898a6a154a543c58b0b052a161b9835095071c44540c80b0fb521b6452886c94ff0c441d3832894fb106c3584a7b8b1a160253cc50305e2024253bc0c30aa129ce4158a7294eb106c2a74a738ec2016a538c0c90aa129be35d86b50e4a086a41cc5990b0520b641c881b80b6206c4164a6d8ee61b12535c74b144129a640a800a94cf002c02d8815115220aa532c45f0afd298e20d89de94c3002c03e8819115620e252fc83900f929763ae8a2294b70dd409f4a59820e160a52bc6e90f95295622f8a5384721b62528c42b0d75293e21886b4949b03a42b24a4b8dd21f22524c9b90dd226f2523ca47145e28dc3708a40948f291c51486e91459291e37186f51469) (q (ReplayFast.packedGroup 6 0x1ef25dec96f12760da44a587cf0dbe1c045fa896a97372e6c4b7806100ba11dc2cf861d0b5a24ec4a785d916c6250c49d85d906e62e943ff8bbc9737255c3198b9a907720ec03e4b9b97361f3260fc7090d692e6e23b89570bb22e6c306894f06d224ec2d5894b0a76153c2b684750f912e6e23b805d00c218742d08369127511de4ab809f013a0174030895b0c322e6c60f8c23026e0d5c2d3896f0b1e254c2d2894b0bb214ec311856d0fa211dc32e4c239276256c2ec8c218c4a2f1a60fc0f3183e18942c789530a7615c260fc625127617645e34ba186d62e8449f4c1d8dde258a60dc4a31295306621586cd8d6a1b342064c1786b20caa60ac09f013a0dfc2d38c0298271c2c35b4bdb874e1fe25dbc369179e24ec07f80e9176d2f465ed8bd098231dc43dc4c0f8eba25aa601c0e902812f6e5ed8c0312de2ff46018c0d8f9a25ba5e0c0a3013a1b7c37d8bc098171fe43a689670fde0e844a34c0397b6020c03f858d18061f7c3358c0a9807300c4b985d906e62d644a14c0b8ba21942604c7ef12cd301e04f809d020e30161bc813e98072f6c041807f0c0e18343284c018ee62ffe34c86c297f7030c5fd4bfd813e02741ab83691276041c2c7813e965f041c5974bfb881e15925fcc0a301421ee25edc06100ba2f6c2e8861897ef166c43c4bf5814602843db47bb8146028440287110f752fce38e87bc97e32d4449f4bef8af60d525f6c45f12c52fae051809d17d3117c38b859709512f9e2cb87e097cb145c32e4bdb97a2253c2ec86670cd618fc4ab8bdb12de1f7c57c89430a6a0de45b0893a97c71d2c5f0c7e712cd2f7e0ff832897bb1fac4a34bdb97a2199c3e68bd997062f3c083893a97af041c09f4bd58a662d6a5e9c0a3013a020c47d8061116e11bc21d84a497a3020c03f85d10ca92f3e04f809d06ae0da409f893a979b0e643fc4bcb808e07fc5824bc9860209725e3c1c10cbd2f165b6814097870dac5df4bc18956252a5dbc09f013a01fc47d8bb702212efe38387ce977b030c067833d12852eee35a895e977312a44a54bb786e205025dac139068e05025d9c5330a9d2ec628b8bad8c4619725d5c0a1013a0ddc5a84b73887e12925b4c96716ce259c05180a1010602045b487d316e52da63a98b69100a25ca356c0c30d5a24ec5d5894f175a166c2d78953129614cc5d7c41b0aa52eb64b786ad127604c4050809d0f921b7c37e86e3127e2d444b14bab8b4e16944b7894b17531bec3e44ba786fa1f725d2c5330aa12e8e0dc86629743028404e835716a12e7e11f86dc973b08fc36c4b9b80c201745cd4abb83822aea5cdc55b0c311ab64b387530e9625cc4b586ad100a2e5e4b78b8386d21f32356c6ad12ce1d4c4b9874b12d6044c05180a101060204030805d116e2da43dc88030f3e1fa42ad87130e221b3430c80ef0b6e199c05d85868d5b2e0c4b786ad06720cd45cb8b988d5b2e0c4b7839901861ab44a1836306612e661b487ce972f028404e86df0dfa0a2449f43eb8efe1b0a127c365024a093c1f54b958382011c1b2812497230dcc19d4b79814202745bc4b8f8dc61f225c5c6df0f912db61ab87cc8d5f1bf43e446ad970625bc356893f0dfa2db435748178826110c24048158a7a29a2357c6af170625bc356893f0dfa07c40ff8943102a205a415c7e90ca92056074833e8d5f2e0c4b78b910d5a24fc37e81ff128607dc0fe81f112ce253c3aa86af12b620545c5841b129616ac40bcb8f127520564b386ad127e07f40fb81ff12862e0c5c887550d5e1d4c4b9856b06e216dc4ad80a30142020c040874b12d620245b487b90e261e7a357c94f0a6615ac0f886570b6a2054357854e902b1a4c29988f71166024c2f785f112e6016c4158817102a0dc45c5833b082a0ef4005894717270c643e24b91970625bc356893f0dfa254c5b686ad127e07dc0fe896711ee22cc0498b91127616642c785951296253c4ad841b0eaa2e4c06185570aa617c429b853914cd2e4e04f809d020e04da5c8c6ad127e2e0c4b786fd171f0dac3e84b8d8e2220143ee4b8392ce1d4c3a58973170625aa5c5c5331713154c5c3c0c3067d2e1647b88b30126031c0668a669707028c0508083010220143de8b738f721c443cf4b6996d22d9a356c6ad12c607c44b380a1013a2dcc11c8282903322ac40c4b8183820fd2416c82d00f91ab64b386ad16cd2de61bb82888d5b07c43568b7917021f5c5bf44b78e8e132c25b4b818142027414487d316ff1f244b74b7d8efe1b125bdc37d05112de635f80a30142020c0408b6a96ef032c19546ad83e2028404e86df0dc61b94356828912de252c1be85a30b2e16bc4a1894f12a624ec568c0cf15a12dd61ae831107360ca25b9c71516cd2dc611c835496df20ac02d4b6d86ae1f3a5b5c79f0f712da605180a10f792d9e3a5896a96cb1edc4b54b5596aa259a5b1c53316c3033c2a84b5f86c61f325aec40f094929a640b8a6896b7112c2b64b5987621fe25abc0cf06552d563a9895e96a70a4414a85c90b8e05240a884b5095e299a41cc10710712236454888c8797102426c843a87930f2c03483c896a308e41434b4f89ba1ad25a6c793047a1b5a585c46716152d2e27084349693119436a85870f261e440878090968f28742c98a02968b2d144ef859313b52d162cb85a914012d0e270843a9673) (ReplayFast.packedGroup 6 0x10860148420883f00a420f404981361462011c0230091147604d851c8a37026c28d404b8046012a069c02501a5339e3918be699770b0465d4ce181423382603c59b180d2a960218aa4969700c45a54bab8e322eaa5a1c031168511be021846e88d3010c234446d808611b2235c04308d510e6018843880a700f4029452d814614b2298c0a30a6114be051852e81db00b407640ef805a03ba078c02d01e10c2e050830a861f028418741cd813e07320e8c09f03a1013e01e804e83a7027c0e94051807a014253cc04314f1044601f8110886b00c421a430d81420c32111c02f0445073e04f81ce84870104121443b806210ea21bc031086d10f6018843c844300bc110421d805e087210fc02f043d086e017821a98b3136462c43cb80620f2a672c7250fc1338e2c987de99c30afc1864cdf83820d6c1f74cdd80da0f3a66dc7b509f21ef266cc04d0951335e20386d8994332844fc4cd58b2215fa669c04d02812a2e1128a8a99a318cc4f74837906e01f2667c44b17fd33362fa8ccb876a1fe2664c173065520ce02d889f1065331e3198cc58a7615b2661c5df13dd330635a840f08f932fe17a8288991f323c4f94cbd8e9a27f240cc8190015220e4538882915707c435e4881912a22ac4404cbb83d6088265cc509087e12a265bc04d0b5e04fa65ac5d90cbd32ce3a989f6996310bc35e4caf8e5e165c3f14cad881e1ac2655c4250d6932a6310857e994f06cc3314ca58e9627da651c7250fb932863a689f6993f1cbc5f34c9d8e5e1f8264dc9f9193332444fe4c978a7627ba64ac7ef13ed324e21786b4910f22a44434c918eba27ca647c75d13f1323611c834c991708fc1aa4c8988ba1b62643c1ab035e29ea642c6ef0f91320e3e086c29903267451189cb06020f5c1f64c7f8242047c0e0899d008e277a63ec46909ea140c3db4c7b87c629e263cc6170c2a01ba309c6110c2601ba63bc6270cc613a42b64c7580d601b41e34b1d86f2041c58e813f092a160a58ec181163a073a639c1af07c931c619f833b030e03ba637c3a113a131b63958ba698d711cc32e4afd80822bf2634c02d00621592633c9c513862724632c53514e9318e2cb8aec98c31c7435e4c5f85c61ee262ec58d0ac5316e3488693146520de454883698b310242604c579432168c4ee4c55805a00c42b34c5386220ca2628c6e1083611f2627c115174931363948c0e9837028c04e843f0896306a625c78b0f6d30c62d18c3098931d744b94c4388ee1fa423b85d91885311e38e87e09887310c4b94c458fe20f92621c7f1159a251a620c58b14c930e62ca8bc1970624ea5b3c77f16cd2d5605180a10f721ef43c5870916a92ee610b86ba976f25cc5b5c74d16cf1fb44b34af38836155a30cc5170382199223bcbd10146027c02e806108ee2bcc30c861d0ff61a32579caf312be2d9c4b7847717a222dc0308b6b176e254c2bf846508be10dc5e087c8976f2d9c4b78b8b16ce25bc5db860d12b6255c311853b15e6257c23b80a3013a15b43e4843f0df62ee2607c0a3013a23ec04184a90956108c2374b6b96ce25bc4b18af3171e257a5b3cc0f176e2bcc4af84770fce259c5b380a3014202040418afb16d5304605180a11821303e3fd8bb696271b845894bb795e6257c23b8bd10146027c02e806112e6186c3468c39176e303a61ec93b182a250a5dbc80b12de0d745fe8bb698732f440518477013e0174030861b0d1a2bcc61e896f18721b7c4b98af312be1d74371896b12c630fe05180a10ea61edc3c58966987b25cc5cd895e98732f440518477013e0174030861b0d1a25cc579895f0f962f3e4b78b9b9016303a579c47717360174030861b0c3a25cc5e78bd10bb230e42ec8bd1187a258c4b780a3013e1a3447d80830afe20345fe8af308d61c7c5494af388ae2bcc4a54c3d8146027c34689730afe117c4a58b59128630f4384880c987b25bc5fe8ab5177e24fa61cc0a3013e1a344058c3898770f441a64c39959a251c4b58c378e9a3022605c70b0dad2f3e5e880a308ee027c02e80611736186c3468bcf12de202c4b589730bb2302a5e7c47712ae254c29d86330ae21f340798bce98631c8c5494bf98eee25aa5cdc7fb17352fb6051809d0dbe1ba45f684a897372e6c23b895717a2028c04f805d00c21764346895b0c322fe44b58c31152630d44a54a93814602745494c318dbe30c44b1870d1296028c04f868d12b630d63128be49863028c04f868d12b61ddc051809d0c4a2f944a58431094610fc361869917c130be23b8bd10146027c5f9896b0fce259c617870b12c61dcc618895b12d61c8c4a585170e4a24fc36f8c3386021e92618c8070d1930be23b87fb0fb530b63758a9a9857145c23e4b9b97361f9c04080830f39308e3868a4e976f2edc4a14b9b88ee2f44051809f00ba01845cd878b12c62fcc4b78c2718461862614c71f149d309e404868c97e7028c050880517e5308e3e486df0dde2f1635a843112952e6e23b89570146028404f809d00ba01842ec8b9b0e121ad43de8805101225bc4ad86190c4a157c32f81c1178a24ea5dec93f06f6250a5cdc08101061e7a5a0c43f0afd11de4ab8bd100ba01842ec84770cae19ec5cd8953168216242c88595129e18744a5853514ea257c6118bbc984b085c38786b89847028c050808101061f9c3ce879f0e12))) (q (ReplayFast.packedGroup 6 0x210c42a4d4b862214ec6a588bd12020f5c1cd87c50ada15c41c5838d19be10040f2814f02a234e2427c84f01f5352e29d83110a8e0f5c1ac839b0f8a314c195856d0ae20e3466f802703ea029c01d84010292352a6bbc1e9173a1b5c6bac50308d135ce28487710f6535c621887230d6935be3f38a3a9adb1c2c36a4d6b8e3a1ada6b4ca451aa626a26abcd571acb345c4df4d579aae282c6a989989aaf355c59289a69aaf355c6b38d651ab5359e6a98a249acb354c188854711da24c41eb83590736337c195838d0716314c1f6814902a207640fd82f701aa21046b1c83f14d21a7c14b4d3d8e1a1ad2206c42b08191aa652f875110350ff61c283fd0d5228744db8d3d145e0f5c1cd8cdf130a169c49787de85f30be43d24d3d9aa6267a354c38507fa1aa46a18d3d1ac3282c4cc8d53136134f669e89911abf1abc4df4d3d9a7a355e6ab8d5d9336356e6a98a189ab30f7c1ee882c9aaf0c446aac53b0f89354e1b087cc9aa31f9c51e46a99a1e1aa46a7c9991a2226c2354c6a91a9b266c68889b29a970354698c81f10891aa669886a91a87270468889a88d5314ec6a588c1120a25046a187c50ada0c5c18c8d4d103a223c6a785c70cba172427684c702921aa26a7c8c1120a353440e89410bc2177441787571a8135362278443137234dc4d64d4b8a760c4469e87c49a930e644014d3d9a2234f26a3c5a71159351638889b89a871a4c6a0c7e7137534fe0a88a669a7b1a4c69dc7e7134534e640c884d01f534de2d18d358e2e1f6a699c09b012e198a698c99d1a2226d2696ca1d1406188c508495792ae005c009801510ed34ae2b68887910e1972692c42100162212443c40109d215442a780c908e613344434d1b8b5e22b2633c3110f890ff61fe8d1a89931d2c52143fd9a1e0ff44e589c5118a24244e689ab1392271c2ed853518ce153c5d285c90b8e11c420a80d1019215b42b884c9032a1f140a98313103a2152425c3790fb90ff668783fd135e26d44db88c1120a25044d989b10bb614d42a785c90b8e106c20e8415029205442b684ed09921f1418b881d111e1aa641787570971132634886971a590ff61fe89f31a22265a1fec3111a1e1aa446e8921143a280c50885db0a761f142a78ba50b8e0ff406484c90ada212c2768887884221fc4438a690d3a1152425cc6b0ad91aa61888d2b0a6a34444ce893d117a24042ed87c50a9e1a4420d86a9134226546928717109534be3f38a209a5b00ec27684550016222a695cd11133534a63498d278fce2852692c3110f8a0cb462986950d2e034406483a314d22dbc691c5ed1a4310742a74d1f897220744474d1d93e227bc31189ec9a37345c4d38a2f13aa34444df4d1990a6297a68bc7cd1a2b0d9c689c35d132134461cd891a9a1f3434507863314013436312862913fd2cd659a8a249a1728942ef8a189a1313dc28084a89a0f1454287882c970326745c089749a0b0bac17781ee847b08f436e4d038ea628f2680c7130da933fe021803f0b052df634c8b7c99fb28842ef8a1499f71ab44af4cf399e628ec3a98a2c99f3022c329464f805e00b419f464d8c9e02343264cf7835a044267ac6f90e0628ba029c09d00a533ce3a6875d145533c62b281890ac133be086834e925700644954ced97b633ae3ae89b699d301ac0b14ce18086010436e490383d6240a65dc7030f952c761bc8976926f07fc53f49338dc22682497c379130924ae0718927867e0cf4164821c9247168c48fc7170fc1246e188835917bd245e2d287e1020e2c74543813d091a1592489c5a312171c8c3f0490783820d941fa49038582086a00fc8eb003d23fe469890a91f7233c48348f391e6240a47cc8db11fd235e47788fa916f239c47c48af919622ba454c8c31151229e45d88a6914b238c452489f91be227a44cc8bf113121f6463887c90ef235c43b4875916e21d2438c8b510e100f6015803c806722c40194869804221a2487c02f1975024616f8ce080a700ac029404f8056013a028c02b00a1008e04a8022809702540254023806a008a025c0350095005e00b8090802b005404840138026024200fc92f003d242e48b801e920f244c00f4903926e007a47fc91f003d23ee499801e91f324ac00f48af921e007a454c907003d229e47f801e914b249c00f489f9246007a44cc903003d21f6485801e90ef246c00f487591f6007a438c8f9003d021e043801e810b021400f40438086007a020c041003d00f601e801e806700cc00f4869915e007a044c089003d00fe01f801e80b721f402d400b90fa002a414c87d1051212643e884880fb227c03e4821913e2082423c89f108d20c6452883090472294411481f914a207a430c8a510e12076453881c90bb229c42e4843914e210a413c8a7104d15164548544906b22a441a483f915221a241ec8a910c1151644c8544863721dc18d483590ea0c6a03ec83f00f920c641e807c80b720d402d482f905e016a411c83100b5002e411800a90432084005481f903e002a40ec81d00152d2600b8b48996f1f345124c7d808631f2626c5a318992bae34c8aea98f7010c63d4c898e1a322228cc381196d0c0e04c83028387025c0e140d5804a035206bc02501ad081e01382068407009c1014205804e081207dc03701f508b601c822c845f00e411744538076114a22ac03b08a9) (q (ReplayFast.packedGroup 6 0xe6c1ac8cdf07160fb46298a9701320944180824716fa31ac2cd897d11fa14d42ed8b5298d71f6c3ef892f0e161c7451a43a39352266c31289970bb614d41d18d3a90c7166c45643a3920222f449e83110f8a36b43508b530b92171c0a48151029e12bc259881d105e20ec1d183dd0715131e15a84c710c6289c4ce8a1d136a31ac51283611b4d31ae2c687df1b6a34bc36f83570b1a0c444ce81ff0d26356a431c4c7056a218c4db89c1136635044c88c6b1abd36866d687c51b2b150c40e4d4586ce1f42635c6250b1a1f7c6da8d451b6a1b7c2c686930e961ac44de840f0e22318c2b089b9135a176463583ea9a8b0f5c36f8357163a07041f98301048e26f45be8d4490c7131c4318d951a2228c43f38a2a9b2b218c69d89a8970322b44ba4887852e21b44224863898e0ad4443899f1336218c36f8db5134e1bec37189951b422682431c7c9134e16343ef886313422bec3a589a490c70d5c2c68693120222f41888a8d0a8615046ad8b7d03f220644318357045a0de4168839b1701221e26382b50622365444386251422286434981ff0b1a36d43ef86df06ae356a443cd95110e1b7c6da8a2f19ea1b9c37f8db313d136d62c687da9b6729046d98a369a932584492882c910f36546888a11145e16343ed87df110e27843948a2d1a9224ba443c88714522bec51685170eea30ca443c95d1242237418888871519369e37e87ca9b2b369c6ca86df0dfa1bc46d08a289b671c4c6d04da79b2a1bf46b2c70713c1356e3588bfb0659131e15a84c71aca18846ad899d144a26d41b08db31882369a6d9ca2506c22efc4ef4db18b1e36be08385809ab7359426386251336356c4d94dad8d3e15043e24dab8452089c5304d978d6e07c45ba4d65898e35944ce8a25136a0d846cb4da79b3e287a6cbcd810f961c1c52789de9acb131c15a8d65138226a452283611b2e28e46cfc6f10f95365e6c087cb0e0e1c0c4f58a4318822a545858d9e9b031b7c3e54d659aca36046cb8da7134e28644b6893111da0c446a88a8d149e27a4443c5410a861a643bf83110de62df43618229044e112440e888714d220ec1ef838d074a0e8c5b78da98bba14426d3c7c90de21bbc52789949b2f360436f83110f92269c50c8d510efe1a645468b7d0d8608a4113843f1b2e10c42c58a8719e215940868da5820e03b26cbc54111da24c42a1881d14d234cc18889e9089220ec44383df071a0e641d283a310062dbc2ec85118a2219726c0cd97164a0e6c4d383591b01368e5ba825107d936866208a95160614146cfc1ad0ca1367620786b49b372d3c2964d978dbe0f5c1cd8d970e121f244d38d7f1481366618083ec9b2f28dc4d08d9586c21f2a6c4c107069d35ee1d1822f83f60ca20ebc25f04ba075c11744c7856a16343ed87df0e3a131c51389c11352290c1bc898f1a930e6c5ffc301120d131e2c687db0e161c7436f84c70c4215fc21f8d490c4a288c50f87e70eee2ffc5104d49942e284c3bb87e717fe2852263c58d0fb61c8c385871d0dbe131c4c889b5137a26e44d68d318eee30be28b8c32910f150c2a0814f14c1131e188858d0fb61c8c38e87df18d2221c2ec8c2f18f20ab43f38d310cba131c50b851713b934c61ab838507363202263c35706222a5c391871d0dbe151c699865d0cbe352426385430a8235845be8039073607040df832b18a603540eb8d309ac328ec28b89e4898f1f142e385c9151a1a6c26384e7029212e44468b6e9a931c2c38e8d7b0a2e28d2443c58d0fbe0d5c62e80c307fb352419542b59a1e0ff435182b5110e27f450d8a27138224d44788a0d0bb60c44695c5331a561f12443cd891ac236244438d649b270d9c3e648879a1e36246ae88871acf359c4ce488786221a8c29d87c50ada00ec6c987cd06c2265c45e88869b2700ec4fd88ed110d363e3e48a18910f176c4434d899a1e36244f689ff1362280429a83110bb61f9c50387c50e82171a6c4c6a31a1e36243f38d8f137626bc4da89b30a66176c2a8854f0ada15c42e385c90cba197c05383f9095e052423981150842034c42488849b1f0c443f38d0f1b2614ec6c789f1123a23644ac8a210fba0d5c3e285710d3e1a841bc8983019e03d45d2832b14d2179c2f183a316dd364e18889ef0a661f741ab83791302033c2a9832d1157103c4554d918a762d6a6c7cd0f0fba0d5c29d83110f8e15b42b8803b01fa1f1420083d707360fbc629832b19be06ec0ee80a71a71362638e87231b1226bc4da89b3137a355c4d64d898e461c2c6c489ef13ba2f545094d898e461c2c29d8d89143e362e5ad89de9b1314ec18887230f8e1a8c6c4856d0ae203f46c54d8d819e176c2a84d8b8a7600ec22589d90bb6221c3e24d898e161c744fa8d7b146a355e2ed8be4856b0ff415a8d569b0f0e6c66f898e9b0b28e46c1cb5b13d536066298d4b83e21ada15acd0f1a9626444da89b3136214ec1eb856d0ae236044a0890511821f6c3ee85a70b460d5c4bb89ad038203dc223865f07e60fbc2f085dd056a0bdc4164d818e161c8c4dc844b1359352e1c28d4b133a0e6c1ac8c53190207c46b54d7f860235f61ac83ec9af71c2c39189e29a97343c6a5899907ae0d641cd8cdf07da25fc18085a714121c743ed4d4b8622151c6a5899b07ae0d646bcc39b06560e3466f83ef02d202a40c8815501aa) (ReplayFast.packedGroup 6 0x38c61d08e2f83820fba716c9430026005c00a88a89c4f26d465bc5ef15992bfe3f689ba8d571aac0fd8cb706b22bfa661c5ef19852bfe35581fb15fe32de4ce88f513352bfe35581fb15fe0f5c65b8e2713e20c441d38c530a9a0cac49b81f103ea030c50e8a0f1c57256446c891d06220e9c5ed84d50bb217ac4178c5d140214ec3e2838d0d6e0544385881d0d36287a713ca0f0bca2f6a57fc6ab03f60f5c47a87cd143223d4713854715fd38a60c281409c4f23d46f789ee91eb177c5ed48918972224402d88f5001538960ca80af02a9388e36f86b89acf1a4437386b08d57359c2de81fb0d5626741eb835912b22364710c311074e2f6c26a854d1c3f38640b6838c9c3317ec411889a8d57359c2de831103f60e9c1eb8e0f132e24f445e8e1906ae2f6c666838d071617cc158882f1086217435589a71c3a0d6c4ba4e1d8b4e1f7a355c3630d561f2270dc01511311aae1588e1b01aa0cbc0ec86aa9c370014054832f0d571aac1024e19917a24f418883a7199a314c1958bdb071a0e2c15781d9015217cc4178833104621744378857040a05543a98077052d3856061832a9c23005446b4aff999a0c441d38bdb0be6153457f8a9718a60cac1c6838b03ea02a4699881b105e20cc70a4aff97b61964314862115fe384404a89511b6229ec49c8e1781e6048a708cccd1c2138566f98895108621bc03b8079032a064406a82970e9a198c09180470a352bfe57f88d11b6222e2709c7cd1261383e1ac8e0e9c2318bc18883a717b617cc6f9838c9c1f16f41fe45118be61442706c7ed1345382e053853f0ae138263bf8a369c0f142c3314e0581863172701c58d0b4e25fa700c743052d37fe3f689f69bfb041c09e4dfb886215826fccc530a9a07d45334df78a7e02bc2b84df5885615826f9c3110a9a0cac41180a910ae05526f6c7ed1479359e0fd83d71bde26746b38ded06b20c441d38df306562f6c1c680cf0a9606544c1857110c628026f9c311074e06641c64ded933a256446c85bd06b20c441d38db90a9a2f6c1c685f71bda21445b74df18fda28826f7c5ef17b537b61888db9065603240aa4a718a7229c23f1c5af0e2e1f8a17ec63b0ad907ee0fd82fd1bd71fa44e04de98d2626ea6f3c9bd0eee26e26f2c9bb0eea26f26f1c0cd024937863898b029bbf18a46de42fd83f60bf43f48a269ba31dfc5104d1f94461dd451042fd83f6347c6e882fc9bbb0f5c6e74ddb98d62d846ecc5370a7220626ebc1ed05450bf64d4835905f9375640e819510aa055217ec9a90b7a1f3452283d71a320bf26e9c59b1b5d37463f481fa904f209c113802304b5373e1cd8cde9b9b372c11f85870c9236da593c599164d372e11f84671b6d0b5616a82db04ad372649d8c0712a5371e23986629b8b165c69a4dc3945a1dd45154dc18e461f6a6b1c5ed0a962dbc6b187c490db16bc69a42fd9b720c4454b83d70736344466f83ed18a60cac1c6838b06020bdc17e81f50192055442a885710da0a5c6df881d11fa248449683790e3a1f726dfc5370d3e1f126dec5330ae134661cd81bb07dd21866dc831107ae0e6c68c83ed071a0e2c629832b00f602a40ec815510aa215c42e8861104608143af83029b7714cc3e24db986220e94068832a9a330c441eb839b071a0e2c19583ed015205541678d189b6f005c00980408997132c3a34db3808e12126bcc7090d6d0ad618883d707360ad268fc1fb0b7a1fa44d484c786b20ff618883d71af10ad6195838d07da337c1f780a902d20bdc06a8843107507ee15a84c703f626441fe89bf0f921f34378870706d626e44d689771073117c41c43fd935e26d44d985db0c4a0ff44db865f1a3e1f740e08b1c9a3f1c8c38e89ad17ca26f21fec6251282241446083fd06320c5c2ed85350a9e17242e3865d082a107420d814909ce29a44498b6f0ec2146a1fec625120a23042ed85350f8a153c34a86970d2617242e3865d083a05442738d1e83f707ec1fe8d669a43178c6904d518f161b521fec4c703f627c45078535133a0ad46a883fc9af71c2c35a4d5186ae0d7c3ef859b13050ff6513831110c6260c06785510bb20ff22a4ca1f0eee288a1d1c40f0aa507ee26382b5074615240fd4c6b8be217b440d454d862235ea2a4cd53074507ee0fd89fd143629142ed853516c2263c2cd8d1114621f6c3ef871d06ae0f5c1cd83ed0602290a0fdc31103f627ec50c85350bb61894201c7c50b8e1d046a841fb8622100c312862f0c5a27bc2a68a1103f6152469341fb92aa246446a83110fb61f742cd859706ae26044ee80cf065a0cac59e81f503f60e9432c8b610aae34a420b8b6e8a93255448c88d50dbe1c2c3918a1313ba1a641f58b7d0f8a111429c8daa8807100c4f7854d1422349c4aa891911aa0c442a4859b0b2e26044ee835f019e0cb419581f103ea07ec1d28c6b16de34a454685531426103c38586b89a5314dc29c8a6898d717b4288454986221f6c3ef86df0e161c7439183791426285c4ee8981151a145c5f280470a9212122a6c3111a5207fc3e2854d0b2e277437f8a7c8a9b1f6c3ef86df06ae1ac42a6832c88073444635831107ae0e6c1ac8cdf071a314c19583ef07160fb454b814902a207d40fd809705ee0a5c437886b108e20cc06a85dd0a6a171c3e28403103a1f9c4944d5f97ca262a635c31107ae)))) (q (q (ReplayFast.packedGroup 6 0x22a4107806e989f25dc2d38b1d172626e43bf8afe97271c443f0491786ca38da287cacd0bbe26cc2f789af0bb233244db875315fd09263488d670d8a091c12483ec823b008c3fa88110239052e2fa83ab0ff1051e6278dbc80470ad44da811d138239e440289bd1cda264418089b5004639d41ab89b507ae0c0473d89771282241446089ad0b5e247c47a8e51137226dc3bb8e7716261a443af8b0d0f4a092411487610a1e359c1fc814b135e051c0dd83f1073e2dbc6948b9314d1051e28782291a0e36ac1cf814706320e320a5c9ad128224144a188c1136a151c48b841f136221fc41b8a690376052c07c819a8047264418080231ceb1c1428b8e750f49008e1eb899106020fcc0dd83ed073a0e7c73d89771282241446089ad1cea39fc3d285151a0e206c412802304ba08a473e4e7f92ee1bb473ec9b9163a247a73dc36503820fca73cc2b5137e345415a87cd137d39de34e82270d8939d63ba8d409ce71584738c40909b210da717c3d71c5d39be3838d449cdb1fa431289b29c57070459e4e218d3e1daa706c40f1c0314d42a74df3888614f26dcc1bf02e6197a2a6c0c30acd131e2c5856087fb163c2b142b5823a0ad41fe88d912b226742638a2707ae15346dc89f0906320c40e14db986b20e9c1888db917b60e341f785e50bee06446f945bf8b7e2f6a2a6c54706b20f5c1d3895911b20c446888a1d065629fc2a68e21018607c40fa8e2a9903079470045bf862216fc1c648f58b5e242a430c75d1439131e4ce8385100a0e6c1ac8c8087fb218426383fd1bde265a1fec4c710c20ad447a8e6d134a266c2a383fd06ae0d6c4ba85a70fc21c744cf87531c1939b647a8e689cd71d744cf4e6993361d3470644c790c237bc2634dff93f21d346ff4e678d6e1aec39184349ccb1ca43f04e6386be2d5a730c94d1cbf17bc35544c791ea131a550c787154114f629e856c9cbb1fb45034e538eba2612728c6df0fc1391e04d8d069b2f1d744f04d3b8eba28a269cc58d1a331c2c3f048878eba1ddc5144861856a047444389a907ae365c4cb88610c4218a44cc8dcf1ba625d2430c39b07ae20144d28901117a24f4188838b10c2266c29a85db16a634ea430c3d71bba25d4188839b07160e3448088bd127a16f469c899910c2166c1ab8dd3020e391c3258053027a04fc0c081ce90c30c441cd83d70716314c68c82af10c1391e2d78379020e20e448585831342267c71cc43f162534e618885330ada37dc6de87c5080206540f28d389b2f221c4d48d970c4a38e26cbc887023a0ad44d48805134a0c446ee89750b4e1fa44cd83791b2e014c4ca85171ca226646d88d89020e160c6438e469b2f169c49f8379123e242c48b89a1133e26646b1c6911aa9221e15a811d1b2e394c4fe881107ae373c4c7888706b20f5c6e7898f073623c44b8893506223444518871d0a9a36e4629832b071a0e2c1f681f501520bdc6b18d2b141a396e1bc836c9cb314cc2b64e578e2e2c0a72ac109069d394e40287e91c9e0c444fc8a17125a23a44b486250a6a176c1eb839b07162d4c6b7491f8b5e247a602c1070b363012726c5af0e2e39261bc87e094cb165c5324d978622151c6cb8e4d126a23c450d83d707360d64629832b0a9a0e2c1c68ddd07da07d40a4815105ee3922728c53b0ae2198c0798ae49c9b151c15a811d100a37747268e4f87ae35fe1cd8d7e9c9b0c4450b892d11d20f5c1cd835907de0fb41958c53071a0e2c2a681bf05ee02a40fa8e4981aa210441f8a691b5a0a5a707c4f50a61365e2a38e0e9ad310fc2bf8a0c910f188431488869993168c6fd48879ba62832201c58d14f615fc086858d18ba158471d80ed080e175c03587ed09f6130215ac11d056a1fd440742b5856a267451283610f961b7c37e8d9714390ad615a8d1713f629141888d691992286429a85db08050b3e712838c856b35a416789a7143237747248a3706b225b44988547062215341eb839b1a320ad41c6838b07da314c195807b029205440fa8251048e03545be88868edb22843b64e4b887e2cba724c9a71c920e6c1ac8d1118a628bc0f88d789c93204c08e4e458bc23912423ca3d0d2628ba167cd6916be151c6a9899b108e0b3a723c5010ca1211e72387c8859f0c4468a83d707362dd41c6838b07da0cac159814902a20b3c18180d5108e21ca723c6df0e021bd44ca8a4f133d368e1cd8da29ad31fa46b44e4582921722721c047090120c6418885a899f198c267865e9c83090436e4e3f84760d3271dc17b017a03b271cc7e913350e9618883a49abb1c345814cc98c4a35721d2c3a5199138ce1cd838c9c4f1fa449a4b7786220e945bb46ab8136025c33246598fd227f21d4c7e9148907ee2ef8acc823b1aac0fd8e27135e26d44c88e33159a17cc2fa865902390be61d482b1071504764d78941120a23046a389771c721f743ef86df0b1a168c4d889ad008e120c71d881b105e210c71e82f914be03dc0dc819b023a37dc06b42f98dbe38fc4de85170efa0be271fc6df0e3a1c444db89b908961e245884e3d87be0f7452f4e3b8ed21d944db871d1379120e2858447090519662ec86210c5219644d8858d14f631743ef80f301860d5c093811f12ed38e61ab8e3787ae38c2719c6ab03f6389c4d789bf132238cc3e44e358b4a37ea719c6df0dfa1c1c4db8a4f1359) (q (ReplayFast.packedGroup 6 0x233a75ccf250f862d8262ac011001e00347ae8f191eae234c4538c551de2236c0e086291d7220144798f0b0cbd3bc6007800d0022151c74488df1d163bc44794eb98022003c006801f1eba3d5c4538f1911a60704314865f0cc6176428b8eb90b4622ba62ac011001a003c7ab88a70fbe167c78c88d311b618a40e08c550cbd3d7e31985709ebb0044006800f1eab3d5446b4f5b8a76188c2b84b2d80c604ac59681ce9eab1f3477fc011001e00341ab8eff11f63d5446b864f06ba22a27aac3570022003c006864f11523d547abc5a718d13d561ad88a69bfb166c6fe4f4f8bde2eca77fc00f001a00441ab864f11523bfc1ac88989dff3d3c47783571eaa3bfc1ab8f569eb316a42534f578022003c006864f0fba22a4405880511b63cc44794f559d12237c008800d001e1cac00f875d11e61d2c3f388b6805f00ac0178ec58e323b127a7c357005a00bc7a74f538a6615ca7a8c239191a3d3413f4f4f86ba0cfc4614f4d85c60c327a5c1070b2a2bc27a4c243011604427a3c2ed04853d16008800f001a3d1402388af0b52168c46d88cf0382033c08f4f458242048c06781c11d16236a7a1c24306a93d061b7833e85b30b6416883ec8a3b13a428e44eb8cca13ac28d4f3f8822299a79ec02d005e0ef41a04eed9dda007a79dc5e50ff13ce64028afa9e6f14d42f285509e6b145c3d2422f875a08ba159c2b307d93cce2c785649e6317bc5ac4f2f90ba0812796c5e516b13cae1d883ec9e531c643f04f278bfa159a792c3b116ad3c2e78588da8c4f189c7034f238fd621f2790c7e910ed3c7e3f588f29e3b033c7804f1b8f0620da784c0a902a500c6018802d1e1121ee411887a9e3316346344f178022003c0068f158b2616b42d488d3114e232c789c41b15a13a2e008800f001a23ec2cf8e8a98ab176462a4f1187e605bc1f6417582ea05c45d24f0f8c763aaa786c67702713bb6018802f1dd93c2e008800f001a17642f78c5511f53c2630385668d4b1f14352854e9e0f1f3446b4f05820a073a781c6950d2e29a2780c1ff06593bfe032802b005e0a1414482e106193bf61c087de9de30044007800d10163bc26fec02d005637f277dc7690d2a1a5c5334ef98d161f4c3434ef78b3e31a277ac44b1801383e0a0813d033e073a033c0310056019c2538e0f09553bce2998a749de31d7400f4eef883a10545334eed8eba1aec46f4eeb820604da774c1a3039d3b9e2c485629dcb0dfc771c0e906793b8639484aa9dbf113c2288a609dbb0f0c1e2806e9db714d46c64ed9819e154a76bc52b09513b56203846e9da70ecc0de83f49da31f041944ecf8346073247cc95b002a004c47c4ecd8d2e0c4c3e24ecb86e60d32764c58d0afd3b1e1d3832a9d8b08e41bb82849d87031418a832a9d830ec41ad83310652032c06287c106261ac43b387690826299a569c5630aca062c5694a6d8d3229b275fc42d098d3af600a8017007d3aee3c586d69d7300b401885689d6f1fb462c85d69d6b160c759c50115493ac638e86b49d5f0b1435b4ead8866307a734c40f0a9936063198a02960f14d42e448bd817603b2124cd810f790796011824903ea26941eb81e517b616fe2f28e6883cb22f449e86571d5a269c2df81e488030d6c06a42af83b20abc14b41e5932e240445e893d074e0c445ed876507160e342ec816d0ec61d7470c8823106620bc2e08151108a217c3e281e5040a207453f832f0802030c5838c5d022e15d44cc4ead917a24f432b83a706222f6c3b2838b071a1d8c3ae816d104620cc70c884510be17043e281e5040a0ca41978363160d3aae223856c9d531bd44cf4ea783ba0812752ce6b13493a8e38087c883eb09240fa80228b7f0e9c1888bdb0eca16fc1c6876302da3862750c6ed1b431ddc74641f59c9e0e9c1888657125a23a44b483d717b60be41c5838d06b205b426a8833114220bc1d38311126e29fc195876b03ea02a43a1881d1b4236fc70c45bf874e16fa74fc74d14793a763f68a18960f05440a480d484a3023408842498046092412889a906220e6c58385ad0b3e25d44cb8b8186b62d5a583c807160e0e6c1eb8311100e0cac1f780c303663a744cb80cf17013a76403860d0ad21a3c34484f709ba1f6c24c852e9d3731742b2860b1d33122c74bc407086d3a562fe85629a8b1d2c50342518492008c1288e4f14850946727880706220f5c1cd83591a2228b4629832b07da09441238e950b5a167c6a24e958fb61c2c51a8b7d1add3a4e29a8a8c8493092468b89a69d23191c3228db69d1f19142bf4e8d813602643d24e8783021a3a5e8cbd11d0d3a2e0168031119e18342b44bd1813e028c5e8868e9a8b262c06789f884930d641248d07148109261ac8d0706b20f5c1248d449d1300bc01886ba9d0f027c051868c9d0b18342b14e83807600dc2b94e818fd2246273fc7e912a932ee2ce8cba9cfb012473cc05b112d39d62e785c702a205242f18a669cdb1d2c5174da38b2a36ba683c3d70736366265dc60d1bf5313e6888a10963b1fb450d450f8b3a17f46fd42499b46290208ec3611975008e15a80231cf204741eb83a1136a264456685d90bde177c4d789b30a1e26b448b89770b4e15842b1840f01ba039c6278d07163a2e4c4dc87e10e3a09244db4e5188961b0c3df856c9a0f250c46186df0dfe26dc35b842b0866) (ReplayFast.packedGroup 6 0x18a45f24a9397163bdc54989630146027403084a90956101c21d87cd0142027c04e808100fe020c1ab8ba1127604fc0a080bb01d221d411f8e2d050e0d8449f4a939dee258c051809d0e1a2a4c25484ab129e10fc20785330146027c2b686210c52256c34385d90a9d3bde2b587c90d7e028c04e80830dbe1bbc76e894a9837020403f8083129e14cc2b68c1b081e153c778c5ef0bb625cc3f489569ddb03a42b14edd89523b542554ebd8e563a461bb87dc9d170d447a3834e9d1306245a58ddb803603ba6e6c33b07730ee41dd806e9b971c6455543ab8ff21d8c1d58b6e9b6f0df41bf804e9b2b16342b04cff8a823652670c5d70fe206740bc816298f33b443584c718a5616743424c69846e1b5a285c5110cba197c285816f105931562fe8ee6979722e449c8832967f016c451876a914f24ec00a80170026229a58bc5150bda032a0dfc1bf0be2197a569c1ab022129be0c380ec91d7126c5a542ff85fe20b229ec3f90a7900360068edc91cf003474848e3801a3af246fc00d15a5236e0068dca91af00346db48d3801a3732465c00d162d021e0068086810b0034042403f801a00fa044c00d0111010600680409187003467f4043801a010a45dc00d19c122d60068c788c27003430948b1801a31c244cc00d14dd01be006806e904b23dc04988b3019e07040178201024a376c412804a875b136425f42d5858e0c32168c17d02c50a8e16082a283f30cf41a0837d0439032e314865c80cf1a4401880651b56297c12b82b71035019611482d50d8900c60fe81f714cd00be0fc8313065900ae39488ee804316a469a4011819e22fa007c3770e561f92006ce8911be0044007800d1dfe00ac01088bb06f20dd401788d6804300ac01088c31dfe0044007800d06e6235c74488df06de00be6d3889880433a2446f802111d61d5c4734021801a004400783ad11f6044c01888e31dfe01944798f07001a004400788fb1d12237c0178e8b1132236c010801f0df22f2c45785a30e2e019a010c1c11d12237c008800f001a00bc44c81ff1e32234c45a88b100421c4479c85a31e8a232c59f80f7008e2cf4776848304b6097c065841905a220b2475c00d0022003c1d688fb0226019462a48b7834a0442032c31d0062238c0158e8911be0044007800d0eba1d4c47588b70f160194247c715161101963c5806500220e0c78c87111aa21b5c120830b0f6e31f42478c68875b033c74488df1dfe08041d648bf8dfe3bc21d6c0cf1d12237c77f83ad03fe22fa6fec80711df16a43ed48bf9d12237c45a8021065a0cc43e183af1bfa154a1d6c8bf0022003c006802b06ee3d52100c3ad04020cc2467c44b1ead00c674488df0022003c006802b00620ddc78b48c78a7622a63198b5a90ef0894079835480630044007800d1d12237c78b80310022003c006889900563bfc1b983791152233c453403191de236c46388d31d12237c008800f001a2264373802b11f63c841b988a918d207fc2d188cb08963bdc479803110ee3d5e29d86230ad93bde008800d001e00ac1bc88a706e622a474488df116a22c40108ec091df3a2446f8011001e003447788fb1dee3c5a477c011001a003c7ae88a7113200ac77f8f6511de0dcc7ab4f659d122e3c46f4f5f81ee3d7a7b1c14f07aa066a7afc6351b793d7674488df0022003c006802b06f23c5a7abc8a9119f033c4674f3d8dce112c20d8e429e4714ac7704f15820e36bc2c3859908d5233e74488df03fe359c198832d057a0ebc79148c78022003c0068899119e231a327c0470c9d231e4638f3d1e2a230a79ece891a22237a78ace8911be00ac008800f001a0dcc78b48cf801a00440078f15119e22a278ac00d0022003c74488df1e7a23cc3a98f14919f0044007800d113200ac77f8e8911be07fc79083791e32229c46780cf06620ec478f4f239d12237c45a80211bfb134c20a8dfd16dd3c8674488df0022003c0068f17971e235a78ac7ef116d3c0608783549de714ec7af4ef183fe3c043e08a7c9ddb3a2446f81ff0022003c00686b11ace1a4c47188b70f16354436b843f044a11f412b850905ea1eda75cc4130d2a1ac26fec8b100420c541898a6898ab1f9c479402b801e0034008802b1ea92c7e0798b1e965b0894142411f8382047a327c4450901018e15b825e80573a2446f8c55119e0044007800d0c9e22a401588db00c623cc4038f150fbd018e01588db001e0034008806310163bb2031cc55119e00ac46d800f001a004432788a91d12237c78b87de805b17bc75c402b801e0034008864f115231544678ef111e600ac453802d069e0f440068011001e373c791402d8382033c77f8f0a8057003400780111de223cc01587df1d12237c62a88cf1bfa16bc46988cb1e423bca015c65718aa233c016802b1eae234c7ae88bb00c62cb409b8f6181e6377a031c063005a00ac7074f5d9eae234c3148c55119e0044007800d1de223cc402801f0c9e22a477f80cf03822d8c2f88663023e0044006800f0c9e22a477f80f301ee0d3c1e881c11162008466f83f3075a0bec7234f57802200340078dfd114e070462a88cf0c9e22a40678ef111e6201400f8f57001a003c0088ef111e631544678f218bb63c827abceff0022003c006865f0cca188428b88af0b2e1604785c0f3023d3bc6007800d0022193c4548c551e62))) (q (ReplayFast.packedGroup 6 0xdcc716802316c6251c2f78bd38fd625ca5b2c771014602845d5872f12c61ddc5b24ba1929e027c2b580670b6a1dc43518ba100fe258c3bb896b0e522f4c00d801d17c304447454ba18a6609244ad86290e2e1b5421f856c813f16d404f896317da019c3b885b5013e258c549896b16ff1dd45f04b799a8e2da63f388109527028c0508a558e221eda47bc5a71725027e2da83790492256c314856b00ce028c04e80830d7e1ddc4b5809f129e2f544a585af0e5222ce7708ed50951027e35f856b013e02742d38c4d027e252c079844b0ae920964b18c4d17f116d64b785b5171e258a3ddc2b7057a0fd2332c4d509a219922dac96f00ce1dc42da87c88d5b18b470345b58dbe1bf478340678492019c36f82ff12a61eec4b786fd0dc61bec37a8a93127e258c621894b12d63bdc58482390b6a1e2c36c86ad0912159a3ddc06711662eac49f86ff0df2252c4b587bb129e168c79c8bec8f77019c36f82ff12a622cc5d5893f0dfe252c37c896b0106020403f88251c5a23dc1bc893b0492256c5b185ef12e61eec79c878b16d123de124895b1246253c3ee891f100a24ec4b985ef16c52096124895b0c520dcc3ee891f1246201449d8825129d22ce124895b00ce0bfc4a986290dbe1a8c02f89630dce1b84372893f12d6252c1bb8b79189a2e844a7822115ce31b42d78805127620964b981c10bde197a17fc6df0d46017c17f882512de22cc4b186e7127e0ddc5bc8ba1044122ce412896f17562fac49f86ff1295209636f86fd0dc61bec49f896314aa252a17fc6df0142027417f896f0dfa1b8c49f896306de2d4217fc6df06e61f842cb894b0dca1bfc4b18bab127d024e34886c480cf019c1eb82ff128d00b61ad802c80cf09244ad8b7f12c61a443e4896f17fa254c3148e510d861b1421f8451089e08944a5824912a6258c348895b01460274033894f189a168c4b58c0f09461cbc207893f0d620c040ff8e7b1879019e4a5824912b618a447b8093010201fc45980830a8e14cc6ef80f3037e306c54285af1c5a24ec5b1835b172e03d42f6806710492ff63e4896f16fe258c348856b1b921b141128bfd05ff1fac17f897297fb09244ad808100fe251c1f28ddd1d96250a5e7c5db0cbd2dfe5e7893f17562dfa5e7c6af12de2f3c5f6c9730eba25ac3888c3e97b3020403f805f00ba0f341f2833b069a2f460f4821c979f1a8c12286af12de020403f805f0fce1fac4a383e517820dcc1a6823f043a249c19d8cfb0ffa1f7a5e0c24900452ef63bb896b100a30425dbc72b0f6d2e86050809d051207a41434af5881611aa17fc753181109261248ba112dd09265db894704920f5c17f894f101625ac57a897307422ef449f83011afe0fb44a18c49182a24ea5dec249101625ac17f894f0b3e0ddc6728bce976f2e844b78249101625ac57a8c3712e52e8617f894f1742254c5fe87cc97430bfc4a78a930b422f025c2c7f112ad09265c2896b01460bfc4a78bd10b3e25bc2d0893b01420da41244b8585fe253c5e8859f12de16845d0893a96bb0ecc23bc5f90ff10bfe23b8b850b56252c5ae896f05fe30743e444178bee105c2a74b8595ea25cc23b8b5d12de2a4c621807f0102020c5f689570bca14d45c2895317b20bfc3e58b5912c61bc45de4b85813e027453b814096bb027c23b85ad013a151c62180a30d0e18845c2837f027e03cc5ae8dbd12a52e161bc809f013a01740a0813f017603c25b5c70b1c912d76603847685ff11dc3e687c906ce1b7c5ae42fb85f60bfa5aecef7127d2d561b986a58e161f722dbc6a5084111de5c280a3013e11dc621868b0c422dac4b58af512e62f4429985710ada10fc2db85a912962d6c5aa89628b6f14cc49d856b0a8e028c04e896f0b6e1f343e481170dbe2d742a94ba18f921b7c5d04b6b95ea25cc5c284770146027c621868b0ad6020c03f8b6b0ca911de57a8973178225bc405896b00fe020404184770bca2edc4ab4c49814202741ab836506b624fc4a1875d12be085c392828897c7033c1984b9781ee18f42b84477927611dc4b5880b172d2f3e624895e97431f343e48ba10dd2258a23bc07f0102020c23b895715ea2eda5cdc705160b011c1b28b0488ef2bd44b9893b08ee257c5c18bce88ef24ec5c2809f0b7a11dc051856b010601fc32a8687172e2e1429987d31e2d2e1649d8af512e6028c04f808100fe020c4a98c43178225bc2c98f190d0e202c31f896b12ae2e6c4af85350bca3cb44a18abd0dbe1c8c38587251296258c49f87771e6e153c73b8765082e10445c24b9b95ea25cc5cd8f1895eb2f8c403896f10122bd2529c70f14a53d7618083f498730f945674be38146027c5f1868b17a201fc0418c3912de164c4154c3997c6028c04f868b17a201fc04187e9187219525f6c0a3013e2fb43434be38c0211da57acbe312be25ac5c1893b15ea0d5c1b3835d127e250c10b87fd06752fb631f8a9312a52bd657a8953152616ac3e8870112952bd62ca8af512962fb43e54be397c625aa7aac33f017622c20dcc1b90cbd3d1615b83ec84df0d54137834e9e4306dc1f74e799cf2146a624c80718913c662c98bd09def028404e823906ea0a1a18dc81f06352fc623486d497bb0c445ee4a939526252c77b8963014202745c58bf09e2f36742a74f07961224fa5f8c7c90f9a1c1c1ab8bf09dff) (q (ReplayFast.packedGroup 6 0x17bc3148bd50a662ecc5d2856d0ff2032c20e817108a21da473c48b3916609ee02e827b009d352e01189aa9a930bc41a64d31835a06bc1a74cfb857e0c2a66bc16b1121334e2c9857e9903090436b4c4d8eba2702624c5010101310e3a989b6987f1d4c4dd4c37939a07fc4c94c3180d2187a615c9d3182b1d744e64c0d817e058a5fac6f7083630aa471c05d0026238a5f1c6910d861b9c37089a497bb330c4f885e5141d2f4e0828580978b08d41a6411f819e0d6c08f4bbb839e07440c0804d02792eae02e8015002e004c4794b67894e12a426e843a966306ac53c4afd85de01fa57ac10f0b0101fe02e807e8993132451841f5848a07d23cdc35f1e390ad618e82b48f331e64047879a94af14d473a4031804e00c24b9c03b1dbd079618e81e492df00e46d5496b91c235224b3c35b1e4908be1ac822e87d71a641f549638dd63bd24afc5891d09256e1588c80929f0b9c6eb494b89f62bd2151c1eb0545251e519874d1469229602e80150026005c452493b8eba2692264c4c9147d235e5988248916f02fc45b424980ba004c00b8015117502760d683548107269c11c8a368103017457e407f802a235a030c9fd1bbe283202ec06112be01744a5807f0e4625bc38f896b0e1a258c393809d1a2a295a03fc083010201fc04e8e2d04920d741ad896f12ce24ea124c083010201fc04e8e2d049225cc5ee8083010201fc04e8e2d129e0ca4041808100fe0274716839b128e09245e9494f80c2352c4af424992b6253c030824912bd259e02e894b00c2257c4a9c37911e902861d8835b17c502764b3895312de2fd44b3835700ba252c030895f0142027410b87270511256e030895f00ba2f12124c6b5081e09244ad85ef010201fc041854f159a14d45b34b7f87ca0d524b3cc0d12a701844af805d129609244ad8c3106e6253c67388f512a624ec0e0896696f7006410888b092cf09244ad808100fe020c4b38ef10cbd259e124862912b5250e0e0893f86ca011c43ac123163e096a051c5ef00bf14cc78b405d80c2257c02f89730492256c49f85ef129e01fc04080830bbe255c4b3896f00ba0284051871d0f6e1fb43f8879f128e21d45d58022927f259c4b7805f12e630dc5ac894316f624fc1b28c15127521d64b3896f00c2257c02e871d0d6e08445bd805f12e6310c5dd842b10ea038c5bf8562986f017c4b9824912b62d643fc8399182a24ec0e08c36982b259c4b7805f12e62d644a187f907322eec2078c1506fe253c61ec33d0186155a61bc96712de250c5bd893f008e049460dc0c318230dcc19e4bf399ae10d24b3c05f00ba092405180a10f8e1f2436f880f0f79017e030895f00ba2fcc4b7808100fe020c3f589470f921b7c38386b7127e07c455a8b751c5901765dd84710492256c040807f010625ac608805f12de01744b18aa50dd61ddc4b389730fd2255c32886251ca23b244a9496792d609244ad808100fe020c3a689670fda255c5dbc6250bbe2f9202fcea312d50176030895f1776304421584710492020403f808318861c2c35b805d10221f9c3f4879d0ca235b436b846903d22edc43a405d80ba01844af8c110e16310c40187db0fba25cc1bb8b7e80bb01844af8c110e161adc5dd842b08e20924040805f00ba020c60e8c1b0fba1e7419987e7079d30763fe8810983701844af80830e1635b46da8468982309244ad896b0a2e253c124895b010201fc0418c1b12e61d344b387ed1821306e124895b010201fc04187e91823255c3128c0f8bb61972604c6250bbe1972603c32906620c5406a4bfd8eb220b25fcc04706ca097a5ddcbf900c22eea5fcc06112be1b7c5c5896f0e3a1c94385896b127e258c1248d3112b52fd61b3893e97db18a42ba4beb820e0dc41a84bd9803203b25e0c8b11eaa00647454b7b80c2257c39280a1013a2dea5dec0e906f60cfa5bdc21716f52ede62e80bb14f52e862d38b8587021f825bfc24912b624fc040807f0106169c2c6893b12a60d940e086290cbe38dc2ef8b67970a251a43dc1eb04390ede43d83b696cb03a42b34a9384660d3252ac01901e116d61bd85a501d2334a169c3ef07ea0b4c18142ff803207a4458409f81e62b02033c01b01d9018605180a100ce1dc42da8b650b6a027c4a98c071886019c351824900ba24fc17f8c5d0b1a0184076837315f229544b18b9312d62dfc4084a5586e61dfc5de89670fde2f62030cc431b2a092403f808300c2006c086843714f62fac3288b6712c50bfe04f89530b6a019c35180a3013a01844a78a5512c61ddc4b582ff1296165c3948ee10952101c21d42ff8b6a019c52a89630efe259c3bb896b013e37244a982ff0ee2028c0508047083612043dc87b7087e1f4c124807f010615fc3f6865094ab16d404f8dc912a60bfc03387710492256c72b894b008e106c6d984810a2e10fc4b588258e221b5204fc0670b6a1dc4124895b01460284314809f127620944a58ba1127e2a4c55d894f12d63cf452a8962974316d40338771014602845b2cbab12c61ddc5db896a952716d4412894b0492256c04f893b038218a40338c430ee224fc1b280470dfe2aec4b58a9312c6112c0928e69090120962b585b500ce1dc45b288251756168c12489230e2e34d41b98bc1128e1fac5fa881096cb09244ad809f1276019c2da808100fe020c4a78b651742) (ReplayFast.packedGroup 6 0x415e1a388110fbd410e17682e903de427420786df03e2410a19bd09d20d231640459093003a0064207843700d601b426e81630bae423c84f81f10dbe415c0f887e918b61b7c31f8c5d066e1cac84b433783e21fa436f822301d20cdc85290a321532734853ca1d133e245c4c250a593d626a45138943131d428e62d86b0a1431d4c519509f83e21fa417182f10dbe1cc43dc90570c7e203a84ec2f1213a122c11e509da0d23164178808b003a006421b806b09ba058c2eb87e9047a11a431f909d0e22405284ec7e921374054820c2e305e2410284cc29f03dd40968128a34a12b1abc4cc5093a0d2424c359908f0fda3162849d0692126122c20783cb2122423c3f6801505e208f462d87e903e21b7c84a8729212f1ac45158a310e9a28b284ac6df2085424e00e8439086a1acc26c908fa11e42460d781a70bad423e00a808105d207ba846c2b52117275c4e6875313a142268409087804630aa842c17b02c5420e36f87250046270c4e389cf20a22742840c02313ad41fe3e4802313a92afe1888abea0fb28ec5168753148541ee4dc89b11376258c4d650799342273c6bf89b8997b27dc65e89f8a0ef28f483ac74d148903c609e813f030203c2839c6990d8941c650f89cf1372373c4c3506f93a626f45118dcf131541b64fc8533141141ae3a68a20a0d31fc4833c08f20cb02341f250638e9a14cc5035061938e14cc4e2505f803a00642eb816300d610d424d848b0afd417651f8b7d1471416e3f690598fd2405280dd01b13e5415e62d86b120a54156829904f98b6413a829ca2b140628a44f0905188960faa827c6b10ea626ec0ff89a2a09b1f24825ca3d145e1d4c522504398b6410a704ce0914794126515877f1451411e68a87d0a08b1f2451b50438d621f245175041901e1ee281fc33b06820dc4077503d99e640c64f59031148540ee1be833aa07328343148a26a03b40745015037943e18a45025035941218a451150338d9227942258a06a063283451f8963147140be504902da05215b2815ca3516fa28ea814ca350896279a813ca2b16fa28a2812c74b1465316e62d8a2b0d3228a274fce9f1481408681090238f922912810d0210f923a7a810c7c91481407e5058629144940763148a1ca03717bc50e50198e9627e26a2ca031a8a282280bc9c11baf375c4de501599e6132271bc9bd1c6e26ea809ca2f14821d745225011892e403e26e8434a01b0d5c1a8500b9dee1a1a804ca390bca284a23ec44b08f91e0611487810d89401e26e84e10d1d0afe3dc87b305be0afc390830aa00b2ecc2a7853513fd2cce2958b32a007042c2c35001842e1c3c35b4f3381d23cca7ffc70f0dad34fe0a48d3e9f1f3e3c5034ffd933a1c0c5114ffb93a23fe63a689d29fef0d2c36e4ff58aca33c40764ff3846a0d4a7f8c66f0cd615827f7cd4514053fb64fe8cb3996627ca7f5c57d06a93e1e5048f8714053fa623280429fcf0ec41f74fe588ce31ec1f083e304913f8e57e86d89fc3119436e4fdf8d1e191429742b38cde19b43dc40638566018a6f1c1bd1bc53f7608685869fb7031c01847958f2e1e544714fd98a523f5e00688029fab21744174fd38ea628a27e8c36f19193f3e23284670026010a7e6c183039923fe00b8013002a23fa7e5c24111b6161a7e4c70313413f1e0c480ee8a3b120428e84849f8b0a1c14282c506193f0e1b78bc49f833f040c48f6701dd3f067dc80ef1f7f01bc7dec4330ac13ee603581811f713eee1e6806b0306062c7dcc52f0d0d3ede45880ef00d208727dac75313c93ece36b824111ad3ec61858c7c9f5f16847b385629f5b084419f4f999f32281a7d5c2190d753c6e3c28f1a9f53039419e4fa78bde1fe43e6862907cf0f9c32f45cd8bca17327d2c30f05953e8e08c88790b5e1cca7d0c37906ee013a7cfc72f0b463e761bb87e09f370da44c44ecf8d1e3b3c3424bad8bb62eb27ccc74d14110a9e16182a69f2f09041a64f95860239ea7c9c6d71aea1b627c8c2110d753e3e3a98a0285430a8400a47af8f5e1a227c6c3e100293e2e3a68a0687830f041df806e9f1312bc4164f878eba28327c2c1a506a93e0e3a98a0c9f030d9c4cc4f45937227d44d089870b6a278a15cc2bd1e890ace15c82b29eff3dfc4cf86f114513dfe37186fd13413df651886fd135136de51285db1431017602e8db69b9b01746e6400d80ba0032473c05d11cd237e02e88de91b7017446d48d380ba234a465c05d1195005602e801480270174009401780ba005a45ac05d116931ee02e8c7a8c2701743094b4980ba2d22027c05d009d014602e805094f3017453c406f80ba01ba7bdc7130f22117436d4bd786ea2f5a302c05d0c1218140374f7983063b8a7bbc3751b113dd61ad8ec29c23017400b8e109ee71a2434684df0a5d3dc64058c62877301741dc4f6f85923db60c583cc9c37017400b8e1a9ed70174649800c966301741a886d916621b5a7b4c74d14653d9e02e860b0c1e01ba7b2c05d002a004c00b887c9e7318a45ad4f2589f6102c25f4f1d821a0d5278cc20b1a093c26045808f08d23c1e00d8110981b06946064ef783020732778c7090dad3b7e0c086869cf30b8c3db4c4d989a26f273ac77f1375313662689b69cd30e8479d4e378e9626da703c85d040d375e3a689ba833317342e381991e11372608580849b57))))) (q (q (q (ReplayFast.packedGroup 6 0x1752873c5d921c240fc5e69022a1cb317c01687e905d210ac21284070d66138436f87210e121c7487290e70cf219ec86e8bb50b0e06ac1f250e9819e155a872c61f21d243860c490e098bf0ba401690e50bfa15643038c5f21d62f84876c72521993fe64e88ff913ad43ae30390218dbe408262fc02d21ca0ba436f87090e3a317a874c02313aa264c4d589c306c22efa62fc5fd0c0e10c42ac8c5f21cf15fc86e4c5f88d6023427a8c5ea0f741ec4de50e585d21acc01684e10dbe2d2c733871f0fd24082871c9c503ca26ba870c18b0681430e1b8833e85d31fb4174509b9856275a843c1ab034e03040425041959a2732174c02d0ba20ba262fd04107c92ed61788c5e85d300b487086070ab217f45da82e90e521cbc8468be190222be2174cbb505d200b42708e9921c2156430385fd086e00745f083e5102202343ef879d068a0ddc36e873297c31cac3888f4707ca06ac542908c976b00b4870860721390f2e4308a2685d300b42708e9921c218242ac857f0c0e157c2fe808f01160bc417682e307960ba400d801d08461b7486181cf176a1ccc40890b6976b1cac3dc80530faa2ed45f042e9805a43842fe808f079613842ac86050c0e103c36f843721361ca4397871718b60b8c174881115f20f2484382cb146207c435850e18fd200b4270843d213a1ca480a402d8fda1fc401650df98ba163405d8582a1af167c84150d393ca268c5198a0721ae2622831d06320d942e626c8409086911862c084610afd42ae083810d007e16ec203857ea0af30342eb4c55954a161a2eac7c9066f2754159c1e5137d00b63f48c5521a60f94047833705c60ba417682f1005a1acc82b842b086210cc04390ab0ac615e42ea80c1068e15ec07f86dd0ca60144159827f0b3e1cda855c0e301c20f24165806ea0af315431090d307ca0bb401686b307a2103c855871d0e161c943919057217240b483cc9d703ca2702816cca121aa14cc816856d20f641e422581e5138543564e381e5136142e6542837301e60cfc0618f8b13fa28344f58bd514713e2e7c58ca0a15b1d344fc4f8b8aa636f47c5906ca0af0bb431f9057150a4332855d0d307ca0bb4178808f0dbe42b485590b90dba4352855d0ad18aa0cdc86983e505c60bc4047802d0dbe18fc1e5880f0f7242ac86f9022a157126c24584252156160a86fc63f21a60f9417182ed0d661b7c86f90e1020e0d42870c05104fe008c80b89d506ba1f2a86fc6df06ae1f2c74f50db8e9a2902856cc55066e434c1f282e305da0bc4047802d0d661b7c85690b90dba436c1b8833f01b6021c21290dd8f92427a86dd0d307ca0bc4176808f21721b7432985d50d661b7c8688357068e1f4424d84990e3e109440680871d9e436606f80c0a1af112c72150ad8c7e2fac1e5880f0f7242b4868cf5506a142b61e886df06ae0dbc86b4c55a1a60f940478c59066e0b8c17482ed05e200b435983d10dbe175c3f4908521a2158c2158431086642b404380bf02b60d44037835705960f24556837118aa42e436e87d18fa2427e51e89e91416414451b4c558dbe315484f90d78fa228944d38a411f2a2632869c08d18b24242868c02d0d660cdc1f2808f05e20bb462c85d7210a434400d80bf06a2435c85c86dd21a61c8c7338a8521061f643ea84dd0d09434e1ab86b30dbe434c1a09069086a1c7c81050d38f96434a719c3111c65435e1ab86b30dbe161c2c0848b0fb210d423590690e1e0d041c18f4b00461f3c4ea50d187ca023c62c85d7210a0b8c17682f10d66021c6708163080e1094214817d0dba0d0486890d70e3a420c2978ef8a1af1b7c86ac7c921a727ec4ea8a3d141628dc4df83110a662a32868c57f0b0e0d1c083805104fe431c38e90cf8b26433684090cb9bae43260f28ffaa18f1b7c8638a45131e2d7c4e050c78f9227ec4ea898d137e269c862c311074e398a016c7f10059430e40787b90e6100b63f4802ca18330dc4d550bb8b1242ea85fd0bf0bad39d673a89b8a17f42142b150bd8c92005c00988c2a17716042bf88e308c304342308042805b00b480a50b9891642ba85bc3770fbd42ae0868086805b00b475b83e521560b8c178808f07a2103c36f90b50c7e0acc84e87290e561c444058af920aa350e4eb8d43146142d620786df0796194c84f87b9101e3174394872b0e22030c552858301e6041c12790b39352263c63fc36518fd093e854875318de428c3a989a3144226240e0824ea1633f4c5194eb7811a3ada855c08f18b2175c8559014a15f101c23450ad98ba169c3ec8351017e0442855c02d011642142b182e305e2023c36f909f0b3e4132852ca3f0efe28e284fc3cb0f721f4c40743cb89321374296402d8fe200b41e581a707c90f2e01683cb18e6175a84ec6df2099421605e9084a12f3a7c522508d804642344d5402d805a416282bc08b011e415c2bd8652805b423c3f482ed05e20b8c045808f21260f2c19b87290e561ee421e8ce910161f5403690690bae0d4410e86530676041c01189c513ae272c4d5802d12f133a621c843d003633a2849c49909ba10f2847c6df0fd24132834c06b00da0f3219bc33720d23adc7c65043876226da19bd0691d6e00541748081066e1acc0f745798af211a275bc1af034e3ada19bc7ed05d20bb420786df213a0cdc0f781f120861ca43f48c5b212d) (q (ReplayFast.packedGroup 6 0x167c36f87290e221c748298c5b0e561ac457c905320aa4332822d0450fda1fa48105045a0ae4114016909d0fda423c204801d0fe2175c00d86df0d661c24390907f1e86431e1689100a13b1fa486387ed21391ebe3d78686a18f415c20490450fd21fc42eb801b080e1acc21587212256161c2bf91290b2a0b448428341218d44ae01690570036007420490450fda1fc435984250e121c842eb8f430dbe0b44842834122853d0e04591291e8541163f4912b20ae1fc43f69045213943c687b90f30ea643c2896c11106a94116310802d0dbe1acc212842b0e121c8489690452262275452289fb196e2892898d0470f960d5c8a4512d8c7e437287fc9af03fe265a87cc2e1059543be3a9901aa1bf13dc28287b8a1af28cc4f28a0721ca2a6a61fcc3f136d435614d81eea19b43bc4d45099a29a27e27aeca3b1eba268a82bc7f1087140b61a081310675402e2f789f69ccf28f435789a29a0f426400a45bb802a0a7c11d81ee88731fa40f685bb1a0e10e26d2c023226a44dc2e9c74b139913ce89481108873174c2dd843903da00b436f84f30e521cac8678e7100d613847338da51f4b1f643f68023069a273c4e88e95844a2df26d2c5631d2a415c324846b0b06437c6d24e958fda3a540938225004644c274ac0ed1c76006405d85d706aa090c67cc08f19f1399e867872b00da41a4733855d0fb20cf2733caf90faa0cec5e88eca9a0f1c4417445d38b7610e42cf8e9503da43ac27990cf101601ac26e868f0fbe04b476744f383da0ba221cc5bb03da10e439482e98fda4052128cbd120d20cea0f6c7e90b761c7473381ed05d209442fe871d08db1fb487642518bfa2f820f6c2511cce16ec3f681ed0e461c2c2c690d683db16ec38e87251cce094435984330fda0f24016856303da11b427988110fbe0d5c86589d7148626a468389c089e743e4087913c88db1c7438587990e46420c23684f283db039c06e8379024e01bc0208e3f03da3e92279c56308661c8c38e8e3b09e640b42eb90d50c863bdc34787d5069e02ec87f44f398b2174c04684f32015094673385bb0e461c2c38e86b3005a0942816c52f011a13dc85f4251959e0dcc19f855d01d2038c3f68af910220944894913d022109463f685d3129631642bf82509ccf16ec39186b3005a399c5a590b900d613743f691510e3a1c8c392870b0dbe43343ec834d069e089460685d70c4215ec81650cd8e3a1c9489690570c7e4332896c71d0e161c8c39286df210645541a6834f044a30342eb8621205b41e4816912d226945563ea83791d9d45463599150a0af415c2c051538a663e628a8d0691721453e51489a11a2226e21e5c3cb1445445688a89f4917722ec506514d948617bc5115115a22a28e28a5c34106760dfc07745bb8fd216ea3e8c7ed0fa116ee2dd85d90dbe1f2489cc9d5159a2912882c7ed212d417e3fc83a116b226aa6a9c3a1076226aa637c10311c51f463fc8c6f0e9a2b344e945bb8fd2441489587090e421c7c3e887ed0d6600b489c85bb227a417c01189d51326354c4d5505fa20a1fb43e89139005a1acc895871f0e121c842dd913d0dbe2e2c4ea8a3d134e291451b8a2516fa245c1128beb131940fe4e88a3f1442268c48b89888b771b7c21a905f0c7e1924235907f00d645241b885bb20d2160c086903ea29336245e0505f886a01ac85c905f0bae30342c3835508d6023c1214127869a049c1aa514787ae270a8a2c5a11dd9411682287c913d227ec5ea8a0aa2734414895871f0e121fb489c5143a08e427a8a0c581227f1404235513d8c7e162485f8c5909f615fa89dcef70d1144e636f90dca26f274c0f289bca26b27440f289ba817f02fc01f5133a19641e255bc02313951f463f69105011a3164894912b0e3e1c242358ab70fa144c64e88b7d139d1f46384808d18b244a4016834f06ae1c7c36f87d0a25f275c4e585ef138944b65be90f4a25306b4894512b8fda4082894c1a50bad449e1b7833aa24b0e2c0cb8154a24725f45ff8996a2433d744d0511f87220e3416b8296a23b27d488dc9ed16b6276288cca2114da287a45dca010bde27b2101cfd504050926180899e847b092411e88baa22f02ec01f4ca5994a27ca88ac5ef143d08c611881eea22728344fe89c115a2263a888c9d317b626f2887c15f01094436109833aa21718fc2bf510994ba2872883c4ff18b144163f6908ea2070e9c1c848c38b0602ec4615101a10a0d026c2cd85141943fe1a7834d007e08ec47150fd84820d5224dc49b09321a1287dc9cd13a2430434986b0a1f3162457850f787ae273287ac3d7139d43ce1eb89d6a1e30f5c4e850ef83fe2702875c5fd1685439e82087f90ea631ba872d0e50eee1dd451950e5946a1dfc51d50d58c82141a867c71d0e5210da85eca070c522882855c015217900b63f8802c91d706ac471402d8fda00b2174c55911d500b601685d105d13fee301806e98bf43ac7fd45d593fa14cc50642e985d21acc01685d9081e1b7c62f801b003a1024203842508561fa487285d50e161c9485590cf21c62ecc86a50cfa19e15fa855c5d921c20dcc81f8bc10732374c77ac7f9147e27ac5068a391dea290a2eac7e90d661b7c87385d50e6e42ac86e50eb97b6375a855c7990afe161c0d590ab068e0d2c083867900a21f24283827f05c638422eac6df0e1e) (ReplayFast.packedGroup 6 0x46665ea8a0ca32f1fe41cc833d01861d643ad814b16de154473b8d28a32b18a45ea504f80c6413c82ac5fd0b3e04b42b0504f80c61c747e980630e3a1cac39486df20aa164c6698af9087e1f7c1ab8fed209e275c51889a913820c441cd8bdea09f46548278fb4a32b0fac515505598b6415450689eb0896429436150558f62414c7f6841b0ea6415457c85ad21a5413e20d904ea3271dfc50351918efe27928c7c77f13ed3f4e5198fd31471437618b90dc9b7736ec505518d944207044c4518b842e3d028c4c36912ed461e164817d00dd461608788e2a30726dc34889b8a3032004880517f873626f28bec1a1035604fa8bdc7f9074230aa8bcc9fd141a2d8c4e051778bde27d28bac361126d45ce00a8017113d45c68b489e0a2df113c40e516d8ace249c19f820d0c0945ae3d38a3ea2d328a44f98bd51405459e4e789c7138641845ad516593ea27b484989d8a2c7439c80d87530f4d458651c8bd513f9457e5188a7d13f93d0e0348f42a1f327ac81090f8a2bb283445d915b959a271a8acc371124d0406080803ea2af14cc6334829905222128a8c74b13a1453616482c704fd452e1ae89b8a29336bc5f58d890c92192c04051438302060c19e513d815a0352898c5a51dd923e600b88f8a257272c18889b48a17276c31489de8327112c2ec8605055a39442ba87f90cbe1e240c9850aa25326ec1d389d0a203084c89350fb959a273a87ccacd1385018e3f480629a070d9471740639716018c5178a450fda340a5d1c05b1036225c5d150f18f0e11443614ba394be146c5d150ed87c60f8470850dd863225ca86dc09701320fca867c0231399386e0098e1a8a4f149c27150c9858e0c2a863c62d0c5e297c40d85f5217f0ecc3fc509f84521e240494477807600e436343b5876a11da43dc2c110f505d62fc81750ff13c9e3f48a38965300b45944bfd833a05e40e641f9910a107a031c7e90fda2e2c5228a3d21b61fc45c589d50fd21fb401686df0e421c7c4d38f2713d228dc3f68a3d0efe1a643f889d50fd229144b6893111da427c1d083d70f0207e48398449044a2fac4c6804706ca018c1f781b7037a2ff2793c9a7148a26fc01183a706223c9c84f50b586ce0da44ba509d81c6159a841c5f90bee2dba83dc0ff007d413634d86c29e8703ac7a14f279e9626341af8e63065627ec0618f26a08b0e9c188838aa05b06f4416502193d627642f789de9ff727ac2258a0c9f1b0f8c7c64f438c0a159a77aca3f1802290a708c0131c2130c62ff8ffa8933029c069446d8ac2159c07485b8887301b461843cf85920f3a0fcca3707d628f2096c12d09c200b40fc870b0e22411430382e886871c2c80a41f98fd200b436f87ed209a1c24810402d8fd210e409684e1005a07e47a182e883f31b7c016907a83db0ec44df402d8fd240b4392812d09c210e47a187f103da1094203801d00361acc0fc802d06861fb4236860321c243b2236c6df0bb201bc30f846d22960e6477a446d879211b41aa834d0faa1f641bc8111011a067c7b9446d8932090a1a1ccd30afe187c3ec818903160d0c236502d8fd21fb421c87f103da109435981f9025a1b7c86e801b080e15fc81185d920be2f348708341205a03ba82bc9f10a2e276281ecb59137510e6841812d0c0e07e4270909d20ae3a6476487ed0fe210e4211903ca13b420c09685fd0c0e157c270871d0e56433c00e87ed0fe242341b98926a1271a4454d50859f162872841c12d0c0e1b7c82b907b8fda413282bc42b20ad4116385871708793d0e38e8729087933a64d28a43145a274c4de898b03fe0d7c53f4ce193862f944e54a6b944e1ebe56689ca8ceb28742e8ca6b1445126617390f883f31744096c02d20ae006c00e8409080e41143f687e9025a175c3f887af03f2126480a840900361acc87690c722522b3a24ccce11df2334c24c84dd0a5e424c047870b0e4a090c1aa834d06f213ca0fcc7af0ce9058e0b1908505a201a40fc47af881200743f885d70e3a1ca439587110f5e3d0c674500ba03a3e2e3a98a208f5f1c443958409003a1fc400d8ce10f5e3d0c7c54fa58b4e3bb27c5c7110e561c742eb86df02c6421416890bf00d207e47d247af8b3e1eba096c7f1025a415c3f69045005a402c047808b0cea3e2c32990150d661c2c39290ed06e645227c5d0150cea103c35984250e4a18fc310870b206241ec1b98acf067e03cc0618f8aa0f740c4864907aa017402c84e908320294276324864b002d420e00e87250e16090c2128ecb2105423e3a99052a0ff14143ce500b8c82190c00b47b19f6a27823d3d00b144119d62159014849f27944d189bb13ee00444c4412d8fd2415c3f687f1025a4114394872b0e3a007400d840f0dbe093c21e806b00da41a410e914b004643ea127c02d20ae006c82287ed0e221cac394871d081e1b7c12785a70b1a33dc5678674849f41140169057003a10243f6812d0fe21c4439587290e3a101c20786df0ac6030c83f8af91dda3b2c56787a70f62090c894808f216a093c879507f8cea160c8408107049f43c41274675a0aa19c2096c7e920ae1fb4016812d208919c651f89eb14724144506412d9016190c394871d003641fc33a8671025a10f403591550fbd04b62b187df030204b40e6507f8c7e202c38e907f21261a3c3ec85ad19ee0d3a83fc80b081e))) (q (ReplayFast.packedGroup 6 0x3c8e4dc89a1130e3fb44f1491b851a202c230891b0b261f6a599c19f0399246e1468fdd204211841b9837706f2246c4e689ab132625e47f68b3292373f747d0837906ee0dcc1469021123628a450289b91342261c7f68ad113c6103c2d48f2292373f741b983a12042246c49789b716af0c445c0491b851a202c23087db1fba0dcc1d0837712363f741bb828d0b520dcc1bc902106ae202c2308b5712ee26b479e89909667270c2d488b28267202c2958b330d0a04cc77084a9080e43aa459c80b0a561a343428185039a023445987bca04327144f9837306ee413a7f6c35f00213f76146846110161f725abc3a106222d5c4bd80ef12fd2cb67608ad903e22cb270fc2f91c3d33a63ae8ce8859f273c4fa89b912ce261a146c2e9051a0b3c51389f113960e841b989b52256008c5c0838113050b3e14682cf13ae43cc1b989c121023e2e6e78381131d0b3e14683731fb90a361468a27143a1fb47c5428d859e0a342308fed13ae43cc4e08dcf06da263a7f6c28d1fbb252c712c5ef20bd0b3e1678d73a22a46f2167c28d059e275c4fe8a31141a2704348915692971fb47f6428d851a28e420cca290fda4282146c41908c20a343f085970b361fb462d80bd0bae252c2c38f5503e23fb48b18a3113d61b9453e40bd817a0cf419f9069230d0a362de82cf13ae23c449a897113fa28c4506903921e61a4429987c51a4601842b68317063206fc079844f08a22b3c542881f103a0bb442b882f07ca38941ce818f071e0a3441d42cf8f4211842de847d225e406c2f785f50be60e843b487e100f723344a6805b112e20cc4398b6f10a222ec31483d7059e11c42d791bb12fa09140e0866307e2146c03d8302859f22ec810911d08961f0c167857488fb1fb487340ef88361b948498d7308f902f605e817b01dd10662ec8fdd083229aa7eec5d923793db62cd8b848833176423084190fc20dcc8e344198832275c4e68d878ea610e63f689d0883310642cd85d90872361c30f44398832166c2cb91b50fae10e47b68fdc94ef1f0c53b4fdd867a0624077801b1fba0434677846b150a0bb4832446f92e615b220cc7a1236a10642ec91bf08c211bc3f0837306ee008c6a591c1138d11be3d091b50832118472444198bb246fc23087d7083211bc4628945138e275c6d589cc88df16cc2ec91bf08de470a4b3c31112cd470e30f905f2389187e56689c088df10e47b6833d06760624077861f0032006c05d84e109be08745428acf04ca0bb425283e5011a11ba20cc5af083216bc2ec91c294ef29dc19e51c7a38e0ddc01151bfa37e27126c3cd87238f417c4eb4d87a0be43cc6c351c5941a2d8c4c751c3a37e2b34506903917aa27aa8dac4610bb21f748e18c630fb6166c1b98377236a433a8e1c84b06e60ddc0118d4b138e27148e0cb6312f146fe56689fca37b273c5668a38a37727f44cb891712f946e6379899e98a3112c28b8c5088c31fa423051b7821a3a2a8dac0231a9627144c989c312f2106c3cd87c30a9d468640391a0a33745444e644618326118451c90cb946a1fb47b4446180c6466c3928461032641e4230806323361c940c987ed219546be89b907922f230aa8cbca3113d6283484e9092a2f31d740f289b6a13b1ddc5214fbb93ae289c4c789c11e8743cc6e744bba2f2263a230c46100c60dcc7dd802d0e4a3d0c7d5860500de365484e85610b4e0f3419d82111d1600fc25d84f29f77018c2308193025a435c7dd85a317c13f061218eca9f771fb409690d70dbe3eec7e09030a1af17f42cf85609f773eec7e0c58d17c13eee62d90530ea6435a230cfbb0326290c031919b0e4a26a439191af06e6374c8ce898f16f60864745810d08c2289c8798f949f77018c8d7919b0e4a1c8c0c983731ba646745bd82191d1604348cb84619ba60dcc2c984611f763f0419e51978dbe064c031919b0e4a1fb41b990e5232e1d344e8916b1599465e4e98a3b11d224b44b489f9134a42648cb8a22a35f1fb4031919b0e46064c8d79030a36703cc8d551af8fda018c8cd87250e4600b40c986df235e46cc3a689e4a36746bc1b9874d0d7627dc503821120c6112c74591b181e615ca8d7d0e5141228ec66789e6a35b2dec74551ab950a089453651a993e227b48d3c6291ca146761b9919ca34b445c49351a3858a0b1c1a051a18b522be28cfc0f315ed466e0c982e8a2e7004c8b94b8783e22e1a8cac7ed19e5064e3f681929237266448d89b0a1a716b4456504f932e3f4e68889ae9f4b07fc53e4f83867607c453e4d6983d2010220cc9c7138a270c8ca89ca8327018c38e8fd300c6064c3e9871d18b61ca436f8419147e27ac85283eb153635a220cc193025a018c40587d30e3a466c2b085d921cd064e031871d1fa63e0c82780630e3a316c39587290dbe064c4eb89eb214a106454d8a0c883316348d041938dbe018c394871d0e56413c7c1919f18b6468c7da91a513a223944948965140e28843148aa10326008c7d28a070c52112c4d18965125223944c490d308321da40a58b6f0aea427c07b8836a34b1b7c0318729209e1c743958f830ea6467a8d1c58d0ea627448d0caf90045467e4e6802315f216348294f8380c61c747e980630e3a413c62d872b0e521b7c7f6919b147e27ac51890a521020dcc53e90931f0607c48cecdd31781466e031871d22c5) (q (ReplayFast.packedGroup 6 0x146432086430c4214e44e38f65138a1fa481051878eee30b2810d02120632f544e1502193ae0ec42d48b2318561c8c6ea890b12f20d5c83145398fd2146418886570b7a19648ab895111a224545068acd07ae0e6c2fb85f90f8a14e429b854b05f20e2c197882f03b22072591c80b0e5214ac5914e1f9702261232cc311129a23344fe839b159a0f5c26a8e1e8a33473432c87e90a32273c8188a389b071efc6c145198d3210e434c87bf0fd20c7428c87ed147e37bc5104519938a27b44f880232042146479c89d88cb319644fa89cf143e37bc793504f8026005c82745198b5e01343978d090ca606b40d18518915f004c00b8015115d413e00a88fa9d2316cc3ef4ce18e5e3a4232cd1cd19c219643f489d68cb3473432c8ce10fd2455c5064dff87360c445c08d1112e9196632c8ce18c421fd48278dff138e274c4e2912f16c633844bc8953185537fe82788bb22ae37fa8aec95313b5413e3fa831d23821fb482748bb8fea22ec566504f8f421fd418e915d0046413c1c091570fea458c18e80230b7a461c67251cd815e28dc6f680af13f627541888dba99b316ac2958cd8a3972dbc4178a6910ba0324195832f06b208126f6c6991bd946de06885f10aa131ae6918761103631ac068855087571d941d551558fb245528a4c019236d424e32b82b49ed71c7c7b54d338dca424a2e6c5350b992e8e6998ba288df025c2374fb98dee424a17ec45105f906260c48fb88c9f1bcc32741f5863a07d284fc6e7213d1e0634c878091a70904469510386e24522744c3112205236e12088da8cb7181c2b045798a0215e2204c55f1d110eb620483ac87eb025c04c83f488df06ec32d846e8c5718ac3bcc1bb0cbd0b663bc82d90d89472618183f0a33b02a488f40af8fd202ba8a3d14713be26b46e7897aa2df277c4d691339bba25ea7c5cf8b13a541be1eb8e32a0cb32c40064f8b87ae41ba6e9c7bd19b614b2077c85102a902be23080af01de164c3f08373015e118407785930fc21f6c40583770fda44ca077c0ef06e603bc6e989d7144e270484090f31f15374e07780af1ba60ddc6a5cd4b056a38944e2493f927e1bcc37589a4927f279c376899481df419405780ef08c21f842cd8ce722de28e4513898f13d6070455a919d127e26a28b7c46101de02bc67390650fc2166c8e489cb159a176405e916ea393118407780af0fc2166c67390652392273c4bc89c303822ad48ce893f1325472623080ef015e1f842cd8ce700a2419465b8cbe927f07c4379893e997f27144f8897d07420f5c0e083ef06ca265c1f88217197d41ae8358a22a0cb02bc23087e10b3647247dd8e259c4a272c8328982a39302bc23087e10b3627f48e3c9c513e226bc4be83a1238b07041ad91c387ae0fba7ccc7ed1f3129de5e68a76a36b085c89348158a7e20528d4c7770dd646a288ac4e10d6940c688a8bda8f4f1d343d342cf98b21ad2057c461015e0b3c8da91bd06e61f842d487ed206146f64058fa0a36b0b3c4fe89d7015e11844e08311073637545c0898ea2cf16b48b342cf815e03bc23082cf06e63e846ea87e1017a16a433d916e859f02bc07784611baa46d41678979138a26ac1ad83b120c7033c56888ab066135ce1d8832a859f118405782cf0fda35ca6eac5ad1c9135ce1d08ca11bae418c188894703ca0ddc3f085ad151a2e044c442cf815e03bc230880b1ae6212c75e87dd06ae1fb48da8dd5059d46d64f689c71362259c4bf4dd59baa270c4e8899308961bcc1f54dd5874246d429983a11baa2d5c4d689bb132239d43798cce9bab25dc1888dd4a36b27644d7897d132e112c3798047090222ac629516787021f926eaca8d131135ce40588ee8ae70b143de40af8ae6289c51c8a0d00c203cc4fe85331e7227ac05780ef08c20dcc4a98acf150a2dec55a8f46815f15cc4fe8a0d0a6628e4513893511e2275c07786a30b7a2704188903921e634ac3e285f100c21a6c34e8e33015e37522b9cd7308c246f42b990a190223e822b9d0a10ae6272c4e3862922cd15ce23090a1237a1fb43d085bd06e61f842d9811300f632dc46c89591402277c5108533089646d456683190eb21d6c2fc8bd50ae6208c31e884e80f727c44f689d907420f5c3148f390f8646fc0a5851105f201ea8dec4612382008c8cb91c108c246f28e0d12f20bd46f63d085bd0046413c1c087e1230e3894500912b0a661fb48daca8d1441461e1d089f1135e46fc1eb85f50be601ec1589044a2df175c85c86b4a14303bc23090a1230e45bc89790611e2d45be23090a1236a118407790a1230e0dcc5bd87ed156a32dc5108e8b11b224744ac8a010d3203cc2998acd0f8a1d6c3ac85f9062e0c64417916f0ae5461e8c391b58b5e0dfc3f0518793e2271455a91baa14303bc8509186a32f20447485187938a44bc4e389ab16c643ae4a98978a1431184011904f0b5e2e12827d021209e4284832d12b20c942862f791c2a0cb0e845c089b4a09f32dc4c1502193e226bc7eecddd12f9246e1bf88f4851b0e0447a40ef851a246c0778cd3087e164c5188a3908c22a04459cb13148503be48d89fd141a14cc51c8a310d22275c146846101de290c370919718ce16a4099cabd138103be5068a311472202c09980ef13d504ce40585a90fca04cc459491b92360ba27d0c3730fb93cf621f85090941) (ReplayFast.packedGroup 6 0x47ce4ec8abb12f9247e1bf891e89270df424951f1a286073a8f7c4630da92d365a68014a3db140428286d4a3d71fe43ae9042a3d30b9417086d6a3cf19b433987daa3cb0b9c17586d6a3c7199c33587daa3c328b44c589a51fda279a8e8d1d113f1477e2338cd2a3bb19e43ed51db93ce1dd44f24cdd80d633728ecd1cf010229e436b51d785e21e728eac04100861b628e9cc9300dd3f8e36c86d505de1e7211ecfe3047947463ba89f689271f842498286a39f1b6457e86d4a39b13fc27d86d4a38f1b5c28186d8a32346444f14ab391c62aca8b3c80b0e56459a5e2c377178902be03083a90c7e1fc40575163a2c6263a8dcc5a92155465659b919513c1093e1278a2aa32b46e4514518f858e1ef2827c80b1d7922961848cda8a33413c47f88af17aa22921d4c0610f8e1fc428c83a89e473c8c5144ab386ee2acc040834ea2c7394c4c5503d8e9a40f28afc6eb07d5446e10c8340a2230e046724ced99da444287cd18f13e93eee472892912ca20b2732c8dd124225744164d4b820e0de47328d88956f0c1c11a828680c32adc6a587e900c21fc4057864b0c920dcc7dd87ed2236316c8ca8bc103e23e2c2bd87e10dbe1ca48b1915f21f146562cd9102a2370dcc38e8add0fc215ec7454fbb8e562aac2bd911a9c4b1cac7b64d4b8fe22adc0308d4b0fda1fa47129163210138963958fba9a9701843f88ab70e3a1fa47dd90811c4a254c6a54e258fe2420403080531c4a166c8ca4fbb9eda3eec712ce25238d470e2f78c42a3831ef43d982e5061543be877916a98872d64621903ca37726243a98984a36f12a425384dd0a6146be1bf836ca35b272c4f88983136a0e6c5c051478e5e3db26e0d14713852ade3f880610fd220448db8ab70b2e2be46e091ae956f46dc3f487f1015e01848dd859b0af61fb480a8ab706e646b28ddd1b700a61fa440887f100c22be48ca87ed156d46de3f48811209a0ba286ec1c10736470a7c5d0dd15092ade55b8f8b21ca24fc01191a9938630bc4c95195a206041c1bc914901e1461e2cb90aaa2372ab486ec081159d432e03f8fc4a1570ddc64e493f927e28d44d0870513c541361bb8ca2a077288451d89e515762622818c6490c9642aa5e2c3e117893ed620386b49f330b941434f8387c20f8c03f8350962b041c58a4f278b2e1cbc3ed4e6581020d4272ec03f00820d42723c6910dca3e0a6f6c5ef174937ae10b903a997f0f8c0848ace996f086435b4c6b8772373419e821901ca01ba630c6bb025a1ada030c7c70fe201825c2c3131a492bfe1d88bfe92970ddc672492f8a2e0bec3d24829889e4132025c04b1052108243fcbc712ed03e637086290a6615b422784510ec21d7c63591b71bbe427c73b882f14be03e440e441f8376198a1fcc7611c8d01963b0875f06020d6437086910d62019458990f107f2107c43f8885106e016c1ed83af07d9242e2d7872f170911be237865e8a730de420cc5af1cc90ea605786210752271c4e789ab138a10645ea89c306e622ea20cc0af138a190431087e9139e271c4eb8c2b20621ca448543a9875210643f4892f147214e4865492f815e188449786990a720dcc45d8aff12962f5472e4aff86e622ec3df911a925f02bc310853906e622ec497894b17aa3e64506494b93ce27ac3a687ed13c924be4f689f9230e2762485c80b0b5214ac3f2805d1db922ee2d4890a8ce31c9455a453990161c747d044198a721064793453987521fa429c8a0d14061d4c72e4539917614e429980af0c42195c33887c517aa0c6418b919511e224d451889eb1486427445986e10b5211442278ae7103226a444a83010f4a1d7c02446718a7202bc310880b06e63e848698ebd0dbe1ca43f68bc103e224bc3388a7d1f6914e63f4894a875326e429c80af0c86190471682cd136226e431083a9135e14cc4a088c117aa26b44a98aff12ed0ea605789af0c86190471689b90c4226dc1d48dea95ff1f142b68b9721b90ea63ae89bd16462f544d6406180c227544fd8a25196e0ea253bc1af159d22ee3f68c5a8a731a6457f406180c227d450f89cf196e3c9a030c0af0a7201844d589c7138a272c67c8c731ec22b3a03dc75d13ad018629c806100f519de7d086598fd2204230fc0f31b79127653b87c480c302bc3f48cf918e6188424e8acf01e6187c0308a268c3f2b3c0798dbd117512764da89c10bde187a03dc539135e1fa403d881113f2326c8d489d90e463e8203dc5bd0cb227cc38e87a113fa27c41b987e100f623d48dd8cbf042e127463046598d46252a29cc51913aa27ec5058533146e37b46334519a39a146429c8659139e1a6421c46598fd21f0432086430cae16f432c867711c225844528a39059a43d456685f70bf20be4822883310de256a33bc5bd0c42195c32c86990cee1fb45038bd513c924be5018bd513c119de2de86570cb20c741e487c10c82190c2d4892f03ca1cbc8e086770cd619cc8e791d107362e044a9898ea3a30e9c35a86b7085e3b5421281f1042a082c254832f00de00f4061815b0319473e34e869b0d221f0418e8a3121ee257449088dd145a33b41d383b505f217dc8e551c18e5e16a4810c3770fc924be2d4831d10161ca43f2892f0b52202c39487e50a562c8c3de86b7002a0b14139821a925f1a445188967125d14e629c89f5140a455c4e74539a39a)))) (q (q (ReplayFast.packedGroup 6 0x154c60cc9eb083628c253bc5292381042e08582111af1042e388810b14ee3ed46b64a7794ee202c60c810a992f4a0c64b4a778e223e820afc97f178e2802085c7111f421c448ea8a770216042486c410b94ee0234402810b0e22475465b806f0d6a10bc26c84691aa232fc0af87f294ef1c448ea8afd14ee366a883c08f0615366e36b91c70f26004a57ed0830f22495253bc10b06e61b4c3388711196e29dc46b82ed1f2d29de234808f1f61042e38891d51616441c08591cf00262bf422f91e90f6e1ed44058d9a82171c445858671196e022c085830b14ee400c6ae9230a20f1c448ea86d70db21e4c7e7810b150943660ab90d8a007191c2c9858094ef042c3698a77200530663c587110d6a441c3c98791156a32dc2128429002e014c0378abd06e6450c8c08c191692043c53b5181820646020e2c103038a460607281369cbb15748434c19983210942d9415f8212057c56780c12122037c270806e95571cac555419d830606740e74c878b1a03b47ce480193a6273458989ce81db4ae4403858d0e5e1f5438c80ed020e36c45978eb50a0233c432d8ee90ca23014643827106a503b638c92b90e5e16340768d952566460445a40eda5721f540768e5d116a20048864e5d8b1a4ae439787d50e323ad4086810f256a15fc4038c5d01d63974006910d00dd3976213812d0fd639743288a93011e31ca95ac407154a010c0478a93061b1fac1f240ed8e5e1c6475a8725021a0c347648e9900d618540768c5c861b1634392872f0fd21c6475a810f25721f5436f8807256a1944047830d0ff6158a186c10d00a203b40358069086e0c3400e87eb044209fc11287e7204e4394049898721ea287c4dc8dcf139d3ad62c68eb4a573163485b4eb59d6a29ea95bcaa51d914ad639588051b694ace2b28ff50176006c53d913f0b0529ce3af8a72a563201c86941d1833e0742957c59f23f54ab610c806ea55720149318dd30fba0b14139830aa55300746bb52a7888a11245304db79b6e27ea952cbdd1436289c2ed89fca54726dc5088edb14394a8624a8052a53f1f147668331062a29a41d78b6e9c433c0c710529d9d9a0c4c3b586a10f894a5e38c87dc974b1c6493e427986f203a42d38bbd0fc2099c13c834d252e05020a6c14d0cae2e944088d46974b290c2ef837913f22e94061833d1adf0e6479d414d829a35ba94dcee501d22004006842d0ad14a6638c91fe829b0de429d86230ad64a540a689a512163ca4817414d8ad64a541bc87e10dbe1a8c39d90150eaa1d5c29d86230ad61a4c94a814d1c8a06ee3f589d2829b0dcc4748969048a1cec5b7882f029a247c94c414d8c4623a4496896921ca40ac51a8225044e08a41a6835121e220a41e880f3106e20740dd814d03354a661b9865700a63d6c0798acf027e4a5e8be91f0a52b16f42d785a713ce27e420d85db20092e1e5c385528913122421a84690aba3b9a949d1cd098140b61f683ef05ee40b2948c1ad0ca5129622c842509494a3e4fd8db725061542946c74920292b864fe8a0d1436176c570528b94364a2650892878eba285a942ca41146e29b451e5281a5064a042a852838a6a14cc4ff528197ba176c50d527f841208cc142527d991a08e459843d385ee0f4c73d418b81d60dcc55e833f067a1acc0c58568a4f703ac1bf85a71ef20502931d2790d6a023c17292630f6549e635a8cdb0f7a498e24b8d9a98e32024638525380c604b46ca80ae9063498c4fd419191c601fc9294169832205a441852778eb21d6c4174e23881e388a93ac719174d49ce4c2874b1315420e38486d487571d9484183aaa4e305541c8526f80263972936ca1f171e2872160cab5132d0a9616082a49fff08e47ff526b820648b27a9c03b006e3d4c48a52698e021c0c4ca4ea9838225ea37eccf514821bf45164cf599ea3aa44d352678e962792932d21d1482487e51686fb13cd487690f921d13d1498e4f4841b145d298e4f88a631439487e37a921ea4c32ad44d2525f956a26f292ec6b7042a01ba92dc21720ca449a92cc39d1035495e34987c4a4ab1c2c8e752539c5a2ab470d4ff386ae3fcc68a5251a44e278c927c6fb1451493624887b6846f1c6c11b524ba0ae27e2924d0af0d69491e91589e30e0228d2922ca1f13e2277c5ea8a00a48727c45d28a00a4830c24165523f8a461eca91ec375009a2ada37ec6fd134924ee49d89a8982b30544eb523b9462359c4d44b1194622c4451c5239947e1a4c5185237809e1292699c9c3139a34cc4e3428385060a041ba8050a46b2a9435a4815902a1f12919c7c3071948c66cd87b6a45f0b7c3db522d86e20d3a915c6e90dde279a914c30904260a22913c6e30dde2782912c20f0d6d488e51389d71b9e2702910cfcf0da90b3e8e682cea43f1c044f0521d8dee28ba90dca430dea28c290cc3090f6d485e37d86fd1329485622c84a0846f08dc36d521388161b52908c2391f893b5676a91b69cab3954042520f86b225d2906c5a72221432e0e78181030a158a7ccd0cb15fa3e62905c5a706fe293409687e0a413168c57352078b4e3bf2902d14f139d2a3e3918a8e98d31e5c634520388d2473a900c6b70d6a086c0368434a3ff08e41bb91fd966232328fdc8070fb547e64e189d30e0a264a7dbcfb7124d19be3ee866f0fc147de35a9014a3eb27ac5138abb131d) (q (ReplayFast.packedGroup 6 0x163422f8717188234248db4043a35e166c5c68beb020e09c495085848067499c4f0401380260644708401f8f820c4c18a881d12de20ec3c486c4802f1c3c36c40158a561cb4254401391c6010c00a8013002e00cc471807f1566386c1ac801f0602393c43e835507a23cac78f40439f1638b201ec7111aa100ce471807f150a38b400a80170026010c438803d10d200cc70288a7047a0c344058dd90b3e3af445787db1c361b7c38e889f03fe14643f58ec117551466471807f16fd0c3670288a711f207040098015002e238c03f8a851c5a0d6c28c88f3061a0d5228cc35507a23f9a11ec8e300fe2a147168017002a004c47d823d100a202c5d58f3111f108f600a8017002623ec6f6837711c601fc5428e2d1c0a229c067835b047a23fc6318015002e004c47d8e1b11c601fc5428e2d115e22fc8b9871d240108f600a80170026381445388e300fe2a1471680430a321c4411e45198ad6005400b801311f602bc4ab863316c602bc4ab8015002e004c47d8043007a176c47c85191bb316a46ec4e0586f237b600b801524dd37663948ed683231f341b3835d032130f661e87de8907120c6f98a609ad30df40944c7f88962c4a61ec7e10e562042487c4e118b90246487809104fd058e3da81630f652fc62be81ad239d2e560668550972716341bf927b01d204f47828140971b0dfc6028d89034247c2537c75d143529ae22f8be91cae13e47f148d3809e12aa429ca5308ca08e438791c71ffe3c748ea8c8b1e324612316cedd011a34240c2c6850d1a06140e645cd8a0612a22dbce0502491046306895f14de200a0b8c5351e76153c15e817109a62dbc411805b108a221445184110b6e034c192862d1c421f122dbc007015616da208c5350a9e134c20d84110ed618b406980ab01521f143a085cc8c5b153c2698a71253a29a2277c0070152173458384ef097113ce3bb86eb234d11f62d3927b24163ccc77684e10c350b461b9812882c714b4036830a825301047da8b8d05a2058c53581290ca6189446989c8825313cc3f6871100822e34094810b02c63ed45c982d114d646bc2cb91bf0c5e18b423e8a3113d6306451f8b9513ae43cc49a897115e6153c42987c314be0a4c1c54b95873230f2531c39f24b1214e429898f13ae43cc49a88f10b7a031c06681550a9e1f0c6ec8295072511f6085804102c611f2469c041159913ce5c68fb505a201040b18a6b0c523ed45c682d1207201048ad816385a22e347da810b0fe21fbc2798163144d194e3128a1a89e718946cd42d182521c440208fb505a213cc4f889ed235e15ee5e3897c89e70b445c6871100823ed4279857b0e22042c7da8041171a0b4427986531406456c3f890050836276c48f815e8ca71c440858fb500822e4c5c682d109e646bc2cb88d30aae030c32948d390f6106c5e3898490f72f1c4bd4653979a0cf2279ca27141a46bc5e3898e85a3042c5c6812900820b4448f84f313fa30645d944f38e22042c020812909e6439c6a8843f159a15ac830856c89e7010408581290ff20e647da82d1123e13cc19e80c30fde37b465944f393e2298c5d942d1971a01047da82d109e615ee56689cb02c73ed40858163143913ce388810b1f6a01045c68b9302520b442b585b30cbe07044be8acd12f2156c2798fd104722b045e283e30af33dec471455b847e1536598834c89e7249c0618dec85a3263c5e38a26825309445c680411f6a042c0948a1d144e2b344e581638ea61fbc51041299f6a01045c988f70b1a04a4687815f0e22042c7da804117262e3447b858d0252343c32f81c1130a263c4c0853b0cbe15b421f8d510ea64632094cb9311ee1c447da810b0252058c3c8879305a2007400b892b0b1a249c2ad84f285a3248c2c6892b0af647520b1c92b0b1a248c0b186d70daa35a42bc84690676023419f87f105a2156c2eb41638b1a007436a840708c61534329892b22da156c3f881630bad1536495858d09e6156c8b641299726163449187110252484c8e68bf08253042c47b8b8d1f6a1e2c4918e7122da030c3f8887a80833ed408587110bb22af41b98b8d025223dc491858d04a224ac469808d00821fc43f684f310f631642a6487ba07e21ec3a990a890f7263c4d48a27172a27aa279c4f321222b3a020c373021604a4128892b11a61c4449188f7171a3ed463f8b3107c608fc02087f31aa21e2c205874910f6253c161833a98ff0dcc7658acf047e03cc49380c31f6e31fc2ef90b298ff267463f89829f6f260463f899a997f280450685df13fd234e1b9810b025209444958711157a163447b81111f160d443c8823f23de0102128c71123fd04a61b98b8d0e223ed4085825123fe04a22bdc23f1f2504a655e88d3025215ea469c91f157a166c1b9833f2552249a2bdcabd0b36247c952837306a208fc49380c30fda43bc4fe85d5197d09467da8373171a4a943f88711157a042c93e8251234a15ec32588d306a109463888fb50bb20dcc5c692a50fe202f493e810b0bae1fb48e6925506a208fc7db801b252601b4128525586e6042c3889231169a08fc0d58ecaa463249c05d8fb6a34b0dcc67c8c731d962b3c11f91a5003633da28ec05b112e14728f4c9f114c6153a8deca010a6627c28c0c6291cb143662f28d9a9f6b1c448de4c97992e4a0c4f64d9b9422286c3a98a14997f) (ReplayFast.packedGroup 6 0x26dc188851882ef4b9496d88050fba0d5c972801725c61fac0088fd3002e1fac40287dd06ae1f6c97187e925ca004437f80470fce093c2d987a11fda106c4a088c1136614740a4839f019a179c0de81768a3b195c3aa87570a3900464d589c5139a264c00889c2a5cb20147d052e3900a1f741b9880500561f6c2cb87eb0fd23af401192e1935627144e389cb139225e42ed8b62a5bf0234045879e9bd337a434982b513a14b6e4ba899713323c4c4c8521387ae2722896c9930dfe270a808c9a3132a41444cc40c1818202126f4cde9136d403e90989f29b030c444e28fed12f100fe084803e892f360450840178e3a20143ed8497002e1c7435b88050fba09ce1399140892f005c38e86b7058a1ad4402859f201e1f74139821b2382007480840178e3a20143de87b5002e022c17882ef0d6a1f6c93c8aaf0b3e16b4808801b2259005e402871d19b61ed43de87e70d6a403c3ed879f092e49e42cf8679002d450693c91410d6d43de2cb871708be299428291728e731ce487b8a31100e4b6c51652dda00e3a6296dcaf90fd626dc72789cca1ef26145168cf306ca0c043f789cd21ee0e841f652d98e3e324a0a1c7f90b920e640a18396a5af268c3a9899e9e933d247454ad39d962b4c54252d5931a289459a8bc6a5a731cc1f28687011a14ba968c3d71cf54b3e3868fe29cfb139c73e52cd8c5226c2955c7e10fba164c4084e2981ca38a2931c42900dd48063858723205d30e63928ba6847b10fc8d78a090fd640a46b686d905de1f9c7f1808d1871005e402871d0fba1f6c35a86b70fd6200c63a92ab086a08f42038263002d45069318fc7858a0c2a05dcfc7003602ec8a088c2a01f0fa4402871d0fb632dc7ec927924c60c2a451c0e511453f6640486131fb24702451c37106791dbe451876e81bf037c0424b4f969e4702243c487201d08f638886b70d6a20140108aaf1f6a1e3c11f92010436101c16482c52106200c11e87bc985f1c1461752cb86fe16b468c52c981e63bca963c5a90b264b164ec88c713d94b0e4f88725015e27bc6738f6d249625f4960c1c10c4a198a956d2ad067514c631480f30ae9129625284590a6213e46b652bf8e323db295ec1f110e94aee39191d2a57314040d68012a3fb08e438a91fca56b1c541b7927ca53f2cc47e8519f803a3e4a8b2c59f15012cb63728b2c96371f843ef87291021035e0918125014e035a3c7d1c724921b623c6c78d0f1e004a017c201065a00bc1988315075e3bba413c6e7105e209c777488f86b207fc37386910d62080419684d3082a1f0c94f404386f236245f58b1b008521960d0819f06a9124e2d4881086470c0437c8256863f119c8f68ec885b3419c567422d8252247c3978b011fa208e47aa81ab04260f947a682f109261b6a014c691082a10740148535161a2c4c3e2847703c22c1c2e380b509da2074447874b0971080e0f086e10d22178c2f38761105e3bbc43286b104060c8c0f08203063e0b641164fb98e32167c05785ad0e4a0df47dc8f5504ce4ad48cf89e09f731c642b587250b3e02bc64b872b0dbe0df41a88267067e030c3f390e51f7245c48b28baf233d3ee631990e5142e3ee44ee52b58ad61c640578c970e561c9454280f30fce15c431990e5142e3ee65098fb91421467e38c872b13ce278c4ee8b0d233e3bca0edc2450d2214d43e286e1153e11dc53e87610ebe31940ed85db0bce2564101882f16260c54222881ca5471d74508529d8c4a3fd494bca6f142d4a4e4f38d9713d549be5378a10a4cf28d492ccbe513c549564f3921f98ca28b290ec53516c1484e9518984a3e326cc5b08980a3df0ddc94b51dd93b227bc4f88bb113d947564d68bd5136146fe2cf8fbf0ac637d4070c0e101093f06861833d124e08341e64bf986e63a2c04581ab1f811f6638282450e162fe43ec859b0b1a260c58281f117812fe638287a1060211c41228053171a2be41b9898317f207c460e833a9e7f14d479b854f082e03340638f3ea36f1fb479287489f333f140458f98a34f116421184a0a34b11948c2c57f0c8a45ca14dc06d05360ee41cb51738b062fc42bf4fbf9ece3efa8b6c19f0d0d456e35b86b5043210cc037514381d6183c2b1507f9a0a41fc3ce85030afd43be3ba8988a1cf1c348f691cea1672604779897e929f253c50850a98c4a27c2848c62513bd3fd650e86251421022604487c89f6f282c7798a189e3f1b5c8e3879c929f1bd450b40878eea2902042c085010d022690e921e810f0224043801289af1e2c03687b709ae1fbc3a4894f1d753c6611c87151d753c162d68a829daf27ec2f28a189d0f1e4c3c880129caf239c2c34e218c66286a70dc5890afd384622e8d009c0b1fe45224c4f943a1be44ce4bd794621be44d44bbb942e28244c58a231486188c0e08bab8bbe197a5bfc3711b112ace2b08563085a03ac0374a8b8b3a37ea53cc46b154a006c7fa49579d0e3b3a0e6d143039923fe07488fb8b423a1247cc04d1b5e041c5eb81a3177523ce7ff88530472294c53c81ab06a1238e39291fe915f1c9c52748a78c662f5244fc6330ad921f63828bc915161202438c723122610c4547805d095619f4664486986ee268a3d4c59323f5146618e839b065209c46ff90fe861b313c4cd42719c3e27ca11ec8070f5247720c8c987146a287c55d89e280ff))) (q (ReplayFast.packedGroup 6 0x19c420883f70a3a20146f48535201e285c46a891912aa283c28b86190bda17c43b986eb0a6a1a64660875114da11245b7888d1a52077c25b48058e4a3db46438247015e19c44a18a7d125620144c04a7d9366176c78b49438e4a1ea47b68671130626d4495c0cf1b3a154a208c9f5225a1042458c0c3231522a61bb8c9f1162321c00b8247015e1c947b688a913c6261c5098a3513ea145c0e086250bb61982454c8b1190e005c12380af0e4a3db44548a17131627e4464c625119122a645487e706ee327c1128c87048e02bc4958a1513ba1bac536492b91521f9c1bb8c9f1162089412387251eda1ea464380170c4a40ec53692c30dd6176c43d48b19152089400b82470e4a1ea42b58a23143e252c5a286eb0fce4462454c7251eda005c1bb8c9f00a20a1c7e282e31c7e3c740424805802e176c76d898b0c4a2f948c3897a8a3b2884237c989142a3b6c4dd4411930e284c50f8d8d1371091e52982390e4a119c6058f6d08be014400b83771f3106f64e489c512f23b6c4d5417789663e2200bc46f02ee1ca4388872b0dbe20140de8863002e0dcc57c91490b1a164c45889d9132e25f44f881f11285005e0bb87110e56005c3f592050fd620140de886308de05dc39487110e561b7c00b8d810b1a1f7c9598357081e3ad408687e70822147462d82468a3b26dc4e6898521ba2872123c2470046264a123c6b1218207fc4bb89bb136a2df412392d0837b1fac0de87e902ee1c4428e892b1392273c45489c69257147423781bd0fd205dc388892b13de27d445489ec925714743f481770e56005c4958a7d1a9a284253ec51d125605dc388872b002e453c00b81770e5606f428e892b11521e6a495c8051a8e06f43f481770e221cac36f801706e62be4495859f0fce2b4c68782251e9207a45c8839914fa2d6c6ff4a7d9342261c6818a1e8a3b11bc0bb87290e221cac36f8017100a278c4ec8d470a3a0dcc49587e715a63a544f2489f869e0d3467b80190485193e095835288df1fa40bb87290c9e2774237897b113e277c84888c98bb62f1a44fc1770e561ca4327899508de25ec3f489dd0e22278c00b89e11292232448681bd100a195c3f589c30a3a227c5a28af8913f1a4444f87c508a2113c18c8317103a2e5c84f883a88df05dc394864f0e56005c23787eb1a9e1472237c1770e521fa432789dd0e22005c39581bd100a277c84885db0fd6277c4f189e10d22265446489c30a3a2fdc4ed87c50cba427c18c831708dd193e2a381bd0fd205dc38888050c9e29f46328a131ab62fdc6a789ff1e72283a6adc7e902ee1c44509872b1336106c2a38373178207c46b34c658a8e193c53e841b02ee1c4439586df002e31941b98bc103e21f9c8514d4f900a21e62d6887898cb05dc38888050c9e2fdc2a38a7d037a434c5a38a1f115228025a3c5db18c929f60de81770e22005c4028a2914fa434c4318a1d1e72280a53ec805002e1fa40bb872b133e1c4436f8985008e29f424b916894fb15ac4cf898506ca0dcc57c8bc1168e07c4971464f8a8e05dc394872b002e20146a788630c9e26dc4cf898506b21fac53e80108c9f20146a7886302ee1c44395864f137226847f689868c9f05dc0de872b100a353c431841b0c9e264476c89748c9f20146a788631ab625dc0de8f23120a25043f389bb0eaa0d94023841b0aa6378c3278fda9e47106c6b34d5b9fda34443f589789a9f1fa40bb87110e56005c6a78a111336284c4d9841b03fe359a6a7c7eb02ee1c440de87290e56005c402879b0c66356c86990cf16b626e46a789a09ab72d6c7914a7d86220d6c28c41bd82ee1c443f48d5b0e52403c00b8fd30e563e9464b86df100a218c6f4804725b606f41b98af91782164c0f88a7d13e20d94971c1c110e929f63df8a7ca5b71fa46ad81770e52403c00b8fd30e563e943df86df03fe29f40bb872b0fd2356c7d28805192e218c6f4835f002e1f0c3f58519138942a685489eea25b284c29a89f4a01f277429a89d89fa7284429a89f29f4b266c29a89969bd325f429a89809ab720146a381770e521c446f4858d15f24acc75a810d082237a42c68805002e05dc3958af90fd61f7c1ab86df0f861efc01189ab139a30dc6ad4de9900a351c3f587e902ee1c4439586df002e37a41b98af912561f9c2cf8ad3044a3d240f48b91073237fc29d899b130227246818a0e9bff28145be8a069bd31fac3f481770e56005c3cd853b1422266c4d98d111391371e07b896e9b8326544cc8b5b1341353e68889ce8f37280c6a789c68a3b27844d689c31a2226520bbc8051d7a20143ee8373100a1f6c0bb85a70b3e168c2c680170fce1fac3f48d0f0f361474867479b8046271c29d89c88a3b008c6f489ab186e271c4e58979138644b40e086b11b8e15b20bbc8050fba0de440287dd06e620143ed81770b264b8c3f587e9002e3af428e87c3037a3704508899b13021e6c4f74dc18a6a36066e089f28a3b403c6e0851d13ba266c4d989811b021e6a6e0c9af132e34444e2451d8a3a26744ef89831fda26d228ecdc10bb629d2127c5db0a9d06f64d98535135d05de4028ebd25ca4b8c40287dd06ae1f9c00b824f02ee25dc4be898512ea25ec34986ff1f4905de00b87eb100a1f741ab92e325ca00440bb89e1135a37fc4ec4177802e1fac40287dd06ae4b8c972801102ee) (q (ReplayFast.packedGroup 6 0x59689591ac81c71834638408581c602120abc157010905760ae8084821b043404240d981b2021206ec0dd0109036e06d808482c3058404240a5814a021200dc01b02c9006600c81648223006408851c7948626a458289eaa33f25f44c08f3b131d464e50c89fb1e7629126bfc98b12ea35fc4bc47798bb61de2208c60f1dce06042084a5b809a296a8b4ca1b144e188c5065149805a2eea861c6230a2e2ec433185df1e5113ce50b8a1313ba13cc4ff50098dd639427e0ca39143627ac4638a0c9abf00b44c54b2992f6260c5948d5e9e53289c0e0898e9e3b183c8df4ee9842207ba6c1ca35139e26844c38a1f1a370c049684c2d933a18944cd4b29930618944c04b0f942e266c4c08b9b13b929f680489f4949b2044548484f8eee40e450689eb1b0630b20adc15b0109196e06f833c8463082c1184425884a48520a0c591161d011632b9034805b00b402289e70cb616b4511859b141205040578b29142d196e0a0802d015e285c4fc804513ce196c53e85db109e252c90f484f8cb6050401680af142e01144f392b1146a03c44638a0881e3041c1bc805322922e34078465b8cb626f45218af91022050451a804513ce00b44fc80af142e229c5048b7f0bca2b344e983e31a9619146d7465b828200b40578a1713f23cb452140eda4f601ba016c5a7005a03b452689bc81db00b42d3865b141233c46a3867f1b5e0de43f080451dd2204460280ed00a5196e02289e7028228d4225831d005a169c1bc87e10dbe351c32d92b107d628ec42787ef0e4a44da32dc56b102240d432d8a170a7640ba016c5a706f21f840a0804514ce28240168a170a7618cc8174b6b81d2430a594c8cf1469299e0838eb4909f290c2d385610bb22b343f78c2a8cff3fc46d7424f8b4e1f82022c5af2156011207fc5c90b8e05ac1fd8a66808b011407f8953029b28b43a987ef147503fe4e981e5137a16bc0a08abd01fe285c59480ae81ff01143fa89530b5e274c0f289bd157a0dfc56685d90bca27e40748fc10ad2127c93d4045948605345048045137a2fdc3f58807008501165218d1b100e05345049147134a0d6418e85af0282041c1bc895301fe08f41a880f106da28b411280450dbe07fc12d423d820e0de452c8f1d25420db20a6ca43047a16bc0a0891b049e28b44038a23253602bc0a68a16849f16bc57c423d8b5e42ac0cac7eb226d03fe00c80ff1d1505061278195137a247c1bf823d0b5a3ca402981410cb3300c33f8eec828306544de891f06fe08f42d68f2900a64b2c516824f100e290c4f38cef141227e4836841b1766154c2f280c3142e05043f881cb1f8108f60ca824f1446213c3e98b6b145a204432c89f9137a247c6778a090fd2460450b92c904792dae4278cef032a288c32c89f9137a247c4f38a0908364a545d98a170fd24262427ccef032a288c32c906d13f226f448f89e706fe282468c8f29145a014c20d8bb30aa642640618e0f078a0cf232cc9bd06fe33bc50485a7241634648b48a16832b0c746778195145a1c2c42786591baa282450b89f9145a1c2c51185db00bd196612787f1226e0e0467285ad0cb1213e2d38b6a832b0c740ca89f91e4644dc42787eb14853c761a7813f027a45f407381ce909f3c8c18e91370d461f8e3f78cf2832b065420d8e4d13cd06566778a090a660c741278113125a23a42a7855301921f8c52188071446176c50b87f113a644dc188917f07ae242c8c089e708863b346ef881f071a065442747e3863a093c3fa85e51022285c2d687f11e3a44da127ccef14120de46a386a50fc627e451689e70836093c5218f4f21a6288a127c3790fc61a946778a7d145a279c6a389f9083641b43f4824f142d4646385884aa2d305345164b9386fe166c7768b930cfe300a8a7c3b106513fa6232917299df0de42cd8daf14b2453c6778fe8a29f166c52c84671b5e06bc6a54fcba3b2471c8f6834b1f953fa67f4857d191544660d791d8a1ef1c5c58150dd8b36444482d4ec583e23b127d2cc871f49433e7d58604a14703a47074de98b462c6a6e8c6bf015e37a42d1858d232637448244de986ee416439587e09ba346443728108999b374450f4c459d2a167c82c8ad38e562a02084cde923221fa482490a520b21cac74a877f0f0e1e240848e75199a2e844c441099bd2464422590590e56316c74a837d2416014455b86c7044a2b4c5428ecb02123112666c44b0c5233343b487670aea03dc7dd500f8b1a38947ed92b29fbf28cc4f28a9b140d3f6e2c68aaa9f4b20446da4de98fd237a474a8f999e4638fe6a785a300a2163438c8e3e9f133a1c36d4f49850e0a148cf830904413c8e2d38f1d87023ca2581d0f716053a5694c80ae9c7f0ddc11c8ec516a2467c16282209bff16a45414de99ad240526adc70b196d353e1bb8f289a9b08e436d4d0388ca1b5267bc18705920ce41e34cc18e9a2852632c657004644dc4e18c35139129f600b92b1144529b65ee8b58928727144bc89c313263fb44e647978f2e40523b9c98f13fa1dcc4f5492b9152483c4bb48a986b60d944c8480592ee07944bc4773938226a47f68a308a3b11ac27a808d030912de4c78b6113f911be510846f13ed10467ef8688848f461c3f38c87002e091c05787251eda1ea420889f112fa27bc92592c08823005c64387250f523db412380af1152) (ReplayFast.packedGroup 6 0x1bc61583490d9b0a740f746278e3a2a022b6c02f17f615b41b986270e3a2c7c55e462793962cb4366802e8be710ac615456d965a264c2b689d3139e2fec4e186f313961ddc8d4456d93562fec4e189cb165a264c00b89d71aa617cc2d3858d12f215b44e345f3802e275c6a989ab005e1c74596899306b22fec4e189cb0fc20de44bc8047038215b44e392b31c2e3ad22b6c1c106b223144a289090c52197c2fa85f30c4e0fbc1ed856c9857043475a4bfb9ae200ba596c02f12960ddc7cf8b1f8b3e272c2c689c70c52273c4e1844b115a27443f688cf139122b62ba8b1f15d515b61ad8fe70f760f64416419387f2275a059c56d0aea2b640598dc6805f22b44e381db002e275c4e7802f139a1a4446289451212064c2cf85a70b46272c4bc89c300a218a4372844b154215b42ba8df315b202cc07980f7044a25bc542899313561cac1bb8b2c8327076c00b802f1daa202c6c388ad138e076c4e7802f1daa202c4e580170326272429d8c2b06e637a479c89c2832709140ed89cf005e22b476a880b002e275c5fd920b06e62af40c9889f99f231cc44f4bfb939a1b9c12289ab2182354c1ac8c7917f60cc276ac01713ae2734462894512122be46a38ebd0fb626ac86089790dbe1ca476089c29a471fb44e448ad83b6005c4eb802f139a23144a289090b1a22b44e48d2310163dc457c8d471d7a270c8ca89ab21823b044bc4d87932634ce1bb8c3c9a47275c4e585df0c4a30ac0218bc712f130ae4eb89cb0bbe417a456c9cd03b6005c6c389d687f31f9c8a8402f938a02bc4e4802f12f20fe446489ca8ef318942ed85350dc200a42a743f9815e273c4e489c50ef2270c45389c70b260fe461589d7100e47ec3ef83770e651de62d481db07f3005c40589d715f2179482f41db9a46274a017c3f90b360de401789d7185622b420c8e25101603c2017c59b002e076c95880f1008600bc4d543f9939e02bc4e289c9139a231448489c70c66229c4e185af06f242ac3f0841913261b7c4e98c2b0eee0c044eb92b11396427c3d28779037e0fe2632c62317a920060d98c04894f1fa44e4428d83b63f3c4e48c651396275c4e78c2b0e4a0a347b689c3119e271a0edcc6513963f3c4e489cf03b6091c4e388cf1216270a0edc9cf1f9e2724632801713a61ddc4e68801161a10fc11284a7228e321c4e181db1389129e6328381139e34cc02685af0e5e129c76a808f1f89319663292b113ad31968b385ad18c93f3e1c080af0b4e1fa44eb8c3d22ce31964a58c2a91a702bc4e789c911a6091c826894b138e201c97088c70b5e270a469c9ab138a272429a801711a6272c2ed8b6121d63192469c9931356271400b89d3100e434c3f3897913a2234c4e18c378e4637f2469c6ed06021ddc46987a508e63002469c0cf1511209e36689cb100e1834869859f0fbe1f6c54785611d0a10cc401818722aa14be297808d09ee44ea366c9cf13a6264c37683010eee1e948d485090e46254c2d1843111a500be0178953139900be4e2811308e2273c4e986e10d221a8c462894512121d844858993186e0d643af86cd0d62209c068802e9e131c7c3d94c278342309a2e9c6a30ba5348e61589d711cf1f9c8cd488d97d6368c11a88e689df165c38b8abc897314d42ed854f081e12e44e1841b1d62273225cc657002e1ca425c84ee91031084440851a89df27344eb85351396177c78b44b9802e275c29a89cb0bbe153c79b88c5128a348c20a875316ba1da45b78851111a14d42e485c709de054c03c84b8837318bc0dc417182e23cda6e4c37519eb166447c46cd862a03241964605906e29ca205c0e70d6a10cc2158fcf00dd0e7635b915b043203ac2b186170c0a1fca159c6df20ee290420589fb0566291c67a927d06ea0dbc4c689bf07362d5a159c40b13f61b7c52086cd134e1bb43828a37056637244f48cb723a60f140b387e9143214d452089a70d4641dc476896d114626341eb830106ca4b441f683f3073a3fa451285e3105e220c7848a0b1f6e18cc08a85530a7a10827f4c98d0fd2286429a92d50aa204547db8f0988be16448c24dc9881641dc52290970fda3b5c56642b3856641da366c40b13f641dc1c28a410d9a28dc37589e91b921f9c3f68a451dae44e26e4cad5146e28f434c9077137e425c18887e9143231a629a87c48d9b294c20586df20ee0e1436687e7148a1fb493e836f1aa6464a366c40b13f61b7c83b86cd08be282c93e835706ea0dbc4c689bf0736418a366c6df1b921afc1228b09010649f42818f1f06ea3c22205c6df1482404c4f492650dd61c1451b89a718d22c2404192150a063e4c857840b0d993c268eb8f0906a93f3e91280dc98d3290480989e924ca41dc6348dc9948227a438289a70dd628dc93286df16124854429850323ad31a638289a70dbe1f9c3f68a4518d216246858bdb156a26fa634c6df0dd628dc38289a7164231a46e485830b023f3c0d7920e9b9337243ca92209b9302347f48dc8a0271b7c5279012a43f00fc0ab80c0a027487c51e87e72025487e52086df0e96293c5175077948227543f587ef20ed485651b86df0e0a020c36c4e8f8a5e13d47474ca9887e32a2907c6eb0e0a28dc42989a6a35b289c28b8a4281ff009407f502d86ca40b2078ccef01e108b67cf822c9b57151c9404c718eba36aa044c7c70111)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x25e405085130c32270a43ec87d06ee21f45d2802e90fb0974860899310fa22ae12e89ab0adb02842b6487d80f625e4017801713a62e6c4e187170b4647ec45545138e16293a03dc25d005e3c8c2d383791a8e23dc68c89cd13a601ec403887c84bb00bc1b985131162157468c8af9124604a46e591f913261b3420789d304ba25e44e189cb0a2e36ca458c02f06e6248c366805112f2144c094833d067e0b24458859f118a1c647e88f4d16a123164e189d31396145c207899323f236ca458c373067e0cf416489231b96346410e801d03a2243c21b46cd86e6248c79185a71a8e03a45b58ee500a604f4164927b1806040c03781cf100e41a2289c02f06e6248c4e1812913a60284289859f0b1a272c77f89c68c0b0dcc1a68a8503563c1a0e8c373047e0742289c02f06e604a457c8d190ac21fec84d4327a1ae3d9c3f9820d0d9907461a68a8502b706ac08840a1805e02844e2815b0b3e353c4c9832703a1100e46d8354864f00bc05089c502b6167c54189d3100e2a4447341d1814227140ad89d7005e167c54189d30eba2734017870b014227140ad81d112f2167c54189d30bb2332433f89c283a302844e2815b005e167c54189d31baa4ac43858c1482b7272c19389d3002e275c2ef89c9005e010438880a1138a17640ad858d19de100c32590311d0e32020adc0a1138a0c9c4e9802f0e22272c02089ab0bb247fc4c9815b0ace158406185a70b4625e471589c282b700bc19389d30e2202844e285d90082272c00b89d70bbe27243f683c9211633243c7823f0a2610ac2d3855d0c0a056c0c681d101811816215843319921c448ff86b700de450416287d718fa2bf475b8e548a2700bc05089c5064e274c38885d91396332402091ff138626ac4c985630fc2030c1bc8e2b12f10c9e4e5851309aa0c9a289c5f50bc2144a21cc9c90e9a10e2193c0a1138a0c9c4e1860511563e7c4c948ab939625e40e087a1005e0914027807f138e18a445585090cc522ae017892306e6168c38b87db102212ac218887d8fce3692302c02f014227141bc8922883f07a410d432788e2272c3d0802f014227141938f2323f246a43ba8b7913a10c9e05089c51396145c3d0802f12f2070419387191f4a271c1dbc6290cc50c9e462894513260d940238301038204945cd89070f760c9c3fb83b68143151c05086570bb6129c89743f98c5e107a0c9c6f7125e1df430240a1805e272c05081930e2e16a455e4193805e272c05081930b260fe44e6870b15790fe601780a113963ed44e9887d005e3ed41fc89d290fb275c3a585e51a4627420c9c02f139602847da819324ea201c80089d70bca416c4e44193938600bc4e580a11f6a274c4c991f903261c2c965867f12f11ae63858d9c8cff0d94023887d11562e6a0c9c02f139602847da819304bb201c84d4193939a264c05089c70a8e418420d802f139621e44bc81931f6a274c4a289090aa605cc12e4513894e275a12ec0471736205c6d985130061064e0638552814300bc050870b139a1c444e9875d032502864e5802f0142271c2c987a9234a275c2f289c90c7e2bc48ef802f021a043c11f8b4d0dae1e547fc40a18d7216b44bc867f0a8e02844eb88070fba0ddc008c01713a626ac1ad856b138600bc4c9801123f2011c180878f044a0972050c97900a226ac017828d1d8a028235ccdd523f6275c4bc87e106ee0a3233fc02f0b5247ec4eb85e51392062c4e38dd512f242ac146c9ab15a2028420781f10d7243020c5c45f221500be017818b138a02bc4e4828d0e4619fc2f285db13ae37f44e5467f831602bc4e4867f12f222c461089ca916300bc14687230b522af4017828d0e4619fc4bc818b138a26ac5b189c70f5215b233fc28d12a600ba208c80b00550a364e1818b015e27244e2802f139e0a342f285db13ae272c469880706e6299a146c41113a6270c0c580af1392271433f89cb061e271c458828d01e3166c07848b18c3225e2413c8b10aa119fe4e1818b015e27244e289cf0cfe0dcc41383991e76275c4038a678fbe231c2c989c6904f19fc1b9841113a6270c0c580af139200bc4e78b911bd607c410889931d162e6c4bc8107118e271a33fc18b005e26ac469856d96b2275a208c18b015e27244e2802f002e1c744eb85e50822272c4058aaf1baa3e844e3897909732d8c4d54411831602bc4e489c50c4a12e2187c5db1761062e0178d71005e15b42cf862713a6273c596899313860c3c4e3818b0822318446389c8882307c43598dd5173625e20c5c30f138e270c5968993031626ac1ac856d0822201c4eb8d53005e273c2cf862713a61ddc37686bb03e23b4454d430f882215b42cf830f14ce19fa187c9c3165a264c0c5856d0822201c1e4802f104e167c31389d312f24acc219842b1d6a3a3c615810f061e21c635b83ad83e22e6a187c7ed0b3e189c3ea86b305963d9c7df8ee703021a1c3228ded075a0a84682874885970a7416581ef05c20c3a0c5c02f0ada10442cf8627165a273c1b98871157a062c4e1805320aa272446389c717263efc03682191f563a3c5c8833f08563ad4161855f010a043c0f781cd04761a1c3228f64904f00bc2b6859f0c4e10444038ff8882315b4017859f0fb641544e48a8f1386351c3ef8af9139e2cb431388271ff2231c4e392b3086610ac3598eb50822) (q (ReplayFast.packedGroup 6 0x43c1aa823925ae1b441a7808b08ce15bc097847119e61fd44a18cef05a2400c8dd8c3f210a058c4e181c10fae00443f885811b3618845d54943821e0d3c1ab894291cf21b4412812f19e61fd446d8355069a239c1ab87110e2a412c5df92d692871fd4483486d90da20943fa84671396004c1f1856f025e11c467989cf047206f44e8908502c6250c40749d1821e1fd48018a80939f15bc36b49cb8ade090436b886d99e61fd438a886d0e22412a4a1c2d104ba270c61f492f8c8a191c0094907977e412a412ccf30ade1fd448388252095241e679856f10da1c546a6486d825e1fd496b81bd177d15be2b78cf310da0b4461f87f5210a270c0088c430bbe27422b7ccf310da0b4461f8e87025e202c43e83b123de11c4029856f020616b41bc81c9027d21b63fa89cb209515be65984710fea46ec49789430fe23cec6cd412f99e61ec4097843b8f223842097c7b10ade241c7c789cf19e61c4c0978459239e10ec168886d210a22ac011801107c60d3c1bc91bb2386070465986630b4614248d3486d9bb221b4027443b8fea299c825412f8f6210ec4e7812f009e46ec3fa8b1f187e2d9c5b68b5f20952db66798dd904ba270c8424b6799e61fd44e781bd0fe2366c3e6904b1bb242145a1c5df16b12c7e67987f5139e06f41688a80825f33cc3898b9d139e04bc06d9158825f33cc2b7812f0fea30fc58f834f06f22c948254b1f939e1fd458f908c95e33a1c04086da825f04bc7c1834e825f1c4c5ce8af106aa0904009815d018204c409780dd16cd2bc61a283e31f1110ee3d88af108752cb60ae8396963f33cc2d5852b0e262cb41f18b1e965b3a1c73c8012963f07240d786870bb2417a436c80b10d92bc63fa89cf037a39343fa8a80887710fc3d887f5139e06f421d8a81120e3e3c8428cf30fea0b4461f89c3002222ac66289d18fe2366a21dc9cf009e33cc3fa852b13a22bc48258b230b52202c43e80131dc2068c803843a93a333cc4e7804f0fea06f44e88a8095e31fd4533c9cf037a1f324e8c52b0b52202c43e8af08adf241c3fa89cf037a33cc38989d1087e117422c8a67009e1f3482582d1187e15bc59185a90a56202c43e92b915e33b845a186848adf03cc7c787f5210a270c00887f11b36188c29d856e94cf040c5a6907a93a3241c3fa89cf037a33cc38989d10206013c36c83490fea03cc7c78cf314ce3764540c7cd2095299e3fa8cf31de61f346cd904b1bd2264a4e8ccf31d0e3402483ccf30e26117c5ce89d1021e241a4e8c7f508be20e48dd85830b2e2e0c82549cf99e61fd411b837716da412a4e6c48f19e508de11c8f7b0e26323456081ab00263a1c1718ab7249a08da4e5c7f50f921f3436f835724fa06f24e3d227249d27163da8cdb0f3d270e8498acd0bde32cc679872b06ee093c6ee91ba91ef16347ce44a78a061eca0edc1db19e61fd41bc88f7196602bc6cd85e50ff2410c5558af90832014c8ca84a70f6105c62f2817083b716b42cd85a70b5e02bc0ed48f799e623dc5148c5b0b4e3874127841910161b7c39587b120922a6c11e8a02932702bc16887f11d2a25e60118010925f431496b490f82ba443c3f949079d0e340c08648e788ca119c0878b4d0219234e1ba8107158123164588a2b0ed23eea458c75b0ea63992455c56b0c52402a0edcd2d22e106f60de8357202a076c4d4836706b2412c4e08129083228e402989eb094a27f405784b98972202c5138b8d1a1a466225cc9fd17ee21e4506916917a9076e0de8357202a4b5c0ed836706b2412c61f8129083228a4029919513c212940578fd3094e2fdc43c8a031a5a2d6a253ca2918b640544059049171a2a6c50141dba5ae06f41ab90150ea60d9c1ac904b187e04a420c805313ca076c4fb84a581d2169c6a3927b1016383a0edc753146640542a380af1b36076c4058b8d114e281a0edcbf710f2281c6328a20837b06f496b8365237506f64d48365131d02fe389923e803302fc0d28018817f02fc0d2801a81431624233857e80f7138421b402f8b2a2962008c25d03b6426c0178011004201ec2534021900e008203dc9cb014201ec01780111c9a16f41b981bc8143272c2de802f002239344bc87170fc2165c68780a1178d076e008825d00f62714050802f12a625e40ed84b9100e12944d588ab243a2722455c7e903b512e6008895312f200bc38b8dc50972271a0edc9d7002200bc38b825d00f627140ed89cb0872165c05189c68873204469a41db93ae00440178717014216a455e905e802309744e9802f1386004467789790872164c6a7899303b6196e385867e83b709740ed443984ba274c4e589c300f6271421c89d70fd20a344e4443984ba274c21c89ca8ba70ddc4794439887209744e989c300f62714146c6251aad00464e1825d13a602844e380111dfe272a008c07b138a418412e89d3014200bc008880713ae1d7432d89cc802301ec4e3825d13a600bc8698979051a275c3f389d10ba62734385904d1f420042146c07b138a271c12e89d3005e1d744e6870b209a3e8414644b980f627140508fa10971196e3858f16894b254c3858d5b06e62ad495d8add009e01ac1e284a50cb515b62d691fa84bb005c4eb80a1005e0b4482f407b84ba26ac03d80170ad921f62cf8a8280f700bc43e870b00f6272c95788aa80f7274c03d802f10fa) (ReplayFast.packedGroup 6 0x22662c687f511d616342c085830a0222642188eb50e162a4488c8811200643f400948998b1a16042b08cf11276478c30d806d113124ee2c6870b0e464aca475c8eb0aca33c4033911691d710ac08648df867e086446f833c800b0354002919c8f5b2a5422f84a906921eb436d4797a3ca33ec3db4739916a0f0c45a8219068222d410c855f0d7504165938599020a439c2bf42cb942e357c76d89bc85372d6465085e51982285a048c3c905350066462859300320b2c048866b0c16183c53d8ec9117a3a5c2b240919b2a02442038ee7118a006421b806b17b2445c75a82cb14f6400c32288db06a20d543ea91188123231400c8ee70186365473882cb100e164c669857d0c8a191c0358069002610dc00e822101221f841bb8c4d22c61ce45188a4320f21d2c3f78a3e8e7333cc3f787970021024602887d50e7208d413f809105ca4a323cbc31107360d6c19547398e721cca165c2cb19a6191c32280130b2636d43ef83770e660c9c30687398f2e39022bec06717b2230a193c8c50b2636547738ef70d1e401c74742cb8b261f7c6da8019118a0b2c1bb823d0e663bdc23386d11ee6004c2be835507c20c9c96e8d94864f18346a18ce90e710b2e2c98e9a8033164c57c859322862314028801919a6160c32286471fe2004c1b98abd05961ccc1208f9705e21b72165c2351f860b8c13f8213041201bc213810c8033164c00c8abc85370b2c3f94019900e164c8a188c500a21f544758ff10aca435c2b08a7b1ece006411e893b0e66028423286d100260a6c04283e1064d24ee886914d046a08cc85d429b9ece201c23286d1010a0a6c19348eb918a3a6430584dd11d61914323857d1f151ce639c899e91d7164c8a18a7b16663be2446cb151119239e49d899e918b164c11e8da30c8a352a412c5eb105d0bc617888ea8f6334444d246c786ca3662318c5e51e7d16d64c080cf13dd14e689b801122f241e213dc7191611076e168837704723d22097c80b0b3e1f92059c7f519e602cc3d881db209604bc29c91ba825f02cc3d88cf30fea076c8258729025e32cc2d1827b101642140e086310c4a16d46cd463181661ec43fa81db209633cc39490850cbe177c6cd85a30b6b3e7c318427b8fea076c8258cf301661ec42d18aec825f044c05987b119e61fd40ed904b0e5204bc2da85970d8e202c2958b230fca1ef43d9827b0b9a1e7a363c0b30f621fd40ed904b0b6a165c0978547015e33cc3948a6d157a30fa2dac7f503b6412c0978547015e366c2f28cf31f1e18cc2da880b178e42122dac7f503b6412c0978547015e044c05987b119e61ca43168a6d0b6918b6394852b0b521ef43f2827b0c5916d67d08c3e887b14ec31a80f70ae10b6e1bd90a283b7076c6598b83237602cc3d8812f19e61f243e686df1efe0d5c1ae8c3f04ba42147d38cf51f1d0976026927f0a5616ac66c84ab080e036c83d813c83b702cc3d8812f19e61f2436f8f7f0f9a0d5c1b4835d237630fc2d281da847b191c57a41db8b6a01340748f792452383c7b39144839f1b1c16d86c2816711c409787f50166412c4e387c882370dc477140b381663e3c238812f104a073c08d8daf1d66296208dc825047a30fc1d880b31f1e11c40e78163025e316c12e8cf323760d6c0ed90851016241c21b843d1d6a36d44738ebd01e6043c36f864525ae004c0238aa1059a250c0b3860f118a31740db80c30235250e0338c5d0bb21fe2483c06b0a52138476748e79d92101c28e41db904a08f461f87f503b62d0c6cd48258fea076c6cd80b31f1e16342cd8593237642145ee8c20839f02cc7c7847119e620947128daf06f2041c029813f027a068c0c081cf10161f7a412c23d187e1fd40ed8d9b01663e3c238812f25663cb4659423d8fea076c6cd80b31f1e11c46798af91556202c0299085171a18942ef8bc72375076e0598f8f08e204bc67987f5015e16340ed9085104a403c2b292d7037a030c11e91032376070459d423d825e33cc807858d047a4aca455c58d06f20dcc959486d8b1a1f8455e8379256520960598f8f025e02bc2c6812d19e6076c3fa8d330c632af413cc0230fe200420edd055155d02ce0b1844b0fea076c84280b31eae366a084c27900a502ce0ed90850c52042461f837302c6112c0978c5b15b602bc90591bb115a259451586e515362a846e892d70166011c40b41db821230fc0b1844b08e204bc62d825d19e61fd440588791d7a2be48dd92d7037a46542cf8047196602bc6cd8de303b618c431a88c504521b1a0edcbd502c5042667981db0212413c842410982c604243728a2b03b60ddc2258629115904260ed8163089615ac238812f18b61fd44738753104a42147ef88ab021233146cd482583b6413c67941db82c611c409792d7232a21b401c81db237620948288a2a91cf058c0978c5b20922a6a412cadb0ea607fc4b28ec083b74b5c0b1812f0fea06f41d8856b03b607fc4738d47104a0ca43e18b5a91cf04bc3fa8cb3015e325c86c8a7490db04bc238919502c6112c62d86c6904b33cc40588aa8adf17ac6654163a16204be3fa812f104a4b5c0de8163120d09763b387591455058e3fa8825037a15bc67982d10e2230fc0b1825d07ae008c40587b505ea3caa0b1ccf30e2215bc0b18f8f0daa10fc3fa87f1198e366a412c56f1399058e412886d11ce))) (q (ReplayFast.packedGroup 6 0x2ae43f884bb0536375a25dca1b141a12ec8898cc7254a103c21f8f589573004483c8483890644da54ec7ed14e2037c3f7801120f2438c0f28e69136529c606f8723092529ae3918a6a94cf33444f644939f42124c55e44838742120a354c6ed0f021aa2530cbb3081e197479e8e5893a72ecc56b8b170a7a29c45c28d2a81bf1fac06f49cf8e462ae206fc0df002230dc01140df8e461adc3918cab0e4632dc10892bb078a037c60844df89be128a4e1c71d22b52626185806d236d259607488de92873b1c00848ef86e62b7474548eb9e76299c79b48c983820d9409145138a52144a44cc7ef016521a64058af890cf273c3fc47b18fde0042289c60b1d9d10f620888ef0e46004428983570879144e51687b1137910f621e848387ae07946cc8990887b1f9c1cd8e36868718cc53742e586fa3392147c0f701ea298213dc27b16a20b9490841f393b62aec4bf41e793ca288430c898883772ad44d141958e9a33f203ec07d04c6290c6af8343032a4abc68f81e71bca37740dd41e780fa098c52187e9164e43941a18195255e347c3128a3b0f061e146af896911d224b43f58abd002216342d18bc71412476c2f085dd0a763bcc5cb80f301ea37cc41b8a5f16022a1440c8b6f134a0894350828f062e07cc0f34195868601f41318a430fd22c9c6af91d1032a3e8440388c91a3d06566f2807d04c6290c3f48b2723a214d46af8343032a363468f4195900e1f741bb819484c7098c8e8807d1abe10f46f289670762274c3f88f3b164d10f63fa901506861fd487287711ada10f420391f6887b01f413183430fea0dcc955906d14122af47d088110b5243943b88d6d087e11a421e91b1159d10f613191d10686419c3f88b270bca3c5a131c2631bca0d0c55e82631bca1fd41a1859f2141098e3fa807d005a0d0c131858d0b3e2eec40887f111d61f72131c07d068643943f088eb0fe22c9c3fa87db10220c740168771138635b4605843f047e22646638a0880fb0d0c21e807d04c647442d387db0a262042131c775087a43942418a0704c6219c68c901490cf0de403e451380fa0d0c6ea448380fa33bc87242638a8e01f43ba843d0b5e16b48ed8d1f22d63bfa03ec775087a28fc872886900fa268c800851280fb0d0c872877509062884434826323a243bc4b289290ef61df435f8365157a16a42c991db140e1c140238533172e0c0403e886703ad21a613191d10eea43bc21e8a3f1bca21a42f28a150fe200448948b5690d337943ba843d16b228fa289c75d1b85098e1a18775090628842cf87e121de1dd421e8a3f21ca0d0c3b88cf31846302c35b91db04c607c45cd89a2890743bc32b843d068620442418fa11bc9120e3ba8483134610f457f8a3e890710f432b88110eea0d0c12288690fb910f6872877104f60d0c3ba87e9090643949578d1f128643bc593862512ca24a43bd877d0d7e268c027830106ca2bdc03f85a3140e2af46f285131b861be40ff853b1d9a095c21e8a9c95ef1dd481d49438686120c2b6c379049d120e3f48b270eea43941a191d1090615b468f85db1286281c7268bb123b5250e8728cef09071fa459391d10eea120c4038d1f231a18945e744838eea0d0c3ee8483048a21a2241c373170d0d0e5bc8b23068643943858dc316661dd424188070b3e250c5c9448396661dd468f8ba514122ccc3c28775125a25a46af83430fd22c9c8728719134a1c5c8ed804706ca3bcc07b80f501e618944748b790e16370c36f848303ee3b3412d8af71bc92e9659987751abe439438b91db1a3e1c644d2804716f22c8c1a186df032a16340e0836515f20dcc60e92bd06752cce872871913462de459183430e16370c5998a21100e167c3f580111a222e4e57c8de49667439438c8b7916460d0c3f4871700a6195c5998aed170f1fac89a4b7986861fa459390e50e161c5c29a853b23a22de450380191a3e33bc5994b798eea0d0c3f48b2721ca1c5c385853523a214ec50480191a3e18946af8719134a25a449685410a861efc6e186df178e17642f085dd1b2a00c46564b27942e1dd450a4b23a3a22c8c5938de50f8243943858dc30e2e476c20d86df16db0dcc5b3cb870d612c8e8e890e50e16370c38b83430fd22c9c6f28b2316ce28ec49488e512ca28544f2898908361f143b085530d2a1a5c063881d0a9e03342f1882e96cf439438592571b852cce50a862520752c8e1a190e50e2e1fa40168775142a2c8c4038d1f0c4a35846074b23805a439438b877506861fa450a870b10f22fdc68f8b231a892c9e8e890e50e161c5c38c831d164e2ccc3ba90e50e3244d2599c7eb06852c9e01691e0964735845d64b1f8bb6495258ac74b20752c2601989e695eb03dc7b1434386864392576c37f0b4e49ec8514adb8b3e41543f049d1a13a28e23e8c7a70fe21f4243dc87b142e165c4ee899b0e0a274428b859b1302011c242840f0fea4a2c1d686ba90f716344e8887b13f23cdc16580c3150335bc608487b8b2e166c2c987a713a22edc848887a94cf030c4e749d18b26288c3a68a210f4e1fbc56680108f4f1fd42c6859313a242643d385930b1a1fb45ee49d18b1a164c4e88bdd00c2010413c49d197ba4a6403049cf873230424e6c71b16a1272e1ac82f707b23caa4e1ca2d20fa250e2cf88070fbe1fac1bb87b1002123ae008837703c9) (q (ReplayFast.packedGroup 6 0xa2e79d80d4800b0e9c3fc817309aa009453883110ed23b34411883310ae21144378005223e179414542d783ea073c5ba8a4083eb073c53883a706221fe43a6876509aa0eac2a383b50b7a17ac0fa8c53065e0094061882310662114437800506c6045c685889d1de6282a0fac3b5074e1e843a687650ff2135453885eb004e20cc43782d70b82217c18887c503ea221a1dac3ab0a8e0e9c3fc84d50eca29c418e83b5153a009c435824506c2008c1d286571c3121ae1da8a9d0eba0e9c3fc87650e9a21aa1dac7f5039e1e848828a18875729c40e78ab911da1e844fd83ab107e21441da8a7d074e1fe418881f51552256c1974ab994fa1e843ae8765074e1d343fc8a9d03ea21ae554816d1d120b5c0ec8f2f10d52aa6013875d074e1fe426a87650e9a29c41888823106620b442b885f10de1f1410282d7016e0764892428b876a0e9c3fc83110a9603243e28155032e0a2a54ec3a70ff213543b2874d14e20c44629832f06c600940b988231066215c422886f000a256e2a580c90f8a0a2c1eec3dd07be256c938428ba08a2afc145895a94fb0e9c0e787a10ff213543b2874d14e20c442de8f3b0bd63b5c4668911104620cc417884510de07d447b8c53065e0d8c00248f7874e1fe42f584d514e20c4447b8a7c952f0abc82242d7874e0c441c68e8905ae0aba53ec82d0f8922762ec8ee71dad219e2a3875b074e1d4c3fc85d909aa195c5388311152e29fc19583a51c32030c93b8dad0ac621742d0889d000623f44338204913b135453883a70622227447b87c4913b1a843ad889c93931a44501489d9b5a1d0c44e48f78b8233fc0ec8e88913b34fc1c8482d85763f5444348158e56459226bd1ed2231125e2cf86268753112c456430d8fda02ca145c07702a9073e18883d716b2411455f828b092e0ea435180b3102a135c0e789f5015e1a4449b89ee839f0ea435180b30fda2d641eb90450516125c1d486a30166135c55f81cf0d460c4418e8385061a272490241cf892e1cac4169165039d20b639588f6839f125c395831116b20f5c822828b07521a8c05984d7157e05b426a82f914e21fd418e83851a1e32fc2b68f9f20e245bc22586e5118e1a440e7857515422a7c48c898101ee20b226bc7110f163aec6a891b700da135c1708f19061520561d383110a8e37bc5c08f3b0fda0e9c3fa830d141e459c8cf43a9892e1e845ac83d7157e05b426a831105f229c41d387f507522a5c53f832b106607c4450876b0e7602cc6bc88150a8e152c0578a8d14f9205624b87a106220f5c17c8b5909aa29c455f816d07522a5c41988a10ed629fc822874310be0764102824500b622742fdcb5907ae2afc0b684d506220ad43e286570b8217ea1d4c49716b20c741ab8359153a0ea44cb892b133e169c62343a996b2125c54e835b06ae1e841eb8abf02da1354822831105f229c43fa872b102a459c1b6890b049e27cc9528aa9075120565e588fd12fa261445c894b11422dbc701876b052a1d0c40a4a9d86b60d5c1d387f50622151c6f78a9d1572387c4c1880b20992ae68b392a5143a02bc4a988f31553294c7ff8d7b080e35d254ec359063a24ac4cf899d0b5a189a24bcb5907ae2afc0b684d5208a0c4417c8a71074e125c01280a9106620bc5b7885f10de210c4288a9d15521d7455c8c5306b60354734854b02aa01dc4ad87c4957307640fa8204955327e45c08d5e953b2d6426a83d7157e05b418882f914e20e9c8228497004a20bc421883310be2dbc05480c30bb2151c62e80d506b629fc0ec81f5040a221c3ae892d102a282224bc32b065e0d641ad802703b2357c419875d092d29c604c8097074e0f5c1f849c98d2224de2e087c491271d744b448878d4e3a9a433c35f074e0c4453f81f11cc63b0c49b8b771bf2244449087cf17861b7c554890c8ab32fac7a38d8889bf157c2ac88de898f162c79984c70aca33c4027808500de115c26f44f18e722d9225dc4310e72159c571880288a7114c27684f10b8d125e42f82048333208c4178857103a0fec0cc4343820e0d5412083430025124e7cb8c6f069d0d0e2ca823c83fb266c4d981f513910536164818700dd05160a28811029a165c57c414d828a0d0c952829b1a1e124c36f8717193640540a684bb0e76030c43381fc86870d0c0574145828a0d0e38b8492828b195c14d8471015e326c1a1814d092e221c478893512e226a45188a1b14722f5c5888301213e1e943af876109d201244498895106e206c2f38145160d221e5ae87630eba25745088a29133e23741248fd30bca1bb43b287a51cfa171a24bc88713a1053664d80af142e290c2f28a43159a053400843438536326c0578343125a23a44b489a5145a285c5218a350ed218e431b85e50ece427c41b90bf16dd0d0e310829b015e0d0c24b829b193602bc3ae8a110bca2b3400887ef2029125e2d4829b092e28e2459c7ef0991125e5188b4111650d0e7c38343092d07f647889a91462290c50d8a3913a214d434887c5005248ec5888e770aaa17242e3875f03fa0ffc27680ab19ad29ae94e83ca89774a9464b855119310a6e06f895314e224ac14d84bb0fde120c00844bb8fde41e214dc0df097629c44a98597009e1c8c03e8a6b015e405c14d89a9148628e418086ed1dea10fc25485090f4912ee4a98a711256013c06f8723153a) (ReplayFast.packedGroup 6 0x1cc038805900aa015c5f5823912d61f243778cf51291088e11183691271088e1ab822306ba2502111c01b127a0e44111895d074f2e2c55a43918f92006c49e86df04ba25a4374927d12c1088e5d48948813303a45de82131f5d006e111801b12e2005c04c4361821e3ad212cc7e700f909560298aec8347169c6d88c050346432a10fcd71053505ee2ef86230cc104766d0896a8037006c04cc96900e201cc02b807500aa016404c8ea112d5006e04c8245023a250400d835706ca24e420c894900a612944a680af12aa3cec1b2893906ae01c4039805700ea015402c809912d609141cc8b91114e25442ac81e917d5006e08e8941013209141fa90db07320e841e88945172230447658acf03d2090c5fc911705ce0e5c3f8817b003504761ac811c8147108c2b040998132028c4b6805700b201c4039807500aa0e42051c21f00ae0164038807300ea015404c8e6500ae01d402c807300aa01c47dd875312e2005c3a589688133087c04c8949014625b412a896900fa1c147464255814625b412a810b06b2250212ac10b1282005c4b8811d87620fd2051c0991cde252204cc361023a0964051870d0db208944b681f1013202541b3825481471c346ff8017184625644b8894d01462c0c4a8425983e2091412c896d06c7308c14d425992d21c343818099012a1b64112825886c309141b0896918460a6c4b687030f910d8622f89510e1a364c4b68dff002e25644b88c230146253208ec36312820f744b6811d12d20d8402b807500b201cc02a80711af20e9a1eec05700ea0164039805500e2087c7dd83df12e2005c1ee43df80ae01d402c807300aa01c410f8fbb00ea01cc038805900aa304c45843639b2625b410f836305a225a21b1c05700ea0164039805500e23eec3d0807d1d1a1d2c36f836287bb25a43a58c1312b90ed639c880287231abc73243638d6e257210fc21f0447364c4b6421f8fce087c4b8807500e601c402c805500ae0b444b483a504461f9c4b8821f05a225a44ac824506c6252402983b5129a2bb449c83910c310ed63f389710446397c4ac436392b2308c730422386c6088c1ab83650fc216b449c42238fce25c41fa83a107b9087e3f3897100ea01cc038805900aa015c1118969043e0e963ae8e64843f087c1b186b68447087c1118d7912b9088e4a08223044a07fc04c809506b20952111c3631d75087e1b1824500ea01cc038805900aa015c48183b51cca087c11181e900da0e944b4878b236e1b6a1eec7ef12890eae1d586b4876b25041228903076a0d8c35a43b586c60eac12287ef03ca25121d5c78b0fda1d2426c8f251aa10d8e3f383628723177c3f6895486c725c41d5836300ae0164038807300ea01541c88e650e22224a1d5c3ab12da1c444b4805700b201c4039807500aa0e441d28e648757015c02c807100e601d402a8391074f369c73243a58eba1f9c4b843918e161b7c1c887cf12d90e46385836386ce25b216bc63b0c6e27fa145ca1b198e28320fad0a51621077e83d80c083b313ac32f4197832e17ac2f48832832f1fe41d987671065062e0378f6715d105ce0678bae82ab1ad435b84330416085478e806e816f1fb462240a980a2484203bc2d1102249d2013c5910315001620785688007001405b83a70ff20c748498d15056a02a40014005816e0e9c3fc8245000a0d741d24005874e1fe426a8005004e29c4188882d0f8a0f5c1d387f9000a411455f81d90b8201da05bc1cf074e1fe426a80050576009c0fa8a71062224c41eb9045157e07640b6883310462dbc450889b016e1f142e08d2900ee09142fd40b785761a9c3a1876a80ef001415d83a70ff213545388027106621bc417885d1046215c18882050ea6447c05b815500ee065c54b4003874a0c445388005004e0e9c3fc84d5105a1f1415d883310de195c195854b1c3205cc2e080031222219c88f40a9800a0aec1d387f909aa009c0fa8a71062245d41eb8361157e0cac1d28b3f03be152c0544173800a0aec1d387f909aa009c53888f71049035629285050f6502b609b813b0b56014a054c5c11c31001618883a7065e009462981f514e21fe426a8173000a1a8c05680d510462cfc42b884505ae0d8c3e2874307160e440cb80a90516055216bc1cf126229c40fa83a70ff21354188832f004a0014351817301aa2cfc5b780ad05ae314c1ab83d706b2411455f8a8d134e0a540548a3701061c84534823711e60fdc7c941df86221f141eb87432089035618883d705f102b618883a7065e1fe40b98c53039e29c42a580ad03be1d6c15882f90722065c2e0815510aa210c06a83631d3a28f20efc0ad0a9605cc26a802510462114200400586220e9c19787f902e6176426a82d70186009462981cf14e202cc39d80050a9602b41d580d506c6045c1af8931145e27ec4d387691e3220cc51b886f076a0e34744911f1ab200240ef83dd0b7a342c7738fb687bb1e1c5b787bf0a8a114436543b58b823a721d5c3a70ff21354538831110822114428882305620be41c883df0b820552002c311074e0cbc3fc817309aa009462981cf14e21f140028363018a24c477d8a2e800b0c443e280b30e760e9c19787f902e6135416b802518a607d40e78a71063a00145178921167e0d8415882f91a263c641c88a2901521a7434d881f1042215c422886f07ba)))) (q (q (ReplayFast.packedGroup 6 0x249401c890d0e2e00d401b8f9f0b4615b44808abd11fa241401088c91239008601c890d012a24942088021125a24d43ae8b5912421764664403b8e16375201cc09b0072245401a803b02f618cc3148919123a435c20784810136058c36f86f70e0a24840aa890082f700e4111891482c700e448a809b012a2494496887d0749026e01c891501362442096c70b156900e604a8925006a00ec096892102c63714486817b12021bfc01c89110836120201cc27311fa05ec4808365012a24940b18dc5121a04b449086ff007200d42c68afb179224b20bdc095253224920b1c1631d020254492817b06bd09ce04a8cef124905ee04a892502f633bc47e417b82c609cc48e8625002e2aec4964163926a05ec0b1892c86bf43dc4864163825a025449282d1120a0d7c48c87ed02c50d7e1398b43123905ee096817a84e704b4490880b100e0eda096c095124a1c2c096835f0fae0dac48e880b100e08f48c2892d126a3f2c46d86d706aa1e54139436b812a249467788fd0ba6240401a803711910d7e0968373120a02544928cef11fa1c2c01b8a911b6a164c488811f123909ce3a68928825b02544928273120a042c09689191a321f447134273812a24943858ac7025a24643f8890906da23f448880cf0622174c48087e906be250c49a412d812a249468c8593123a1c2c1b688fd158e2444673890d025a176c29a8095124a3b6c2a78905081e042c612892d0e0a2402096c095124a339c486803500761ae4240409586d604b404a891504e6100449086e50dce243479389008803025448a836b025a09cc4e7890d0de641344804273812a24541b5812d007200ec23b869112421b243b88777125a1c746b58aaf0f6a1f7413987da86d70dac49843df8c8a368a1b5c36b190a24321b5c095122a0dac0838599092205041ef8d9f1202296c0e4801308021f2a248c36b012a24542cc847f12020dd447c447f86ce367a200c6df0dd21bc4496923d12010fde2958f0887bf0d5c04a8915020e04b40a083df0392191c09f868d092216121efc095122a041c00983df16fe3fca1efc08117d60f7a1b5c8fd07ee24041b58d9e87ef23f41fb8b5f12090fde5258b8f125a0fa4490412d825a24c420089010de2025448a83f7120a11fc49084a50f9510061fb890508fe24842008935042e1ff489344a592620d5c1b4836711fa240444683e9102511fe0968b8f1261100609687f507ee241404a8915080224c41ab836906ce23f4480888d101d108e10b8b6a880304b470943f7825a2c94498412d825a248401c803b15b2025448a86df0dca1b9c486890106ee2f9a1dbc9350eba24b2096c12d076e240404a8915007200ec1fb892d0e3a2abc011801115d61fbc49443f7807200ec1fb412d876e240401c803b025a24d400b8422825b0edc4808039007604b423f85d9012a245435f85df0bde24644889253080104b61db8901007200ec096847f923a202c211c92d07ef1ddc37686c8825b025448a86bf07ee2464057840124a604b48674401812a24542c68abc87ef1894200871d0e460fdc496440186e6025448a91af11fa0edc480803919ce24343798b7d12521fbc48b8908876f1c941db8ab512090ede04a83b712290fde5f2890c876f025c4888247126a3cc448e85931295025e2c6894a812b02541db8931012e1f243e686f10dc624041fac921156a0f7e1ae8904876f025c35f8039007602bc1d2859f0bfa0edc49687770d921b8437589211bf624321dbd165015d0e9648e8629044700dc01d857482f724d408ec75d1241025e01c803b0dbe025c56c8920812f025c498871d125a1b7c01c803b0eee1b2204dc56b1ea5025e35f87c700c6025648c853b1d0501d68f889ee80e74b344da40718dbe1ad45234059942e005c50c40579c42283202acbe51b2d006e02b805500b201c40398075044625b41ef83f712e2025c4aa80af023a02544a4850f00360fd204ac09712aa088c4b683df015e047486b840f074a2544038807300ae01d402a805912d6025404d844b08fd04761d28951076e256204bc3f712e20e944a88097013604740bd8958823b01c4039805700ea015402c83df12d60e944a8822312da18cc08e859f0b5225345ea89488037088c4b6801b209e24f208ec401044625b400d893d0dbe1cac08e4401844625b41fb897100e201cc02b807500aa016400d893d06ee252c3f28e651016224a08ec11d12d10fde73f83f7044625b41d2895100e201cc02b807500aa01641ef896b003624f44638f9f12910476038807300ae01d402a805907be04721fbc22312da0f7c0578955074a2544038807300ae01d402a805912d6006c49e83f712b2201c4638ce112910e96111896d003624f41bb822312da006c49e807500e601c402c805500ae0e945638c870e4a1cac1fa8970874b0e944ac83f787be088c4b6894d015e25542ed86aa874b0fdc111896d00e201cc02b807500aa016400d893d100e202c2c9897112d233941d243f7844625b4038807300ae01d402a805907be006c49e8caf19462b0c4a48e65129a02bc4aa8b4719c625621fac8931cc90f7e00d893d04464a644b643b7812e026c1db410588be04121eec7390ace10cc006834087230dbc11c8fd10e362cc2111c7cd0446256404b809b07220edc4a8439186ba25041b4893904460d5c00d893d00ea) (q (ReplayFast.packedGroup 6 0x266c617836313b9012e16b88071366283c00b87c700b21ddc025899b06021bb479a821f13b9012e3e380590eee27fc16b88071a1e283c3518245129613cc4c0835b0382402462b89ef0b6a2d8c56881250bda14f402544f393fe0b5c4038d0f12a648344ee8bd513dd0b5e82682d71436005c2798a130e163e8416e44f389e627fc826899b0f8e0b5c50d8059002e24844ee870508960fac69344f3a09a0b5c50d8017124227743e380591336218c4c084f306e61a9456183ad178113ce4d982d7143641343e38059133613cc494ce4f002113ce16b87eb14350b5e82682d7142e13cc43d8af9125113ce82682d7124224cc1b98af90d4a13cc50788790b3e2f0449ac1f1161d24ce82682d7142e24a60fe874d12610b5e826871d10963e844c089b31252283c2088497155e27744f78c9713fe2e5c4b3801113fe325c4f789b3133623545ae893113960a3c49682d70a0924c63f78a14925b272c1478eab0a0924a638e87db0cae4502492c505051d2486547829a85bb1fac0fe41e383c2078c16e491da0e640ca48ccd770d6d0eae38483aa922b37846208a950e261e445f849119dee06840cf834e921b28e450f8987122e2682484cb9b135915f68e3898e853f004c1f08e3b080603840c3829f072d100e2be88bd080611aa483c37304323732442c05b110924162c08a85159e160c0d78c4890d3167c4344901821a3a2a47ec08517f23c1a47ccc5d1b2a030c7858eb491ef169c1bf896491e7106412a40ed86fe093c216849f01d91db626d876c91bf48242d1801725363e8a458c651256d22860428562913b023c045920291370ce42b34893852a1b6a447c01107ae37746bf45278c2a10b429346f9911e1be4499488f934a1b9c51a452da382374c883852c831316040c488bc9117222c4ef488d93b61bcc502488b8de6287a443c991135a1c144de4775869203023b7ceaf0f6d198607483710b1e237a30cc233229917365858e871902004a2c5c39f0a87016c3b744f78b4a15a2043c07d010d132e10b836f19623732043c0871479128e1a8822501250a3e3ad8759092105be25187eb13aa195c59a8a1911da0a3c265874713d21d4425a84b302de0c5c5f285e10b8617ec1c944a38cae2cd434f86a1051e05bc4f4428f8e9628bc32b8b35051e28dc50c8657184634f44fd8db71c1905be50c8a250a2e1d3452287510e9e23b43f589d50db6114c25984a30bc239143e185430cc216140b786190719128e24885fb0a960c641c944538b9e172c35385e109b10a3e73687a1056630045be845314160a3c4d387270d4611c455a89bf149e28944fd8db710490a3e51287750f420acc50588290d3243c450c853b1cee1e043a8828f094627ec6db928f17662c5c5838df701fd128e47685a51bf617642e485c7095e1b6c4ea87eb20e90a3e50588ed131a0a3c7db445388e210fc2b584530862293c2c58a870e4e15fc0d6865109ee128c597804e88a7286447689fb1b6e2c1c29a85c7151a12d405a81e108a6002c44540ef81de124227cc4f90b99143e2ba850e90d7284c5ad89dc90cf26c429d89b290ab2724502483b8a96124241bca2d002e28c2419c505092120be4d889b3118e26b2097c72b06fa04ba416c999133626844638994832f28e44e88ffb1621006e00d81968333006c59f40218042006c0cc46a98042006c35448258042274a0b8c021003605c2147c02100360a3a0bbc01b004205da0c9c0210036064a07fc021003603fa411c01b14c5080e010801b0405208600d8a72903f008400d888e903b008400d92a68c63008400d8630803f006c010801e9037008400d8eee9033008400d902c82d3008400d81688fcb006c93b47d78042006c8e547cf80423492032c01b0042019207cc021003603e217dc02100360bea3b5c02117451bde00d8021218d1b6e010801b1a7d1b2e0108f028d73008400d8f1a8d57006c63846a7804233fa018c021003600c234dc02100363b02346c0210036295a311c01b12e51866010801b1c7917ee00d80211ab1170600d8e18801700840054585804220622bac0211039152e0108a688a8b008400d8a5e8a1f008400d883a8a0b006c010883689d7006c41144db803620ca02dc01b00b5136600d882e894b006c40d449180362dba240c0211a5511de00d896e8803008400d8b5287eb1bcc54d43b7839e264218dc02106350e9690b8d65133d0db63a98a3106d727f491c8c190d610d7e3a484db236d09ce2d5923682b70d440ad834c82f705ec2b042239ece1674559418d9ece3b9a0bdc907086d058e5428ecb21a6056a0abc6f1146905567d4806e823f06bc5e9411d942e17944fc409b93321c0c50440958432137c35d40398c8a028201ac0e102ae0632010c021126200d45c188fc806b00d44808021126200e44968ea3121a1f243e686f512420084498835d15aa241201cc035120200844988095124a1c5401c890d0f9a1f2437d83f4807300d4480802112621f3404a89250e2a0084498835d120a08e4580923d1ef631ba01ac021126200d43e640379d0e3eca01ac02106ce24c2010c095124a00e44868717004200d42d491fb1a9e24d4208829b023a24b201ac095124a00e44868035006e247404d8905123e0dcc47e88c9120201dc3f5822c813700844888039121a02544928037023e393447e4021812a) (ReplayFast.packedGroup 6 0x26cc03a812f03fe4a94079805903b60f441aa82250645076e0498f95133505a672689810e2e195c2a387c70fba05a402c87eb0126266c9098f9482d3325c952881105a201d2097cddf13fd024e0dc803b1422286c943816914261c640978093254a286c01d916703fa1e9c2d4805103b507f60b48d4f142505a60978093254a286c01d8a110eba285c395880b02d227fc3d3902082d304bc04992a5143600ec508875d142e202c8b386bf0ad605a431689dc82d304bc4f78093254a286c01d8a110eba285c8b3898110161cac5d38f13136504be097898117421cac50b8f2314260e041b0803b142231fc3ae89ff190e286a097c113025e26cc1be920900a205a46b487191fa22d44171921082d304bc4d9837d06c2024c2ec803b1422284c34886e502d23d040f88cad0acd05a6509812f1366044c904805106fa0d840b489ff089600ec50886e503fa1cac93f8085075218120feca13025e26cc0b4850d13fd05a601d81fd142104be089803b063a04bc71f8a12825f05a44ff812f0a1b285c01d8a1118fe3e7c4ee412f82d227fc01d8a11025e005c50d83b119be0ddc1e88361069a1b9422583a9844a2b620b4c12f0cae321c2c68d32825f00ec5088a0f025e202c4039296825f167c85b4093825e26cc049801716b2286a049c09313de285c0b48a1b190e27fc04989ef007628441bb836118fe4a6450943618f8e277462b8c9c825f024c4f7803b142204bc0fecc871fb64a5a097c09313de0df40fe872b025e093c5078d0f178e26020fec1fd0076284450b8361100e29ba1b0ca17012627bc90489dd141e08ae28b8d0f0cb907f601d8a1118da285c0b481fd1435024e1d48a1b0456285c0498a131ad22d644d940938456285c39583a914360d8404989810a1a27745ac89b3235e27fc6878bd48a1b08ac50b809313020e0420c422b84560ea61b08a0f0126260401d8a110f8e016448589dd08360ea450992bf20090ea601d8a1118a227fc2cd8bf519522f921b0c093130216b41b088071df90d86049898122ce0b5e50b822b807649ba049c093143606e63e3805902eb00ec0fe8a10812705d44d9803b1422024c5098d69250d024e0ba89b30126277457385970a8e325c1be803b14221a4424e409382ea26cc01d8a1111aa0b5c50b8c6d1ad2202c5098a0f0ed21b943b381c1083606e435685570a9e031c06685370922152c28287890456024a16bc03b254505d6067803b142205d457989dc843f01640fec74b1a4d05d618e81130a8e461c64b91f082d300ec94440b992a6166c4a58053034603c201dc2d70096286c0fe803b142e1c744058a0f01721ad4207856d19de27bc7a789fe817300ec50b871d03fa05a472d80b882d300ec50b871d0ada07f205cc2d70096286c0fe803b142e202c4ff8d0f254a325c5ac886b123626ca01dc1fd0752266c0258a1b05ae23543d0881102d200ec50986ed01720d5c1ac88bb1366277446288f713fe27bc64b87651e1e2d6c31e844b082e05d43648491045214120b4c2d700961e8440881fd0eee087a05cc2d700961e8440881fd0076284c4a9837913ba23144ff844b0d92089461d804b14360ea44cd830105ae1e84408803b142607f44a989dd118a27fc1fa876508961b2411482250f821efc4148e770cae044c46a87a51e560fb41f98f1109a214344d9839902d212445428c110a9603cc06180b8807700ec0fe421f8076284a103c80b043d07f616b804b0752266c4c0836506c2202c50b85b514261ddc37683011436235473b87650e9a3b4c3b18a1509b6217c103831d0fde07f2103c2d71016285c35189b3040e0dcc5cd88bb13b916d616b83611016285c2da870b0752266c4c0829b0cfe27722dac70b05ae0d8440583a90d6e308c49a43618752012c16b88110e3a16d41b088758d6a187e215831f8e3a308c0858d7912060eac3f9861f123208fc18f85cd1f1a3c0230fc10b1af2240c10d82c9058a187c1f18b2c8c3f1c7457e85cd18f90d862da898114260b5c50781c10096286c30f89b307620ea44cd8365004600443f78a1507de0f6c34c877f1396204438e88d518521ad44ee843308561bcc54d89ff18560d8491288b100de13940b389248c3f0b5c02588110e3a283c0e083a913360d944cd87c706e62af456e8e8b18ae03cc02381228b6b0b5c02588110e3a283c1d48a1b13de3cc44d982d11ad616d4108837317ce3a2c4ff8d0f0c3d16d61d4899b13020d9450782d7009620440e089ef14363cc44d982d1142635ac0f889dd008e1bcc1b9887487530ea433889b289e7085c392837d050a0a2417082d517210ea61d4804b143613cc88885ad254a2d62279c3a913de13cc4ee87250096286c16b898100a216d41ad8f31141e202c1bb8a17255627fc6b9896700222f149088a130eee112c3758c82875313cc4ee87250096286c906898106ee252c55a8ac70b3e26cc4ff8a0f1a1e0ec466f83d124261fbc50a8c8d0752284a279c4f31366012c50d83771f3e22ec4f78f31141d13ce48589810e4a012c1be920911762f9c50792a51a1e2f1a025c04b0ce20b5c02587eb2426201c50787c700b2266c7ca8981123627741b18c2e80970b5c4038a0f0f8e0164025824713360d8c2798c2f13b913ce12380de86c7005c12c404b802e09640258a1311c6012c50982d7100e283c00b87c700b2))) (q (ReplayFast.packedGroup 6 0x48c7828fb500ea1c2c35a840f2225048e12a807502461fb47e041239472010403a8a0d04aa27ac51f8123092e1754057805716b5048e12a80751ff627ac8af8a42808301d4506825513d640e40208a391ff6048c3f78a3f214a22b41bb89a90de63942091c25500ea010451c8ffb050e263c5068a27024643cc5f680f324462ad4477404184f20a1c7948075131e09544f58a2720721fc4879865f0cc6488c02091ac84f3016413c828700ea283412a89eb144e048c16b91ff21861ad430f8a4285af016403a8a0d0a76095481c8d8484f301d4143898f0246289c506825513fa16cc55e8278850f01d45068123109615b440889fd050e0b448ff86b50046103c4eb87f1254a2eca143c075141a09544f5903922c1048e03a82550e3a1c2c521884f1471024694c81e480eb0244091810b05ae263c4e0871d155e289c12e80910e3a2abc16b898f0246042c4e08a2700ea0a1c4fe82dda54a4872143c09102461c7458582870b1a45cc232831e85af33bc091c0910e3a396c4c782871352024438e8aaf1e520d9409180610b1a2af44e087f1002243cc1cd83ee8247024438e8aaf144e09544f582871352048c4368eb501e607fa091c0910e3a2abc0918a26850f024438e8aaf144e38944c785d306ee2b1c0578123a54a194c5e3409184aa27ac521809102460b5c2e9828685af289c05782d6850f048c143859b14990b6e51382d7a54a194c5f24287948626a44c7870b04aa19fc4f54123948609544f588c50b26263c091870b129619fc4d441238b26252c04889fd04aa27ac51c89d1118a263c35189a9008e0a1c18e83651bc626a4521830113d61bac478857d1cee1e9415d84d11c0e1362090c3650242048c5e480c7036e11da143c09113fa23144c780af00b214d44e080cf074609544f58a4314721bac46286bb014307c42be40918b1a290c12a89eb0122289c40887db15221c944e88c2f1351024605087250e1609544628091031217cc49d41898b1a450c1b98fbf120210ac7d54091918a263c050872513520d9452183010b1a02448a182111f7e2e440368907073243cc1f640918312163411e80a10e4a26a412a88c51486270449d84330d663a3c0488c5d12221a1c3228e4f0b76275a048c0a1118a24ec359858d03121f7c39290550e161b7c3358f671d9210fc0488a390fde3bd20c4c58d047a0284392870b04aa1f541b988ab064e1acc75a8f6720f20d2486a40a184aa23142c68a43158e36d4143801d047a0ddc1b989a913820284335864518ba0a7c49440a1958e0dcc2c6823d118a29ec7648349014222ac53c843309ea48947b3806f1dbe0632050c0a10dae06243ca907f041e0632143c255118a36d42c682870cd619143238c5d1bea021446180e108d6135c201428794f62b7c08642558e46293c12a82870e462f9c1bb829a804f009c057428784aa1c8c5f38aaf12a60dcc4c789c11ae227f4758840f050e4a9487442878e462c0c03042558e46293c12a837313820ddc4a9898f141a27f414d841116c6008c95287f113ad095612a8953131e283439189230fba22ec4fe8811144e042c13cc9c116c64a9412ec7f11e86004212ac72304aa22ec2d48377040e1f6a12ac953144e3ca412a85a3015e2b8212ac953131e28343918abd1382293c05789fd16c6176466492a4848716bc724421f83d2090a0ffc047119103461b281c28193127c2b44045808a343a052c0c901a220ea022c0450fda42f2022c1ff043e1fc40088621008a118405790370ada1a643bf80030ea601cc80e837312262b742858e8b17f21bcc1fa8f0707d639dc3c088d114020294317881c808b07fc3f88011008a1fd440882d1056a01ca0ffc0450fea20443f880110fda1cac85e80030ea601cc55a901c808b01140ff8fa104f2343a022cebd0089087e4ce8629133101160228a230e9a087c5104045808a1d343148a07043f1fb468741ff8c4207fc6878629043e01143a6875d140e407438587ef08c1087e68786210e221fc423041ff83fe1fc468741ff8c42343c23087110e16218481a41f98a2e278a002c0c30009002e3e08313062a1ac400581f883fb0dd483d8350837301341bd8e2905b505d622e8523095105a614282c5050d058e396825c8127363c02cc1750022024c4cd803b14221f1c0b480591436058c4d981ff06220d648a7416380ea283c0b48a1702c621a44f7416382d2285c03a8a0f1f6a284c20889dd02c600ec50883731c8d058e0dc817500ea283c049803b07920dcc0fe8cf70592249c5e882d710162be42c9816283fb286c03a8a0f012600ec508928703b70dcc4058fb510d221e45e040758cae024c0ba8011004605a450b807513de195c04981db13020dfc47941db8f8e05a402c8a1b02ea00440498917133505d63e3816900b200ec3f78d9a82d300ec508817514dd03e62d38d472536095203ac6570a8e01d450d92a5159a03e4008412f90f62f8207cc03b14221d4c498407580ea195c07c87eb00861fac00887c700b226040498d1b133503e600b809305b901d601d8a110f8e27fc03a89dd043e00ec508841b1e9e286a03ac9ff0076284446a8075142603e43558a1a81f3284c3e380590eee024c4cd803b14221b9c46a80f913660dcc7b084a281f31ddc07c40758cae151c64b803b1422024c4cd87c71c9a26040b4835706e6) (q (ReplayFast.packedGroup 6 0x263a01ec491172e03d417d85450d961df41ec87c503c6206c2a98117022a0fca018c0051486002c23889fd008228c41bc85af006228e422a8d4f123e105434a90cd17ae1ac2018ca43213a1b84251400b800a27f40208a3111e227ac60c803100b214d403a8379007a02844d486ff00ca290c00588c5141a015c3b08bb30bc6179c2488b670aa6382c3654065807a02840298075006227ac00289fd05a212e451c403d938201d41bc80411462028402990cd018a00f42cd81071b1229646d7835122fa312201ec065006200144fe89eb141a015c5ea8e59147210fc01e40c5808228c44f589a90dfe00144fe8c1911e2290c3af86b11d721d8434b80a506b222fa050c075006201644f5800513fa4a6451c80a10016229c4628a0c814301d401889eb000a27f48b38a270ca62f547128a0c80eb00144fe803100b214d40208c19131e01d476c89c080eb010403a82d125322ce40508041000a00c402c837313fa14d460c8b8880eb0dcc4f5800513fa00c402c8535008230645188a390d22048a032c00513fa00c402c8535008230644f58a31247203144d486ff00ca2db43b94065800a27f4020803100b227ac06280751472229c506805300ca275c1bc859b020e36246028e8b06a204f41f080f10302087c26481db14a901d603a89eb000a010451880c513521bfc51f90cd06d9031694c8377008200c402c89eb000a27f45188a39214a1b944538a0d018a041c25140c5808203144e0800513fa00c402c853518323b644c740c580ca275c5e28377008248e400289fd0062016429a8c1913d628c40628a3902471b945b340c586ee0b4411c8719018a01447e240c5806227ac00282d11a9e16b4005407580820b4480a406580620e143f9403193d600140208a3100623a544d490cd0dfe1fb41b54031800a02bc16881e880170b6c5214005808228c40058a3900ea0014513880b10d200ac75e90cd13d626a40188a0d1ace103c86b805900ae3642018c075000a289c4058ebd13520104518800b005621a4866859f00ca28e4959840f1acd00160028a0d0062002c51c80411462163432b80751a6626a43738065009e3ca43948c63157a048c06287ef03ea32e433140c58b1a195c03a8d330e522af463181230fe2194a018c005141a163432b8d33135201944c789eb008e00c43108a7b01e62322018c065131e0014506858d0cae34cc4d483651e52002c65a88f8800b002c51c8041146200142d189eb0dca1a44550856b1ff601940288075131e23c401889a90e56049411280c4824b0ddc2b5815b02d20a141108531150903160058a39008228c400285a313d61b94314905d16b614ec58e403183821b943148365008e133c0ff8125102e03d407b8db908ee00c412d400580ca263c32b8d3313520d940058a39008228c43738f290c5215ac32f86630bb2142406289eb1ff6011c09280051c850316032804f1352002c51c8075008228c43948ee1157a103c8668d6680170194062804f008228c44d4800b0dfe27ac03a87110b4634dc4c7887d144e3ca449183570f5a0dcc4e090cd207208040618cb50ac508063d086ff024a094c2678a0d11e20cb419882011cf61f0c1d783d918ee1daa062c07500ca01046b48e3e801701d443e871100ca263c0208a31048a013c1688f291382433468889d7001616346da8ac705d21eb44f586b1081e15940618b3c801723c40208a3100ca263c03a887d144e09140278f2905a2270445490cd2072283414385a30a8e002c33184cf045e0ca41968509075e03147708491081e1b2c358400b88e21f0435884d30a7a002a143c07505a227040208a311a22275c14382e980821fbc91c428780ca263c03a887d144e3ca402082d1048a28c486689c1207227ac358840f167a030c65a856680eb0a1c03a858d1a9e01d41438065009e0ba403fc07f18822fa438b91e685d3290c0208bd713521634032898f146227ac00c8811160a2be48664075948601041748bd713520a1c032898f06ca01d40e88373124e248c04289eb0c0a011c1128bc885d30ba42cf8d4f050d0c7e38c919685d340e41438a4300ca204469b91f4850f0a1c0f4804105d211c47e087330b1a006440887da85d30a1c0208a31147227445f1804100ca263c14389a906ca290c1808a3114721b844e888f10f4a1d8480a875f09d21fbc00890f325a23c4416bc04900b6225a143cf9f03d201047e0858d003234ca13cc5a3193907a602082e8832f38e452c406580ca2e843959207102201947918ba10e561b7c4858041118a065a032cd4703d2048c3f88064824741e4405908080cb010451881e9219a27040918d4706f215b42d3854700ca36bc52c81071b1209562808351041b06bc040406580b228e44d48041141a14ec03289eb0e66202c79c8a2680cb010451888f108e21ca40328a4283d3048c51c83790b4e010490580e916d60164493820d03d22fac5428a0d00ae03cc29d85771ff637a40768f670ad1048e6a383790ada169c38b871100a6204432c8075808222cc29c40418082048c3858dd50246010403a849714861c2c12a828713d501d6091870b04aa27ac13c8a4300ea0a1e4c7867f253226a203ac0750fe209e40918041259616b4888907880eb09544f58075141a27f402b82791cb210fc52181230e1601046ea8a53135219fc4c742798082) (ReplayFast.packedGroup 6 0x1794010805f155e3cb46eb87ef20bd017e08a80590bca031402f89b0822b03fc2a38021015e1fc43f6870b002204546a98dd5022e0edc0e788c1135a26ec4d8897707ae2b342998b970bee1d6c7878818822f00842a380af0e16375407f81150fe2004455786b7226e079440281f112120eda08ac54711c602ba07fc547004216a407f862721560a6a07fc0210822226400880ff03ca46e401040ff8042151c3fa85a9189a2b9c0a240f58cba057c2848b731cb1031e442842080cb1c2c0594055a2ba25fa025cbc71abd00a636d831a804300a401085ef009601645668011113214d42f7871d1e2d012e0148547132500a601085470bde00a4022805500ca02bc02586a3018e0b2c3a680f512a61fbc237404b8a8e02bc02c87f5189a3e1c02584710a8e02bc2f782cb0eba209207acbe513b620944d640c78a8e00a403280af192e015401085ef0022008c3928f1680cb019401087170e1600a402287f500aa031c29c87f100960162032c547004217bc0148055018e1fd440887db109616cc14d806523d64522063c7f5063d015601480210fea17bc3fc83991822030c2a88dab0fda454a014c0210a8e00a41b98055015e016431280c7193e19c402540c7815e1fd4097405580521fd494c812f0fda02cc3e880f4805301543fa80c70052204443140c780aa00842f780c710f603d405987ef19da004207ac7f51499031e3f887ed18bd00a63fa854700520a6c05987ef211100a62a380af00b2008401480c713cd0156010854706ee327c02a9299015e016406389ad1db625ea063c0210a8e02bc02c86250bde2f941654055804217bc016859b21ba1d7488889e11fea2f92025c5ef00aa2c7a010c0c70042012c2a3829b0fea204482640c7a212012e01085470096031c87b80ae818f0084025872917ce0dcc4da80c59e5a0162025c04b0a8e02bc2a38bdd14da1fe44da83991836490a025c0c505a2012c4da40c58fe20b4400881cf1369008601089b500961fc4050c1cf0021012e2a38a6c8043277c3fa80c50042042c800870b14462674408811910e2260a010c0c50a8e02bc02c804b14461c7429a8bdd143e277c46c80a113060dcc24e84171e6e153c5ae87f9159a1a7406382bd004102862a391af014103162a380c5015e01645ee85350a8e47a2062ca1d05a22972050c0452489012e2de8547009629b44da404b8fea1e84408804b17ee02443ae8a1f23222872025c7f50f4220443ae8a1d0142287c025809081431d745aa8a1c8123277c03ac8c71401012e3fa87a10096267439283772555012e4ef89830cb6151c05782450fea1e84536812f1369010673b87650c6100a62f287a1127e189492c86250bca14d43bb8be512f626542a785511cee1d8c3b280c701fd002e0028017100e002c95880290082012c306859f0ac2158c02bc95709ba14ba025c8070cae012c4d687e70fd2279402c805713c62be47d08b450dbe46cc7794057900e1f9c4f2874b16aa2782025c057009626dc3a58d4080974ac402b8977135e230440387e9009601d43f387a90b26091c4dd86df0e1626444dc804707d610fc22284490b0603cc090407592ee26c4463904d1372196c4c84057a562201c3f4805915f20dcc2c9805718722dec3528e8b178203cc0f88ef321662e6c4cc4057900e1f9c3f48af90b26325c652880715f2164c3f38fef100e3e8436f8af90b260dcc3f387e900b2005c03e92b1198e3ee439981d1124e030c2a9841b08e609243d240418052002c0028807002e26f44f387e7008227e402b859315f1015e00b87e900b214d451d8a090c660dcc7d086df240228b420d869316cd0106403859f15f100a60138005005200444038017209a0792014c02700220e6c18880050016201c014860d0b3e1f7c2b183571c2900a6008839b06224ac41388011002e00a4020809107360c4495887e900b24a0c02b89db02e625fa02bcd550d222e044c340418052005c4ec89ed03ca4a643f489f50063231c02c4029900e164c3ef835725620c441bb8518804f1fac002400b8b5200148d091fb0e5e201c3ef87eb087900160058027005237fc0058031131e01044858004808300a4005862114ca40e2002c00b0062263c2d78a27004e001401482d113821ca44fe8041141a0ad44eb87f1254a2982020c031131e33bc0144031944e009c002802905a227044fe825d05ba0162014c00b004e10440028029141a02bc5138653254a002c013872900ad00a60188005015e4a944fe80590a6a00a2018c00b0b2e009c39481328053002c0138729000a090c25b4027801600144fe80411462290c0188597004e10e451c80af14d601d43708059254a26a40a290cd0052359a03ac00b230e00c2013c00b0062165c8558031001643dc002800b028a27040208a31219a290c4d489fd0062009c02c853511e228e4766923b0ec21d7c20a80a5103d00c6002803100160104032c7f11d2a051429c4057801600144fe8a610cbe16bc0a3898e806328345218041051600c43bd845109d228e494c89a917ae30ca018c041146200144fe8a0d00b201942ea8057007a290c47880310ec21292018c041146200144fe8a0d00b201942ea8057007a290c3b0803080cb10742f18bb2807b179c2a8816b0b9100c64448a0d00b23bcc079828b000a175452189fd008228c4478803d0062))))) (q (q (q (ReplayFast.packedGroup 6 0x79c51d41198fea016449f906b0bbe20446a383eb087e04642c6812f03fe160a08cc93f07d619343a6830c80eb03140708059001e1c742b6819502d6333451089df143e04642c680748233287c34c898313be23643fa8abd1a6624ac4da899d0762272c44581191eea39dc14341958e3a293a0b5c0590bbe1c74070800f02d60fa41bb8ac7032905ae02c85df001e1c742b680e104ba16340b58abd1d6a07fe0798b59132225dc0ff89ac84bb003c38e856d01c209741b98add1d1623f419e83bb13850c8e7ad815e84bb038402c85df032b2d6441789b881c303143fa800f11321c2c8ff87ef10ea1fd44088fa11b6a45240ca8322818b097444c800f0fea21f42cf8d4f18461c2c68c856d157a1fbc062878f047e0d1435a842b01c2158c2ec832281c338ec07086b70653240c1e7839686472d646eb40c5801e167c3858abd184615b411e80c5234a46147e5829f11b606341aa922502190976007859f003e2264313825d0fde375a12ec00f06e60c8c7b391bf0422097419d432380da241a097c12f0009003e3f7800f0fd600143f883230652164c19683318042202c5418af9003e26ba196c02119410ca60028021254a42a401089f70e9a27e419485970e522af41964329804227c4078857a86471fc400787eb0646001401089ed13ee0cc44d7832921590cc63f8800f0fd6001464b802114ce0c8c19889ed13ee42b43f880590fd60014010880b0056434c4ec897d1de61fc402c80050bd6003c0108997119a03dc4964331804227b46508329065b2d644d74329901600ac4ec89f71f6a3e844fa90f9064f1b7c6674323800a00845338c9713ee4a946508b59135e0dcc16887530ff227cc1cc871d15ba304488e8bf91d16445c20c8f0681eb03d42ed815e859f14d43128be5135a2d844bd40a98bb62f9477989da801f1fac1bb800f23fa0014010800f209e27c43f892a506ee42a432f81c112fa389420c8c972239003e0028021191e2f1405480050042003c33889ae8153001419187f1059d003e392894b209a0ddc6ea85a9101602a4007432380420e641d88deb135d0c7e22787ce828f176c312837712161cbc5f3865f02be051c3bc898481eb176c5d9840f01e90c6e46e86e1153d0c3621f90291d922822174c01113a90b7625a84af107505761a882ff1d1504c60838daf0b0e11947f28d8906aa322c098877502ba236a16dc3bd224d0b3e95287f885970dc400688a325590a8e11f89271592036a145c74f09210a1e40e86c284e31e2c77883ab05ce1fbc1518d7884c714ac2c8818484bb0ee412dc43311361aea129c5891f7d090e2d0837112c9081e5088a170eba081a117c0dd010a0e0a051c0a3114108863da86730f6d024e85a87ca80b3016450c80930f99081e3f38a1a84032b2c450409380b2286404983671335024e1008093142201641d38a1881270d5c02c8a190d46024c37d86e3129e277411b8a12837316940dc91308403016450c835d136507d64978da283d33a1c77841e386962cc20edc1e51321070e0d6916c83030f742ae86ba82e71bbc667416b958e163458c92b2827f102c2b1413d8e562e82099c43309e1031e6bc870904323f62003ce9313f500060038001018d048e2c88122824b17ac2f48777105239dc3b284910db620fc2a58319151a1fdc88f412388be1c4c8c2411d8246047451b4123943e246c47b80af13c627d450980210bb6189451c801717ca28d208ec7cd024604744fa8a39004228dc1b383a71341048e50f811d13ea1fa4509912d0bb618940918a37002e246c93341238bb60d9c41389a0823b108c47b89a106ce28da05ec4af0bc6171a020c7f5063a34cc011403b8b3e252c1038a8e803f007c3f780a0803f02cc007c00f0b3e252c00784970762195c18e804103ca00443f8803b0fde098c00f874d11ca268c1ac83010dda1d943b1903d0f4a3d7479585eb07b60f6427584d91f76215c42d863709ce070c73b86a70b9e3dd40a9401f801e010424b81e500220c743f887ef017a00ec1d8859f005a262c51d892b003e04660db83db07dd007e00f8cc91412231c4f3401f8d3226944748c5d1bf6030c4f3893f06560fac5508445003d02f62ec8b588083003c24b8a35039e00443f78f68801f008405789f516b2003c02081190e3a02f408e4119804227bc05e89f9155e104496240bd80420c743d0874d192a438a020c02113de4b1c4a5400f804227d405787f519360104405800f0b52164c4ec89ed192e299c5ad404180421fd464d89f3015e27bc5ac85e90bd60ec4466831d132e43fc2088b3706b21da44ec84eb108a1a6c603402182460c340208547004202f49658124817b01041b981190fea151c01081330e163464337867b02461c2c1b987f10fda02f416785d68267151c092c0af024701644758040823301042a38671004221e408c870b015e01641b98af916f6164c5fc8e8b1e0e445c54041199f42010208ac06d14ed03fe0e48103027d031632291de808303fc08a804100b2179406280b281ff045402c85e50a6a010407f89b714ea26b208ac041061903165ed87b080bf1fd444c85388083045402c80ff00be1c2c02080c5022f26b44d888c71371031608a80c48083045402c8f2d01fe017c38e8021118a1c9438586df022a016446089ad132225dc4de89b91bce010202fc11500b2) (q (ReplayFast.packedGroup 6 0x8945868a1d154e085c832409f8016003c008809f000a000c03b89b4813f002c50087e900b20ddc04f40418fd2016200fc0410016260c00f80c901be02dc5008381002e19d43f68059013f027c77940df801602dc0208983003e0324007801107ae3c8c8de89f111b21a8c3f3812d0fd2288489589b500b2343c01e839b18ce36fc1c586a1017a0a443eb40c9801602dc50080411306007c48589df002e357c50f86eb08960fac69740b7803e01040058983001e4afc6438247143e02bc4f88a1d00b21a4429a87c5008644aa00fc00b0032002c4c1801f123e014c5c6800f0016010400b801f1abe280405b87e70e161fa402c8ef3198e03cc21f82d91fc502de50e80918e9634ba00fc00b003e260c02080b701be277c0578059143e267400b8d5f01221f648d740b78016007c4f880af00b214d400780110082005c6af899d143e1bb44c1837f0602236450e869107ae1ddc3a5909f0086280468787c50f4a2c4c25188291cee43c418c84d10ec203cc36d868d0c4622440da819a803f0104005898301f2007a020c0410016260c002802113e2483409e80c88083002c4c18005004227c42d3800f002202dc02089b4819321846af40b78ada169c005800f15da03a45b5805318223dbc06440a18036002c1ab892b017203c4399824e80bf0dcc00d893f001e004402f89a5052e357c4f381c1008e38bc1cc92bd1721017e1b9805300162e34007805f132a25d428b81c10cc61884616806108c22b1a02fc05300162e3402f809512f61ddc6174095801e346c008405f8036014c005800f0022287c4d08a3500be26e45c68d1b130d017e00589a1143e003c008839b06b22ffc8908801130d006e00b800500be006c38e800f00222b1c00583730045017e010800b001e017c008401b802e0014010800b001e004400d805f93e202bc6618acc8037005c00280530016007c23e801b143e26844c3800f122e004200dc017003e003c00883d700a6002c23e858d232a003c008800501661cec3f6890500b2043c85381fb001e004434887670ed22a7c02c800b133a1ebc84f83a1003617642f5886f1b2a124420788b10d62139415785050077053c1c7401f8016006600789788017002c0108019003e00ec4d7805f05a24004647405f8016008405789f500b24b1c00580210fea2b4c1728c9a8077002c015c00f0141007e00780110016008400c801f039e26ba00fc019001600844cb800f00220e841eb802b118a25f41b2801f0032002c0158593066100ae00c800b0042265c466800f002227b4015836512fa375486986df101627e401d80af13ea016464b80ec8077002c010801921a6202c4fc92cb192100ae00580210032265c007801107420f5c01582d1003d00ae00c800b0042265c015837313da02bc0ae92c900b100ae0058021001e00441d083d721a6202c00fcd9913f1006600c88690016006443e801f1372202c01589ad092e20542cf87df06ae1f6c05990550312016446389b0803300ec2cf894b0076017c04a859f00161fd490482e500323e1a02fc03b0b3e017c17280b70016167c01d805f05ca372c90480590fea4a4c66388c71a7640a202fc03b00be02567cc81cc80bf00ec2cf894a8077167c005800f002200ec02f809503ca049489b81db110e1d344dd87ed060223042b5800f0022002c1d083d700b2219c1f683571a3203b44dc4125812a017c01d859f040e049455e870b20aa40a46638058840f15ac2cf8abd0e164154416412591ee003c008800b07420f5c2cf8301157a1b7c385905500b214ec1f683651172261c076c125159902562cf80ed012a016482a8abc81db003c89b800f0022002c01d81cf13622314495800b0e9a06244dd40958b7a003c008800b07420f5c02f803b11ee02544cc8a090d8e25fa04ac8c50b3e002c3fa800f22863efc0368e8f012a1fca02fc0ed00be003c0088361001503b601d80190b3e003c0168a09226e0dcc55e873303a2249c04289110c0a09040768adb00b103b600780110b3e002c7798acd01e61764567820125a5017e14b803b00161fd4473800f0016167c1ab87e10e661fd41b285390d9a394a01dc59f00161fd4007803b00be081c14b8e6b06ca458c5b5811b01d23dbc16480ed0ad10a5e6af83651349081e005803b053a248c007801106c226945168a350ed2427c34888e91abe0e841eb859f0fc21b7c02f875319e645ec1f787ed040e13542ec81b70036028c40c886f03aa1e1c14b86c3071e113436d436187420f5c6cc8e6a853b0dcc02fc03b00be002a0e6c00b0fea007c626418986c2164c00c88c506d6450c7df806d1d1e02562c991431f7e086411e83731a3207340c48095053a07bc343823b125d0dae00780110906002a1b0c00f0022002c2c9887d155e3dc424b880b102a007c36f87ed10c62be402c89771372460c4db8d53132223044d6876907ae2b3455085e906973c8440c42a58b460a6a0f5c1eb05490cb607589c2861b22344cc42878de62df212ec65d0cbe145c75441ff8e9a00120f3c9ad185e2642007c7f1001d06563f4802781660012007c00f004d05ae4cc89db185e2822070c0172049031603a8005002e409c8158b0d204901d600280170df220dc51486ed133d003e44c87ef0fea0314070800f00ea35c4408904d128e046602c906b0bbe1fd44088d470232) (ReplayFast.packedGroup 6 0x382025c05d024a316c00f800f002204b402c80df0a8e00842ed8535000a005c03e83730096057403a923103aa0bfc765815b03562f9c1f282cd0c4a1f1418c8c8315322c1c2e3814f07fe13b4287404b86e60084002801700b2007c2ed800b193e343c0a3804a825b04940ca40df8b7a04b409785a3157a1b7c394812500fa0dcc2de805d18b6002c00786c50d86089421f8a851d96419c0d586511d92044406f412f824a27dc4f980ed002e4062096c3730b7a04940059209193e27dc4f980ed13da347400b8ef3115a27e458680f30d8246aa04fc0af00b2007c005812d0c4a176c4be89f90382027a096c01f015e0164312800b025a097458f412d93f2415c32e40ed8016003c0768010824b1f9c09241298eee40240f94125801e004400283a1003e2a8c085c7ed00b103d6002801f00b2017400780110016011448685df02be14ec4678dc1122e25ea048c0e90b4e0dfc127800b15da003c24f8ee3067e3dbc2b4406580b2325c00f8625005a44748b885db0ef2499a02ec06506c6017403280170122091c38591af09de1fa407a801f00b21894005810b0bb62f1c594410b819227e207cc4530bba172a07ac70b001e1f9c2c6839c812301740328017003e02446af84ef0382279c07a8c87052e269402387e900b218945e385d90b6d03d60488065002e017427789f9003e1fa458f805881230174677809081932764617899680671fa46528033051a0162048c05d00ca13bc06492990fd2016400b801f00160242064c05d09de03d400f87ed00b2189406440f580ca1f9c007806500ba321c00b86cd09de007c00587e900b202463128b390066145c3d28b15049101de2c68af880bb017403b8999003e019400b8a09001e00441eb80911f2a25fa048c07700ba019400f8017123e09640b5407780ba019400b812d0fce3512032c05d003e002c0078005004201dc03289ed008a1b3416881f31411019616880910e32002c002812f0fda0192048c2d10016428203bc4ef000a008402e89ed06e6248a02ec00b001e0044048807700ba03b60028097a54a2b3202ec091002e01dc02c801f0c5201744fc85db009501760488097003e003c00880ed00ba25f41b9822d1a36265a02ec0ed012e003c07a805d045a013a07ac07700b2025c00f87170c5215ac00580f481db024404b807700b2007c31480c9a3e6176c12e4097812e464400b802d123e024403b8059003e1f9c652830f0065027e331865f0bb6415a04bc0170fce247c1bf800f00ee016477980f3150a2b3c5808cc70482419c1f28053087e475c8be87d30da901de04882d100ee1fa4016800b000a20440109191192101de3f4809105a20dcc2b5800b00ee05144088e9081230b4404b905b0121025e048800b02161c2c33b409181220164007801f00221f9c0fd80048123003c366856b003e024494c837305a20744491892700fa030c04b8d5f12ea30bc4bd409780fa007c04b899f145a30bc4f04097803e18a4005903b03821d2c14b89a51676279a048c05902161c2c04892c9159d02460079067198e10fc7f1401f803e0dcc00580970031007e04b801f0226002c0078011013e024450080c91446005c00280230042011416889f101da2432064c0970192002c627899d001e00441808a1d01220f5c00f8365022634441f689b5073230445c881f104ae0894542860502b6445a064c00b01222804007801107ae007c04b899d06ca236435180c9143e03e4511854906021bb43d283ed07e63c4415c84d1074206dc3b6869921e21aa207cc00b0192287c0488a01013e005c0028021008a27c4076cde91b1503260058097001e004407680c9144503b668c870b0016025c4ce801f0f420a9433f89de8123002c00f8097133a024467389df01da34e438589f10042001400b867f144503b60058097133a007c0488ce713be003c00880ed1446393c5cd89b503e21f6435b4091801e004400583d7003e025c4ce836511b228740488a1f0dce427c0768a230a920c0458987a507e63c4441084e9036e1412076c00b002e006c2cb8b1a8123002c007801107ae007c04b899d06ca02444da839b07da0c0451180170e220014563802113e1024600581291446287404889f100421d2c69780048123002c0948a23143a2b0c048881081bf249c47e8e8a813f002c04f8a1f0f7e007c04b899d06ca2364007801101be288c18086ed07ae152436186c50f4a0fb41f9822909d2134441181b70a89037e0058017000a00844f8809f143e025c4ce8de913be222c00d8a010a76112c02c83eb1be1027e04b800b001e004404f80c98252008a04fc00b1446027c3858a1d0ba21f9c3ae8004813f002c04b899d1446007c3f0809f144207fc51087e900b21d2c29d8a1d0cfe2d1204fc00b16d21f7204bc00b048a027c04b8377016e327c94c89f10042001400b8a23001e004450e88d9143e02bc34880590a6a1f148f48b0d0632080a05bc00b190e163461e4097813e002c12380050042025c4f8409f8016003c00880b7002e00141bb809f07d2000c4da409f8016287405b8017000a00844f88045001e00441d08a01013e287c46c827913be112c1eb8acd198e1d9c3b485c102da48cc5ad40b786ee002c05b83cb1022328a05bc041013e003c00583771446287c500801f0226231c4ef872f1f3e059477980f3150a))) (q (ReplayFast.packedGroup 6 0x46600281ec8213001423640fd800a399a07ac005066d020e002808281e3001459a40ef800a16c2076c00507050386002880c81bf00144d340d9800a2892067c00511d903260028812818b001451e40b9800a290205bc005101d02be0028a44815300144f440a1800a16e204fc0051415025e00289fa812b00144df4091800a263203fc0050e6d01f60028a3680f700143984077800a28ba03ac0050e6901960028a4680bf00145128a45000a017c4fd40618fe2016202fc5ef159a1fbc174405d91ba2e3c47040559382177c4da404b8f9a2e3c1ae89b68087021402140458ace44c421b4043914201ec2b24031971e261a016c005144a29144ea8e31131900ae00287cb250900a6002904a804f001474f4021800a408a00fc0d90181006e05a84b5095e00a200cc00511da275451e815102920b7200bc7cd00230d748c4400f800a203402b400b9ce61d22002c01b0016003c008802b000a165c8558022800b006400f854700ba02bc02c85db0056006c005800501e20b3c00c802b000a017400d80a1002e003c0138010800b00ac00c801f0a8e017405780590bb600840028017048e00c42cd802d1b5e18849338be5032e2782018c01900420014015824706ee017400b8074804f357c4de917f019e0c4419540198056006c00f800f002200640218027135e27d41cd8cef2532448a013c043003200ac00b800b001e009c87a80450ada02e41bc8031016e1cca022c01b0016003c8384027801600ac2c680170036003c0088027000a2044548800319d5009e015801719de012c027807f0036007c3f3807d004e005c00f800f111d010e00c80170036003c51a89f9009644da00cc01906ee00ac00d8017003e002c0078011016e27e44d78ddd12fa02e42cd819713e500c6015800b0ada068c24a8b2e8057006c007802b00be011402189ed006227644a9890b1b0100c64fa80af0061010e015805f015e016400f85db002e0114016801b0016003c0088043206e008c32e890b03f1010e015805f015e016400f85db002e0114016800b008608ac0228113001e006c4ed805512161e6a021c02b00be02bc02c801f002e011401680430c520c3c2ed877910490116015800b001e004402f80af00b2325c0218311003e1f1c6878fdd008a176c19187c501fa1a44240815e80bf002c021800f00224a6415a405da5320062021c00b003601cc4d8802b135e007c00780110046377c0798ac5137202bc8ea80591216176c43f402b802e006c00580191f3e012c021802b136226f403989ad0dd6379c728402b802e006c00f800f002200ac6af917f238900ae00780110622010c00c804b1f3e005c00f800b0056481c5d0920d0dbe20443f48059063601744678d6313c101764ed8855140641bc550875f029e05240c9402b808600640258f9f005601040078011003e18940949132808700640258017003628d402189b880973e7c79180510095010e00c8f9f00860144022804b86ee005c38c827a808b003c008801f1bba261a021c017003e002c9038f23241a238481b8a0513c628a428b88110cba1fa402c8cc70bba17841fc8447032500ce36d80f8804f079c4de4017801e004400d800b0046094400b8027003204f4015c00b0036003c0028d530022007c6998f9f0b1a011401588c1137225dc4d689b107ae3ce422588cf0f8614fc5f680f702960be41c6851101dd0066005801b0031009e00b80050016003c02180108037002c007801100ba006c1bf8033002e10640028027008702bc04b403380360dfc02e803311ea010c46f80908087006c02e803312160dfc47a8125005a007c005800f0096008402180c5044a2a140798ddf1fdd012e00d837f006623d40928ca5005900ce092807d003600b402e801f0016009c05780590066176c4fa804b235e03243928ca48097276464b89ed1a3a2d6a019c05d004e02bc02c8125003600b400f800b001e00443e38033235e477464b80651a1e047432e80a90d462f946b0851501fa276c546918117660c5c18c831e8067017401987330dbe009c0578059024a006c0168113003e002c02589e313b2279407880550c5246ac07980a88097017401380af00b2006c0168c35003d00ce392801b005a007c092802700664052013c01b00160424576401b80360174013837d0096017c0308075816e027a02fc04b0036003c0088017155600143d38acc8097006c092804b002e00141f480b28097049402e801b0096009c005805f00b201845848d45118e0642030c01b004e0144279405f8ce24162025c01f0016011468687e90009006e025800500160174013805f00360114092801f001e00441b9890d207e018418688ad089625ec48b899480c3017409280270096001402f801b0016003c81f8075002224343bf80f500c224743a9822520a62a147658605065a1adc45b906718224a447b790690982175a03ac6df0e3a423a02fc04b000a0084092800b197a204403b805f0016012c408805d001e00140108125004e32f41b981191f42227c230405f80ba002c0078d828097005c02e800b001e360c00f81250fd20164312802700ba005c49f807d00be40440b5853b119e40bc04a897a804f0174013804b06e6244c05780ed002e0a6a025c0270e4601741be9209154e085c057906501d9009e025805d14520494013805d024a) (q (ReplayFast.packedGroup 6 0x1f0403b82e907ae0dc416581bf01de1d440a440ef80ee033c05c854307d24b6415b82bd01de014c57283f085b302bc168c3110075032e26884d501950a2e3a8828a859f036479880950bde0dc43e187c1093a15443fc832501290a8e219889b1195079e06280af0eb61f0c06c80cf06220c4c18a82e900c2177c31281e705ba171a0f3c56f015d00663518029003200ea098c13103ce1e4c64042299fa22c0438a823920ce043c1788b4d1fc204320f3c22903ce004a149c37116fe09e45f5810718e60a8a0a7c535008100663518029018a1a4c3ab80190eaa053c6348040829f053c06241778be22e520a7c69302931f0c06c80cf01e201042ed82aa81f31f142a0838d11260e2a00cc6a3005201043518029012e006401dc7eb05d100661eb80d9018a1d5c3aa80cf003218943c187850e7e1cf40a485e1094a15140a785cf0f860e4a00cc03b0d4600a43fd83d7070a036431280c50eae1d543a58693019e00643a382d905260a542f080f909b60e241c38873059e0b440549131012238bc0e08365239100661eb80d90c4a03143ab8693019e1d141728e450032170c1c98319062e0b7200cc0d90c4a0f5c17283850b9200643e2403b818a1a8c14e80290eae1d5434980d9019e1fac078804105d20f5c01d88030bb222d40a482d90e8a0b942e48e45029e00640bb838b07360254880811b01be0f4c04842e58f8617141c942d98e8e171c14a8541006505263c187850e7a172c0a78149106500ee3f582e9008203c406c83990ffe0b3c00683d70eae1d5406782e509220b6439f803b0d710b663ab80cf0eaa0f5c17284db10e61d2c34982d9015244c42938091095a38bc0e0874706ca0fc4149830285cb39140a4923285b31d5c34982d10f860c6418b82dd0e8e0e242e742d18eaa1d5c26c84a50d260e2c1c6874505260a540a786db0d4e1514209844108090b3e17483d70eae1d5434980cf012a0c4415989371c650ace1eb82af86220e2c7198401052a150436d401985d20c5c00c42ab855612d42e342ab8f8a2c1c18b86da854b49a44d2870713cd0a7606280b90e9601da14dc4fd048d0a5e3908309244a1ed414b821524810a5e17582aa83d302040f44255820e296412a8dae85231fac17483110082030c833839b0522176c06c8da300e6305c06f4291808214d42a8428d8e26153213dc4d10f4909e65f582ed16fd076e0db81da83c70d1c0f141c586e20712139c5bd0ca909762de861a84b316f43f942518b7a1942127c5bd0c3909262de84c2848f16f425f4059a21e01620b0c16100b108be25e8058845b182402c415982b20162115c60700b108a63258058841b190c02c42078c820162101c63f00b107fe301805883f3180402c41f38bfe01620f6c5fd00b1079e324805882a31fa40a840578812015a0f2c01d123100f629a803c83b718d457a41d180d6144a0e7c4070911017602e80ce831716740c541cd8e42497205ec4cd1101029629a80bc804b009405241b58e3e132a0d9c3710ab1068e13984a082c70dc40b1419ba12a027a0cbc92f217505d63898174817f1e4405f41958e1a10920c9c6151d7d026e04d809e832311c44e34189a29601f20bcd21b015d05ce7fe80d882df3e6c062416b9efa02ba0b4ca49012903fe203848681f706847e640b1809a16ac07f80b081c33a1c24740b184720134070401586ba005202ac04d0e360152039cf77041a0402031c5d700b1005668a835706d225dc0398063016226b402680e1002a452a070c71b1582015455b8578816334540318c8513722ea475189b7137a3a1c7ff40739a2a08e48a5816f1a2a08e4039914a80c7018c8a5835d02de452c1ae807386d225dc00ac015149626f2031c35d06d225dc0818d1506ae2b0200acd150e5a48f4026914b06ae0054031807301fe14ac66c8809094e38b2039cd15002a452c0318dc9136226d4966804d0e5a2e3c4db8c29135e46046de843f01e612a452d8509194d018e2cc89b10b4a26bc29985ab136a01cc46081130f4211c43f389bb1b7a2a3417e80b11cb22e3c0df844f0fd626ac18b85850a96213442080fb01a618ac1fc85530bda220200ac16b1a2a1cb491e914b002a26d46e4804b136230a47d389ae80ab08e44e681691e9a323200ac0631a2a0da44bb914b06ae32144d6804d0b5603fc716852106d225dc2d58d15009a00540b580551a121fbc4d58d5320be0f5c2ec86850d0e03840d987b705ea0fc2031cd1506d225dc8a58357190a26b402685ab00aa03fc27c8e2c80ab1cb43938c4c802b0da44bb8d1500aa00546d1892f046a040202ac06300b201544da816b0c4a0f9c3fc4015802a018e0b580631bad00564d8816b06d225dc8a58d1500b2219c3198b5b135a01342d58cc7087e00546eb4063937605ac1b489772296345473a81891362064403181731359018e031804d19b214ac2d58edd0956190427d8503243230c42eb868702f201bc21780b2832326c44da8fa7135e05cc0258c29135906267a58dc902df32144d6416b93820d740574101820e0dd41a8401f8202007a002c0051c110596002822e800f0014003415f800a1bf20aec005203d0546002816e80e30014038414b800a211a0a3c005056505160029138827b0014702412f800a4992096c005250904a60028830824b0014876411d800a36ea031c00500c5) (ReplayFast.packedGroup 6 0x79485782c914a6086a078c7090e3e01f4077cb5b0151009634f802481bb18c405440258d42009206bc5351b7e1f1435087430db60e4a064c1d10019007e799842b0b1e3ccc77684e104ba43840bf8211003d016e597913f1b6100ce56e81b2803300fc1aa4009803200cc04b805b0012025406e807701b2032410c8d790d6e009c05c870d015e02a40788be481930314019809701920ba406e80d901ae009c05c8087015e03c402085350082033c200815081af0064019809700b6037403b80d70e121ad4207813101de1c2458586b5016e47048a080ff22e504c603b87090d6a103c06e8e01008103be5d9809e81bb03642f785db008202ba064c033012e03640648149003201dc02d80dd0e121ad420780330a9e025a004c13f05d2002406ec02701dd002602d8019018a0024019813f05d2025c06480d9037e037404b80d90f8a1d040a480770e12025c5b085c70262024206ec09701b203740a4c5ef01dd04fe15a80d7803201dc02d8033012e036406280cf2002025406b8027017202bc3a8874f0fd603c402082e90bb60e6c159411f8e1e08e478f40dd81b2033c04f815d0901035e00c807700b6400404a870f01b2123c7438b210d6a08e45298407007e07f41aa809107a231ec6e782e881970e641cd91b50129016e02d82e9018a01f4019809700122a34064c53500c1016e06280090066025c02d807d1d26010202dc3850066025c06c80af0bde0512019c01900ee031406c80cf00b602bc0648091006601f400280f100821fac17483d70196176439c88b50c2a185c04a82ad056a0e6c15781cd0e9e02e2065c0cb1c6a02a2065c699119e027c2c7813f0dbe392c36140338192024402d80af003201dc00480c50fd60b6404a8c2301b2033c174839b0066176445a861504560ab431282b30e9e02e46bc8709058a1fec6e9403385d20b6404a839b07ae308c05480d9019e03c402080cb013e331c221838b1b521d1415882950065032e2c783fd165e36c40838df501ba119c645811f04a1032602d80af003201dc06c8161012a1fac39c80d705d2032403b814907ae07041f7839f0cca032a0b0c16105d2016c07741619bba0362065c7a1019e032c15e854281af0ed412d800c819701dc0a48e2e80b7006403b85470012036406280cf004e1d6c3ac80d70bb21fdc2ef85f509b2210c42e805b0382058404a81490195058606c81c106b60fbc1eb80e780c20ba202dc547018a01dc048805b012a039c03e86990f8a000c174913d065e0cac0f8835914a208140ea80dd02c2077a073c09118521fd405b8ead0e1235e435a8dd308560b14296806f04c2039c1fe8f9281af009c00c807701ae0244011805b985202a43fa80b7018a108c02d80df00fa001437986991536198404f40d7818a009c00c80770a8e036406781c100460c740a487f90766032e0bb80d7019505de61480a881af1d6c3ac84d91086011c06b414986ca032e1f480de80b7308c80081e6804704643fc40098032031406580910292037c0048023050e03640e080cf00b60f5c1ec82e90fd605dc057875b0dee197a02dc31d0a8e0d9406c81c1019e0adc17487eb02ee02bc3a6875b0ff20ecc26c805b1086225c06b804703b10ade06c81c1019e199415b4287819602440a480df0032036406784d5050e0ba41eb82b786ca07043dd8f951c62162c1f7428781b21fac16780ae83cf35e47568709057106fe3128060804702540a4802305d21fac0f341778eb203be3f580ae8013052404b8009012a008c06c8f31007602ba004c0970f8203140048027017202bc3a8874f01dd002600c8077012e03643e180090e121ad42078177056e02ba0bbc7c301b206fc2a740098f42032c04b80910292037c1b280d903821f0c00c80cf00120fbc15e866507e60bdc14381770a850a1e2f786f7178d002603e8019063a032c04b814901be036404880c5019e0f5c17487eb015e0f5c3e187590bde0adc2a880cd01560a3c3f28835110600240f0828708410ade2f7854e82931f0c00c807701b205240138721056e025c79885ef012a085c35e840f0a9d0ade00c80770292009c1f4801900ee05240138721048a032c04880c5012a04641ad8ab1042a0adc03784330d690ade3ac875b0e9a036404881c1019e059c26d887305a5052600c8077015e05243f582e90622025410b8739224e06047de800c829302bc0a482d1012905260658097003202bc06c809103821f0403b80c5042e0b6c17483d7224e0e6400683f1098a0adc0a440cb803201dc065809701b20b7415d8661012a0c4417480610fd62d0c05742dd8196025c00c80771852009c06480af0fd622bc25d80f48577032c04b801900ee0aec3f582e90622025416cc13305950aee06c80cb012e006403b80af016e009c15d809506222d6417482cf8bbe018215dc42302362dac1b8839912ca1fe48a085d90d66042215cc2190a59032e06c82cf015e032c0dfc5db0081032e00c82cf019601dc06282d9037e0ab415b82bb05ba1d4405c87c30a9e103c60f87c30a9e103c2a880c305720d5c19080951f220cfc10b81b285bb1f0c1e88d891eee041c5bf835701be0d54112841f0a9e388c12b42d98f86134c2a741bf815e1f04077c7eb02920ba2065c2cf05b2025400c80c5015e057404f87c30ae21fac07980d9013e032c057815d0a8e)))) (q (q (ReplayFast.packedGroup 6 0x390200cc71501160a9c18587b90d9e07bc72e8018826b0cfc488868b1a6209ca07fc3c3066603fc38a8bd102b6087207fd27d1fb103c6004809d012e010401188091006019c3f580d7013e14ec17480f10e1235e461480ff183d03c60788094824f002404e80970082008c404880300ce1fac06b809f0a760ba447d80e919ee02546bc80f18622052c3e240d78b1224542b0823d00263a1c0df85cd048239047f0817b1d3209e463a409d8046002440488030d7e02741df82c907860b1c1748d79012a01dc68880df01062bbc38a8282813b151c01180091012200c0338399013a14ac294806f078200340be8183030e0ba404a831101ae03c406f835917be01dc3848d79183e107c5f940f1812a03c464682f1091d03c6188813481af0254188852b0152035c0788351024e04d61ba8b810121049e1ab809501be014c07681390b2a2f7c03b87090f1d03c604a86bf010608e41a2841f015a35e40488fed00ed035e1aa834f048208e4076801300a604e433681b0813b008c004880901ae1ee43de8e870d9e219434581af0139035e00488090046200c03380d7060e004c07881af035a2dc2078c68b033e06845b840d780122024011880300ce470418587ab01162ed412080bf10563fac72040bf8d161a147e681350c9d019e04785250f221ee43d982c70e2a0c2a011c0090bb2019c2928023101218340fc80970a6a035c09380bf0399035e004802303f2183404b85350c26031403e86990fd60ba406b83c318ce025206bc00900ce008c03e80c501ae07e42ec86130c1a025c0788633013e20240c787eb015214d415687f50f42033c0c28077052e037c1ef86f301220d940238de30a8613442698484830b02a453a809681e31a6415680cf0076029629a80a50555035e062807d0d32002401181f90c1a025c30982ad00ce1764310864501ae01dc3aa8535019e0762011c00900ce1494014812700fa03c433382070c8a008c05d4127811e1e443848fff0f6e1dbc18540f18052019c047808d0012031403e8005024e19ec01180f103da3d9c05d8e1b032e10fc91286df07d503c600480c500ce00a403e8005024e19ec01180a90d3202bc3ad808f019e025c07885350f8a229c04f81770c6207d4048417783c22d0457540f18bb205da011c0290012019c29285d91852051403085d9028a1c7c04780f1004606d418587b70a0612a4250804f085e05261b88c6a8047008c05741278d3202bc292808d0bb2049c0a28185013e0524054871f00c203c43fc91c1036a04620a4c3f51536231c06f86df114a05220c2c5d9011a14940938145031e02a40c28060831f02340a0810704c5061606780af0eb6025c2ec87a102e2054e29a86990f8a18c42a781e116fa11d4575412783da30a405d8db10b12061205dc1510151019e2ec800900ce19ac3338669017607b4306860b1ece00a41248c290152049c0c7809f02a609ca0c7c7090ae635e20a9c0c500fa001496f83270f65049e05780c5125e191c18281bf0f721ef403e800505d60bbc36f86990d862d6421f8095081a160c774810c8177002403386690cce19ac31085d9018a033c04b8127040624bc3238535176a054c3098611055a0c143dc87bd1d0e0bac177807d0d320d541a681070176063c03b40bb8e421c7c0f280ed017607020a9cbb5005202bc0a2814305d60afa093c0c50012019c3108127012e027c29985d9019e054c30980d7055a01dc0a5818f8eaa07620bfcdf30151054e0628097016a02ba093c5d903f205da078c06d00d2093a033c06702fe077c06b80af013e025c2ec80c5016a2b3407340b58a66033c3198acd05d204945ac80950ff20e641d9828f10a2050c2e485c70e821f1405a8153031e3d7c009809105ce0dc4093833c81af025c04f8009018a033c0fc86130fd60ab4174863307ae03c404a8311014a035a078c097013e14cc10c80f10d6d077e033809702fe027c29985d900120314067802900ee052c0fc87550eae18cc0ecc7eb05560ba20bfc067001205fc01481d90c2620240ef823d25be19e42c887b30f720c2403a41df9b46025c0fc8535101201dc2ec826314ea02a20ecc09703f214d42ec8123039b04a42a7417f80ce00240bf81cd03b21c240918c1f16922d2a0ecc013021e184c404879f07ee07643dc8679047907661628c550d75073600480c5011606fc03e86990c22184c0fc85d90fd60ba404b8535012e319c2a8809501860706006911a82ff019c04b85d90012031405781c1029205fc00981bf059a01f434c8005028a04940ec82eb05be079c2bf843f039a077c33e87b483cf19ec33c82be83b3033c0ec41e59dd208c407641df8d320b3404b80cf039a0764175922e83b314d40a186370c7214145ae828e839b1b7c361417f8012019c0e08149015e1764045810f039a05fc12784e1015e05140928355069e1fe408c836f043e1aea0bfc5d902fd07360878067001202bc2ec81cd02ff071c0bf81b1024a2b3417441cd8e1207040a49115049d07062ec806d00d2093c0bbc0610289019e2ec800903da18343078f67005230a40bb8db10b12386c11e8067037f1c242e6406788d62a9452885650432019a0bbcc29013e02a405788c716b201f404a82191af1058660f90af21050546463809e829307cc0ff806e827f12a42818edc8263126c27f84e281ff) (q (ReplayFast.packedGroup 6 0x1494343401b803200140048023006a00fc00080c5015e1d6c02d8da301221d6403e801b0116033c07383a107ae259c04a83e901be0d941a5408b818a008c00c807d006a002401f80af00021d6c02d8da30122001400d809d15d6022c073409d887e11242bf85910151022e1f583a107ae032406f836504960fb200dcda3012202bc3ad801b0a6a368c0488699019e1f14045823d0afe05dc009845b01b9022e2f280cf0b22054c054401b815e1d6c06782cd003618e431b8505051e033479b401b815e17940a283e10a6a033c546813d076204647e185c7160e037c00d8e770dbe3c5a02dc03f015e01f406280cf0c4224bc101800500b2025c00385350bca3cb40a28b070b8e0f8400d814303c20b7c17590730dbe088202cc2030c8a24bc3238c290b123b9c2b08df5154a016c461823b04b2341c108829e800300640628009004600d401f80af00fa001404580df013a0164000809680b30ba404f8c290152112c02c400181be027c03e869900020fd40544001815e037c04e82e9013e1a8c238852b0e3e000421f81a3081e14cc03085e50a9d0006067807d015e027c2998699023a00041ed83d90a6602bc06780d5051e0bf428240d596ba02ba000c7590eb60fac5758b5d04960934113828f1e560fb441a87f7015600042aa409d813e01f434c80cf07420f5c1fa80a91852025c08e8b5d06320c5c147854b1052113c575824b049a0fb2045c0af011630a404b809d01920ba204ec1b502320272045c0af0192022c17440c98e42000c55a80948117027c054844b0115027679d80608117027c02cccc700c100fe062807d0d32202440187eb05d2010402c803f012e14d4045809f0f8a0c4404a88a71ed602a2045c8090082031440187eb00b200fc04b82e90732368c048809d01161a2c294800d016b2d5c04a408b90121a0c7e680fb01164b7c08787b30f7209bc864409d9b4608f47e68688807f202403e8c290176162401f8da31bea147202cc04100fa027461480a902a2191402c409d901201043f582e91006025c0038311012a00341e283e91ed614a408a80a90dbe229c5be809f044a24bc5f58bb517de3b3a01ac00900460064014803500d2025440488030732031403b87570eaa01f434c80cf0fd6010417483d7062203e2034c525011e202440187eb001a0f0c8338069022a0c2c03a90df02621ee2034c525011e0dbc1a6834f013a271486f826700d102761b7852504da098406a80699e821a2c342812b122100d60118029001220244018019006a004c3cf8069001a0f0c29487b90f660c2c13e826d155a06ac1a6406980ee006403e8009005220240118803006a1e7c04e80a90dca0014062869900d20164064409d8a561ee43d982c70e5a0c2a034c019001200a401a8013000a008c40480c500ee200c03e80a90dca02d4034809d0fd631d204ec2c707320f0403780bf01c6071c0c3809104d209ac77540698012006401480231012200c03b807d01521b9401a879f000a03141cc86990f7214a41e080bf012207d4064403580320024014800500462024401807700fa03140458035013a02d40348235101200341b78529176a0d32034c235013a02a4404806910060e643f580e38d3202fc048810101932a6c04f40bf812a0ba41888b81012d02d6404807701be01d408a83c1001a0ba46888094813b022c40488030a562ed405a87b905de027205ac8090a562ed4045880305c2027605f804104e616441aa868f020e3f32034c6e70dca037c054830715dd00d600480290032008c01a80599012200c2c4895f0ac2061c01f8aa5031614ac245918e807f257c0c385891012160c01780c9117900d600480290082006403e809f04e614ec31980e301dd006600c802901e200d438482c500da0024093808b03d60274011803f011a1c2460f81cf080e08f4234852b029a1eda01fc00900460064014870901e2049c01a8069196e085410780af013a022c0f5808d183e316401f80df012a0d640f880c5016a29fc174403f811a2b7c01f8059121e0304031816504b204941a74059841a06a426b832904b100d60788009003200a43848127011607ac04e80230272307c02c8ead00de05340e38b9d00690166004801900521c240788127011a02bc04e808b03d604e460f8c59004603140a68b9d016a0964106806302b2498c02c40b5812e023403083e30bca0e5c05a81a9034a161c04f414d811a3164369814d07c63e141cb414d84b208340318159181a069c1aa403595be00d209cc709024e022c046848f06161ed43db852b0d0208f40b041279d0e123c64080130a4a3f1c3db40f1803235e4014409d803200a46bc80190052008c0048709183e027458581bf021e191c11e858701e2073a04ecc1f05921c2406b808d18b20274214840700de294c36c817d083e0ee412c820d00c502761648c1f01ae023404e8709024e14ac96c814d00de060c90f8211173a2c842ad81cf091a03b40e18138824f02349548435007e03c68348cdd024a0ccc1a740d78e123a1c24790831902235c85784631f6102763848c291d5a2b7c6bc82c9029a01bc0c692a91f26227490f82390616004c74385250f6d006601180091012200c033809d012e1fac02080d7024e03c400683c3044614a40e88ead01fe04d419a8567084e42bc0a5836f003204520a5c0131d0e) (ReplayFast.packedGroup 6 0x14403d802f050a08d416a403b804a00cc4c590b5042e26143a587e702dd00d6019802506ae046c19d87e702de42d410b836924e500360128357001a046c19e833b01d601bc10990b4806718344048fd70c1a45143f3804110120d5c035806d0a5207440c588030b120a8c019813500ce01a2019c809100603fc03480330f3e0bbc6a440338f661ee413a8074805f014403d8288805708cc0ad40258fce000200dc23315260d4413f81ab05c60f9200cc7ef0001004e13f82810e5a0142003c6ed0dd2037a000c0c50012000414e8027017202bc3a8874f000e025c30680b90fd60ba400c801300360234047811f01be00947428df520ce393c04a82d9010a0444645402581be32ec01280a88037004c65d80a9017200cc06f801b004b00947278094804b168404883ad0301006e0098cbb0066037c30680b90ac23a146fa90af1c9e0254042823f173e006c3ce40138c1a02e401c858912be08f40098df50482006c04a80251c9e037a012cfff23ae214a00dc08522863ba414c8fbe803332ec05487eb05d20104062860d0172033c03e86eb003215847428df507d602ec21f8445005e230c02b81d50ffa1b6c8378095073a46d403f40198b120542003c0c50002009c0578007013e006403e87eb00820ba431980b90d3214cc3a880cf014a051c00d4023889e152a00cc001004e02bc0208001004e02bc003829d0032008c01980df013e02a429980c501721d3c3a88f0f00561aec20780248067294c3879248805707c404f8633010e14cc05c80cf0e0a0c0477987a5007a13645cd8cc7108611e4239825f0aa60d6424c40258fd6009417440238e1a3f8c21f8041198e027a00cc00700020a7401380af018a023c272801900461afc644870d1a7a047c1128083085e010401d809f070a02e43a786b703e202e406780f5196e0b2c8e9809102ce0d947af814705f6095a011c001004e02bc01d80c500fa00040038019013e009c057829d0d3214cc05c8751019e01043199157012a2b5406f86ed014a006e54683eb0bce0c6418b844f0a960a2a00cc001053a009c04780b9015e001c00c811f013e031401187eb01be02a401586bb008203d40f8801a80570ba406f80a909ca02e420786b3004b14cc3a78751019e01046638443005613642fd8843004a02542a98ef30186029c1a080d30aea0e645cd81dd062e03e2015c5e70a9d009618887c5004a154a011c0a90172023c00c811f01be027c35b81f100821fac07a801b8172419c5cd8ef3012203cc9164019813e02a4062896300f9001e2a38001053a009c0578009018a0064322801b0046294c017807d012200ac3f5857f0b0e0ba401990b90d76085c1058095021a0c44003822e8067000401380af00121e6428386810a3e19e44018399001a02fa015c5910069008e06280090002006400d864519aa03140048001053a009c0578019003619140478023081e053c01580950066041c76c8090806719142c3402b8b0e037c05481070122151c20780b90fd60eb47aa8349005600fc1a0402b801a0a9c21481ef0219008e05480df01721aec0f88587020e008a00dc43f08ce116c05c80a922be01f200cc00101720a7401380af0012006400d802b0066011c3cc846b154a01fc00e86bb04ee09d413382150fd60d4c154810f05e6004a023c6df087e214c23286d106aa0d341a1810d01da3e44207809c806702a491a88530d6e037c0f88343004500ae21f80c508be01f40a383ea8037000414e802b259e00043cc8001004e00ac05787eb05d20f5c00d402b8002002401380af053a02e406280a90066037c024802b005e0242015c00100fa02e400c80c5019e011c1b2870507d61124222802b10ee0482024c00900020a7401380af0032031405c80330152037c38283430122011c1a1809106ca1afc18080cf0092378c087828b002620f416681d68093161c1aa8241125d00ce01780a914a601f437580910a8e2df4112805b012a00ec0658b56803300040048027015e151c06280b90e9e0a741e8812523ae0ba400c801b0152012403e80330dd62df401780cb044a024405a805b842e0dbc868403380fa02a405c915f0892033c06f830100fe03d4019809106ca0fcc78881b70d51012636e8ff7173e390472b401b85d2000404380c501721d3c3a8829d0012195c06784710b22357403e801b025a0fac112803501be03d41808beb0f4a0244274804906ca225478884a4806b1c9c59085831956043200dc6ed0f46037c01780cb01220fb41ad8ad50129006609282e907a202e421f801908be115c03e83eb0dbe1bb43d180df1642032c575810d07da08948064019887e049417483d10a8e02e4054915f00fa3ffc23280df060200640838347021a02445bd8365012a0e6c1f640198a8e0f4409282e9017210fc054915f00fa3ffc23280190036037c3828053006a103c21a806b00b61b4404e8beb0b2a02541e382910b023c34401409d81be02a4721809080b71b5c8ec823f210e00fe02080c3151100d605480b901be0c0421f915f00fa1aec35a81f10da20d441ab83ed073602541b880239736024200cc0b901be0c0403684350031006e05c80df0602184c5a580198d76086404a839b1af9000600480c50046006401a803f015e1d6c000805b0116006c04b408b9b4630a42c48ee7047a37d42bf8ef708d6))) (q (q (ReplayFast.packedGroup 6 0x2bc3718ad50095005601287cd06d201cc0338dc90029015e00180730372015a012c0c500061f341f487c924a206e41b48025130d03163e480ed018a1b8c06340cd8e3e32aa064d2b50005020e04187c8818301ec5a7852c808701ec29640398bd617a424880cd0181002e001878b0b1200e411e814b08ca010c150835f001502fe2f280be8103000c5bf8beb047e020406d9086816b4004001404f8722000a01eccb7000500ee29587130f1635446408c4b00762622014c0ff0b3a00a407e804f02ea02d42ce852b0e2607b401e80c9041a2d3207fc00304720dbc14640fd800614ac389859d234e3aec11f80c9010a3d9c8d18c4a8053000c6118713005203a41b8855b124d03ee121800281f310c454580031f563d9a07acb2b000503ce001837116d6046c0748211014e3a2c078c567085641ea077c00301d22dac08d82c91f5d03b61f48002801f000c121821715aa462c35d855d001d039e00186df0de21ba493040e387aa3c82070cab50005037656a800281ab456c00140d382ae269205ec0bd13c61c1c4d040cd8632152a065c4d503310326001859d0145031e80d9040818b287c8bb90fa8037000c10982091ece006a060c5e90bd6124436d80c0806700cc17440c388c641ea060c83f223d02de03a875d00ed00ce05c874d016d000e0198002817f177c4f8408b970601ca004c5890ac210cc6fa8ee7011619140048aa5048e1e343a482a1118502f637886ef132902ee02f8000812b3024085405780ce00566428056800701d404a8003002902de3f780c480b31d4c06240098012016200fc009003d02d6004825880bf002402f402d801200b2007c009001d02be0048ffa815700240de40a780123dba052c00922c502860048144813b00247c34093801205e2047c0091935023600483ca804300240104087801241a2041c00902d501ee00480b680eb002405740738012263a038c00913f901ae0048a4280cf002451c40638012289a02bc00913d501560048a0c809b00241e6404b801228c2024c009135101060049014807b07b43438bfd00c6042c8e68c590ac100ee29587130f2d00c60858000805f49443e4402986ea02c200ac01905d100460048028801b09e410f8bea80131f9c0088009008200bc01887a1001a00ec02487c90f9a005436f86a306ce06ec2ed86250079012600880310f921f3436f801506ce2ad44ce403b8f921b7c3e6801506ce0b02018c0110012010401d802f0f4200440068031143a27cc51585db0f9200f629a854f0b8e19741fd84b308f602f2018c02f006203f45c787cd175228cc1ab823713c900c6006802f007601040248b830a6a1e8434980310bb61f345d4835d007a1f142a880570b8e197405584b30a36034c424889680630044018926c80931abc023899717062ea44be89d906ea08da023c9f3171e27d2018c011143a00c4017403b80220104312926d008218940088633140228745c186af1306234c4ce40318d5e1f243e6899d00760d5c11b402f8fce00040178031008e1f2492386e90e061f344d080750029011e51a87c90f9a11fc915801500ea2692018c069005f00c401787cd00d60152018c02f009201ac3e6402f8f9202245c1815f0056261437a898a80231f9c0088000804b1b8c4c240178b2a012a008c0251012005c020802f006200443e487cd1a2e0d740c480470dde26b2008c7c90f9a345c36f801106ba013408b4031804a005c5c583e900e500be038807b0f99005e00b802f002e00c4012404b96fe0dc412a403197061f247bf925102c600c44c2402f8f9a012c0c44017804a00bc0338123002e0e94823401791a6005a033c025005e048c3f592b505260e94049402f80ce345c3e6835700220d74058802e80cf009402092b500ce1f347798cc70f920d5c85a80f3087e1b7c1d2834f0a5610ec2d58af109ae309a03dc35700223454560810301c101ce65b8fd8809b14ac1fb804d0b5604fa038c3e9018d019e0cd8a02808f00440838da3028201ca012c04700ce00943f3806b800201ac038835d02d21f22038c06b00ea42d4165842f00e21f2203ac72724b501ae1ab870d24fa345485a8cb7059601ac8e9405b84f6016a033c7e700ce0004034c0650f91019e14e804700ce1f240af86f500d1019e02380670f9101a65c1802b1309019e0af87cd06ae0da4058898a808f1f9c023405b85ae1e9202bc5351a41011e0008047009201563e486df054a1c043e6835d156a26b2024c0b900921b7c15287cd06ba497a024c7c90171011e0448000801b1f9c0068000807f11342588404801b0034019403b943a1bec4ef4033802a1f32017c9b7175226b2015c37500a900963e68024801b009400687cc80370804037400d804a00cc85a800d0c2a0d5c3f5802b03260144017801b040200ec10b8180807742d41ab803b0f91006e104801a80771b7c93e8190805f0da44bd402b86ae009401990b5005e0034015803f15aa11c403581d3063a151c01d403f991a2b0438d81e2807742d41228369130a2e3c7a2402b8c2a028401582008067003430a802f06ae2dac074811b006608242b3842720f603040ce813704ca07f2019c00d0c2a03a40198025026600d61d287c8806710b427b402f91fe00940178369007500be006806b00da0d5c01290b50316014401a80331ea200bc0c08fbe805f) (ReplayFast.packedGroup 6 0x1400980ed01be1dc41748031003e0026009802100ba294435d806d0b1230a4018823d0012157c03182c306be1d2414d857e803f003400180d9003e245c048402f8006003400a83a10d461e8439d80ed1852037c05483f50f822b3417c838d02da032a011c00d002a17dc2fc84a4802f01dc3f78034802700bc001800d002a01f403b869105d2004c06f86e70ed2427c00b80910046027c0188acd0ece17ac0ed84a521e21512011c003001a005c03e801301be00dc174802b0742008c04b8f3b0061008e001809100ee1cec17485890216028400a800d06ca1da41eb83a10d2217642f585e90ac213642078d6701c607dc40c86a7007e00e200bc0030026037c01b8077002e03bc04b800305d20284001800d002a01f43b3809f213e1da42fc84a5004618f431d8544804700340018015013e01f43488acd0ed21d9c2fc811d0922396418c83170045004e0098031001a000c020c097003739a41744013802a0034001803705d200ac39d83a100fa01dc34880310036027c3198d55159a0c5c3b485d900aa004c0bf8038803700dc02a801a806f003400182e901b207ec0184035800601640064031800600c2017c7ef0057000c00040258006003403b810b00b1005600180ce801b01d4001c0030116000c0128015016a00ac006812f009e0052015c015016a02cc78c801580060054012d0b50f99005600a800d0dbe038200ec08301a90056028800d00961b8c033400d800600343e58003003a00540b7874d06d2262a00ec01d000603b485a40218b120224129401d80a2000c045400d973201ca001c02f000601ac00e8093001a1c0c05a8048803b000c01040158fde0052001c7c90dbe0074001802f002a00ac05a8025015d00ae029815f016204ba00ec7c9001b00bc032924701ba00d40694003800600bc006801d0056011c3e481730e06026c7d389f8805700bc41c804c803b000c01780b500550036001802f002a003402880f50099003605183950109000e0178003001a00743e4400d805e037401b4003805e0034001808f011a3e9c04e400d801a010400a80a300c200bc07a807f01a901060178068801b005404c802f00ae1fbc02040038102011405f800d00a6000c5e6807a801b003401780dd00e10206006802f015a020407a801f07fa01fc11680d4801b00bc3f180148007003400140bd9f22000a057c1490005007e00f8002815b108c00140ab9f56000a053c4c70005029626f80028147046c001409996d6000a044d1430005021e5dc8002810b3f44001408381d6000a040c0e9000501ee19d800280c70d0400140618776000a02ec2190005015e10b800280ab0dbc001405386e2000a017c055002a00bc07687c9017a014c01780ed00aa1f2436f803d0181014e00187090d6e014c0934055805e005400192d9029100be0178051010500ee01d80b280a70f8c935404780c62662017c02f00ae012a017c05300c2011c02a802e80a7014c3e44047800601140dc87a102260154023805d02e101860b1800280af01545c7806680ab000c1bd808080a7000c1bd86df24fa4942028c899002901160308014806f000c8008070803b039c00e8a34802b005401b8045009b0a943e4404580a61f3401b90b5009a011404c801500a20154082870d1f0214cc3e487030b7e3c5a029c7cd006e013400a8051003a1f22026c7cd002a00dc026405186ce2692026c05506ce3a92022c0030f9a00dc85a835701d22dac08d82c9014e01340c1804501ea3eb40298056808b000c3e68045006f000c01b805100f6462c8da8087030e376c0428435177102160018ad500f5014600187cd006e0d5c03d821723162b548da8a5101d601440428619009901ee3e68037002a0da405240378006005401b9001005700ac04440378006005401b8ad500e3491c3e44037802a01a201ac6e91f91009664982a4803b039c7e44015800600543e6835723fa42d400e80250e1200f456e803500a600dc24981e903c607240e280ad00de036c2148c1e806f000c3848add0f22419c84180c3069d00d6001870915ba14ac2d58037032a072408180db027500963e68357002a47f400e90b5006a000c1ab87130b5600dc2ad81c9020604ec06d84591aa202aa00ec0150f9a0d5c8fe807b003a1c2401e80c100060d5c38486b7007a42d496c828d087600dc0aa82410926040c0d08339061649e409d401d800600943e68357002a47f402a8f81216a01c4074811b16d6249c04380a7003a08fc14684370211020638a8239253d009600180150f9a0d5c01290b51b1209e48338c73020e2b2404040258452000a00ac015004a000c3e690b506ae028c3e486df017a2b7465b92d900de03940e580ad019a41ea051cf7f0f9102661b38996802f005c00140258f9a028c01287c90dc603b404c40a3800600540b180ed005d02661b48984804b0da44c34013800602642ce80a3228608cc104818b0612004a00dc0030132162411e914300360cec0268309002608cc11a8196802b1f3400a802500ab0d9c02440258f9a00540128f8100aa01c61b38063933a3e9c4cb40558f9a42d4079805480af03c409b405580061f34022d0b502362dac053808701d20d5c493801d0089009600187cd216a06cc13c8b7f003a419c6398f14802b000c3e6802500ce018c1b4805700e2005402a91810f92)) (q (ReplayFast.packedGroup 4 0x2c1d083d7000e03ec0488011001e037a008c6c70009003e0008055001e02940434007800a000c006802b000e02a406c80098a2e0252003c001000600340028011012e002432b807d0eee11c400580270eca037406f80070fde000c0068015000a0c0417480a107420f5c2fc802310b2016c1f683f100f20342009c001001a000c013810b0fde006a008c00901f2002a004c009000602ea004c00b01ba000c002800d01ea024406f843101b202f405580a700121fdc5ff400b800a000c05b40058002000c05c4001800600040028271001a000c005800500223c6402f803b0252000c006800b012e00942f28e008017002c0028709007a004c7b380211d5a01bc00e8c230ace10ac7c9823f243e035a009c00b000a1c2401e8ead184602d4021400b80060064001800d002a0ba41eb83a1002e037c00f8013012201dc00280290152002c04f802b02163bcc66380f7159a111c3b485e91031002e0018005003e00a40058000803f000c17480130122005c06f83d706ca00b200bc0c90009004e0778003002e000c00680d905d207ec01240098006057406c8bc70121001600180010fde000c00680310082000c174801300fa00141eb802b005e027c0018031002603b406f801f0b12002411e878c800b000c018801300fa30a405481510006) (ReplayFast.packedGroup 2 0x1587ef001a000c174810b001e0034001800105d20f5c1d0800701be002c07d80110121000600182e9000a000c00680d9000200240544001801a000c000800b1846042c007ce69012d001e002800d0002000c3ae80b500ed000600180010026025a000c001001a000c019800d0006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2471399 : (runProg 6 (evenMask 217) (s2471399,get4 s2471399 0) p2471399).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1.H3 := by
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
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z498 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z572 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z592 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z593 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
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
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z742 := (m.upC 15 0 [14, 13, 31] (by decide))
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
  have Z846 := (m.upC 17 0 [16, 19, 21] (by decide))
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
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z960 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z970 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1011 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1458 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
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
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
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
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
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
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1747 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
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
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2318 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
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
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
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
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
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
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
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
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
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
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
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
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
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
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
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
  intro h32 h44 h54 h58 h59 h63 h64 h91 h122 h123 h125 h191
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u191 := posOk (f:=f) (i:=191) ((endpointIff z 62 (by decide)).mpr h191)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u27 := (R u91 Z1322 91)
  have u96 := (R u32 Z1587 32)
  have u118 := (R u54 Z2753 54)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u61 := (R u125 Z3105 125)
  have u127 := (R u63 Z3211 63)
  have u205 := (R u191 Z3880 191)
  have u206 := (R u205 Z3881 205)
  have u208 := (R u191 Z3882 191)
  have u210 := (R u191 Z3883 191)
  have u212 := (R u191 Z3884 191)
  have u214 := (R u191 Z3885 191)
  have u5 := Z3893
  have u69 := Z3894
  have u207 := (R u208 Z3331 208)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3403 u207 207)
  have u140 := (R Z3432 u206 206)
  have u142 := (R Z3451 u206 206)
  have u143 := (R Z3465 u213 213)
  have u145 := (R Z3479 u207 207)
  have u148 := (R Z3508 u206 206)
  have u151 := (R Z3540 u211 211)
  have u154 := (R Z3563 u206 206)
  have u157 := (R Z3591 u207 207)
  have u160 := (R Z3614 u206 206)
  have u161 := (R Z3623 u207 207)
  have u164 := (R Z3652 u206 206)
  have u170 := (R Z3707 u206 206)
  have u171 := (R Z3719 u209 209)
  have u173 := (R Z3735 u207 207)
  have u176 := (R Z3758 u206 206)
  have u178 := (R Z3775 u206 206)
  have u179 := (R Z3787 u209 209)
  have u181 := (R Z3803 u207 207)
  have u184 := (R Z3826 u206 206)
  have u185 := (R Z3835 u207 207)
  have u188 := (R Z3858 u206 206)
  have u190 := (R Z3873 u206 206)
  have good : Claims4 f s2471399 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3200,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z863,Z4124,Z863,Z863⟩,(R u1 Z1656 1),Z2358⟩,⟨⟨(R u71 Z302 71),Z3633,(R u71 Z302 71),(R u71 Z302 71)⟩,Z999,(R (R Z1823 u44 44) u164 164),Z2478⟩,⟨⟨Z504,Z3945,Z504,Z504⟩,(R u32 Z1181 32),(R u71 Z2002 71),Z2664⟩,⟨⟨(R u70 Z670 70),Z4023,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1421,(R (R Z2219 u105 105) u123 123),Z2819⟩⟩,⟨⟨⟨Z35,Z3325,Z35,Z35⟩,⟨Z896,Z4142,Z896,Z896⟩,Z1716,Z2382⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3816,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1043,Z1846,(R u57 Z2506 57)⟩,⟨⟨(R (R Z551 u44 44) u140 140),Z3965,(R (R Z551 u44 44) u140 140),(R (R Z551 u44 44) u140 140)⟩,Z1272,Z2042,Z2686⟩,⟨⟨(R u71 Z720 71),Z4042,(R u71 Z720 71),(R u71 Z720 71)⟩,(R u32 Z1485 32),Z2262,Z2859⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3412,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u91 Z942 91),Z4162,(R u91 Z942 91),(R u91 Z942 91)⟩,Z1747,Z2410⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3907,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,(R u70 Z1089 70),(R Z1901 u69 69),Z2604⟩,⟨⟨Z579,Z3983,Z579,Z579⟩,(R (R Z1320 u89 89) u122 122),(R u57 Z2081 57),(R u54 Z2706 54)⟩,⟨⟨(R u32 Z758 32),Z4061,(R u32 Z758 32),(R u32 Z758 32)⟩,Z1517,Z2283,(R u57 Z2927 57)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3498,(R u70 Z273 70),(R u70 Z273 70)⟩,Z978,Z1783,(R (R Z2459 u64 64) u176 176)⟩,⟨⟨Z454,Z3927,Z454,Z454⟩,(R u71 Z1142 71),(R u70 Z1949 70),Z2648⟩,⟨⟨Z625,Z4003,Z625,Z625⟩,Z1390,(R (R Z2164 u105 105) u122 122),(R u54 Z2766 54)⟩,⟨⟨(R u1 Z806 1),Z4106,(R u1 Z806 1),(R u1 Z806 1)⟩,(R u91 Z1571 91),Z2333,(R (R Z3102 u122 122) u123 123)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3304,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z873,Z4128,Z873,Z873⟩,(R u65 Z1673 65),Z2362⟩,⟨⟨(R u71 Z310 71),Z3644,(R u71 Z310 71),(R u71 Z310 71)⟩,Z1003,Z1827,Z2484⟩,⟨⟨(R u91 Z512 91),Z3951,(R u91 Z512 91),(R u91 Z512 91)⟩,Z1202,Z2011,Z2674⟩,⟨⟨(R u70 Z677 70),Z4027,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1445,Z2250,(R u63 Z2824 63)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3359,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z905,Z4147,Z905,Z905⟩,Z1725,(R u63 Z2388 63)⟩,⟨⟨(R u1 Z373 1),Z3866,(R u1 Z373 1),(R u1 Z373 1)⟩,(R Z1055 u69 69),Z1850,Z2551⟩,⟨⟨Z557,Z3969,Z557,Z557⟩,(R (R Z1291 u58 58) u154 154),Z2051,Z2690⟩,⟨⟨(R u71 Z727 71),Z4046,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1490,Z2266,Z2891⟩⟩,⟨⟨⟨Z163,Z3420,Z163,Z163⟩,Z953,Z1752,Z2419⟩,⟨⟨Z431,Z3915,Z431,Z431⟩,(R u70 Z1100 70),(R u6 Z1912 6),(R (R Z2619 u59 59) u179 179)⟩,⟨⟨Z590,Z3991,Z590,Z590⟩,(R u91 Z1356 91),Z2122,(R (R Z2749 u113 113) u118 118)⟩,⟨⟨Z772,Z4081,Z772,Z772⟩,(R Z1529 u96 96),(R (R Z2299 u61 61) u173 173),(R (R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64) u188 188)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3517,(R u70 Z277 70),(R u70 Z277 70)⟩,Z982,Z1794,Z2463⟩,⟨⟨Z463,Z3931,Z463,Z463⟩,(R u71 Z1150 71),(R u7 Z1965 7),Z2652⟩,⟨⟨(R u6 Z635 6),Z4007,(R u6 Z635 6),(R u6 Z635 6)⟩,(R u32 Z1394 32),(R Z2169 u122 122),(R u54 Z2771 54)⟩,⟨⟨(R u65 Z821 65),Z4110,(R u65 Z821 65),(R u65 Z821 65)⟩,(R u32 Z1601 32),Z2337,(R u125 (R u121 Z3137 121) 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z3314 u96 96) u127 127),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z880,Z4133,Z880,Z880⟩,Z1695,Z2369⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3670,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,Z1013,Z1832,(R u57 Z2490 57)⟩,⟨⟨Z522,Z3957,Z522,Z522⟩,(R u57 Z1223 57),Z2022,Z2678⟩,⟨⟨(R u7 Z688 7),Z4032,(R u7 Z688 7),(R u7 Z688 7)⟩,(R (R Z1453 u61 61) u157 157),Z2254,Z2838⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3376,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z925,Z4151,Z925,Z925⟩,Z1733,Z2393⟩,⟨⟨(R u1 Z382 1),Z3897,(R u1 Z382 1),(R u1 Z382 1)⟩,(R u54 (R u6 Z1067 6) 54),Z1863,(R (R Z2565 u58 58) u178 178)⟩,⟨⟨Z569,Z3973,Z569,Z569⟩,(R (R Z1295 u58 58) u154 154),Z2061,Z2694⟩,⟨⟨Z735,Z4053,Z735,Z735⟩,(R u32 Z1494 32),Z2270,Z2903⟩⟩,⟨⟨⟨Z189,Z3441,Z189,Z189⟩,Z964,Z1763,(R Z2432 u127 127)⟩,⟨⟨Z440,Z3919,Z440,Z440⟩,(R u7 Z1116 7),(R u54 (R u6 Z1921 6) 54),Z2630⟩,⟨⟨Z599,Z3995,Z599,Z599⟩,(R (R u91 (R Z1372 u89 89) 91) u123 123),(R (R (R Z2140 u44 44) u58 58) u170 170),(R u54 Z2757 54)⟩,⟨⟨(R Z790 u96 96),Z4085,(R Z790 u96 96),(R Z790 u96 96)⟩,Z1534,(R u125 Z2305 125),(R (R (R (R Z3077 u44 44) u59 59) u64 64) u188 188)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3548,(R u7 Z285 7),(R u7 Z285 7)⟩,Z987,Z1799,Z2468⟩,⟨⟨Z472,Z3935,Z472,Z472⟩,(R u71 Z1156 71),(R u7 Z1976 7),Z2656⟩,⟨⟨(R u6 Z650 6),Z4011,(R u6 Z650 6),(R u6 Z650 6)⟩,(R u91 Z1404 91),(R (R (R Z2193 u44 44) u59 59) u171 171),Z2806⟩,⟨⟨Z845,Z4115,Z845,Z845⟩,(R (R (R u32 Z1611 32) u64 64) u160 160),Z2342,(R u125 (R u121 Z3150 121) 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3319,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z889,Z4137,Z889,Z889⟩,Z1705,Z2377⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3697,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,Z1031,Z1837,(R u57 Z2499 57)⟩,⟨⟨Z533,Z3961,Z533,Z533⟩,(R u57 Z1235 57),Z2033,Z2682⟩,⟨⟨(R u7 Z701 7),Z4038,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1481,Z2258,(R Z2853 u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3384,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u91 Z933 91),Z4156,(R u91 Z933 91),(R u91 Z933 91)⟩,Z1743,(R u63 Z2398 63)⟩,⟨⟨(R Z391 u137 137),Z3903,(R Z391 u137 137),(R Z391 u137 137)⟩,(R u6 Z1074 6),(R Z1875 u5 5),(R (R Z2591 u113 113) u122 122)⟩,⟨⟨Z575,Z3979,Z575,Z575⟩,Z1312,(R u57 Z2074 57),Z2699⟩,⟨⟨Z746,Z4057,Z746,Z746⟩,Z1512,Z2274,(R Z2909 u118 118)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3470,(R u6 Z257 6),(R u6 Z257 6)⟩,(R Z974 u148 148),Z1775,Z2439⟩,⟨⟨Z448,Z3923,Z448,Z448⟩,(R u7 Z1127 7),(R u70 Z1938 70),(R (R Z2644 u113 113) u123 123)⟩,⟨⟨Z610,Z3999,Z610,Z610⟩,(R u32 Z1386 32),Z2154,(R u54 Z2761 54)⟩,⟨⟨(R u1 Z798 1),Z4102,(R u1 Z798 1),(R u1 Z798 1)⟩,(R u63 (R u32 Z1543 32) 63),Z2329,Z3098⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3581,(R u7 Z296 7),(R u7 Z296 7)⟩,Z993,Z1806,Z2472⟩,⟨⟨Z487,Z3941,Z487,Z487⟩,Z1170,(R u71 Z1994 71),Z2660⟩,⟨⟨(R u70 Z661 70),Z4018,(R u70 Z661 70),(R u70 Z661 70)⟩,(R u91 Z1411 91),Z2201,Z2813⟩,⟨⟨Z854,Z4119,Z854,Z854⟩,(R u1 Z1644 1),Z2348,(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R (R Z3210 u118 118) u122 122),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z866,Z4125,Z866,Z866⟩,(R u1 Z1659 1),Z2359⟩,⟨⟨(R u71 Z303 71),Z3635,(R u71 Z303 71),(R u71 Z303 71)⟩,Z1000,(R (R Z1824 u44 44) u164 164),Z2479⟩,⟨⟨(R u91 Z506 91),Z3946,(R u91 Z506 91),(R u91 Z506 91)⟩,Z1186,(R u71 Z2003 71),Z2665⟩,⟨⟨(R u70 Z673 70),Z4024,(R u70 Z673 70),(R u70 Z673 70)⟩,(R Z1427 u96 96),(R (R Z2220 u105 105) u123 123),(R u63 Z2820 63)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3327,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z897,Z4143,Z897,Z897⟩,Z1721,Z2383⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3817,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R Z1051 u69 69),Z1847,Z2541⟩,⟨⟨(R (R Z552 u44 44) u140 140),Z3966,(R (R Z552 u44 44) u140 140),(R (R Z552 u44 44) u140 140)⟩,Z1274,Z2043,Z2687⟩,⟨⟨(R u71 Z721 71),Z4043,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1486,Z2263,(R u54 Z2872 54)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3415,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z947,Z4163,Z947,Z947⟩,Z1748,Z2412⟩,⟨⟨Z421,Z3908,Z421,Z421⟩,(R u70 Z1091 70),(R Z1902 u69 69),(R (R Z2615 u59 59) u179 179)⟩,⟨⟨Z580,Z3984,Z580,Z580⟩,(R Z1321 u122 122),(R u57 Z2083 57),(R u54 Z2707 54)⟩,⟨⟨Z761,Z4078,Z761,Z761⟩,Z1525,Z2285,(R u57 Z2928 57)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3500,(R u70 Z274 70),(R u70 Z274 70)⟩,Z979,Z1784,(R (R (R Z2460 u44 44) u64 64) u176 176)⟩,⟨⟨Z457,Z3928,Z457,Z457⟩,(R u71 Z1144 71),(R Z1952 u118 118),Z2649⟩,⟨⟨(R Z627 u69 69),Z4004,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1391,(R (R Z2166 u105 105) u122 122),(R u54 Z2767 54)⟩,⟨⟨(R u1 Z809 1),Z4107,(R u1 Z809 1),(R u1 Z809 1)⟩,(R u91 Z1572 91),Z2334,(R Z3103 u123 123)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3307,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z875,Z4129,Z875,Z875⟩,(R u65 Z1679 65),Z2366⟩,⟨⟨(R u71 Z311 71),Z3651,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1004,Z1828,Z2485⟩,⟨⟨Z513,Z3952,Z513,Z513⟩,(R Z1210 u96 96),Z2016,Z2675⟩,⟨⟨(R u70 Z679 70),Z4028,(R u70 Z679 70),(R u70 Z679 70)⟩,(R (R Z1450 u61 61) u157 157),Z2251,Z2833⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3372,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z911,Z4148,Z911,Z911⟩,Z1727,Z2389⟩,⟨⟨(R u1 Z376 1),Z3868,(R u1 Z376 1),(R u1 Z376 1)⟩,(R Z1056 u69 69),Z1851,(R u54 Z2554 54)⟩,⟨⟨Z560,Z3970,Z560,Z560⟩,(R (R Z1292 u58 58) u154 154),Z2054,Z2691⟩,⟨⟨(R u71 Z729 71),Z4049,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1491,Z2267,Z2892⟩⟩,⟨⟨⟨Z164,Z3422,Z164,Z164⟩,Z958,Z1754,Z2421⟩,⟨⟨Z433,Z3916,Z433,Z433⟩,(R Z1105 u118 118),(R u54 (R u6 Z1915 6) 54),(R (R Z2620 u59 59) u179 179)⟩,⟨⟨Z592,Z3992,Z592,Z592⟩,(R u91 Z1365 91),Z2124,(R u54 Z2754 54)⟩,⟨⟨Z778,Z4082,Z778,Z778⟩,(R Z1530 u96 96),(R (R Z2300 u61 61) u173 173),(R (R (R (R Z3074 u58 58) u59 59) u64 64) u188 188)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3521,(R u70 Z278 70),(R u70 Z278 70)⟩,Z983,Z1795,Z2464⟩,⟨⟨Z466,Z3932,Z466,Z466⟩,(R u71 Z1152 71),(R u7 Z1967 7),Z2653⟩,⟨⟨(R u6 Z638 6),Z4008,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1395,Z2170,(R u54 Z2776 54)⟩,⟨⟨(R u65 Z824 65),Z4111,(R u65 Z824 65),(R u65 Z824 65)⟩,(R (R u32 Z1608 32) u160 160),Z2339,(R u125 (R u121 Z3138 121) 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z3315 u96 96) u127 127),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z882,Z4134,Z882,Z882⟩,Z1696,Z2371⟩,⟨⟨Z315,Z3689,Z315,Z315⟩,Z1019,Z1834,(R u57 Z2493 57)⟩,⟨⟨Z527,Z3958,Z527,Z527⟩,(R u57 Z1225 57),Z2023,Z2679⟩,⟨⟨(R u7 Z691 7),Z4034,(R u7 Z691 7),(R u7 Z691 7)⟩,(R (R Z1454 u61 61) u157 157),Z2255,Z2839⟩⟩,⟨⟨⟨Z88,Z3378,Z88,Z88⟩,⟨(R u91 Z926 91),Z4153,(R u91 Z926 91),(R u91 Z926 91)⟩,Z1736,(R u63 Z2394 63)⟩,⟨⟨(R u1 Z383 1),Z3900,(R u1 Z383 1),(R u1 Z383 1)⟩,(R u6 Z1069 6),Z1866,Z2583⟩,⟨⟨Z570,Z3974,Z570,Z570⟩,Z1306,(R u57 Z2067 57),Z2696⟩,⟨⟨Z739,Z4054,Z739,Z739⟩,(R u32 Z1497 32),Z2271,(R Z2906 u118 118)⟩⟩,⟨⟨⟨Z190,Z3443,Z190,Z190⟩,Z970,Z1768,(R Z2433 u127 127)⟩,⟨⟨Z442,Z3920,Z442,Z442⟩,(R u7 Z1118 7),(R u54 (R u6 Z1924 6) 54),Z2639⟩,⟨⟨(R Z601 u5 5),Z3996,(R Z601 u5 5),(R Z601 u5 5)⟩,(R (R u91 Z1373 91) u123 123),(R (R (R Z2141 u44 44) u58 58) u170 170),(R u54 Z2758 54)⟩,⟨⟨(R Z791 u96 96),Z4086,(R Z791 u96 96),(R Z791 u96 96)⟩,(R u32 Z1536 32),(R u125 Z2316 125),Z3095⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3550,(R u7 Z286 7),(R u7 Z286 7)⟩,Z988,Z1800,Z2469⟩,⟨⟨Z474,Z3936,Z474,Z474⟩,Z1158,(R u71 Z1988 71),Z2657⟩,⟨⟨(R u6 Z651 6),Z4012,(R u6 Z651 6),(R u6 Z651 6)⟩,(R u91 Z1405 91),(R (R (R Z2194 u44 44) u59 59) u171 171),Z2807⟩,⟨⟨Z846,Z4116,Z846,Z846⟩,(R (R (R u32 Z1612 32) u64 64) u160 160),Z2343,(R (R u125 Z3155 125) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3320,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z892,Z4138,Z892,Z892⟩,Z1707,Z2379⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3746,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,Z1035,Z1839,(R u57 Z2502 57)⟩,⟨⟨(R Z548 u140 140),Z3962,(R Z548 u140 140),(R Z548 u140 140)⟩,(R Z1237 u27 27),Z2034,Z2683⟩,⟨⟨(R Z709 u143 143),Z4039,(R Z709 u143 143),(R Z709 u143 143)⟩,(R u32 Z1482 32),Z2259,(R Z2854 u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3385,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u91 Z935 91),Z4158,(R u91 Z935 91),(R u91 Z935 91)⟩,Z1744,(R u63 Z2399 63)⟩,⟨⟨(R u65 Z396 65),Z3904,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u54 (R u6 Z1076 6) 54),Z1883,(R (R (R Z2592 u113 113) u118 118) u122 122)⟩,⟨⟨Z576,Z3980,Z576,Z576⟩,(R (R Z1317 u89 89) u122 122),(R u57 Z2076 57),Z2700⟩,⟨⟨(R u32 Z749 32),Z4058,(R u32 Z749 32),(R u32 Z749 32)⟩,Z1513,Z2275,Z2910⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3472,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R Z975 u148 148),Z1777,Z2444⟩,⟨⟨Z450,Z3924,Z450,Z450⟩,(R u7 Z1129 7),(R u70 Z1940 70),(R Z2645 u123 123)⟩,⟨⟨Z613,Z4000,Z613,Z613⟩,(R u32 Z1387 32),Z2156,(R u54 Z2762 54)⟩,⟨⟨(R u1 Z800 1),Z4103,(R u1 Z800 1),(R u1 Z800 1)⟩,(R u63 (R u32 Z1544 32) 63),Z2330,(R (R Z3099 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3602,(R u7 Z297 7),(R u7 Z297 7)⟩,Z994,Z1811,Z2473⟩,⟨⟨(R Z495 u27 27),Z3942,(R Z495 u27 27),(R Z495 u27 27)⟩,(R u32 Z1172 32),(R u71 Z1997 71),Z2661⟩,⟨⟨(R u70 Z664 70),Z4020,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1415,Z2203,(R u63 Z2814 63)⟩,⟨⟨Z856,Z4120,Z856,Z856⟩,(R u1 Z1647 1),Z2351,(R u125 Z3187 125)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3301,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z868,Z4126,Z868,Z868⟩,(R Z1661 u161 161),Z2360⟩,⟨⟨(R u71 Z308 71),Z3641,(R u71 Z308 71),(R u71 Z308 71)⟩,Z1001,(R (R Z1825 u44 44) u164 164),Z2482⟩,⟨⟨Z507,Z3947,Z507,Z507⟩,Z1193,(R u71 Z2004 71),Z2666⟩,⟨⟨(R u70 Z674 70),Z4025,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1428,(R Z2221 u123 123),(R u63 Z2821 63)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3352,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z898,Z4144,Z898,Z898⟩,Z1722,(R u63 Z2385 63)⟩,⟨⟨Z368,Z3823,Z368,Z368⟩,(R Z1053 u69 69),Z1848,(R u54 Z2547 54)⟩,⟨⟨(R (R Z553 u44 44) u140 140),Z3967,(R (R Z553 u44 44) u140 140),(R (R Z553 u44 44) u140 140)⟩,Z1275,Z2045,Z2688⟩,⟨⟨(R u71 Z723 71),Z4044,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1487,Z2264,(R (R Z2884 u64 64) u184 184)⟩⟩,⟨⟨⟨Z141,Z3417,Z141,Z141⟩,⟨Z951,Z4165,Z951,Z951⟩,Z1749,Z2413⟩,⟨⟨Z424,Z3911,Z424,Z424⟩,(R u70 Z1095 70),Z1905,(R (R Z2616 u59 59) u179 179)⟩,⟨⟨Z584,Z3987,Z584,Z584⟩,(R u91 Z1353 91),Z2086,(R u54 Z2710 54)⟩,⟨⟨Z766,Z4079,Z766,Z766⟩,Z1526,Z2294,(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3501,(R u70 Z275 70),(R u70 Z275 70)⟩,Z980,Z1786,(R (R (R Z2461 u44 44) u64 64) u176 176)⟩,⟨⟨Z459,Z3929,Z459,Z459⟩,(R u71 Z1146 71),Z1958,Z2650⟩,⟨⟨(R Z628 u69 69),Z4005,(R Z628 u69 69),(R Z628 u69 69)⟩,(R u32 Z1392 32),(R (R Z2167 u105 105) u122 122),(R u54 Z2768 54)⟩,⟨⟨(R u1 Z811 1),Z4108,(R u1 Z811 1),(R u1 Z811 1)⟩,(R (R Z1584 u96 96) u127 127),Z2335,(R Z3104 u122 122)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z3312 u96 96) u127 127),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z876,Z4130,Z876,Z876⟩,(R (R Z1687 u105 105) u113 113),Z2367⟩,⟨⟨(R u71 Z312 71),Z3661,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1006,Z1829,Z2486⟩,⟨⟨(R u91 Z516 91),Z3955,(R u91 Z516 91),(R u91 Z516 91)⟩,(R Z1213 u96 96),Z2017,Z2676⟩,⟨⟨Z682,Z4029,Z682,Z682⟩,(R (R Z1451 u61 61) u157 157),Z2252,Z2835⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3373,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R Z919 u27 27),Z4149,(R Z919 u27 27),(R Z919 u27 27)⟩,Z1730,(R u63 Z2390 63)⟩,⟨⟨(R u1 Z377 1),Z3895,(R u1 Z377 1),(R u1 Z377 1)⟩,Z1057,Z1852,Z2557⟩,⟨⟨Z565,Z3971,Z565,Z565⟩,(R (R Z1293 u58 58) u154 154),Z2059,Z2692⟩,⟨⟨(R u71 Z730 71),Z4051,(R u71 Z730 71),(R u71 Z730 71)⟩,(R u32 Z1492 32),Z2268,Z2893⟩⟩,⟨⟨⟨Z187,Z3424,Z187,Z187⟩,Z960,Z1758,(R Z2429 u127 127)⟩,⟨⟨Z434,Z3917,Z434,Z434⟩,Z1110,(R u6 Z1918 6),Z2626⟩,⟨⟨Z593,Z3993,Z593,Z593⟩,(R (R u91 (R Z1370 u89 89) 91) u123 123),Z2126,(R u54 Z2755 54)⟩,⟨⟨(R Z786 u96 96),Z4083,(R Z786 u96 96),(R Z786 u96 96)⟩,(R Z1531 u96 96),(R (R Z2301 u61 61) u173 173),(R (R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64) u188 188)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3522,(R u70 Z279 70),(R u70 Z279 70)⟩,Z984,Z1796,Z2466⟩,⟨⟨Z468,Z3933,Z468,Z468⟩,(R u71 Z1153 71),(R u7 Z1971 7),Z2654⟩,⟨⟨(R u6 Z642 6),Z4009,(R u6 Z642 6),(R u6 Z642 6)⟩,(R Z1399 u27 27),(R (R (R Z2191 u44 44) u59 59) u171 171),(R u54 Z2778 54)⟩,⟨⟨(R u65 Z830 65),Z4113,(R u65 Z830 65),(R u65 Z830 65)⟩,(R (R (R u32 Z1609 32) u64 64) u160 160),Z2340,(R u125 (R u121 Z3148 121) 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3317,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z884,Z4135,Z884,Z884⟩,Z1701,Z2372⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3690,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,Z1022,Z1835,(R u57 Z2496 57)⟩,⟨⟨Z528,Z3959,Z528,Z528⟩,(R u57 Z1226 57),Z2025,Z2680⟩,⟨⟨(R u7 Z697 7),Z4036,(R u7 Z697 7),(R u7 Z697 7)⟩,(R u125 Z1458 125),Z2256,Z2844⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3380,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u91 Z929 91),Z4154,(R u91 Z929 91),(R u91 Z929 91)⟩,Z1741,Z2395⟩,⟨⟨(R u1 Z385 1),Z3901,(R u1 Z385 1),(R u1 Z385 1)⟩,(R u6 Z1071 6),Z1869,(R (R (R Z2588 u113 113) u118 118) u122 122)⟩,⟨⟨Z572,Z3975,Z572,Z572⟩,Z1307,(R u57 Z2070 57),Z2697⟩,⟨⟨(R u32 Z742 32),Z4055,(R u32 Z742 32),(R u32 Z742 32)⟩,Z1500,Z2272,(R Z2907 u118 118)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3445,(R u6 Z255 6),(R u6 Z255 6)⟩,(R Z972 u148 148),Z1769,(R Z2434 u127 127)⟩,⟨⟨Z443,Z3921,Z443,Z443⟩,(R u7 Z1120 7),(R u54 (R u6 Z1925 6) 54),(R (R Z2641 u113 113) u123 123)⟩,⟨⟨(R Z602 u5 5),Z3997,(R Z602 u5 5),(R Z602 u5 5)⟩,(R (R u91 (R Z1374 u89 89) 91) u123 123),(R (R Z2142 u58 58) u170 170),(R u54 Z2759 54)⟩,⟨⟨Z792,Z4087,Z792,Z792⟩,(R u32 Z1537 32),(R u125 Z2318 125),Z3096⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3553,(R u7 Z287 7),(R u7 Z287 7)⟩,Z990,Z1802,Z2470⟩,⟨⟨Z478,Z3939,Z478,Z478⟩,Z1163,(R u71 Z1991 71),Z2658⟩,⟨⟨(R u6 Z653 6),Z4015,(R u6 Z653 6),(R u6 Z653 6)⟩,(R u91 Z1409 91),(R (R (R Z2195 u44 44) u59 59) u171 171),(R u63 Z2808 63)⟩,⟨⟨Z847,Z4117,Z847,Z847⟩,(R (R (R u32 Z1613 32) u64 64) u160 160),Z2345,Z3158⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3321,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z894,Z4140,Z894,Z894⟩,Z1710,Z2380⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3749,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,Z1037,Z1840,(R u57 Z2503 57)⟩,⟨⟨(R (R Z549 u44 44) u140 140),Z3963,(R (R Z549 u44 44) u140 140),(R (R Z549 u44 44) u140 140)⟩,Z1269,Z2035,Z2684⟩,⟨⟨(R u71 Z714 71),Z4040,(R u71 Z714 71),(R u71 Z714 71)⟩,(R u32 Z1483 32),Z2260,(R Z2856 u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3386,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z937,Z4159,Z937,Z937⟩,Z1745,(R u63 Z2401 63)⟩,⟨⟨(R u65 Z399 65),Z3905,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u54 (R u6 Z1077 6) 54),Z1889,(R (R Z2593 u118 118) u122 122)⟩,⟨⟨Z577,Z3981,Z577,Z577⟩,(R (R Z1318 u89 89) u122 122),(R u57 Z2078 57),(R u54 Z2703 54)⟩,⟨⟨(R u32 Z751 32),Z4059,(R u32 Z751 32),(R u32 Z751 32)⟩,Z1514,Z2276,(R Z2911 u118 118)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3491,(R u70 Z271 70),(R u70 Z271 70)⟩,(R Z976 u148 148),Z1778,(R (R (R Z2456 u44 44) u64 64) u176 176)⟩,⟨⟨Z451,Z3925,Z451,Z451⟩,(R Z1132 u151 151),(R u70 Z1944 70),(R (R Z2646 u113 113) u123 123)⟩,⟨⟨Z618,Z4001,Z618,Z618⟩,(R u32 Z1388 32),Z2158,(R u54 Z2764 54)⟩,⟨⟨(R u1 Z802 1),Z4104,(R u1 Z802 1),(R u1 Z802 1)⟩,(R u63 Z1549 63),Z2331,(R (R Z3100 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3613,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,Z995,(R (R Z1820 u44 44) u164 164),Z2475⟩,⟨⟨(R Z498 u27 27),Z3943,(R Z498 u27 27),(R Z498 u27 27)⟩,(R u32 Z1174 32),(R u71 Z1999 71),Z2662⟩,⟨⟨(R u70 Z667 70),Z4021,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1416,Z2214,(R u63 Z2815 63)⟩,⟨⟨Z858,Z4121,Z858,Z858⟩,(R u1 Z1650 1),Z2356,(R u125 Z3188 125)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3302,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z870,Z4127,Z870,Z870⟩,(R u65 Z1670 65),Z2361⟩,⟨⟨(R u71 Z309 71),Z3642,(R u71 Z309 71),(R u71 Z309 71)⟩,Z1002,Z1826,Z2483⟩,⟨⟨(R u91 Z510 91),Z3948,(R u91 Z510 91),(R u91 Z510 91)⟩,Z1196,Z2005,Z2667⟩,⟨⟨(R u70 Z676 70),Z4026,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1436,(R (R Z2222 u105 105) u123 123),(R u63 Z2823 63)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3353,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z902,Z4145,Z902,Z902⟩,Z1724,Z2387⟩,⟨⟨(R u1 Z370 1),Z3854,(R u1 Z370 1),(R u1 Z370 1)⟩,(R Z1054 u69 69),Z1849,(R u54 Z2548 54)⟩,⟨⟨Z556,Z3968,Z556,Z556⟩,Z1286,Z2049,Z2689⟩,⟨⟨(R u71 Z726 71),Z4045,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1488,Z2265,Z2890⟩⟩,⟨⟨⟨Z161,Z3418,Z161,Z161⟩,Z952,Z1751,Z2415⟩,⟨⟨Z425,Z3912,Z425,Z425⟩,(R u70 Z1097 70),(R u6 Z1909 6),(R (R Z2618 u59 59) u179 179)⟩,⟨⟨Z586,Z3988,Z586,Z586⟩,(R u91 Z1354 91),Z2117,(R (R Z2726 u61 61) u181 181)⟩,⟨⟨Z769,Z4080,Z769,Z769⟩,(R Z1528 u96 96),(R (R Z2297 u61 61) u173 173),Z3052⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3505,(R u70 Z276 70),(R u70 Z276 70)⟩,Z981,Z1789,Z2462⟩,⟨⟨Z460,Z3930,Z460,Z460⟩,(R u71 Z1148 71),(R u7 Z1962 7),Z2651⟩,⟨⟨Z633,Z4006,Z633,Z633⟩,(R u32 Z1393 32),(R (R Z2168 u105 105) u122 122),(R u54 Z2770 54)⟩,⟨⟨(R Z814 u145 145),Z4109,(R Z814 u145 145),(R Z814 u145 145)⟩,(R u32 Z1599 32),Z2336,(R u125 (R u121 Z3136 121) 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z3313 u96 96) u127 127),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z878,Z4132,Z878,Z878⟩,Z1693,Z2368⟩,⟨⟨(R u71 Z313 71),Z3665,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1011,Z1830,Z2487⟩,⟨⟨(R u91 Z519 91),Z3956,(R u91 Z519 91),(R u91 Z519 91)⟩,(R Z1214 u96 96),Z2019,Z2677⟩,⟨⟨Z686,Z4030,Z686,Z686⟩,(R (R Z1452 u61 61) u157 157),Z2253,Z2836⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3375,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R Z924 u27 27),Z4150,(R Z924 u27 27),(R Z924 u27 27)⟩,Z1731,(R u63 Z2392 63)⟩,⟨⟨(R u1 Z379 1),Z3896,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u6 Z1063 6),Z1860,(R u54 Z2560 54)⟩,⟨⟨Z567,Z3972,Z567,Z567⟩,(R (R Z1294 u58 58) u154 154),Z2060,Z2693⟩,⟨⟨(R u71 Z732 71),Z4052,(R u71 Z732 71),(R u71 Z732 71)⟩,(R u32 Z1493 32),Z2269,Z2902⟩⟩,⟨⟨⟨Z188,Z3427,Z188,Z188⟩,Z963,Z1760,(R Z2431 u127 127)⟩,⟨⟨Z437,Z3918,Z437,Z437⟩,(R u7 Z1113 7),(R u6 Z1920 6),Z2627⟩,⟨⟨Z596,Z3994,Z596,Z596⟩,(R (R u91 (R Z1371 u89 89) 91) u123 123),(R (R (R Z2138 u44 44) u58 58) u170 170),(R u54 Z2756 54)⟩,⟨⟨(R Z789 u96 96),Z4084,(R Z789 u96 96),(R Z789 u96 96)⟩,(R Z1533 u96 96),(R (R Z2302 u61 61) u173 173),(R (R (R (R Z3076 u44 44) u58 58) u59 59) u188 188)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3524,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,Z986,Z1798,Z2467⟩,⟨⟨Z469,Z3934,Z469,Z469⟩,(R u71 Z1155 71),(R u7 Z1973 7),Z2655⟩,⟨⟨(R u6 Z647 6),Z4010,(R u6 Z647 6),(R u6 Z647 6)⟩,(R u91 Z1403 91),(R (R Z2192 u44 44) u171 171),(R u54 Z2779 54)⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z4114,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,(R (R (R u32 Z1610 32) u64 64) u160 160),Z2341,(R u125 (R u121 Z3149 121) 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3318,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z886,Z4136,Z886,Z886⟩,Z1704,Z2374⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3696,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R Z1027 u5 5),Z1836,(R u57 Z2497 57)⟩,⟨⟨Z530,Z3960,Z530,Z530⟩,(R u57 Z1234 57),Z2028,Z2681⟩,⟨⟨(R u7 Z700 7),Z4037,(R u7 Z700 7),(R u7 Z700 7)⟩,(R Z1475 u89 89),Z2257,Z2845⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3382,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z931,Z4155,Z931,Z931⟩,Z1742,(R u63 Z2396 63)⟩,⟨⟨(R u1 Z386 1),Z3902,(R u1 Z386 1),(R u1 Z386 1)⟩,(R u54 (R u6 Z1073 6) 54),(R Z1874 u5 5),(R (R (R Z2589 u113 113) u118 118) u122 122)⟩,⟨⟨Z574,Z3976,Z574,Z574⟩,Z1309,(R u57 Z2072 57),Z2698⟩,⟨⟨(R u32 Z745 32),Z4056,(R u32 Z745 32),(R u32 Z745 32)⟩,Z1506,Z2273,(R Z2908 u118 118)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3446,(R u6 Z256 6),(R u6 Z256 6)⟩,(R Z973 u148 148),Z1774,Z2435⟩,⟨⟨Z446,Z3922,Z446,Z446⟩,(R u7 Z1124 7),(R u70 Z1935 70),(R (R Z2642 u113 113) u123 123)⟩,⟨⟨Z607,Z3998,Z607,Z607⟩,Z1375,(R (R (R Z2143 u44 44) u58 58) u170 170),(R u54 Z2760 54)⟩,⟨⟨(R u1 Z795 1),Z4088,(R u1 Z795 1),(R u1 Z795 1)⟩,(R u63 (R u32 Z1538 32) 63),(R Z2324 u105 105),Z3097⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3559,(R u7 Z295 7),(R u7 Z295 7)⟩,Z992,Z1805,Z2471⟩,⟨⟨Z481,Z3940,Z481,Z481⟩,(R u32 Z1168 32),(R u71 Z1993 71),Z2659⟩,⟨⟨(R Z656 u142 142),Z4016,(R Z656 u142 142),(R Z656 u142 142)⟩,(R u91 Z1410 91),(R (R Z2196 u59 59) u171 171),(R u63 Z2811 63)⟩,⟨⟨Z849,Z4118,Z849,Z849⟩,Z1640,Z2346,(R u54 Z3178 54)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3323,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z895,Z4141,Z895,Z895⟩,Z1715,Z2381⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3756,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,Z1041,Z1841,(R u57 Z2505 57)⟩,⟨⟨(R (R Z550 u44 44) u140 140),Z3964,(R (R Z550 u44 44) u140 140),(R (R Z550 u44 44) u140 140)⟩,Z1271,Z2039,Z2685⟩,⟨⟨(R u71 Z717 71),Z4041,(R u71 Z717 71),(R u71 Z717 71)⟩,(R u32 Z1484 32),Z2261,(R Z2858 u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3388,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u91 Z939 91),Z4160,(R u91 Z939 91),(R u91 Z939 91)⟩,Z1746,Z2409⟩,⟨⟨(R u65 Z405 65),Z3906,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u70 Z1086 70),(R Z1900 u69 69),Z2594⟩,⟨⟨Z578,Z3982,Z578,Z578⟩,(R (R Z1319 u89 89) u122 122),(R u57 Z2080 57),(R u54 Z2704 54)⟩,⟨⟨(R u32 Z755 32),Z4060,(R u32 Z755 32),(R u32 Z755 32)⟩,Z1516,Z2280,(R u57 Z2926 57)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3495,(R u70 Z272 70),(R u70 Z272 70)⟩,(R Z977 u148 148),Z1780,(R (R (R Z2458 u44 44) u64 64) u176 176)⟩,⟨⟨Z453,Z3926,Z453,Z453⟩,(R u71 Z1139 71),(R u70 Z1946 70),Z2647⟩,⟨⟨Z619,Z4002,Z619,Z619⟩,Z1389,Z2161,(R u54 Z2765 54)⟩,⟨⟨(R u1 Z804 1),Z4105,(R u1 Z804 1),(R u1 Z804 1)⟩,(R u63 Z1550 63),Z2332,(R (R Z3101 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3632,(R u71 Z301 71),(R u71 Z301 71)⟩,Z998,(R (R Z1821 u44 44) u164 164),Z2477⟩,⟨⟨(R u91 Z503 91),Z3944,(R u91 Z503 91),(R u91 Z503 91)⟩,(R u32 Z1178 32),(R u71 Z2000 71),Z2663⟩,⟨⟨(R u70 Z668 70),Z4022,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1417,(R (R Z2217 u105 105) u123 123),(R u63 Z2817 63)⟩,⟨⟨Z860,Z4123,Z860,Z860⟩,(R u1 Z1653 1),Z2357,(R u125 Z3194 125)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2471399 ok2471399)
