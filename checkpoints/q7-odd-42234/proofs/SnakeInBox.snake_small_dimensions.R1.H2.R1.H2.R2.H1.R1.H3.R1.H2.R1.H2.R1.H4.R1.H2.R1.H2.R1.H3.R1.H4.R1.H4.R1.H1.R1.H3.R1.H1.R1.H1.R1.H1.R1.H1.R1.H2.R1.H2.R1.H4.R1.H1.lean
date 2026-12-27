import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1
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
private def s2458782 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 15906726061) (lf 286739) (lf 286739)) (node (lf 95119098552483) (lf 3277139) (lf 95119098552483) (lf 95119098552483)) (node (lf 106115691405487) (lf 128657491050586) (lf 106115691405487) (lf 106115691405487)) (lf 9150593986187708924056)) (node (node (lf 1695879) (lf 811091) (lf 1695879) (lf 1695879)) (node (lf 1053937981860438178) (lf 3416479) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 117111747322053) (lf 69825498701855)) (node (node (lf 2214797333) (lf 141304359002337) (lf 2214797333) (lf 2214797333)) (node (lf 3959840787) (lf 14227767303) (lf 3959840787) (lf 3959840787)) (lf 129206509478091) (lf 15504007331)) (node (node (lf 4228112411) (lf 3391779) (lf 4228112411) (lf 4228112411)) (node (lf 105016045559963) (lf 105564391079976) (lf 105016045559963) (lf 105016045559963)) (lf 123709085556937) (lf 13282196222757233557544))) (node (node (node (lf 172037) (lf 61030076833871) (lf 172037) (lf 172037)) (node (lf 2751782947) (lf 3440993) (lf 2751782947) (lf 2751782947)) (node (lf 11806208975238779502624) (lf 136354877866086) (lf 11806208975238779502624) (lf 11806208975238779502624)) (lf 122060556427418)) (node (node (lf 3422724115) (lf 141303956300009) (lf 3422724115) (lf 3422724115)) (node (lf 12684992683) (lf 1187845) (lf 12684992683) (lf 12684992683)) (lf 127007083520195) (lf 140202699612367)) (node (node (lf 972865490711117960) (lf 141303956119745) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 103915996995749) (lf 17046683655) (lf 103915996995749) (lf 103915996995749)) (lf 7315497035) (lf 13134568226422339960868)) (node (node (lf 53328528793625) (lf 3309873) (lf 53328528793625) (lf 53328528793625)) (node (lf 35738222026781) (lf 123157382692916) (lf 35738222026781) (lf 35738222026781)) (lf 1531274456545771540) (lf 128108474212521))) (node (node (node (lf 40134926082057) (lf 17114718383) (lf 40134926082057) (lf 40134926082057)) (node (lf 1384489) (lf 3228009) (lf 1384489) (lf 1384489)) (lf 1597507) (lf 68725987057741)) (node (node (lf 46732801122323) (lf 141304224522429) (lf 46732801122323) (lf 46732801122323)) (node (lf 11879702695) (lf 14228168788) (lf 11879702695) (lf 11879702695)) (lf 12101532526851584983048) (lf 141302345490649)) (node (node (lf 120407194820755) (lf 3383707) (lf 120407194820755) (lf 120407194820755)) (node (lf 991285) (lf 14630469649) (lf 991285) (lf 991285)) (lf 8707854109071898132676) (lf 61029808365607)) (node (node (lf 8264866511433774596240) (lf 3178813) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 139101174472891) (lf 138550948364346) (lf 139101174472891) (lf 139101174472891)) (lf 14967054487) (lf 13355938164705535475754))) (node (node (node (lf 1417349) (lf 17248936113) (lf 1417349) (lf 1417349)) (node (lf 58827026554915) (lf 3391859) (lf 58827026554915) (lf 58827026554915)) (lf 1613893) (lf 123709890928797)) (node (node (lf 6641530511650192507012) (lf 141304358953183) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 11879702697) (lf 17046741118) (lf 11879702697) (lf 11879702697)) (lf 128107132035209) (lf 1859683)) (node (node (lf 10805813403) (lf 3178773) (lf 10805813403) (lf 10805813403)) (node (lf 8120508441) (lf 92369177608216) (lf 8120508441) (lf 8120508441)) (lf 13893198023) (lf 8781695141208057757862)) (node (node (lf 15235063971) (lf 3408201) (lf 15235063971) (lf 15235063971)) (node (lf 9298023808194401632412) (lf 126457259802696) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 15101272265) (lf 1062978719843958954)))) (node (node (node (node (lf 1204357) (lf 139104127639757) (lf 1204357) (lf 1204357)) (node (lf 125905692565667) (lf 3424597) (lf 125905692565667) (lf 125905692565667)) (node (lf 140200686117023) (lf 125359358771296) (lf 140200686117023) (lf 140200686117023)) (lf 51133398212635)) (node (node (lf 927837191354318982) (lf 2023651) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 1417261) (lf 3539325) (lf 1417261) (lf 1417261)) (lf 7822338331541218279556) (lf 15101321435)) (node (node (lf 119307280507029) (lf 141304358969537) (lf 119307280507029) (lf 119307280507029)) (node (lf 12550824099) (lf 15033171975) (lf 12550824099) (lf 12550824099)) (lf 120410416439491) (lf 1876069)) (node (node (lf 10805829787) (lf 3178789) (lf 10805829787) (lf 10805829787)) (node (lf 105015911276715) (lf 123156577386536) (lf 105015911276715) (lf 105015911276715)) (lf 8265082710607389065360) (lf 128108608659625))) (node (node (node (lf 1220741) (lf 69826438291535) (lf 1220741) (lf 1220741)) (node (lf 56628003266595) (lf 3391845) (lf 56628003266595) (lf 56628003266595)) (node (lf 106115691323553) (lf 138554169589866) (lf 106115691323553) (lf 106115691323553)) (lf 1810525)) (node (node (lf 10134659219) (lf 140754200477928) (lf 10134659219) (lf 10134659219)) (node (lf 15906250925) (lf 10201636888) (lf 15906250925) (lf 15906250925)) (lf 13893165251) (lf 9371954918371161129118)) (node (node (lf 50031738724379) (lf 3187075) (lf 50031738724379) (lf 50031738724379)) (node (lf 103366241173668) (lf 11274616849) (lf 103366241173668) (lf 103366241173668)) (lf 7315497029) (lf 125909316706469)) (node (node (lf 53330676293657) (lf 3359031) (lf 53330676293657) (lf 53330676293657)) (node (lf 68723570860085) (lf 136351522422836) (lf 68723570860085) (lf 68723570860085)) (lf 121510599237829) (lf 136904835670185))) (node (node (node (lf 7379382255801213173892) (lf 140203773485263) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 128104447402149) (lf 3457387) (lf 128104447402149) (lf 128104447402149)) (lf 6644342851) (lf 105180088500219139439820828)) (node (node (lf 83417800140907063963435012) (lf 140754468700348) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12819226795) (lf 15033475168) (lf 12819226795) (lf 12819226795)) (lf 119310502125765) (lf 123709890961617)) (node (node (lf 981871590655615122) (lf 3178765) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 335897) (lf 15301640209) (lf 335897) (lf 335897)) (lf 6376005711) (lf 13208364209916567142438)) (node (node (lf 1335331) (lf 3408193) (lf 1335331) (lf 1335331)) (node (lf 139100906021037) (lf 119859653066816) (lf 139100906021037) (lf 139100906021037)) (lf 14966907031) (lf 131407546245323))) (node (node (node (lf 918828892453732484) (lf 15906709681) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 10994736874783114616866) (lf 3539315) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 55531042021443) (lf 139103053717661)) (node (node (lf 1237015) (lf 141304358756543) (lf 1237015) (lf 1237015)) (node (lf 12953460909) (lf 10200743943) (lf 12953460909) (lf 12953460909)) (lf 8560262138234951729288) (lf 6778806307)) (node (node (lf 10805813397) (lf 3162391) (lf 10805813397) (lf 10805813397)) (node (lf 33539064487963) (lf 109961363914776) (lf 33539064487963) (lf 33539064487963)) (lf 16040714439) (lf 1908841)) (node (node (lf 12013887651) (lf 3195211) (lf 12013887651) (lf 12013887651)) (node (lf 4362592315) (lf 139651399532616) (lf 4362592315) (lf 4362592315)) (lf 14564270233) (lf 59930565189709)))) (node (node (node (node (lf 1335431) (lf 15906676909) (lf 1335431) (lf 1335431)) (node (lf 125906229469349) (lf 3391835) (lf 125906229469349) (lf 125906229469349)) (node (lf 1144019871287689390) (lf 138553498501216) (lf 1144019871287689390) (lf 1144019871287689390)) (lf 12765570287955624935450)) (node (node (lf 401425) (lf 17114800375) (lf 401425) (lf 401425)) (node (lf 3288703013) (lf 3441023) (lf 3288703013) (lf 3288703013)) (lf 8412670172896167501956) (lf 15101321423)) (node (node (lf 119307817394325) (lf 17249050873) (lf 119307817394325) (lf 119307817394325)) (node (lf 3557187605) (lf 15435874311) (lf 3557187605) (lf 3557187605)) (lf 981897982156300482) (lf 55531981545509)) (node (node (lf 10671579287) (lf 3211559) (lf 10671579287) (lf 10671579287)) (node (lf 855787295844221098) (lf 136350717116456) (lf 855787295844221098) (lf 855787295844221098)) (lf 6107586627) (lf 136904835915977))) (node (node (node (lf 73735) (lf 16040943847) (lf 73735) (lf 73735)) (node (lf 96218610196643) (lf 3539301) (lf 96218610196643) (lf 96218610196643)) (node (lf 141300197728433) (lf 139654889193596) (lf 141300197728433) (lf 141300197728433)) (lf 53332555816989)) (node (node (lf 12013723795) (lf 2072701) (lf 12013723795) (lf 12013723795)) (node (lf 8707709976289488486564) (lf 12080685108) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 8486430125394151096454) (lf 1585320401457348640)) (node (node (lf 10404368998033204142098) (lf 3260675) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 103366241058964) (lf 12482723857) (lf 103366241058964) (lf 103366241058964)) (lf 14832738507) (lf 130307497435301)) (node (node (lf 106113677910169) (lf 3178809) (lf 106113677910169) (lf 106113677910169)) (node (lf 68723839311917) (lf 109963645616186) (lf 68723839311917) (lf 68723839311917)) (lf 120960776315076) (lf 61030211084363))) (node (node (node (lf 630801) (lf 9372022478413690945710) (lf 630801) (lf 630801)) (node (lf 1044931881915957412) (lf 3244397) (lf 1044931881915957412) (lf 1044931881915957412)) (lf 97322144410151951708749891) (lf 123709890977949)) (node (node (lf 117108257235091) (lf 2089087) (lf 117108257235091) (lf 117108257235091)) (node (lf 16040583343) (lf 15436128358) (lf 16040583343) (lf 16040583343)) (lf 114912455614601) (lf 141302345474209)) (node (node (lf 1946378261) (lf 3293453) (lf 1946378261) (lf 1946378261)) (node (lf 4362510361) (lf 15704342545) (lf 4362510361) (lf 4362510361)) (lf 7449731147) (lf 135805324288167)) (node (node (lf 6644080675) (lf 3391811) (lf 6644080675) (lf 6644080675)) (node (lf 139101174472885) (lf 128655746220096) (lf 139101174472885) (lf 139101174472885)) (lf 122060287819926) (lf 130307900137643))) (node (node (node (lf 385055) (lf 17248886961) (lf 385055) (lf 385055)) (node (lf 102815948431523) (lf 3424633) (lf 102815948431523) (lf 102815948431523)) (lf 55531042086981) (lf 9298167940976811278492)) (node (node (lf 10268893331) (lf 140203773386943) (lf 10268893331) (lf 10268893331)) (node (lf 434227) (lf 12080021511) (lf 434227) (lf 434227)) (lf 58829979623499) (lf 7181459523)) (node (node (lf 14832345237) (lf 3162395) (lf 14832345237) (lf 14832345237)) (node (lf 94902964506261946789871642) (lf 125354526933016) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (lf 53331750412361) (lf 66527500755017)) (node (node (lf 55528088969251) (lf 3178833) (lf 55528088969251) (lf 55528088969251)) (node (lf 69823350956063) (lf 126458065109076) (lf 69823350956063) (lf 69823350956063)) (lf 123709622493337) (lf 68726792429645)))) (node (node (node (node (lf 1597603) (lf 139104127590573) (lf 1597603) (lf 1597603)) (node (lf 8412526037914533249156) (lf 3318163) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1144019321196232862) (lf 136354743648356) (lf 1144019321196232862) (lf 1144019321196232862)) (lf 122610379350171)) (node (node (lf 1450129) (lf 2089207) (lf 1450129) (lf 1450129)) (node (lf 7315365933) (lf 57349) (lf 7315365933) (lf 7315365933)) (lf 56630151028807) (lf 140202833862815)) (node (node (lf 7969714099905612644488) (lf 17249050817) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 4094074917) (lf 16643981319) (lf 4094074917) (lf 4094074917)) (lf 1679437) (lf 13134568226422340206660)) (node (node (lf 14966579351) (lf 3309867) (lf 14966579351) (lf 14966579351)) (node (lf 855786745484361882) (lf 105565196386356) (lf 855786745484361882) (lf 855786745484361882)) (lf 51132995625029) (lf 15638241481))) (node (node (node (lf 1122439) (lf 17114718439) (lf 1122439) (lf 1122439)) (node (lf 783718705347707014) (lf 3457383) (lf 783718705347707014) (lf 783718705347707014)) (lf 1153027620231151776) (lf 68725718605853)) (node (node (lf 29138736029715) (lf 208915598639164) (lf 29138736029715) (lf 29138736029715)) (node (lf 7449468971) (lf 12885991488) (lf 7449468971) (lf 7449468971)) (lf 57729796874311) (lf 123710025212121)) (node (node (lf 102814874558611) (lf 3449251) (lf 102814874558611) (lf 102814874558611)) (node (lf 1396149972701069334) (lf 13422362641) (lf 1396149972701069334) (lf 1396149972701069334)) (lf 15906513101) (lf 1062975421309026468)) (node (node (lf 123705863938201) (lf 3440955) (lf 123705863938201) (lf 123705863938201)) (node (lf 95507501207548606221221916) (lf 125356808634426) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (lf 120960574849172) (lf 59930564976683))) (node (node (node (lf 1286289) (lf 17248936169) (lf 1286289) (lf 1286289)) (node (lf 1044931881915941000) (lf 3285391) (lf 1044931881915941000) (lf 1044931881915941000)) (lf 13624729795) (lf 139103053766861)) (node (node (lf 99516339658901) (lf 210015244501054) (lf 99516339658901) (lf 99516339658901)) (node (lf 11215841098488869093392) (lf 16644087928) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 114912455598217) (lf 9445746397716005191840)) (node (node (lf 4093911069) (lf 3244303) (lf 4093911069) (lf 4093911069)) (node (lf 8120606745) (lf 16912449553) (lf 8120606745) (lf 8120606745)) (lf 14027448523) (lf 131407143297191)) (node (node (lf 87650737709102135901454371) (lf 3162439) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 139100905971869) (lf 116561655005256) (lf 139100905971869) (lf 139100905971869)) (lf 15101272277) (lf 129207851638955))) (node (node (node (lf 1433745) (lf 1071986469257216176) (lf 1433745) (lf 1433745)) (node (lf 129204361715875) (lf 3187075) (lf 129204361715875) (lf 129204361715875)) (lf 125907571876035) (lf 53332690034767)) (node (node (lf 1253401) (lf 1153061708313116862) (lf 1253401) (lf 1253401)) (node (lf 483379) (lf 12885426183) (lf 483379) (lf 483379)) (lf 12175256455500821782594) (lf 15369789635)) (node (node (lf 2214846491) (lf 3178785) (lf 2214846491) (lf 2214846491)) (node (lf 11584825526706189451290) (lf 138548666662936) (lf 11584825526706189451290) (lf 11584825526706189451290)) (lf 114912858317001) (lf 66527500738601)) (node (node (lf 55528894308389) (lf 3342673) (lf 55528894308389) (lf 55528894308389)) (node (lf 69823216705583) (lf 139652204838996) (lf 69823216705583) (lf 69823216705583)) (lf 136904298930377) (lf 13429788191944442740780))))) (node (node (node (node (node (lf 548883) (lf 139104127639781) (lf 548883) (lf 548883)) (node (lf 99517145063587) (lf 3342675) (lf 99517145063587) (lf 99517145063587)) (node (lf 106115691405471) (lf 136354072559706) (lf 106115691405471) (lf 106115691405471)) (lf 1794139)) (node (node (lf 1433759) (lf 811059) (lf 1433759) (lf 1433759)) (node (lf 1053944579064430763) (lf 3441021) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 125907840344261) (lf 69825364451407)) (node (node (lf 10330320810210796666888) (lf 141304359002305) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 12550840499) (lf 14228185172) (lf 12550840499) (lf 12550840499)) (lf 120410282221763) (lf 15772442819)) (node (node (lf 6375596059) (lf 3424547) (lf 6375596059) (lf 6375596059)) (node (lf 103916399648939) (lf 109962437656616) (lf 103916399648939) (lf 103916399648939)) (lf 14027432137) (lf 15638257893))) (node (node (node (lf 303109) (lf 61030076833839) (lf 303109) (lf 303109)) (node (lf 56627600613411) (lf 3490145) (lf 56627600613411) (lf 56627600613411)) (node (lf 106115691421873) (lf 138553901154406) (lf 106115691421873) (lf 106115691421873)) (lf 999920078253801626)) (node (node (lf 5570207763) (lf 136905775456473) (lf 5570207763) (lf 5570207763)) (node (lf 15906218155) (lf 1089553) (lf 15906218155) (lf 15906218155)) (lf 13893181639) (lf 140202699612319)) (node (node (lf 1269787) (lf 17248821441) (lf 1269787) (lf 1269787)) (node (lf 103915996995733) (lf 17046757502) (lf 103915996995733) (lf 103915996995733)) (lf 5436448837) (lf 128108474425541)) (node (node (lf 53330676293663) (lf 3391797) (lf 53330676293663) (lf 53330676293663)) (node (lf 68723839311931) (lf 125356405981236) (lf 68723839311931) (lf 68723839311931)) (lf 1531270608053633044) (lf 16712016073))) (node (node (node (lf 79790579942186610048679940) (lf 140203773485287) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 7046766629) (lf 3359083) (lf 7046766629) (lf 7046766629)) (lf 4765294659) (lf 68725987057693)) (node (node (lf 46731190542357) (lf 139104127525053) (lf 46731190542357) (lf 46731190542357)) (node (lf 12819243183) (lf 14630469637) (lf 12819243183) (lf 12819243183)) (lf 12101532530700077023240) (lf 123710025179297)) (node (node (lf 120409073901723) (lf 3178761) (lf 120409073901723) (lf 120409073901723)) (node (lf 532521) (lf 14630920282) (lf 532521) (lf 532521)) (lf 1695823) (lf 13208364209916567371846)) (node (node (lf 8265006124671624773776) (lf 3277117) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 103916399665325) (lf 139650460008506) (lf 103916399665325) (lf 103916399665325)) (lf 16577667271) (lf 13355929156955920744490))) (node (node (node (lf 1417373) (lf 16040730801) (lf 1417373) (lf 1417373)) (node (lf 58827831894059) (lf 3424627) (lf 58827831894059) (lf 58827831894059)) (lf 46734143692867) (lf 139103322218701)) (node (node (lf 7822122132367603810436) (lf 141304358953151) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 12953460911) (lf 1187847) (lf 12953460911) (lf 12953460911)) (lf 8560262142083443769540) (lf 6913040483)) (node (node (lf 10537361557) (lf 3195157) (lf 10537361557) (lf 10537361557)) (node (lf 11511308769137906745368) (lf 98966247473176) (lf 11511308769137906745368) (lf 11511308769137906745368)) (lf 14966972619) (lf 9076843046387410583718)) (node (node (lf 11476983971) (lf 3457353) (lf 11476983971) (lf 11476983971)) (node (lf 9298010295745849426076) (lf 128656283091016) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 16711950553) (lf 1071985919098699946)))) (node (node (node (node (lf 1335429) (lf 139104127639725) (lf 1335429) (lf 1335429)) (node (lf 125906229436579) (lf 3473749) (lf 125906229436579) (lf 125906229436579)) (node (lf 140200551866543) (lf 126458870415456) (lf 140200551866543) (lf 140200551866543)) (lf 50033349713947)) (node (node (lf 1187857) (lf 2023603) (lf 1187857) (lf 1187857)) (node (lf 3020251173) (lf 3359103) (lf 3020251173) (lf 3020251173)) (lf 8412634141899923931268) (lf 123710025195727)) (node (node (lf 119307817394327) (lf 17249067233) (lf 119307817394327) (lf 119307817394327)) (node (lf 12550824083) (lf 15033491552) (lf 12550824083) (lf 12550824083)) (lf 129206509461699) (lf 57731139264581)) (node (node (lf 10805829783) (lf 3195173) (lf 10805829783) (lf 10805829783)) (node (lf 105015911276699) (lf 125355600674856) (lf 105015911276699) (lf 105015911276699)) (lf 6107603027) (lf 16712016103))) (node (node (node (lf 1351813) (lf 69826438291503) (lf 1351813) (lf 1351813)) (node (lf 6912532515) (lf 3424613) (lf 6912532515) (lf 6912532515)) (node (lf 141300197744817) (lf 139653681234026) (lf 141300197744817) (lf 141300197744817)) (lf 53332555817045)) (node (node (lf 10403094675) (lf 140754200477912) (lf 10403094675) (lf 10403094675)) (node (lf 12684992677) (lf 11274616837) (lf 12684992677) (lf 12684992677)) (lf 127007486173379) (lf 1843297)) (node (node (lf 50031738740763) (lf 3195139) (lf 50031738740763) (lf 50031738740763)) (node (lf 103366241173652) (lf 11275477032) (lf 103366241173652) (lf 103366241173652)) (lf 7315628109) (lf 130307766132933)) (node (node (lf 87045020344130017658339344) (lf 3408183) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 68723570860077) (lf 138550545711156) (lf 68723570860077) (lf 68723570860077)) (lf 121510599237781) (lf 9150634525732254580904))) (node (node (node (lf 7379454313395251101828) (lf 140203773485231) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 128104984289445) (lf 3539307) (lf 128104984289445) (lf 128104984289445)) (lf 5570617411) (lf 123709890978005)) (node (node (lf 83418980732527781374738436) (lf 1153060608667254972) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 16040452267) (lf 15301640197) (lf 16040452267) (lf 16040452267)) (lf 128106595147973) (lf 141302345474265)) (node (node (lf 981886983952629915) (lf 3195149) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 991273) (lf 15302008932) (lf 991273) (lf 991273)) (lf 7449747535) (lf 13208364209366475784230)) (node (node (lf 2617548835) (lf 3522881) (lf 2617548835) (lf 2617548835)) (node (lf 139100906021021) (lf 123158187999296) (lf 139100906021021) (lf 139100906021021)) (lf 16577716375) (lf 131407546245291))) (node (node (node (lf 253969) (lf 17248919761) (lf 253969) (lf 253969)) (node (lf 10994736881380318609451) (lf 3252619) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 46734412161093) (lf 9298167940976811344076)) (node (node (lf 2080579607) (lf 140204310388959) (lf 2080579607) (lf 2080579607)) (node (lf 12953460905) (lf 10201653272) (lf 12953460905) (lf 12953460905)) (lf 8560262142083443769480) (lf 7181492323)) (node (node (lf 12684894365) (lf 3211543) (lf 12684894365) (lf 12684894365)) (node (lf 33539064422427) (lf 116558433779736) (lf 33539064422427) (lf 33539064422427)) (lf 16040845519) (lf 66527500755045)) (node (node (lf 15235113123) (lf 3244363) (lf 15235113123) (lf 15235113123)) (node (lf 69823350956091) (lf 119860995244116) (lf 69823350956091) (lf 69823350956091)) (lf 16711884953) (lf 59930565189677)))) (node (node (node (node (lf 1597575) (lf 16980484301) (lf 1597575) (lf 1597575)) (node (lf 125906229502117) (lf 3440987) (lf 125906229502117) (lf 125906229502117)) (node (lf 1144019871287689374) (lf 139653010145376) (lf 1144019871287689374) (lf 1144019871287689374)) (lf 12765561280206010400794)) (node (node (lf 663569) (lf 16712130791) (lf 663569) (lf 663569)) (node (lf 7315267629) (lf 3473791) (lf 7315267629) (lf 7315267629)) (lf 1630279) (lf 17114603743)) (node (node (lf 119307280490633) (lf 141304224751841) (lf 119307280490633) (lf 119307280490633)) (node (lf 33538661834789) (lf 15436144742) (lf 33538661834789) (lf 33538661834789)) (lf 1053955576194228418) (lf 59930430971973)) (node (node (lf 12819095707) (lf 3162411) (lf 12819095707) (lf 12819095707)) (node (lf 855787295844221082) (lf 138549740404776) (lf 855787295844221082) (lf 855787295844221082)) (lf 6107586579) (lf 136904835915945))) (node (node (node (lf 188423) (lf 17114718443) (lf 188423) (lf 188423)) (node (lf 127004935774371) (lf 3359079) (lf 127004935774371) (lf 127004935774371)) (lf 141300197728417) (lf 51133398294605)) (node (node (lf 12013756563) (lf 68726792364093) (lf 12013756563) (lf 12013756563)) (node (lf 1433647) (lf 12482723845) (lf 1433647) (lf 1433647)) (lf 1646665) (lf 12986944728738600452128)) (node (node (lf 87421711769747) (lf 3326211) (lf 87421711769747) (lf 87421711769747)) (node (lf 516135) (lf 12483436602) (lf 516135) (lf 516135)) (lf 15906480331) (lf 1062977070778040516)) (node (node (lf 123705863954585) (lf 3211577) (lf 123705863954585) (lf 123705863954585)) (node (lf 68723839311901) (lf 116560715481146) (lf 68723839311901) (lf 68723839311901)) (lf 990910679573102740) (lf 61030211084331))) (node (node (node (lf 368669) (lf 16040960233) (lf 368669) (lf 368669)) (node (lf 8560081976655523119240) (lf 3309933) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 13356277955) (lf 121510733455565)) (node (node (lf 99516339626131) (lf 69826438225983) (lf 99516339626131) (lf 99516339626131)) (node (lf 8781505959783715651750) (lf 15704342533) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 128107668906183) (lf 123709622460577)) (node (node (lf 4093878299) (lf 3326221) (lf 4093878299) (lf 4093878299)) (node (lf 8120705077) (lf 15704662122) (lf 8120705077) (lf 8120705077)) (lf 6375989319) (lf 131407143526599)) (node (node (lf 2886000675) (lf 3424579) (lf 2886000675) (lf 2886000675)) (node (lf 139101174472877) (lf 136352327729216) (lf 139101174472877) (lf 139101174472877)) (lf 135254830153878) (lf 131407411962059))) (node (node (node (lf 647199) (lf 15638077617) (lf 647199) (lf 647199)) (node (lf 129204227498147) (lf 3449251) (lf 129204227498147) (lf 129204227498147)) (lf 97926681079912863791333380) (lf 9298154428528259072156)) (node (node (lf 10671562903) (lf 1153061708850118878) (lf 10671562903) (lf 10671562903)) (node (lf 3959857203) (lf 12080701492) (lf 3959857203) (lf 3959857203)) (lf 58829174300739) (lf 7181459491)) (node (node (lf 14832607389) (lf 3195163) (lf 14832607389) (lf 14832607389)) (node (lf 11584834534455804051498) (lf 126454038577176) (lf 11584834534455804051498) (lf 11584834534455804051498)) (lf 53331750395977) (lf 66527500754985)) (node (node (lf 55528894275619) (lf 3211601) (lf 55528894275619) (lf 55528894275619)) (node (lf 4228341807) (lf 128657088397396) (lf 4228341807) (lf 4228341807)) (lf 136903762026697) (lf 68726792429613)))) (node (node (node (node (lf 873787397950718084) (lf 9298226494919463764140) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 8412526040113556504708) (lf 3342687) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1581121) (lf 138553766936676) (lf 1581121) (lf 1581121)) (lf 121510733373595)) (node (node (lf 1712273) (lf 2023655) (lf 1712273) (lf 1712273)) (node (lf 90673421238059478307651620) (lf 1105925) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 12027628456416746422278) (lf 14967070927)) (node (node (lf 972865490711134356) (lf 141304224555201) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 3557072917) (lf 16644104312) (lf 3557072917) (lf 3557072917)) (lf 5436448843) (lf 13134568226422340206628)) (node (node (lf 14966841503) (lf 3522861) (lf 14966841503) (lf 14966841503)) (node (lf 1548349) (lf 109963242962996) (lf 1548349) (lf 1548349)) (lf 51132995624981) (lf 15638241449))) (node (node (node (lf 1237127) (lf 16040911055) (lf 1237127) (lf 1237127)) (node (lf 1035920284480454790) (lf 3506535) (lf 1035920284480454790) (lf 1035920284480454790)) (lf 9445602264933595480224) (lf 53332555767885)) (node (node (lf 46730922074131) (lf 1711436585126035516) (lf 46730922074131) (lf 46730922074131)) (node (lf 4228243495) (lf 13422362629) (lf 4228243495) (lf 4228243495)) (lf 44535120453641) (lf 123710025212113)) (node (node (lf 120407060603027) (lf 3482023) (lf 120407060603027) (lf 120407060603027)) (node (lf 532533) (lf 13422960712) (lf 532533) (lf 532533)) (lf 14832738501) (lf 1062977070777794724)) (node (node (lf 123708011454621) (lf 3473723) (lf 123708011454621) (lf 123708011454621)) (node (lf 106115557187765) (lf 126456320278586) (lf 106115557187765) (lf 106115557187765)) (lf 990910679573102740) (lf 61030076801099))) (node (node (node (lf 1417361) (lf 16040927441) (lf 1417361) (lf 1417361)) (node (lf 1400875) (lf 3309935) (lf 1400875) (lf 1400875)) (lf 15235342531) (lf 139103053766813)) (node (node (lf 117108525703317) (lf 1720444884026638398) (lf 117108525703317) (lf 117108525703317)) (node (lf 106114751783085) (lf 16912449541) (lf 106114751783085) (lf 106114751783085)) (lf 128107668906181) (lf 9445746397716005126304)) (node (node (lf 4093878293) (lf 3260687) (lf 4093878293) (lf 4093878293)) (node (lf 4362412057) (lf 16912621692) (lf 4362412057) (lf 4362412057)) (lf 14027448519) (lf 135805189808295)) (node (node (lf 11208532131) (lf 3211591) (lf 11208532131) (lf 11208532131)) (node (lf 7084401006900703232156) (lf 119860189937736) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 14564368585) (lf 1071986469458690250))) (node (node (node (lf 1695889) (lf 1153052362329948336) (lf 1695889) (lf 1695889)) (node (lf 129205167055019) (lf 3219847) (lf 129205167055019) (lf 129205167055019)) (lf 117111747289283) (lf 69825498701915)) (node (node (lf 1677910037) (lf 1148553160883421374) (lf 1677910037) (lf 1677910037)) (node (lf 417827) (lf 12886007872) (lf 417827) (lf 417827)) (lf 12175328513094859710530) (lf 15369789603)) (node (node (lf 2214846487) (lf 3211553) (lf 2214846487) (lf 2214846487)) (node (lf 11584834533905444192282) (lf 139648178307096) (lf 11584834533905444192282) (lf 11584834533905444192282)) (lf 14027448525) (lf 57731139051561)) (node (node (lf 55528894341157) (lf 3162451) (lf 55528894341157) (lf 55528894341157)) (node (lf 69823216705567) (lf 123159932829786) (lf 69823216705567) (lf 69823216705567)) (lf 123709622395033) (lf 15906726117))))) (node (node (node (node (node (lf 548899) (lf 130307900350669) (lf 548899) (lf 548899)) (node (lf 125905424130211) (lf 3375445) (lf 125905424130211) (lf 125905424130211)) (node (lf 140200686117051) (lf 138553095848026) (lf 140200686117051) (lf 140200686117051)) (lf 51133398278219)) (node (node (lf 1695903) (lf 679987) (lf 1695903) (lf 1695903)) (node (lf 1053944578930204834) (lf 3473789) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 125908377215173) (lf 69825364451359)) (node (node (lf 88520954929301) (lf 17249067257) (lf 88520954929301) (lf 88520954929301)) (node (lf 12148170915) (lf 14630469639) (lf 12148170915) (lf 12148170915)) (lf 129206375243971) (lf 15772442787)) (node (node (lf 6375596055) (lf 3457315) (lf 6375596055) (lf 6375596055)) (node (lf 103916399648923) (lf 116559507521576) (lf 103916399648923) (lf 103916399648923)) (lf 15101206733) (lf 136904835916005))) (node (node (node (lf 565253) (lf 69826438324303) (lf 565253) (lf 565253)) (node (lf 56628003282983) (lf 3514795) (lf 56628003282983) (lf 56628003282983)) (node (lf 106115691421857) (lf 139653412798566) (lf 106115691421857) (lf 106115691421857)) (lf 120960977551514)) (node (node (lf 3422773267) (lf 141303956185305) (lf 3422773267) (lf 3422773267)) (node (lf 11879686309) (lf 1187973) (lf 11879686309) (lf 11879686309)) (lf 127007486189767) (lf 17114587343)) (node (node (lf 32437673631771) (lf 9482770506747171569856) (lf 32437673631771) (lf 32437673631771)) (node (lf 99517816152213) (lf 10200743953) (lf 99517816152213) (lf 99517816152213)) (lf 7315529805) (lf 128108474425509)) (node (node (lf 53328528777241) (lf 3424565) (lf 53328528777241) (lf 53328528777241)) (node (lf 33539064504365) (lf 126455917625396) (lf 33539064504365) (lf 33539064504365)) (lf 12544200348022960848916) (lf 16712016041))) (node (node (node (lf 110512261243017) (lf 131407411994831) (lf 110512261243017) (lf 110512261243017)) (node (lf 97318121824421) (lf 3391851) (lf 97318121824421) (lf 97318121824421)) (lf 5033730115) (lf 68725718556749)) (node (node (lf 46732801155093) (lf 140754468831452) (lf 46732801155093) (lf 46732801155093)) (node (lf 16040468655) (lf 14630821978) (lf 16040468655) (lf 16040468655)) (lf 12101532530700077006856) (lf 123710025113761)) (node (node (lf 120409073868947) (lf 3211529) (lf 120409073868947) (lf 120409073868947)) (node (lf 532505) (lf 15033171985) (lf 532505) (lf 532505)) (lf 5436465227) (lf 13208364209916567371814)) (node (node (lf 8265006124671624741008) (lf 3309885) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 103916399665309) (lf 109964048269376) (lf 103916399665309) (lf 103916399665309)) (lf 16577667223) (lf 13355938164155175485482))) (node (node (node (lf 1679517) (lf 17248919785) (lf 1679517) (lf 1679517)) (node (lf 58827831861283) (lf 3473779) (lf 58827831861283) (lf 58827831861283)) (lf 55530236715075) (lf 139103322218653)) (node (node (lf 7822230220957683957892) (lf 141304358887647) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 106114751766697) (lf 1105937) (lf 106114751766697) (lf 106114751766697)) (lf 7969930299079227113608) (lf 7181475939)) (node (node (lf 12684861595) (lf 3227925) (lf 12684861595) (lf 12684861595)) (node (lf 1531963) (lf 102264782405656) (lf 1531963) (lf 1531963)) (lf 16040714443) (lf 9076870068535266164902)) (node (node (lf 12013854883) (lf 3490121) (lf 12013854883) (lf 12013854883)) (node (lf 9298023808193998979228) (lf 136352864600136) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 15101272217) (lf 1941613)))) (node (node (node (node (lf 1597573) (lf 16980484325) (lf 1597573) (lf 1597573)) (node (lf 99517413531813) (lf 3490133) (lf 99517413531813) (lf 99517413531813)) (node (lf 140200551866527) (lf 128657893703776) (lf 140200551866527) (lf 140200551866527)) (lf 12765570287955625001034)) (node (node (lf 139273) (lf 1859763) (lf 139273) (lf 139273)) (node (lf 4094009387) (lf 3383707) (lf 4094009387) (lf 4094009387)) (lf 8412670170696942895236) (lf 140202833862875)) (node (node (lf 119307280507017) (lf 17249067201) (lf 119307280507017) (lf 119307280507017)) (node (lf 837768498751226002) (lf 15301640199) (lf 837768498751226002) (lf 837768498751226002)) (lf 129207314800843) (lf 59930162520133)) (node (node (lf 12819112095) (lf 3227941) (lf 12819112095) (lf 12819112095)) (node (lf 105015911211163) (lf 126455112319016) (lf 105015911211163) (lf 105015911211163)) (lf 5704933443) (lf 15638257865))) (node (node (node (lf 1613957) (lf 13503516619794991923246) (lf 1613957) (lf 1613957)) (node (lf 6912598055) (lf 3457381) (lf 6912598055) (lf 6912598055)) (node (lf 141300197744801) (lf 138555109113976) (lf 141300197744801) (lf 141300197744801)) (lf 53332555817037)) (node (node (lf 12013707411) (lf 136905708339416) (lf 12013707411) (lf 12013707411)) (node (lf 15906218149) (lf 11275378728) (lf 15906218149) (lf 15906218149)) (lf 15503777987) (lf 53332690051153)) (node (node (lf 50031738707987) (lf 3219847) (lf 50031738707987) (lf 50031738707987)) (node (lf 99517749035156) (lf 12080021521) (lf 99517749035156) (lf 99517749035156)) (lf 14027432139) (lf 130307766132901)) (node (node (lf 106113677910173) (lf 3424567) (lf 106113677910173) (lf 106113677910173)) (node (lf 68723570860061) (lf 139650057355316) (lf 68723570860061) (lf 68723570860061)) (lf 119311307415701) (lf 1925227))) (node (node (node (lf 237585) (lf 140203773452495) (lf 237585) (lf 237585)) (node (lf 128104447385737) (lf 3178861) (lf 128104447385737) (lf 128104447385737)) (lf 5570650179) (lf 123709890977997)) (node (node (lf 86321931657363) (lf 139104060407996) (lf 86321931657363) (lf 86321931657363)) (node (lf 12819226791) (lf 15301910628) (lf 12819226791) (lf 12819226791)) (lf 110514274869385) (lf 123709890961569)) (node (node (lf 1286173) (lf 3244301) (lf 1286173) (lf 1286173)) (node (lf 991257) (lf 15435874321) (lf 991257) (lf 991257)) (lf 5302214727) (lf 128108608643271)) (node (node (lf 2885984291) (lf 3547567) (lf 2885984291) (lf 2885984291)) (node (lf 106115557138605) (lf 125357211287616) (lf 106115557138605) (lf 106115557138605)) (lf 16577519767) (lf 130307900334283))) (node (node (node (lf 385041) (lf 17248919729) (lf 385041) (lf 385041)) (node (lf 102816082665643) (lf 3375481) (lf 102816082665643) (lf 102816082665643)) (lf 55530505183301) (lf 8265136760400524181660)) (node (node (lf 10256524826167014998022) (lf 140204310388927) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 7084346957107568115856) (lf 11274616839) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 8560262142083443753096) (lf 6913024067)) (node (node (lf 14832378013) (lf 3227927) (lf 14832378013) (lf 14832378013)) (node (lf 34638576115755) (lf 119856968712216) (lf 34638576115755) (lf 34638576115755)) (lf 8781650092566125297862) (lf 57731273498697)) (node (node (lf 8338730055520019054755) (lf 3260747) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 8523358271) (lf 123159530176596) (lf 8523358271) (lf 8523358271)) (lf 123709622493385) (lf 68726792478797)))) (node (node (node (node (lf 1335443) (lf 16980484269) (lf 1335443) (lf 1335443)) (node (lf 6641602578041397330052) (lf 3490139) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 9371810785588751483038) (lf 126459138850916) (lf 9371810785588751483038) (lf 9371810785588751483038)) (lf 12765570287405265141786)) (node (node (lf 1187977) (lf 2040055) (lf 1187977) (lf 1187977)) (node (lf 4094009381) (lf 3506559) (lf 4094009381) (lf 4094009381)) (lf 43435608825923) (lf 15101321375)) (node (node (lf 119307817394313) (lf 141304224751809) (lf 119307817394313) (lf 119307817394313)) (node (lf 33538661834773) (lf 15704342535) (lf 33538661834773) (lf 33538661834773)) (lf 1053962173398221003) (lf 59930430971941)) (node (node (lf 14966579355) (lf 3195179) (lf 14966579355) (lf 14966579355)) (node (lf 855787295844155546) (lf 139649252048936) (lf 855787295844155546) (lf 855787295844155546)) (lf 12470404363979179180050) (lf 128108608430249))) (node (node (node (lf 319495) (lf 16040943823) (lf 319495) (lf 319495)) (node (lf 127005338443943) (lf 3408231) (lf 127005338443943) (lf 127005338443943)) (lf 869299194305052832) (lf 68725718605909)) (node (node (lf 801725406134829203) (lf 208915598770268) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 3154468903) (lf 12483338298) (lf 3154468903) (lf 3154468903)) (lf 44535120453701) (lf 1585320401457250336)) (node (node (lf 102815008792731) (lf 3350935) (lf 102815008792731) (lf 102815008792731)) (node (lf 319511) (lf 12885426193) (lf 319511) (lf 319511)) (lf 14027432133) (lf 1062977070778040484)) (node (node (lf 123708011454623) (lf 3359035) (lf 123708011454623) (lf 123708011454623)) (node (lf 68723570810925) (lf 119859250413626) (lf 68723570810925) (lf 68723570810925)) (lf 120960776315028) (lf 59930565173323))) (node (node (node (lf 630813) (lf 17248936173) (lf 630813) (lf 630813)) (node (lf 1044928033423917192) (lf 3342701) (lf 1044928033423917192) (lf 1044928033423917192)) (lf 13624713411) (lf 139103053766869)) (node (node (lf 117108525670547) (lf 210015244632158) (lf 117108525670547) (lf 117108525670547)) (node (lf 1450033) (lf 15704563818) (lf 1450033) (lf 1450033)) (lf 119311039013061) (lf 9445746397716005191888)) (node (node (lf 6241361947) (lf 3162383) (lf 6241361947) (lf 6241361947)) (node (lf 3557105689) (lf 16643981329) (lf 3557105689) (lf 3557105689)) (lf 7449731143) (lf 131407143526567)) (node (node (lf 3422904355) (lf 3195205) (lf 3422904355) (lf 3422904355)) (node (lf 139101174472861) (lf 138551351017536) (lf 139101174472861) (lf 139101174472861)) (lf 135254427353238) (lf 131407411962027))) (node (node (node (lf 9961593105864873607174) (lf 1153052362330144976) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 129205167038635) (lf 3473785) (lf 129205167038635) (lf 129205167038635)) (lf 112713432342723) (lf 9298167940976408625308)) (node (node (lf 10671546515) (lf 1153061708850118846) (lf 10671546515) (lf 10671546515)) (node (lf 3557187619) (lf 12482723847) (lf 3557187619) (lf 3557187619)) (lf 58829979639883) (lf 15504023779)) (node (node (lf 8117414157133615939732) (lf 3244315) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 11584834534455804051482) (lf 128653061865496) (lf 11584834534455804051482) (lf 11584834534455804051482)) (lf 12396576851988690042896) (lf 57731273269289)) (node (node (lf 29140078370853) (lf 3244369) (lf 29140078370853) (lf 29140078370853)) (node (lf 4228341791) (lf 136353669906516) (lf 4228341791) (lf 4228341791)) (lf 119311307448473) (lf 13429720636300764741676)))) (node (node (node (node (lf 1089541) (lf 1957999) (lf 1089541) (lf 1089541)) (node (lf 8412526040113757855876) (lf 3375457) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 35738356260897) (lf 139653278580836) (lf 35738356260897) (lf 35738356260897)) (lf 122610245001371)) (node (node (lf 1204243) (lf 2039929) (lf 1204243) (lf 1204243)) (node (lf 11879686315) (lf 1089543) (lf 11879686315) (lf 11879686315)) (lf 12027736546106338197510) (lf 17114587355)) (node (node (lf 972861642219094152) (lf 17249018081) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 33538661720085) (lf 16912449543) (lf 33538661720085) (lf 33538661720085)) (lf 5167996997) (lf 13134550210374361710628)) (node (node (lf 8191210140627843104918) (lf 3178801) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 35738222026805) (lf 116560312827956) (lf 35738222026805) (lf 35738222026805)) (lf 46734814781461) (lf 136904835899593))) (node (node (node (lf 1368199) (lf 16040911023) (lf 1368199) (lf 1368199)) (node (lf 1035923583082487942) (lf 3539303) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 1153027620231053472) (lf 68725987057749)) (node (node (lf 29139004465171) (lf 1711436585126035516) (lf 29139004465171) (lf 29139004465171)) (node (lf 7449600047) (lf 13422862408) (lf 7449600047) (lf 7449600047)) (lf 57729796874309) (lf 141302345490653)) (node (node (lf 120409073885339) (lf 3514795) (lf 120409073885339) (lf 120409073885339)) (node (lf 434217) (lf 14227767313) (lf 434217) (lf 434217)) (lf 15906480325) (lf 1892455)) (node (node (lf 123708011454617) (lf 3506491) (lf 123708011454617) (lf 123708011454617)) (node (lf 106115557187757) (lf 128655343566906) (lf 106115557187757) (lf 106115557187757)) (lf 14967054535) (lf 61030076801067))) (node (node (node (lf 1679505) (lf 16040927409) (lf 1679505) (lf 1679505)) (node (lf 58827026571307) (lf 3482023) (lf 58827026571307) (lf 58827026571307)) (lf 15235375299) (lf 123709890928845)) (node (node (lf 117110136316053) (lf 1720444884026638398) (lf 117110136316053) (lf 117110136316053)) (node (lf 11879702701) (lf 16912523388) (lf 11879702701) (lf 11879702701)) (lf 128106595131529) (lf 9445746397715736690848)) (node (node (lf 6241361941) (lf 3293455) (lf 6241361941) (lf 6241361941)) (node (lf 8120705065) (lf 17046683665) (lf 8120705065) (lf 8120705065)) (lf 14966989007) (lf 9076870068535266394310)) (node (node (lf 11476967587) (lf 3227975) (lf 11476967587) (lf 11476967587)) (node (lf 9298023808194401697964) (lf 123158724870216) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 16711885013) (lf 1071986469458690218))) (node (node (node (lf 1302663) (lf 1153052362061512880) (lf 1302663) (lf 1302663)) (node (lf 129205167022243) (lf 3375485) (lf 129205167022243) (lf 129205167022243)) (lf 125907840311491) (lf 53332690034719)) (node (node (lf 2214797335) (lf 141304359002361) (lf 2214797335) (lf 2214797335)) (node (lf 417811) (lf 13422362631) (lf 417811) (lf 417811)) (lf 12175328519692063703115) (lf 15772475619)) (node (node (lf 4228128799) (lf 3277089) (lf 4228128799) (lf 4228128799)) (node (lf 105016045559987) (lf 98967321215016) (lf 105016045559987) (lf 105016045559987)) (lf 14027448521) (lf 66527500509225)) (node (node (lf 88253503491431971867082756) (lf 3195219) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 8523341871) (lf 125358956118106) (lf 8523341871) (lf 8523341871)) (lf 136904298930329) (lf 16980484331))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 130307900350637) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 99517413499043) (lf 3391829) (lf 99517413499043) (lf 99517413499043)) (node (lf 140200686117039) (lf 139652607492186) (lf 140200686117039) (lf 140200686117039)) (lf 51133398278171)) (node (node (lf 1695919) (lf 203416228479026) (lf 1695919) (lf 1695919)) (node (lf 1053944579064422562) (lf 3506557) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 125908377247941) (lf 12913153249393756454942)) (node (node (lf 84122774184073) (lf 141304358969569) (lf 84122774184073) (lf 84122774184073)) (node (lf 12148170899) (lf 14630838362) (lf 12148170899) (lf 12148170899)) (lf 129207314784459) (lf 8634112179769926238370)) (node (node (lf 6375858207) (lf 3522851) (lf 6375858207) (lf 6375858207)) (node (lf 103916399583387) (lf 119858042454056) (lf 103916399583387) (lf 103916399583387)) (lf 15101206729) (lf 128108608659657))) (node (node (node (lf 1122437) (lf 69826438324271) (lf 1122437) (lf 1122437)) (node (lf 6912548903) (lf 3375461) (lf 6912548903) (lf 6912548903)) (node (lf 141300197744829) (lf 136355146301546) (lf 141300197744829) (lf 141300197744829)) (lf 122060489179290)) (node (node (lf 5570256915) (lf 1153058410315186392) (lf 5570256915) (lf 5570256915)) (node (lf 12685025453) (lf 10200743941) (lf 12685025453) (lf 12685025453)) (lf 15503794375) (lf 17114587295)) (node (node (lf 32437539397651) (lf 3162371) (lf 32437539397651) (lf 32437539397651)) (node (lf 103915996881045) (lf 10201735192) (lf 103915996881045) (lf 103915996881045)) (lf 6241755205) (lf 130307497681093)) (node (node (lf 53330676293661) (lf 3522869) (lf 53330676293661) (lf 53330676293661)) (node (lf 33539064504349) (lf 128654940913716) (lf 33539064504349) (lf 33539064504349)) (lf 1531274456545656852) (lf 15638012073))) (node (node (node (lf 6198790635083801870468) (lf 131407411994799) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 92919941079177) (lf 3441003) (lf 92919941079177) (lf 92919941079177)) (lf 5570601027) (lf 68725718556701)) (node (node (lf 46732801187861) (lf 140754468831420) (lf 46732801187861) (lf 46732801187861)) (node (lf 11745452199) (lf 15033171973) (lf 11745452199) (lf 11745452199)) (lf 114912455614661) (lf 141302345490593)) (node (node (lf 837756402579759250) (lf 3227913) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 991297) (lf 15033573472) (lf 991297) (lf 991297)) (lf 5436465223) (lf 13208337187768711561254)) (node (node (lf 8265006124671490523280) (lf 3350935) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 139100906021045) (lf 116561118134336) (lf 139100906021045) (lf 139100906021045)) (lf 16577716423) (lf 131407546245347))) (node (node (node (lf 1679533) (lf 15906709713) (lf 1679533) (lf 1679533)) (node (lf 10994520702001000833058) (lf 3506547) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 46734412128323) (lf 139103053717709)) (node (node (lf 7822230220957885309060) (lf 141304358887615) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 11879686313) (lf 1187975) (lf 11879686313) (lf 11879686313)) (lf 8560226109437932765320) (lf 6778806339)) (node (node (lf 14832345243) (lf 3277077) (lf 14832345243) (lf 14832345243)) (node (lf 34638710399019) (lf 105563317338136) (lf 34638710399019) (lf 34638710399019)) (lf 14966972615) (lf 9076870067985174806694)) (node (node (lf 15235080355) (lf 3162443) (lf 15235080355) (lf 15235080355)) (node (lf 1564735) (lf 138551887888456) (lf 1564735) (lf 1564735)) (lf 16711885001) (lf 68726792478821)))) (node (node (node (node (lf 1204359) (lf 15906676941) (lf 1204359) (lf 1204359)) (node (lf 125905692598437) (lf 3359067) (lf 125905692598437) (lf 125905692598437)) (node (lf 864796144299262110) (lf 136354475212896) (lf 864796144299262110) (lf 864796144299262110)) (lf 12765570287955625000986)) (node (node (lf 270353) (lf 16510632114) (lf 270353) (lf 270353)) (node (lf 7315234859) (lf 3408255) (lf 7315234859) (lf 7315234859)) (lf 8412670172895966150788) (lf 123710025195679)) (node (node (lf 88520954912905) (lf 141304358772929) (lf 88520954912905) (lf 88520954912905)) (node (lf 1482805) (lf 15301927012) (lf 1482805) (lf 1482805)) (lf 129207314768067) (lf 59930162520101)) (node (node (lf 14966595743) (lf 3309861) (lf 14966595743) (lf 14966595743)) (node (lf 102816351084699) (lf 128654135607336) (lf 102816351084699) (lf 102816351084699)) (lf 5704933395) (lf 15638257833))) (node (node (node (lf 1105927) (lf 13503584176538449985582) (lf 1105927) (lf 1105927)) (node (lf 88859811084653856798556166) (lf 3506533) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 106115557105825) (lf 139654620758136) (lf 106115557105825) (lf 106115557105825)) (lf 68725987057755)) (node (node (lf 10403111059) (lf 140754200363224) (lf 10403111059) (lf 10403111059)) (node (lf 15906349229) (lf 12080021509) (lf 15906349229) (lf 15906349229)) (lf 15503843527) (lf 1585320401457348688)) (node (node (lf 10404224882845128286226) (lf 3227907) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 846776247694688404) (lf 12080783412) (lf 846776247694688404) (lf 846776247694688404)) (lf 13758980293) (lf 128108474179749)) (node (node (lf 123705863954589) (lf 3522871) (lf 123705863954589) (lf 123705863954589)) (node (lf 68723839311925) (lf 105565599039546) (lf 68723839311925) (lf 68723839311925)) (lf 121510330671253) (lf 61030211084387))) (node (node (node (lf 368657) (lf 140203773452463) (lf 368657) (lf 368657)) (node (lf 792726454291169416) (lf 3195245) (lf 792726454291169416) (lf 792726454291169416)) (lf 6644392003) (lf 139103322218715)) (node (node (lf 99516071190675) (lf 1153060608667254972) (lf 99516071190675) (lf 99516071190675)) (node (lf 16040452263) (lf 15435874309) (lf 16040452263) (lf 16040452263)) (lf 119311039013063) (lf 123709890896033)) (node (node (lf 2214830107) (lf 3260685) (lf 2214830107) (lf 2214830107)) (node (lf 4362510377) (lf 15436226662) (lf 4362510377) (lf 4362510377)) (lf 6375989323) (lf 128108608643239)) (node (node (lf 3422855203) (lf 3359043) (lf 3422855203) (lf 3422855203)) (node (lf 106115557138589) (lf 126456722931776) (lf 106115557138589) (lf 106115557138589)) (lf 135254830153926) (lf 130307900334251))) (node (node (node (lf 647185) (lf 17248886993) (lf 647185) (lf 647185)) (node (lf 129204361732267) (lf 3408249) (lf 129204361732267) (lf 129204361732267)) (lf 55531042054213) (lf 9298167940976811344028)) (node (node (lf 87421443301523) (lf 140204310257855) (lf 87421443301523) (lf 87421443301523)) (node (lf 1466419) (lf 11275395112) (lf 1466419) (lf 1466419)) (lf 1663051) (lf 6913024035)) (node (node (lf 12684861589) (lf 3424537) (lf 12684861589) (lf 12684861589)) (node (lf 32439015923739) (lf 123155503644696) (lf 32439015923739) (lf 32439015923739)) (lf 1712209) (lf 57731273498665)) (node (node (lf 1351717) (lf 3342667) (lf 1351717) (lf 1351717)) (node (lf 69823350956079) (lf 125358553464916) (lf 69823350956079) (lf 69823350956079)) (lf 136904298930389) (lf 68726792478765)))) (node (node (node (node (lf 1597587) (lf 139104127590605) (lf 1597587) (lf 1597587)) (node (lf 8412490009117514285188) (lf 3277149) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1144019871287591070) (lf 128658162139236) (lf 1144019871287591070) (lf 1144019871287591070)) (lf 122610379350219)) (node (node (lf 1319057) (lf 17114783975) (lf 1319057) (lf 1319057)) (node (lf 7315234853) (lf 3539327) (lf 7315234853) (lf 7315234853)) (lf 56629748359235) (lf 140202833862863)) (node (node (lf 720660063086346376) (lf 17249050849) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 29140480991253) (lf 15704580202) (lf 29140480991253) (lf 29140480991253)) (lf 1053962173398212802) (lf 59930162274341)) (node (node (lf 12819095703) (lf 3244331) (lf 12819095703) (lf 12819095703)) (node (lf 846779546229620890) (lf 102266661453876) (lf 846779546229620890) (lf 846779546229620890)) (lf 1744981) (lf 16712016101))) (node (node (node (lf 581639) (lf 16040943791) (lf 581639) (lf 581639)) (node (lf 127005338427555) (lf 3424615) (lf 127005338427555) (lf 127005338427555)) (lf 1153027620231151792) (lf 51133398294557)) (node (node (lf 1220629) (lf 208915598770236) (lf 1220629) (lf 1220629)) (node (lf 4228243499) (lf 12885426181) (lf 4228243499) (lf 4228243499)) (lf 57729259987013) (lf 1585320401323032608)) (node (node (lf 120407194837147) (lf 3416479) (lf 120407194837147) (lf 120407194837147)) (node (lf 4228276263) (lf 12886089792) (lf 4228276263) (lf 4228276263)) (lf 14832771277) (lf 1044961022799544484)) (node (node (lf 106113677893785) (lf 3391803) (lf 106113677893785) (lf 106113677893785)) (node (lf 68723570810909) (lf 123157785346106) (lf 68723570810909) (lf 68723570810909)) (lf 118761551593620) (lf 59930565173291))) (node (node (node (lf 9887797121271134814212) (lf 16040960209) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 1044931881915957384) (lf 3162479) (lf 1044931881915957384) (lf 1044931881915957384)) (lf 15235326147) (lf 121510733455517)) (node (node (lf 117110136283283) (lf 210015244632126) (lf 117110136283283) (lf 117110136283283)) (node (lf 26941189365801) (lf 16643981317) (lf 26941189365801) (lf 26941189365801)) (lf 128107132035269) (lf 8302034753247350751392)) (node (node (lf 2214830101) (lf 3211535) (lf 2214830101) (lf 2214830101)) (node (lf 8120606761) (lf 16644186232) (lf 8120606761) (lf 8120606761)) (lf 7449862223) (lf 135805726941351)) (node (node (lf 6644129827) (lf 3342661) (lf 6644129827) (lf 6644129827)) (node (lf 139100905971885) (lf 139650862661696) (lf 139100905971885) (lf 139100905971885)) (lf 135254830006422) (lf 131407411765419))) (node (node (node (lf 1302673) (lf 1153052362330144944) (lf 1302673) (lf 1302673)) (node (lf 102816082649251) (lf 3506553) (lf 102816082649251) (lf 102816082649251)) (lf 117111478853827) (lf 1826911)) (node (node (lf 711652314142883974) (lf 1153061708849987774) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 3557187603) (lf 12483354682) (lf 3557187603) (lf 3557187603)) (lf 58829979607107) (lf 15772459235)) (node (node (lf 1302559) (lf 3277083) (lf 1302559) (lf 1302559)) (node (lf 11584834534455803985946) (lf 136349643374616) (lf 11584834534455803985946) (lf 11584834534455803985946)) (lf 12396644407632502292496) (lf 66527500738633)) (node (node (lf 55528357437477) (lf 3260753) (lf 55528357437477) (lf 55528357437477)) (node (lf 8523341883) (lf 138552693194836) (lf 8523341883) (lf 8523341883)) (lf 136903762026649) (lf 13429788191944845393964)))) (node (node (node (node (lf 73733) (lf 69826438324327) (lf 73733) (lf 73733)) (node (lf 1368103) (lf 3408225) (lf 1368103) (lf 1368103)) (node (lf 4362575905) (lf 128658296356966) (lf 4362575905) (lf 4362575905)) (lf 122060556427466)) (node (node (lf 1812111379) (lf 25233924200) (lf 1812111379) (lf 1812111379)) (node (lf 11611234469) (lf 1106053) (lf 11611234469) (lf 11611234469)) (lf 13490512067) (lf 14967070879)) (node (node (lf 972865490711134344) (lf 17249018049) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 11363464594523139899412) (lf 16912539772) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 6241755211) (lf 13134568224772871192612)) (node (node (lf 1318945) (lf 3211569) (lf 1318945) (lf 1318945)) (node (lf 35738222026797) (lf 119858847760436) (lf 35738222026797) (lf 35738222026797)) (lf 1531274456545771588) (lf 136904835899561))) (node (node (node (lf 1630343) (lf 17114718415) (lf 1630343) (lf 1630343)) (node (lf 1035923583015338118) (lf 3178857) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 1153027620096835744) (lf 53332555767837)) (node (node (lf 46731190509587) (lf 141304224653533) (lf 46731190509587) (lf 46731190509587)) (node (lf 11879702699) (lf 14227767301) (lf 11879702699) (lf 11879702699)) (lf 12101532530700077023300) (lf 123710025179345)) (node (node (lf 102815008776339) (lf 3547567) (lf 102815008776339) (lf 102815008776339)) (node (lf 434201) (lf 14228267092) (lf 434201) (lf 434201)) (lf 15906611405) (lf 61029942616103)) (node (node (lf 7084274890716363292816) (lf 3522875) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 106115557187741) (lf 136351925076026) (lf 106115557187741) (lf 106115557187741)) (lf 16577716441) (lf 13355938164705535475786))) (node (node (node (lf 1286277) (lf 17248936145) (lf 1286277) (lf 1286277)) (node (lf 58827831877675) (lf 3359091) (lf 58827831877675) (lf 58827831877675)) (lf 1017924579749298371) (lf 139103322218709)) (node (node (lf 117110136348821) (lf 1720444884026638398) (lf 117110136348821) (lf 117110136348821)) (node (lf 106114751783081) (lf 17046683653) (lf 106114751783081) (lf 106114751783081)) (lf 128107668971721) (lf 9445746396616225063072)) (node (node (lf 6241624093) (lf 3326223) (lf 6241624093) (lf 6241624093)) (node (lf 8120705049) (lf 17046839422) (lf 8120705049) (lf 8120705049)) (lf 16040730831) (lf 9076870068535266394278)) (node (node (lf 12013838499) (lf 3342663) (lf 12013838499) (lf 12013838499)) (node (lf 9298023808194401697948) (lf 125357748158536) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 14564368537) (lf 1071986469458493610))) (node (node (node (lf 1433735) (lf 1153051262549885104) (lf 1433735) (lf 1433735)) (node (lf 837765199746654370) (lf 3391869) (lf 837765199746654370) (lf 837765199746654370)) (lf 125908377182403) (lf 69825498701903)) (node (node (lf 18143619751945) (lf 17249067261) (lf 18143619751945) (lf 18143619751945)) (node (lf 3959840803) (lf 13422878792) (lf 3959840803) (lf 3959840803)) (lf 120410416455883) (lf 15504007363)) (node (node (lf 6375612447) (lf 3359011) (lf 6375612447) (lf 6375612447)) (node (lf 105016045559979) (lf 102265856147496) (lf 105016045559979) (lf 105016045559979)) (lf 15101206735) (lf 13282196222757367775272)) (node (node (lf 88255274378863047984037892) (lf 3227987) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8523341855) (lf 126458467762266) (lf 8523341855) (lf 8523341855)) (lf 136903761928345) (lf 15906726093))))))
set_option maxRecDepth 524288 in
private def p2458782 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x167a71ec075105a257450c8a5a9c77097c132860f0c1a04a409684f709e231624f3ca7913cd0f7e22a852f091d0f761ef806307b934ee48c8e391a06204c69d4e399192231c3348d8a9c6f1b8c3728c211062309a71ac8b914fa38ce4a08a8b189d36362c28d8c9c6302c407b4d0387aa340a717c5390a6a1cca716c83d046e1d7a714ce291c57198c40b88c49c53352446288c70cca340a713cc8f0a21376e2578dda9c4b14fc03486651035388e29d84889c43226c00c84ad0eba1d8c41e82389c3f14ec2474e1d907a21f270dc09701362d1c2f186dc9c3320e45a74e17807600fc2eb4e1580b6017404d881b10fd384e5f4877b18393836704881710323832708c6f50e6d383e70488151026383663680691c170f544644e09918a231c1e98c6c9c0f17745fc4e059c062f843bd8b8c9c071db43b78b82899f174c26785d69c03062c0cb843a98db196c6364dff907e15f443e4dfd837a047a6fdc5fb0db937e61e8832a9bef177c2ea4df58d221b52651c83d194537ce6648abe9adb05b429f8d6c9be30bac21b4def88f21cda6f6cc83113d37ae17282589bd329bc44f4de7846209526f2c1db0651378e5488de19aca227a6efca5d13c53776679889e9bb720ec3ae4dd98fca1cca6ebc4850b75375656987e71595374e67d8a6e9ba30aac0344dcf87da235a66accd50e85373631e88d91b9722d46e4ccf114f9371e4198c969b8b2a0c45a4dc387da23626e0ccb9144d36fe3b4878b0f2e36f65678cdf159536ee4448db984221e6c39a4db7902a0f5c4634db58dee223a6d9c2110f361bdc3fd87349aeb15246ba4db1804a00846a34daf860636b61dd832892bf0bac21a493580ea24d44af4dab87520dd26d4c88d0fb9369e0a286269b4b0bc45574da388a612c26d0c82911a9367e33b88d89b3b0f1c4664d9b828a0e626ccc80f00d1365e1e888c89b2b1fec43c4d9399e2289a67fccff1969337e012802319bd364624287329b1f204c43f4d8d901e21fa6c5c8131ad9335666a8a3a9b1330fc5044d878dc61d0a6c2c6e30e8d360e352884d11e53606253875c9aff1ac46bec8d51af733c450e4d0791ea341c47b4d79859a0222637cc6f151535de33f86b51aeb152c46a49a39502268a6b9c6890ba535c63d288a89adf2a045144d6d902a01a26b5c8951959334666888d69ad31e8c4534d67903e1d2a6b2c93914e125c653c89709ac71ea44564d618336105a6afc8d90aae235a6aec69d0c41356e34988f69ab30c0c1c94d5780ea04c44ab897394f625ca6aaca8b11b1354e41f857f10f5354624380689a9f0e8c45c4d4d8d3614343134d4b88f616c26a4c81900d1347644c8d1c9a8f18f42d34d459212350e44a8d418f2622a269fc67711a934f641c88f49a77199c4624d3985d610f269bc8b91a6b29bc699ca8114fd34c649b8a7f117134be44a85e31242229a696c5dd115934ae2ee88aa9a3722542f18d1a999300940108cc89a531e2c4534d278bce229a67cc7a519f134962028c509a471e944564d21926e28d268fc67b11b134762ec8d1b8d26174a68cc69f0bad345e1e388c69a2b0bac21f4d13903a1d7a688c50f0c4d343e32586209a1b255c4158074934f24fc4d34d0b8bc632fa684c3cb1199341e353884101113416406887e9a070f4c034493d927a2832680c915115533fe2d18cfd945a297450549e193c233ee5408a0699f322546674cf78bc633d644a8cbe99e7235c5368cf1951a2a2a677c2eb04a133b63a18ceb997229b2674c88d0651339e34e85d699cb18bc45c4ce385d6095a670c4990e85337e371871c936b25044da4cdd9206231266dc4a7198d33662498cc699af12142764cd58982279649e89e499a7200c4634cd194e62a42667c91f11513336253876293bb29ac4ee4ccb8dd6221a664c58b0b45331e2ed85d4998b20e443e4cc387a210fa660c5e30f1632fe48e88a6997b0f444634cbb9136129c2f385d499732a345194cb78a7601a265ac46f0e3932ce371871a99630f340344caf8b16221a647c531191d32b62ee85d299571cdc39a853d102201a2654c7370e6a14f42444c998ad23262653c84f0ad20222652c27d0fc5328e41d8088994320c43f14c9f9126223a64ec6e50fce1efa64dca7d14872a345214c9985a2022264bc891120a23ca64ac7010035324e09e81450286324c00d827104ee01a427f8088992704f40a185030a1201a4136808899231b943e24c8f8a662312646c3850c41322e1368394991310342058088990f20fc642c8ff11e5320e5148a8114dd28e652e8a38990308ac1168c45988a001a63fc0b70b4131f644c840d0d4e23ea63dc1450c4131e649d8a2c98ef11bc2cf4c758a7e1f6a639c8970dfa223a638c8890fb531be4a08a0498db19640344c6b87962022634c3090616006a633c7dd0fc60abc299806898cb17a42ea4c6392ae24b602b892d1295249e493800698c31c0c28787e098bf1f8c62ec7030e0a006a62dc0c718b3001c02b892714f225224d4ca8d1351315e4aa8a7913e12026405880900d131562868c538d42187a628c30307760e4a627c3f711ad31361d788b69897129c2e74c4988de2f72623c50908bd311603a892b14f6255a621c95700e9310645a8c3f92722a0a61ec45708aa1f6a61dc0dd0b6d30e606e832c986f084439b4c35865230ce1a083471731) (ReplayFast.packedGroup 6 0x20744188b4f1de22cdc46a8a8b1282289c536889f16ae1e8c3d28797118e2cec5958b4b07a211bc3718b2f1e0307e438e4ef18132026c3fe887b103a3be43148f0112822a2c77847d58faa0e62780c769143a29b444f8b57112a1ac40d48eff964e3bf62f588aa9df729b444f4d559df21da43fe807900b6230442c89110fbe1f6c5ab81eb111a227c13f8a6d072625041f38d549df31ff404d8099012a3bd440e883110fe2d3c488891916ae2cdc7788a8b128229b444f8e9f0ee60d4c5a58b2b165e3bde10882589de30fb446e4a0796a62d7c3148ae31542022c68288d511b2207415e8825103e2d3c72f8b571de229bc53889371272281c5148a210d6205f403a89551252252477a87690f061e345a58b3b0dca39f42378cb51ca6169c14b815700ad3bd604d809910fa22fc43c4e5f81360264488878b10f9341604d809915162a3c4a08937144e29b47788b571222397c5a587971a09397e3d6809b013201ec03c86e51cbe1da43d1878b167621442378ef310f5397e37288950f5a391c4538e5f1ce21c7a778c89f0ed23bd45a587770ed62cec5a784a71de13bd604d8099101a21fc48c8e649de71f9438c4ef18136025444f8769069a13ac2f48b269ddf026c04a8eed894e1e442f384ea9dd7179c4564ee983521ac276ac7690f3a1ea45a58b2b0dc63a8a35cc6b90d7a3b54773cb571dcb22544554ee3844e221c3a28d219a4229824d6ca7313593b865488edf94e628da694c8951a513b7654a893d0b3d3b5676a8edb86822cba76cc7fd10a13b5e37e87da9dab1af47698099012e0d1c6618b369da7017402c86750d1219ca52fc94114be221a768c015002e1c1a767c7eb00ad32565738aa50dfe3252766c87d10fe20e44068b4f0ed62d2a765c39b11713b261dd84189d8f13b459d4ec5878e103a761c09b013220cc3fe887a9d83207443c4ebf903a1d0a75ec81d11a93aee32a861e9c8f1f9c723891116b5039e0738b270bd62d5c5a98e9901ce2c9c2ef8b3f0dca17a459d8eb78eee37b465a4e8787a22cda073c0b71d0e039c5ad834d16ae2d4c3728e990bc62d1c2ee8e71167e1c7c31e8eb69cf32d4c37287091d721da43b58e789d7337b438d4eb19132223a721c09b012a1da43bd8e4281cf2d4c3728e9901ce3a1c75880b7119218a42d58b3f069a2d5c738871f1d6f33f42d34eb58c9e2322759ca6d12822a2c6e14e8796a61f9c5ad8e871d63244448c89cb16ad3abe28986269d230fac68f4e8781ce1f945a987e7118e2d6a49dc8ff118d039e5a980e716ae24ec3f38b5b1d223a1a673c89919cd3ab647f88c49d0f039c7438b569277039c5ab8e9912763a1e1ac8b2e92770e6c5a986e5064e24ec38d8a2b12722a0c7438e9187a2272e1af8b369277026404a87690ef20c8e12c8b2a81cf03e405b8e9916a61b9403d805d00b22a9444a85dd1ce22cfc07380e30646005400b80ab0a26272c38f8a2d1276282c2d185a70b1618a474849cb8e122d4c04d80990fca1f9c5ad891110fe1e2c383888e927f24fc4e54eab90a221f2753c22716553a8640f87429d333a645ab8ea703de3a845958343166d3aa62f18b469d4f3a645ab81ef1d422cac0fc8b2f1b5e3a9c3b48ea89d4f07bc74c8b571d422cac0fc8b2f1b5e3a9c754c91f0132025c03c8077115210f444884189d4f07bc74c8b571d422cac0fc8b2f0e12026404b805d00b6229421f83d110361e2c74c8b57114a2cac72f8937146a2d4c372809b01322d3c43d8ea5903a3a8e11387449d43026404a87a504b130fe61f8a2a9d33397c49b8a6f1d313a7e3b5889e9d3b1da444f4e9b903e1d1274cc1ef013202541a58b2b113e3a5e3b482589d2b11b438c4e938cee187a743ce8716a53a463128b429d1f245c4624e8d8c7a22d2745c917119d3a2648c88ce9d0f2d6c742c7e7116d39de11387469cbf397c5958e7706962d5a741c63f1d0316342c78c589cff0c14183801a9cfb1b943f484710e3139de72f8b2b03e207dc5148a0716a61b9473885e70bd6177459d8b27167e1dec38c87e50fce1fa45ad8e730c52169c2cf858d1ced39ee3c589111151391e04d80991c8d39e67338b4e9cef2b8c550808b0176030c62c4e759122223a739c911118939c62f385dd167611bc59f492b94f624aa737c09b012a1e5425384e69cdb069c631cc6300e9397e0f78e5f169e026404a878f04b1399e04d809900ba016c41c8cc51cc7206c43c4e5f83de2d4c7318e671cbd39ae3e287c10a4213e2734c81f1b9d399e53f86e5013202541278259043e229442c8b57113e29b44a08a330e8a207c5af88ff121a242c44c8b5b166e2d1c3f388b50c5e22dc3148b4307360ebc1d1869d0c422cbc59988fb07160ca272fcb53013602647318e5f0fca1f9c43f8b5b0f4a2d5c4638341165e0f44732c347166d398e3b5876d16ae39862f38b3a9cbf1cf451481ef16a61b9404c80950e32397c59d846f167e17745ab824f00f22b9c11f8341069a07945978c39164d397e04c80950f4e0962662c09b013223fc6624e5d87222cca72dc94900ad396633b88de9c9f19dc33d8e4e988331045384e57880a10ea72ac0c50b41394e3bb846f0e3139462378ded0e31393e30f8b429c9b248c59b49279252249a725c3e71c930e6c21d4e478fca21fa722c3af1171390e2738b3a9c8311bc71fc71919fa)) (q (ReplayFast.packedGroup 6 0x3b9e7c28a929dab39347734cd799ae39345ab805900ba17742f1867499af39345ab889500b601647898b2f19ae3c741f18ed516be0cec59b890911553b5604c809700f201dc46884191da93c765458e4d16ae1ae444a85cf0132025c5528ae718d21164313838507163b5621a833b166d335e3148e4d16ae2d6c35c88950ba63d8c78985cf0136026403c805b154a2b9c03d805d1f2a03c44478c9518ba116c5a784b116a6335c5a5881b0fce22d45418a731daa21443d188789dab39345ab88950d723c744538f49103a3b527cbc91f1a513e565978f91867e2c9a789cf631c9a2d5c7898b27112a3e447c9c91f11553e461a28b369f1f1f643134f638d7239345ab809b012e016402e8f630ce93c06371876f1e01393679a8e4c9e73176c79c4f7d80f2016c5528ae71ef9393672686b90136025c02c805d1e120d3433a8b270bca1b727c6c09b01321f9443d887f10621e0c5a987e716953e2e0ac86b09f131bac40f8ea29c9b016402e8f09068e393433a4f8781ae0caa79ac099012e0d1c1a08b371e6a2cba4d7c9cd135d39de1138e769deb2a2c35c807900b62a94573807b00ba12b477a888f18d23ddc31385130ffa20c43ee81e904fd3bd63a687531de93e1651c87429f0703dc7c0c017015e3aba7aec76b0ee22d2c59d85db1eb93dfe3ec83989efb07ac62e82809ef70fb459b4f798d723c7447b4f7780ee01647bac0b3028d3dce44d8017095a03dc2eb4f57903a1f7270dc0af07252a2e35c809b012e016402e8e1b151619b47ab86729e73226c6254f2b91fe20e479c4a8b95163caa7b7c4b1002e006422d830d861a223a7b2cde311a93b6604d8099103a207c43d87fd16a52a2e70d8f6f15163be45af4ed5946e3b52545cf650cbe2d1c5a1867b11a23dbc5458b4b1c363dcc6948b4f0dc623545488a73146e3d6c04d809900f201ec77a8ed910fd3d6e3b487a51eb53dce04d8099103a21ec72f87fd1ee32d3c40f8b529edf24447b24f6d9dc223527b2ce1b1ec93c5e491891d1e2d3dae04d80990fca1f9c43c883116a53da6119875e9517386c5458f6580b2017433886730d723d947954f5d8ed21dc47ae4f67873634da4f1ca5d13c613027b2c09b012e3d8e48e86dc9ec3207446b4f5f860636d266bc79d19ad3d7666b8b3a9e5f1c944474a8b95163d545ab8f2f1dea1e6c48c8f2d16553cbe5458f2e99af026c04a8cd69e5f026c04c8f2e9eb73a9c3a24f59913e374c2cf4f519132173a545c81d1c362d0c35c809b012e016402e880d151620cc41886f716be2d3c7aa8b571eae2d1c7a8866c9b231e646c84f57922e1b727aac80d013602644888f538f2e21fa7a8c67b11aa2a445398a71113e1da43b88733090a2cea545c80d103a386c5a1809b0132025c04a805900ba18a47a886f50f0620e4399887f16be246448b8b37168e19b433d85af11aa2a2c5468a1d0d6206a40908b269ea3203404d809900f201ec42888ff10fe1e5c3cd8b5716563d441ab8b2e9ea3203404d809911fe21fc3cb8b570f362cac49d83d11e5b0d7459b4e1b8d723cb435586cb1c36179479d8b569d8b0f447624f4f8dea08443c487369e9b11842cf4f4b87d6235a7a4c89911e5330e04c809719853d1e3cc887e9e8b1b9438d495992b201d279ec7691e793d0e620889e99db33b444f4f419a6a227a79fc7830e653cf643e87711c313cee1a68b269e5b016402e8f2d0cd93ce644b88f29e6f203449d4ecd813602643b48ecc9e6b24646614f33903a21ea798ce31111d35ee6bd86b09e5f203443d4f2d8bba3cae7848b569e53226447b4f278d6e3c965128a229e4701dc57380dd01ae03da78ccf19169d3c8619d8b2e9e3f005c0a28eae9e3b241478dcb57121a399264dcc9b0f813c6637a8b4a9e2f2cdc78ac34716ad3c4e04b80950bee3c12788c099012e10d4474843e9e1f0ea445c48eb91d61f6a786c7db111a0e4a785c771113d39de3d38b2a9a572d4c419887a925320e44198b4f0dd62d4a35cc6b912523c2c5ab8a33912a34aa4a0c6e31ced24a64948a330cee18a403d80770d7a1aa430c8f0b16ae2d6c48f8b5f00f201dc59b84171b862a2c4a08a7d11720e6c1d783a3165e35645994f0b8d723c2604b809506820d345978b271e0f177c782c0dd02413c0e6e488b89d9f2074763c8b51d7f372446a4e79813602543b487771d8d355635888b91a66287a519c6b900f601dc32a865f0d51252637587429273124c75f493781ae0cba494c05900ba1a4c34e86710d722d1c44c86770c52026c04c88ff1d8639e443f887b103a20e46aa8b4f16a62cdc4948d2b16ad24a6375876915c62a84045889f14da29bc5388941126e24e45198a2914421d143a186af0d62151c0d381a3044e08b459580750f4e1e6c4aa8b3b169624a425a857312923b3c38c4e798d72016402e86930d3a19c447f8ec30fca20345a58f0316ae39e404b80951aaa2cdc1af8b27024203746194e799d3239e2781c05900ba1a4c34e867111fe1ae42ee8ef9913222aa778ced1111d3b4e0fc8cb29aab017434e80590d2619c447f809b0132025c6aa887b118610fa6aac69d00b20174349867111fe026404b88f10879281e536894114663a8a35cc05d00b21ae4349869d0cd91ae67698b3f0cee017402c8b5f0d722d1c33686170c32281c77c87690ffa026c04c8d5510f6) (ReplayFast.packedGroup 6 0x190c7c588b89d8b1d24668ccd1146d3906334866700d138fe331866500d134a6032806707b5341e196832902de038a661cbbd07462f42654cca9191300b439b49e18a721622461c6e31c81108e482889519863e8c69484231186278403e807f153e2bcc6b88c891d8a232449d8e390fca1ff440a8d8b02e2203454f8011161e085c19782ef1f6532264f0842315e622544828d7115de23d478e885312760f441a18afa93c322547da8cc3120a341c44a8fb5120a3e8c66189e110820b0c7a486931f3e1e946444d1b8b1638fa644ccc3112a3ed46448d1b1f322dfa68dc90519863e8c44a8fb51a52108c46189e110820b0c2038f490d263e7c7bd8f8110f6227417c8f991a3539fe53088869a371ff43f28aad1a36362c71c81731cfd3e664f08407120a22541a18349115617ac5b34f95896a1aba7bdc7971ef32f341a18b8a93c3330c44a8fb513c2022278ec9051c2f22544544d21912a35c266ac2050e6932be48288a893c3241444a86a711e620740cb8cad1b8e10246618fb51912230c6948fa31e3a174c2eb85eb0926368c258845b111e0bbc7bd893b06423e9c45487690f4a32bc462862913c132be5e68b7106b62e2a4f0cf1313c233545c38b850e8634846574cd59c2e3de466a835b178d3de61ad8bc499ab11bc0208cd49c2f0d0c5b349e197e22ffc5f08b73171a162c23780410b3e27842604d1b9c0a3e52461c8951f6a330c482869d11ee23cc6e38e17108202240c981970c42189c2eb86591a35108e69488951f6a24147d18cc3061e108c34e88f711e6385c64488410112065c78e44239a52241444a84231ef2230c5878a0d8f2e22a2461c8951f6a330c4828d071a52108c7bc88951f6a24147d18cc319123e6c46185dd0bd6232449d8629101a30545fe8c1717722fbc5b8858b0dd60bcc0628a0d0b4134a644a8fb51986241441c8f2b1a521e2c47a86a70b7a1d946bcc03d1af1108e44a8fb5198624143fe8833127623d4211837f19121f7c0098e269ef322547da890519863e642ee88a71f5a3e6c3d283c11f723e947bc4f999e2622547da89051f46330c7cc87e5118a24ec31488c31f720bc47bc8aff160e2c0c2378fb78b16167c506ca0d195e28945334f99912a3ed44828fa319863e647db8fb99082102c47a4fb785e23ecc7bc4f99912a24146b88f989f6b1a946434fb39e262c4c57f8b0716063e0e3b68f829f630b84420887c9f333e6c2ee89051f46230c49d87fd0fca22547cc88391e561e2c47a85bd0eba1d943808faf807a0b3411c4f9985e238147cc4f9b920a3e8c461893b101a1ff43f288c90c52330c44a8d29114e1da43d288531e9223d434e86a50d4e3eb47cd808916262bfc5838aef162e2c3c58181f90dd6162c7d44f9b880e0bc47cc8f9a9f5b38e4014802d0b6d3eae2c58c769f372ee41798f9a9f4722542f38d689187108c420883f1066330c48288951f46230c34e865911ee385c0448193032e189c2eb8d1b88b2144a461cfa302e63e844828cc3084620fc42088c300ce0f4c7d2889501121a9c47b81971a3632b43364fa595f60d3c57748c39f46230c0b986291f42108c420883f106620e41878cc307b63e94353808900222a7c5898aff160e2bbc58b82151a0634ec3ba86eb0a762c0c2c58fa7161e07e47d4c46f19f93e9e3cb873a9f4b22544828cc3107e210447b840901120cf45774fa3912a24142118f7b1d593e8644a89051ae13e7615383da8847330c48288951e9223d434986a50d4e108c7ce88a70bce103c1618f9f90ee21f440985889f3b2414661889511ea3d2435286a708461a4c34e87690f161e5c3d187a51f02103c161887b0fca230c3fe8ed51f0a0bc47cdcf9906762f327ccc33d1f2b3c4c5c18b871f062e127c2c5dd0b693e0e2378caf0e3231e45324f8190ce162429b88c48847101c1e983d50846022454f8d8b00d22314790c53710f5330e48288950132026c5168ead1e423e0447a887d0f4a2cac661833d165d330e03c80771986103a7c0c905112a3dea790c905145a23241e083c71e422cda7bdc85311513de60448c891edf1a9c47b4f6396360222798c1970bad3c767b785d69e271b8c3728c1e92ab29e44aa4ef588aa144a6e0c7431b821c6276ac02902de362a743c029005a16e273fc16f07b216d42ee8ba894af29e452b4cfd8b3e33f438e4e71912224144534e4d8fce22d26cac7e5116934165528ae71cfd335e04d809910623652504ca73141132561c7888e944706a43588a23144a2a546e14a8b987e1c6a515ca73145528b635c807715ce39345ab88951daa17ac68285d71e621ae47268b571516341476a8ef50d722a2c66b8e4d16ae225468285d7192a2d3c44686e11daa179c59d85eb164e195459f8aa515ce18a462e86f701522d2c738876d145a32d40f7832d067e2cba516ca2d14ba282c2d380c5165e0d14743832a9deb22542eb85eb00ee2b9c03d805d1f05325603d805d192a1bf47c04d059c9a2d5c76a85e719ae2254573807b1a0a116c77a4d059c9a2d5c66b8a8b112a1ae45528ae7111e3c4c3138f7707160e3c63483851ef212b45a78d050ffa3182682cb5f1c9a2d5c5458cd70caa2cfc04c809716a6207c4888d0508763dec46b4f1399ae39345ab88951daa179c573807b08b23bd677a84b092df29cc4b74ed59c9a2d5c66b89111da9))) (q (q (ReplayFast.packedGroup 6 0x2b045148ddb05d6328c3c7887d0afa15fc2ad855d0eca1d7411986ff1a82006c2eb85cf01e21802665c4af0ecd29865408a611995376e5148ddb17da35c45fa900f86820d345ce8b6b07763f4e0de8d149f7f1ff44634f99878235b421f4ddb97e228a43d4840517f20f9c6ed8bf51f32235c538ca9114e629c47df902c9f8306dc21f4fbf9d3e2fd27cccbf505d62fc43d4840517f22c0c59f84010806022440e900f103e2fcc6f18c5f87ce2c0c56088d90cf6317a6edca291ae129fe2b5855d10f9291643b855f10fd28a63d4840517f22c0c59f8401080602241f38ac1084e3efc48f8ca31232248c3c78bf717da376c5f78a2911ae2a445478a73150229c453f8a451f321b8444686fd0e021bfc5f9801b0fce1f0445a825b0c5e0e5c0a28bea9f332fd43ae84a5113e3e645ec4ddb8f523efc3c78b03167e100420180890dea376a514c7a912322fdc4918bed1f7e1e3c59f8b030806247c5fa842d084e10ac20080891bb61ea42028bf90f1e2cfc581840319462cf455f8b0115821b8444686fd0e021bfc5f9801b104e1f9c7e98bd90eee227c5378a71150229cc5148a7f15221c6c80681ef12963f027e9c7a916062cfc2008403011215f443c9017072e02ac057832b1fea2e741ac8b6a9f7f247c5fa902d0f52247c5fa8bf1080a2fe45818b3f0802100c04483e715821dac4918bed113e29c45398a9111ae236440e881f0cf62fcc62fcbeb0a1a35341c6814518bd3eb65488c5d94e629c474f4a498a1a15b23d4c7a917b229245f8889b0f522f6462e8fad205e2fd27d6cfad0f522f645248d4117e13eb63d48bd918ba3e645f7891f20562fd27ccc7771f7d292662e8769167e2b043b8876d17ea2fbc175891f1f7610dc44483bf077a01a46cc8e2f10fd255e52e8a488f53255c1dd8b9d1f323eb43d48fd292af0bac7d68f9912ae10ec5818b3f194638040c7889b1fc7129c2eb4f999fc610cc218891f1f322fd27f1c923167e2c0c7d6895719460bac21a81b103163f8a7f6c3fd11ad3f6602281209f5b31743b48b3f15822fc481a8fd9077e0ef40348d2717ea1dac17585831f5a2fba7ecd0351be131a644d8dda92af0bac63483bd167e2b041df806912ae31743b490049b03226c6c047a991261ea2634c2eb086e255e1758c5d123e2fd44ab902f17b1255e48f8bf512ae31a24d2ca73134931a681a892318ba1da45818b3f15823fb41c88393086a3f646348161046a08cc43c901d202d40de44d888ea06b247c5fa8c5d17e21dac816503395022912818c1610871408e44b88f49fdb22344458feca01f20743b48bf1103e1dac43b8bf30ff62fba4abc4331f31252e809882500ea255c53d894b2046403a817c777205b2fbc815cfcd2029408e3f787ed00ad3f6612b80451fb22234445875e98d30bac2be843518d222341c98fd903120114044823504ad31a663482350ec2134412b4c6998d202244459022a05309b41694c698ebe1d747f984a5094231a2813c4830e75409640287db0a5e1cca7f4cfe914dd408e0c48392a04306541c9501f8b0a1b6a6b6c8c71ada232280ec7ff100201a280dc2750721317667c8bf518ba0bac21b83bb202925564aa8074a03314043ed501785460a026adc53b0e71324e44c8d5a98bb33e45fa890d17f2248c5f6891917ee227c5388a73152228845378a81148a29fc80b88d50cfe40541758b03167e0eec181895f1f9a3174628839117de0b2c0c48c930fce022441a8bf2a02f33e45fa890d17f2248c48c8bf7113e29c45398a91144229bc5408a4514fe207462e901586822e72809c64320230edc45c500f916e22d41db83b50c82015a806c3ff1f4b1a0446c4c5d97da0bac5818b3f15820eec181895f1f9a067c5f78d7719261f943f38bf31b523f64628827504fa09ec0d880891f4a1f6c62e900981560caa649c30307762fb45818b3d16022cfc56088b50c5219043178beb1fb231441c881b11926051412d861f0cee1a6c46c808907fa0ffc13d827700ea2fcc00d89570dca110453d87c313d213e2634c08918d240241c9495180ae28644a8500b91021c62804c13f0035401e3178bea8da71b4c43f500590ee14e443e42d585aa0962801c891115134fe69f85cea00306ec21d4fff8dc62fba495c92b000d36a66d483909ffb09ec1c849d593e629ec4ea4ffb8782231a7fcc0ab02c603927fbc1dd04353fd602281169fe707940f183909fe3223437b86fb05020e427f7c62f11693fb663484a10eb93fae1cd8fe9950229fc45b4fe7853e0e427f2c39506120a027f1c795094e10d47ec889b111a1d8c6ed85d7046a063c0444fe184561bbc3a24d27912a1ea63d48d269fbf207c46a4c578aea315c03a4fdd8cf63d927edc27d07213f661c98fc508693f5e18183909fab22547754fd386822fd27e8c89511593f3e23c87329f9b08446d74fcb869a2daa70dc30b1c353f2624f85ce9f8f1a7447d4fc5831205840e04fc399d6227a7e0cdaf17393efe48f8bf49f7b247c6b84fbb8f3e22a27dac50b08bd3ece491858710f93eb66cc887e9f4b1404285806900360efc09c83929f3f120c3994f9b87320e440b28c669f330d045ce8f8b877610d26ccc8111b31276653c89d8946f29cc51b87449f030be41fb8374995b187c1578165191e01a2209c197033632b2208c413010610427bdca831442) (ReplayFast.packedGroup 6 0x42464499090a12f04b462c50958bee22aa849ca5b105942463c888a6a11f024c04786b4a11b421433486671012340c46349f792ee27dc2ba508b9686004c0078011142942261798a00a10f224447b5073a0e604ba842c8c511920f54404508399e23882840ce2120ff2804547507d835624cc4be507b951e388283cc63b20ef11c42cf507589f624bc4f5507392e6310a838d07106ba0d4c5be507197020d5c5cc506f86960d045be506d84de1f7a835c5b708a61752834cc0f0c5e300a833c6a50d4e004a832c55d0ace13aa831d03b08b61752830c27d1f35417e5de8bd107d20dd282ec4d509b621e282dca69068e29e282ccd351d09415e06f83cf065541561a6834b16c1414e609862f180d414603d80770d51413e60e8779172941360c781c0a097366403484870e71412616582cf03d9411e11b8766a08b09f480e87dca08740743ed5041810e158c81fc7e3154609fa81ec78d0eb940ee01f803b0ba93a6e3758e9a9fef38847fb502fa05e40e661587e7183940d60ca8146a05f30ac7148c1c81cf039c5a550259e26403e3f387189fef370c5d74e7f94ca2904714c6e50e3132260158c889c430fdc46c4941983a2e544a08c24805300ac014832c96471c14182888e963f216443287da96371c0c4474b1789021392589c6ff0eb92c3e182888f03c20ca2585c32b06620c1410b404b812a012a583c343068a2d82581caff0ce216c257fc5b702e216c257dc307111d2b9635c865315c92bde14e87dc95bb00541838adc95e701940a34aef805600a41984aeb807e00f43b34ae78e722a7e0ee8a9e95cb185c32b8aa300d12b7606b8ad5865a0cac155821695a3143c22f4abd8be62a963ce88ac95471f6c15187e2953f0a7c10a4a9d83ee32ca54dc6ff1c412a3648d8e2894f728b4739401b9582006a53ccab914f529ce56e8a7894d72b245394a6995b229aa533cae114d1299656a8a6694c72af45324a5d9562298a52ccaa914b9293e5688a5894832b345274a25955a290250ccab5144928565628a1881132a940444a11954a28524e3caa3142100e60138038805f2a74017401d803a271a540c02b1fed012e013804a808f009c0234049804e0122021c08d0062010a044ca9f0111004e009808880230044044400f801e022200dcb03003529ee57d801a94f32c7c00d4a739616006a535cb1b003529a6591801a94cf2c5c00d4a6595fe006a531caf300352976575801a94b32c4c00d4a4f961e006a520caef0035289657b801a94332c1c00d4a1595ce006a508cae5003501fe03f801a80fb01f400d403f807e006a01ec03d003500e601c801a805f00bc00d49c79536006a040c081003500ee01d801a80af271c02b4007938e001a03aca1900e9253e52c894e92672964499493194b224c24fbca5913ed27b652c89ec930b29ac4c2492f94d624ba507ca6b14812636535898c92db29ac4b6496594d625924a3ca6b128d273e53d89ce940729ec52749e994f627a24caca7b1329262e53d898a92c729ec4b1499b94f2266a4c9ca79132525a653c896893a729cc4e9498394e6260a4aeca7312b928065408e7e88a32a04228497f950225fa4ffca81142126de54089b693032a344c04953951a254a4e6ca8d141d0a6e4e6829a92b727344ad49bf939a26fa4feca251429076652e81d8910f29a444349fb94ce221a4e9ca63110d274653288868b2b28042ca49cf93fa16524cdc9fb0b29261e5018594930b27fc2ca445193a211424c1c9d308a126064e784508537266c14d41d9930a07624bfc98103b125764c181d892b7261c0ec495392fe076203ac95d00e9253e4ad807480af254c02b494d929a015a499c94f00ad001e4998006926324c4003492f925e001a652c705194937063718dc091871db44614e2180263882640c035190135b604b8d6c9de302cc7784f7380263dca707c9191c1d3b4e37b90249c2b026470a4d678dd6359a69ec8971a793b363b78ed29c5b23fc7664ca78e0238b2650c03f194d03b601980ec85b31bf4650409181220b620d5c08f0355032e01080ca83fb008c0fe41ff804607fa117c035045d126e01b849a893b00dc24e4473804a11ca021c01f008515de04985768aeb024c2ba40c9804203227fcc79d1fa93fde14f8ff6882722542094ec3922a3fea4f0c09b13c1335e3c18cd69b4700fc6d14e2391fe3b0a016c02d1c45387e0168e1e9c6300ec7184cdb9136336a258c03f09611236016848c809700e4025458981361622070c02901c1038e01480e281cb00a407242ed81320bb20dfc097037d071604b81c4808f00e402341c7812e071a024c0390091070604b81c0993300fc64c40f7807603da11ec03d047908e601e8238891300b4244421d805608720e1c097038508ee01e823a847f00f411f448f805a123a245c02d091512460168490843700ac10d42178056085a10cc02b0431085601582149f8b025c7e24f9980523fe277ac52f1de90f7e01683de99471e7c4564c5f82e619d4538c06707c928a648c8f988f5328a43d4889b17e11ea63d4840517f2328c5fa8b03167e1004201808918be403c538502d808a047a62fc7a9080a2fe46518bf516062cfc20084030112248c538cbed14e20f9c46b881d103e317c5f9502b8a1a187a6edc50d0fc1350634d861e99472254514c7a916062cfc20084030112)) (q (ReplayFast.packedGroup 6 0x1e1c6c051879006233287ac33d21e9461612d87dca30724645e35181875622dc1478372a2ff20a47f0517987f60fe462141f583ea45e28bec7f3153945ee46c83f907f622e445a86af21d60eac2928c62a2f32df41a4906f16c6445c5d451778a5a16228bacb2f001e004c0088a5ca2531bf489e50e9a25211bc3f881f11d02167a0fad14d21d207d419e9174a00f18f4803517597122e1c8b9c3f722dd45c60b68120a2df18bc33d8f0f1b9223623a4c2270e91451e3248933142d43a68a3833d21d22e128b6c33f16c145ae0088a24a2d300445345167950e3c9435850c98c8243228b2cc3f116d456e496915b1885458e174887ea2c3207c610515f8ae21ad28aec0b71f09456e33f90eb1aea190483e86b4a2b31edc13451578a0e16228aac4850e75454e24285b0a2a325dc098514f800200142ca5147a28e453619e8b94a29705f4358514783ea0fdc8a39149867a2e228a3c63d1e1e29f467888d90cfe1a0446b83a905e626d41b982b906ea2a0c4d28a090c0636c487e833d16522bb44a78c4312ee04c4063831f0b42073489c5125818e0c7a87ec58f01821682875c67f2249119e4aa8467188507d60fa90eb17562df487e914586862e628a1c301124d450646488c7103231b205fc0bf125544fe23784c0a27b1e346c0513ba2723d62233ce5b08ce24aa87ecb2f1562383a50dc6e90dce24aa343c93514361a1a875d0fd21d544e62c6858f125544de37b8734a26b1bd485384ad195144ce0f1827ea1fb43f40fa513196be2b84707512f82620dd287ed0fd225e2cac5568b911c1e41c2897d0fd06ae0d3c895d12b17a544b62f484a70ba944ae5ab8ad91c1d44a6237877b0b3e220465a444988922802465c8cb0c420e6c091837488cf1634233859ea24f35944dc51259aea1aba87ec33d21f9448e06085a2a243445c5ba511f82461882848c5e721214476062911b88de169a554d117155144665b89117912a3bf288ac58d0de2274a87ecb2b155a225445585eb16c20d4487e51138e0a09cc3ee511186762e02887caad1656383a886c18f0875442e009800f007944263e085210f89440637a87fb2201441e37b88070e71441602084c4a2071bd4880c7830e692b165628b94a1df07e43718ecd105643ba87ece0f170143ae19e8b929aaf054415c8d56995b23244628cad0c41429640488c6874b158c77a41f5a14a07d45d68bab216a2e745d08b9f0c56162c1d28ba321fa0be487550fd97422e7c33d8e20a1d72a4450489d30b3e1b84230879721f90e9617c83a4a0eb27c42ba43a58cf62bc45578e210c56162c5488a8f152a28244e989ff1e4a167c37386e90dca183c30686af08e204b42a2907483eb07d45c483a521d543fe418875c874b07d41d28b88a1fb203439950f3901a1cd285dc9bf152d42c63fe88c4874b22541aa88ab0bd62dba0fac1f5172a0e94562c357185d0e961d28b948b3b0d545bd43a5912a0d5477e8b7a83eb4294879835703e90b5e31f863b12590a6e440859d0e3907d60fa8bf7180a30b433d8e21112a19ec315858b15b62c741798a91151e2a5450489d313fe3c9472a860d0c1e2de4094812d025617ac87f90bb183507d60fa8e210cf6300c44a867b06aa43f20faca951e4a2a3c4ff8a9114120bcc1b28ac517ea2b5c58c8b551806162c315867b13a63954307860d0dc204a4096812b09de43fc60c81f5184e42c440188c7118a1f840b982a1059619b413f853b03ba1ce20fac44f151e27fc54b8e3b0de613c427a87b51256249c72d8c43074a07d416b829aa1ff113c1a786e50dd224ac003897b13de06ac359851b0a8a13ea87cc7971c2d2b1687c8beb158a2ff444a90bb0bd60d545b650fb8b1a163c4934b438c764322562cb43158a22545488a09069e2f2487d88810dca300484286291caa43f677e8b6ca1f707e444a8a91145622ac2f38bdb0ef632d287cd0f9112a22ac2f5835511521e5c5b850f9912a2a445048355115617ac2f38b6b16d231de2c5862b18ed43de1aa8b6aa1e72e4c87990f5a0de2e42879cb870cf62e14315858b15da2aac59482f321e62e3c87a8a05139a33c452f860f0c1a236446a812d0256113c1fc881d0aa242c44ac8b8b0dd224ba87ac895115617ac2d080c516c143ce5768aab16520bcc7108a91151e274c4db89ff21be1bcc71d860f0c1a04a4096812b09e213d4497894d12b20e941fc8372a1d70d5c60750a5a1d62eac5be8a3317520d748528b98a1e3164c49750ef8e3a310c294892ca1db1fdc02b8a54a1d70cf4874d06f14662e42873c5dd21cb225445350e3969a2c446314e339c6629b2870c81f189d437e37890dd8b22280286dc2250446311286ccc2f172a435e1ab8baca1ab15bc35750d38ade21ea868c5df0b61433e1ab8ba0a18f431c5e950cd8c5a4322865c33d172143262b986aea18f0d3c5c850c59e72336c6c0856b03321aa2861c7370e660ab410a50c19c5e162285fd0a1113d42f62ee889521771e5c45350b98b2616440958c44a16f279c72d50b596fa0d2c5d450b18dee200c3ed88c5118e323c85850b39372284c71d8372a16305cc33650af818a42b631585a0a15725944ba50a98dd6207c5008a8f11a9429e37a878511261d72852cab1165e34ea851c0db0b7542868418a6ca13f1bd4399509d8ab6162284dc3fb07f2318a84cc78b1151) (q (ReplayFast.packedGroup 6 0x4ae640f88d6a56f1194373871ca56b15fc43a52b3892e1302958c1a318c54abe1f88c62a55b187c2b587daa557212435088fa82ff05f40bf88d8a55323ec42c88f69fd71b843a283911fd628d2953c62911694a9617e858f1401151e2a385768a931adc2a48574a547118c62c52a1832a0e62006c3c7065d0026004800ca53f18d445c529d8b1618d42d0529b8c7a3c3a94cc5df0b6d4a5e31e8e44a52b1e3c3af4947928e010a949c5530e854a46537928f9a663912946c27b0fc54a2e1688416a51309ec2058398a50f1e4c456528588d224ba941c899157323fc47b400980120cec55c52819112229a93fc91f222d49f648f87a3115d49ee89c8c42a4f308e43b35277873618a445c5275904a2552939c919118d499e29388b4a403027c0974ad9863a0a6a558c67b11b2183c1f3812307252aa648c8df0804f2254447400d804e2ac2005c5fd24010026006800b0012009c52e926715b20cfc48f8aa8a4e3111427c526f913249b648688f2a4d724cc4e183b880531a8c30f4027804e00a2934ca5f14d9499e013834100522ac2932c3bb072149462ef80f69d0f0fec7d24aef8bd2174a564c1f322712ad61c1827e81130ffc6214061846a0b7c169405f8d1a23da013c00d00160024044802714e6246492840278112009c564892324a1009e458806101120034005800900be29a43558925156a009c44f4ab59d0e29bc69988b90736499455a83a915de2ac2932c00d0016002402f8a6906062ab2030c00d0016002402f8a69011224340304f6f84f61f72743c00d00160024314863d1d0e006a644c4091edd1c36699870d11692b86418913c8e1b33ec500870d0b3d2b362ba81a50d6d0226006800b0012017c5348089155b0d0452e402b90761d7a013c00d0016002402f8a69111a009c015876919122b343bc8aac9583066c0ca8394811349440448ae124ca0034005800900be29a4577839b06062ad4013802b07a229cc5608a6f113e0d2c3b48aada49e2ab2560c00d0016002469989b711723e0431481231d0e18845608635142949961818ab5001a002c0048aef073619dc92883d114e638845478d33117218a47438ac10c7a18d4564868914294946006800b0012017c0308a6881130034005800900be29a444592510d4a1a9c044884111ea101c0305251801a002c004805f14d2222c47b88f3108220fc044840900c30d1c55c405fa4a22ac41818aef24ca018402f8911123e0f82932c88b001a002c00488ab1ae217ac931ca2506922962930c5e324bf2484455525da1f626240fe525b8eba49663b1883d0471495e07981c2a4ab1b9c3748926a4a702142585251a4a6222c006800b001222ac19d9250a4a7494c006800b001217ac52c83550f4a2ab2929c88b001a002c00488ad115217ac52c835124a3247c53c524f85d60962926c121023a062c0e1524b8ffa1f6a924c087081d491e202890911ed4916238846918b1490e52f8a7ca483158c312523f831e070a91ec7f3076222f27a2c5d90b69201e0fd8f44900b201c4028068a4770374195523980ca018c40d52378f4613b291ac3d707b201a265bc8c7118a0f5c1ec8cb69ba3231c462873502e63742919c3c907963904034853d118942be2c590aea46304f4312522f8b0e13aa916cbd707d22f0a915c39305420e62914c2b503a6099a913cd59072e0b2480b522584221cd2911c6e123f21c62910c18f037d476e8ed8718a43f0844403880506520cb40b78068a43b2d1c008800f14d5486e37482f513a543fe37e90fea4330ed43f988b6a42f1ba417a8a00a42b00dc4969208a4272264352884d11f548464849116a41f243c649520d832203da905c6ff0e022992904c553030e310a6a8c5b50b6e05cc6a84cb1a0ae32c2903c04509d140fe446903ea40b12048df52038022004c01d5201837a04828ffc6831b4147f6418875e9beb15fc6fa51fb8baa159c6d151f988c216c28fbc4871e7d0236049808d098a2ce28fac5850dbd47ce174843aa3e3162c30751ef85d221ea8f6c917119147ae0e6828b04d107460e881fea3d329f44e6860ca3cf26fc54451e5927a27ea8f1c1bd0db1478626584530915477e32585b4a3bb19944644a1b8182286a8edcc7913a1352640b8d488d73476c04b809b0d721b7a8edc09701361b728ecc05713f1449617983a72249462637a9188a16b03142d14c4b8bc2312a0fac1f521ea2df485a891f2289475e449878b1159475632191d3875a22e28e8ca211ef6432472d50b5a1ea42d28e7c3ab116d47363f788b6a3971bbc1118744a39311548e3c52f091547161cd8f80928f251c4a64d5b8dee356c37b87390e6a21643cc8c3d0911470e2c5859ea383069c0ae86b0a37f176c2d851bd8bbe16d28ddc6550b6945660eb9158a22317fc55250f5867a43d40fa891f222146e639a87390f3a1222773c82909323b9c6d051b7890a16da8dac7851fa146ce08e811f02d2070a8d8c5eb1fa146be4e68a1ca35b0fac46c51ab8cee18828d4c5610a25464e8c9861ea34f1fec39951a585421f728d1cd351e1d468639c919f953e1f82879c7830dea43ca8cbc631232d467661386e51831336666c8742a3371c14447519984b60dca8cbc1290c1d46560ca80b4a3270654312497d8356253c4be519189de1f6a8c7c163015603828c6c9191789462e40a88cca313) (ReplayFast.packedGroup 6 0x34fc3b487c716ae026c04c809700f2016c43d883311e22d4c44f8a6f1a6622d445c87e707362d2c21d8ff1166e353c5994e47a3b215d2721c9f30ae935fe03c807700f61a74349908b0c5e2d1a69fc09b013221e4472887e8f8f34fc3e38ea894f718d445a47c78f8e2d2c37a86f70f2e29ec3f28f5516b634fc44485dd167e18f445a8a7d19e235fc6578b5e9aff017403d87c716961bdc37c851316a61bd45a78a2d103e398a53dc09b013201e403d887910fe241442847c79a7e177469f8b3f1cc2390c69f86e10f8e2d4c74c8cb5144e178c6788a43168e35fc53d8b5b0fce4d2a6bfcd3f0bc62d1c5a98e5f169e1c2451686e100b601743f2881b08462d7c40f88d50f7e13bc72747c78f8e34fc4528e430dc2026c04c8d7f10f61f943fe8b5b26963aa26bfc7c70f4a2cac69f88a508de397c5a78e43145a1b84571808b1542207441988530fa62d7c4628b5b0bc62d1c9a58e4f0c7a1fcc46a8f5b152228242f585a721d2030c59347c79c8634fc370809b0132178c2f58b47164e391c3e388790fca1ff49a58b5a8f8f28b404d8099103a20cc3e387d316be21fc7278911123e2d6c59b863d035235fa723cd3f0bc62d1c72f8e430dc2026c04c807900f62d4c723934b16b624442118eaa9cbf390c3848d3f145a1b8403d805d0dfa1bfc3c58b531d32399c72f85131c8e2d7c40e871b144e178c6788b471cc7393c46a4e438e1234fc02e8e630be62cec9a2876d1c862d3a731c7091a7e01749aa8e43169e1db47304e438ed21c2404c80950dfa397c3aa87531c86095c5954e5f8136026402d805d1cbe398a69fca2d1a7e2cfc2d8934d0136026403c807b120a4d4c5a586f50dee1c8c3938ecea6a728b469f8b3f0b62115c444805d0e12122c91bc7a311593b3e42888789a7f4d3451688890dc2026c04a807b00ba165c69f8b4b26aa244448f8905123a48dc5ad8b3716be2d1c59d863d26a63b3c5a7876d26921f9c5a987050e06284425885d501e2288c5935357835235ea767cb5b1696026c04c805b00ba1bf43c58b531036391c7678878a6ab115c24753539112026c04b807900ee01ec02e86770dae2d1c2e785d30cf6393c22d908b0a26188438280af14214d460a28f7f0c4934fe37b8b530dea2d3c37c934d1112026c04c809500f201ec48889050f2e24745ad8b5f10a221e45a3881f0fca1c9c31e9237116a12c469f8a7ca69f0514312534d911222aa7adca2719723d6a69fccf11a7d4d2e31e93489a57026c04c87e50fce34aa9a4c46f0e324d1e63c8a8511694d1622b848a9caf026404b8e56a5cf115c97353438bc61ae29a0c621211537662308dd911691d964448764a67f03742da4f8b8132025c7c5533d85d621da7ebc3c71fad4b1644b92c4a38f30f48e3533b97863e245de533982e200b499bc01701c54cd613e87e0a65b0cb4194816f26594cce181832926630f0c1e28068a65f0c1437d832d06521cd439b816f0a7a4cb61578068a65718bc33d8610a653102c13d884b264f23ec992c8890fb94c8e13d839105a21f72990c88b07260e640b982a100d14c7e37d8738a63b1a7c0a08620a63717742d853198a7e05cc03450f18b2243c298bc3032475315e33d889f14de29b453b8fdd1eb227fc6788f2508e211bc8f888d921d61abc0c082bd18ad199698986651c7e362c98ac3c9118d41ce30a860d030205548395313919223141e58d8aa62320241ec88c8a61f16e4398832ea61b161c2f686d4a6171e3c984c2350ebd3a563f88e94a60f432435786b10ae205646315305881223da981c40711e9498644a9260a603246497fc2eb10fd4bf64df8a4aa5f70c1c37e888b060a2bac181903f08b21d743b392f98f1e08e297bc58712461b7a97ac02500461c82979c05714aa1fd2920d2410c414bc659380110026003c52c52ef834e4bb631f86b0996f136c0164009801232da919c009246532c60048cb0a46b002491a52038012480a6a4c0091a9120160048804a14b0024852508d8012423290fc009243d37460048dd09aa300246a84cad801232b28a0c009228138260048e08a2170024885504b8012412a842c009210941160049044a0c30024830407f801201fa821c00920852b960048ae480fb002403e403b801200ea040c009010100f6004803ca077002481d403f801200fa575c00915d5418e00490629adb00246b64a29801228a2720c0091c8136660048d989c7f002471f4f9b80123e6a80ec0092039341e0048d069c73002471c4e25801238926c5c0091b1534ee0048d3a9c1b00247064a8d80122a32681c0091a05383e0048e0e98db00246364cab801232aa034c00900d1319e0048c66901300244044c6b801231aa975c81d0f7d4ba60b9816707294b9e29e848aa5cb17d408c52e38a5e144255ac2a115694b860b28146a5bf197c74752dd853e09fa96dc16908754b660b681c0a5af284448c83d125ae0bac17488c70012362c4068b0b02e2232296bc00912320f446b6843ea5ab1bf444b8766a5a70c0c20c52d191361d9a967c90111894b2e004803d007e1da43b58a4f0dfa20c43b04a9d99662a7496552cd83ee4b2e0f88c589ba7374c2d152c98f4a22ba963c6fd108e3dba962c84311e94b0e02091050a8e130242bc8570db54b0625885d6a567010495952bf8c7222e295ec1b508794aee21c88710869))))) (q (q (q (ReplayFast.packedGroup 6 0x26c04c881d1db22d6c48f887b10fa1f943b487a326962cea9c5c5f723ad4e2635c8b4700f201dc03d86770cf6422c9c18620a70f14ac29286b6a2bf19fc8af53858dca3ae29c1c50f26d54e063718744a6ff18ac358537d8f163daa9bdc7e70dca3a1438d839b26f307bc194537783b6085a78acf1526eb0d0c595537387da1b8c3b7822719a21d12777ceef16753b664888ed8a6df1ff44664a37844e28da78ac70908ce026c04c809500f2016c02e8f15103a0d1c5ab87a510fa21e4488881b06762cbc12b936f047e4bec64f53718c5e372c9b4536f8132025412c81db04ad4db612c825703b6086a9b5c07700b24dac00a827d028d4dae03c805b1422051413f53698cf6370a791c45909613c5678a83ed1e46235a9b2c91121613c8e3d28099012a01e454a8f25112a4d9419d8b2f04b2095c1018f23047d4d9635c8b4700f201dc03d86770cf6422c9b29367867645d29b2ca2d1eed3c8e3d287090d722d1c7778f23167e35c445689110bd62d6c593863d1dd13c8e5168099012a01e402d805d263617747c2848b0032114c2ea8f23115a086c3c98e66a6c7026c04c87e50fce21e43c18b4a9e7b026c04c8f3c9e77026404a807900ee01ec44f87690eee1df45a58b2b04b2084479a46b99e76179435c536187ce235a9afc3b326bb191c45c535b8c8a11ac2cf5359812e025402c8121023e02a407253538c1a22d427787e50fb54d463c288a88e1b1c34239534d84160cba9a1c82b11ad3cee79d8b57123a4d0a6ecca91151e28246998dd90b3d4d066c4929c9eef119c310888f06063dda74bcb2b113e084474b522381663ddc8ecc309142143a61d188b6a0a30c0c1974f7d8a1e187a7b8c6890dad3d6e3ee8b529e6b0d048ba4f19865a02a46834e7789da13942498e770e8d3c5e0d086b09d53116c2584e8f813a28423e3c9191b2d119e3e38b5708ce3cd45ad4e79913e320c38e4e618bb216c2727c7fd1d1d1f361ac917488cf28b42334753828a0e5a233c7cd08ce1f1c5ab88b100ba398459f85b11e2e2d2c9a28e790ed62d3c72787529cf31f1c5ab8ded0f9a398459f85b108ce3c5c5a5845708c23aa444486e10e321f9c5a987051cf13c5e2d88457111201ec37a91530962173a730cea90f9a119c4448e610df21bec73cca110152174a730c7c716ae119c04b809b0f9a1b5c5a3863d00ba165c9aa8b4b1cf2378454188b50fce39845a94ea988ce025c04d87cd0dae2d1c3e38b57111a1b8402e85b5167e18f47548b2706b20d845978b2b06560cb41cd81ef04222d2c9aa8e79117239845418b5314563b3e3f3871a9d5711bc59d4ea9812e1f3404a81209cdf259406447cd80f6119c3e686f90dea1bec5088e6f164e1f1c69fc34d16ad1f3645887cd1cc234fa737c8890bd203c49604e638fe222d2730cb4b0f8e2d5c37e8b4f1d3e29d451c8a6f19f635bc381870514222234370809b013202547308e631cde0cb40f78eb90e3a1f9423085b9167e32d459d87a709ce24e443c4e6f88ce01e403b807b016e02ac06b8621167e4a748454e6388ce223403c807700f62b7456a8b3f016e02ac94e93409cc31f1c5ab86fd0e0a01e403b805b00f645d410d8e6106ae2caa730c099012a01e47334e1b8b7202ac3104d3f91621f345a587c716ae1b845a98e990fce3ae23e6cb4b0f8e2d5c04d8099012a1da43b58779169e2cac72788790eaa095a233c7c716ae1b8402e8d3f08ce1f345a58e1b0dfa2d4c74c87e71d721ddc3bc8b3b1656176c9aa8e6e9c371f1c5ab8d3f16be119c3e68b4b0cee223404d8099169e1dac74f8a6f14da35bc6998cf111aa23646d0881d103e0f9c5a987050e06284470d887b0d82414471093511665386e1f3888d0dc22b8c0458aa10fca1f3c45a88b70e321c6c1cd815f052a149c1c8909b16651f363e38b5716be19dc04d809900f201ec37a86f71cc62d3c42888d51522359444f87690ee22cec730887888cf1f1c5ab846716761f343b887771e311f362338b3b0f8e2d5c69f8b5f0cee1b8404d8099012a01e43e68a6f14da35bc67888d5103a386c2d88b3f1cc62d2c7298cb50fca1f9c0f7887916a61bf438287ab1ccf08fc1274e638dea1bdc7b84e1b8136026402e93450e461c9c43c47cd8f8e227c5ab446788ce34fc04d809900f201ec3e68b4b0dea1e647308ece8f9b1ae45a3846716a61f1c5ab88b100b6017438487e710361d4c3e69223167e227c6bfc63d18811f363e38ded16ad1d4e3e38b570136026404a87690ed621e42758753169d119e23386b99e2e1ae2233cd3f16be1c0c3828a110cee222404d8099168e414423385b10b6a02ac0548625198e1f343e984cb10f1119e37e8b4f0dee2d2c3818705142202743e38b570ed61b84571809b012a022c550805d167e4d5444f863d09ca13b45378a7514da29dc6b284930f4e35bc67d8a3919e23c947bd87430e8e2cac6d088d90d6220ac111917d02fa119a69fcd3f1162393c5a78e1b167639843e38b5716961dac3f28d7e9cc3026c04a87990e4e139c2de84ec9c9f016c02e86fd0dea206a6bfc89f14de34cc6bf4e1b8f8e2d5c3b8889f14de34cc69f87e51aff35fc45a4d3f9a7e35fc727890d11d2386c59b4e5f86ba2caa70dc7c716ae1da444f835f14de2c9c6998d4f166622e44468097012a0e6c1c983911efa02ac70d81169c9f) (ReplayFast.packedGroup 6 0x2cdc0738b4b013202545418d6524462d5c1ae8e96a4472cdc8b7d34b26e93c26784807b00f201dc78a91749b8b28246e251658f2e39c2788c07900ee01ec7888b571e6a3bde73a8b3f0d722d1c31e80e71696026404a88b51506359444f834b0ed23bdc5954f1181ce2d2c3cb888b199e2cdc1a291b1164d3c26784807b00f201dc8ba833d16553c2673a807900ee01ec9a59175067e2c9c9a585eb26b139d67848b57145a3e147848b571e2245949a5846700b203848b780ad1ce945960738b4b0f3e45928b7cb5f00f601e403b8f111e122d5c9a5917500b2038400b916f24454d2e0738b4b0f3e026404a8ef6a4473c245ab8467004d476633f8da0a357177c070516fa44645bc599830b23b145be35c8b4700f201dc03d92d307ee29f48b78cf12116236451691aaa5a70ea445b51658bee3f42805c897111d3fa62ee8fd09e233c447bbcb571ebb0d2c5954f2d8f061d7a0f2c1e504713c6e0f2888e9e2317740738b4b0f2e3f424e5c91f115d0c8e44889092129039e1918b5f01ce24144e54eff8dc64d2a4e5c32316be039c44889cb1dfd3b6e0ee82169d5717d42da4e6588de07bc716c5a71c2b02dc1984d2b84fa1f72073c32316be3c6c5ab832316be039c3b48e2d1c29039e5ab8099012e039c5ad8d2b1cca10fc74cc39b1c4539de06e832e9c473fa444f40e781ce2d5a6cbccfb1ade402a6a2c01501c933162fa80dd1fb1039e0738b4f06462d7c662878f165628b476d8d971e59039e1918b5f1c462d4c3728a2d0136025444f8a6f14ea35bc51c80e7167623143f287190e36118474c8e7681cf0c8c5af8e23113e29bc6b78b530dca1c2451688c50fca1c64729846101ce2cfa4e5cf5d1d562d6c69586b9168e35145a789cb18f229d474f8b57150a0c8c5af807900ee01ec8b2839b116a18bc8458f1122ea0ebc1d492d3166d3c464488a2d068a3ddc7888b36a2cb3d747558b5b1a5645944e54d2b864634ac5af4f5d939631e453a8d45169e0c8c5af8e9f120a2d5a69fc3031d61272e6a28b4f0dc63d745ad832316be0d1459b890d1a5638543b4871908c2272c69f8a2d2635395e1dd8e56a65720cc486840511e93d764e58d45169e1b8c1918b5f0e1228b471188ff118a1f947ae8b3b0eda1c6423080e69ebb0c8c5af88ff145a23143f28e23169e3d7474c85f316ae1dac6594f5da6560c8c5af88ff145a23143f28b4f0dc6026c04a8e7109da2d5c2308f5d0e314cae516832316be23fc46287e5169e1b8c3b4871908c246fa4e5c9cb1d5734fc191842316bd272e59f8d45169e1b8c1918b5f16b6272c4828d2b1c2a1da43d18eab0e3138561918b5f0e12026c04c887d106638524e5cb3f06462d7c5ab932b139634aa995c6b9168e35145a78d7f1d3d4b4e72b8b329b2f240c6cb500ba016167a073c5b101ce16e24e5c90d139547e61d888b69a8b0c8c6a28b5e9f171ba40e5871a9a8b0d141a4834d166e2cac6a28b569d130f047444f5b9056397646b82bb27010c8e03d807900ee39748ba83231e2b0d045ab4e5d86462d5c04b809527062cfc72e8a6f1e762cec1a68b2701ba17d40904e5da6fa2d6c699832316ae3c5459b88d10e12119c04d8099012e025402d805d1cba2d4c40d8e8507363d6c3b487790ed62cac5a7825712be21e43ab92d3111d3d6e9be8b5b16a61f9c3729383167e3d6c3148d6f06462d5c75c87191d3247e272ec32316ae119c72e87690ed61ddc5a78b3b1062360272ecf15166e0c8c5ab889f14da33c472e881d11ae313c1f38f8b1665397635c8b4706462d5c78a8b37113e29b4678807700f201ec9be8b5b1eb618bc845862913fe34cc04c80971ed61f9445b839b1cba187c33b88d907ce10d272ecd330d722d1c1918b5726fa2d6c3f288b70736227c5368cf1201a01dc03c807b1eb618bc84586430c8235bc233850f0fa23414447932b07ce0fdc72e532b95c6022c55088d71abe226c5a78cb310560a546314f6b88ce1f6c3ee932b2712236471083e718a22cca7adcd3326fa2d6c45a88b907363dac5368cf11e2a2cdc9c18b3f26fa2d6c35c8b4711a2026404b807900ee016403d843507ce4b4c46c832b145a19dc33d80d71eb6422c9c9c1470c413dae1918b57113e3a7c7b55383a6fa2d6c1918b570d722d1c31e938315222a3c6b28d33113e3a7c45a8f6b8ed23dac5a753838d722d1c9be8b5b0c7a017402c85970cea3c5459b8099012e4e541dd8f5b08694cae09186b9168e01e403b807b09de4cac9c1908a9eb70c8c5ab86b9168e119c03c807700f60f9c46b88d9103a19dc33d908b0c420e349c98467116a39343f28f5aa72b4df49ca8b5a9ecf3d9c44f53958d722d1c1918b57166618f478a8b3711a2119c04c809700f201dc6278419103a10d41cd88b927272a0c6b28f3b1d3e2cec89e8b4ea72307bc75c52d380f201dc969537d9e2a2cdc51687c686470c8c59f937d14654e3e00b80e0a6fb3c5448f8b369ddf445c07b4ed9923e3e8a191c6b9168e3b645a7938f16b64df431e88b5150628ac5048eef01320254237859f11021c7c38c81ef0ed21dec191538f9db22d3c4498f15166e245484c4ed980f201dc78a8b371db22d6c48a88d10132025c21e843f0782106276cced91e2a2cdc35c8b470c7a247c04c8097087a10fc1f3839b271b3c0c46b4ed98dc63c5459b86b9168e)) (q (ReplayFast.packedGroup 6 0x4ebe14c92f2a75b1ddc23784bea757010c2604a1782b624b2324c6e51d0a1f9c72688270e363a540af8295126624b450b8c430d021a1432453a9827a0e5a9d3c4a30b9d4e9640f8ba69cdb1e9c73653a381a203c408d53a192464cf29cfc227045607f29cec1bd0db94e6e91493999326396a900c6130c1a060c9005397907e23ca9cac7a710fd4e2612d82b0a7070b7443d537d843e4e029b5c409080e45d29b3c2e9087d4d8e07a807ca697065c05a53498ab245da99aca8f189d4c2e1fb82f906714b9e077807ca5bb06d48ba52d583ea2e5a966c8b51b92370a906c29d05d9482e02c86c50376407443d40a5814a04ba904c7e51185480e12d87c0a3ef179c516517d9e963724874516f84660952831c46f20c545661fb913594022a3c46f4ebf9d7e3932899c56700f144b61558390a21743a487acdc92359438e40f9372a1b733c44e688d911aa183415e85511c79403e372900ea0c71db46e0504785f2401a820c2f9172d40962988512a00f490c45a4f91977207e45bf4f8d8c4e187c0b381469eef018c33a4f6b815e051a747c05911ee3a3c4794f5d868a2d8a7aac059001e480a7a9cba5179e0d445b94f3da00e2fb431a8bfa98b716340f98c5a9e770f7c313861f02ce14ec33a4f2382de0f9278ac6a5109223ca784c84b11e93bfe02c80110026003c5394ea789d213ac29a848e9d430b0c12b4e8f832e326273ac04504b139b602282569cbf0b3c03bc05900ed373e3b68dce9caf1db477f4d79861e35e266bc78519ad38663d69024900f1fac40347659112418a3b0c05902c601a2337c7650ec119ae33580650cdd373e37193489b07008c9664d5b8ff6356a6bcc8d121e9341601a90da92fb023c4be4cd7a31244d25afcacf21c52d6e1b28ff696af203c8fb4b538ad641025a7c6eb1d412d2e3b7917c968f22646c14b3f907a4c2a59dc03724112cde44d912c96671c048234b2f8e0a4cd2595c84325a92b8e1479158956b0b1c8994a2d8ac23c8a393c72725cd28460f48ab49253077496e48e5815e483245ec6fd2415039e274855b09d9026602c8011001e004c527409580b20044007801314f101ee02c800f00260044575407980b235e203bc0112215016603d807900ee02548ba8f9101ce2d2c02c8b3b01322d5c35cc79d0bfe3f42233c3c11191026603d807900ee025479a409786ae45d204ac09716ae3d7402c8b3b01ce2d2c04c809504221e8412c409781ce2d2c02c8ff91675016602c8b3700f201dc03d936700b22cdc04b916f16ad026e05b85a6812f025c73a80590d72026c04c889d08ce1da445e892510fd119e02c8b371cea039c5a5809b0132119c43c879b1cbd119e571889908ce12cc7bb889f14de223c1778a75147228b473a80e7169601e403b807b103a20e44948833169e368c3a28ef514022cac42c88e50e6a175c30f81df0162422c508858b08fe2cfa595ce7501ce2d2c04d809910fe1e6c7534ae380b22cdc35c8097113e29b4678889d1cea026c04c8b5f124a21ec40e8dce9543280c62148bd9cea026c04c87690ee2386443c40979cea025c5af8a2d1d59025e35c8b4700b22cdc0738b4b1eaa2d5c73a8f7708ce01e403b807b012e227c5368cf1117a28b446683c7166646b47a586770cf62074845861f0c423bd422a936b0fb922f603c807700f645d40738b4b1eaa3c5204bc0e716963d545ab8059166e39d4233807900ee01ec3b4877d16564894045c35322e90176184888e80b7068c73640599cea016448f805901ce2d2c04d80991ea5016678a8b2f01ce2d2c7bb805908fe341466b8b5b117a1f9435c8b4716ae025c2338ae301360264045807900b62a84486887b10fe3cf472b8f8d103a24a4419872f0f362ccc1418b4f16a62cac3f687ef1e7629bc53a8d33147247543a18f092396396c24b821f124e07b474740598d722d1c5ab8cd716b6025c7bb8461096601e403b805900f6017459f84890cea18f422a890d1e7a3d642c5908b19bb1a7430f4cd799ba025e73a8f15165e025c593c3d124e5025e5af8b570d722d1c7bb807900ee01ec5ad8f3b14da33c404b8b531dea28b459388d50cee19ec30f908a964f22f440e881f26c62d3a04bcb5716be039c5a58cd7169e1dc49a58b2b145a2d5c0738b4b19ae2d3c79d8a6d19e229bc4ff8d331e2a2cbc04b8b2711aa20747b5537591721ac414c8f0782fe4c1a593c6b9168e35d445e85250f5a039c2338ae3011601e403b807b0cee1a0433d86ad211622e430f829927121fd43ee8a4d103a3fb44aa409796ae1dc435c8b471e7629dc7928a6d19e229d46ef8d651e2a2cbc20d8f7708c212cc04b809500f201dc03d805d097e441424c8b2726b2422c9ba86770c3e11547838488a6eb1ae45a38ae30116235435a8f7b105605fc4be53598cf618bc3574cdd945a39d466e534b8d722d1c5af8f3b14da33c445e87e51eee039c5a584670136026403c807700f61e6c43c881d11aa3f7451686772116187c31084550e6a08145088145189e2cca911cef50c3d3dde7bb80e71696119c73a87329eef039c5a587970f363dda788c01501c139d60738b4b0fca203473a4f09903a24a43a24e7596b622f645e80e7169639d45ab8ef7912a3a5e3cb8cce9ceb3bdc78448bd8d722d1c59b8f091e2239d459f863d01ce2d2c74b88bd07360ca410893749d2f) (ReplayFast.packedGroup 6 0x3c77f921d22d2290400e89c7005e1dac44f8a6f14ea29b46998a3919e222d445c8d5f201a3d6ca7ac7f10532318a6e6c27529e601a409e8d4d04f609f444487db0c4e18943f286770d121a7c6368ae526425274009800f1dfe0f9c00d8dcd14d553ce13a888900ca53c60348507208553be18187dd0ffe40749d4d331275153b6611863517fd53ae032806707c54e760908ca300950fd6491939c87e70fcc1fa8c42a9d3084419851dd87522f0a546c91b23ba2a32a73c6f50baa174c2b38ea8a9cb08944118744a9c71a54348949d802252728fac92323e95386175878f04ad537e2378d6f19f639f462dccb521fa169c62d859e801b0c0c00654dda4823bd431254db906a20dc7aa54d990f621d415f829d0f360bb2a6bc47509ce14b422f547180d251a4a38516f840645baa6ac1430c41534e1d688baa9a314eca344dfb8b0e37eaa67c79b26590c061808a5ea99b210c47d54cb911e0c14183803ea99302dc09054c7911a0cb2a62c6f50f12530e1028ca8a9830c1c18294a4a97f177c99f54bd8bbe52e406e85b50a76390491a94bb841a0cc24a3c1a70352251aa5cc0dd253152de07885d6a96b1bd43c4875ea12f04a484b54b3a94a1d72a58c3a925a652be8f38374a95b050c04c53a78bb64e9aa55c5b715fe0382a54c2df049d520600984a929014a5641c9294a94f143c3ed54a5895a00faa51ce5f0ec552862568766a93f340c467544f858621ea8f6c8c5289e47b2a4ec00f0026299aa4dc83b107a3d52a4cc87d10ea0aa41765497931a2532a4ac839121a23e2a49c50f27a9480e9018390a92312b4257800f007d523ea0e807b0e9a175a88fcd4f06ea18a488f45478982151c262548d80d2121c2d8548b8e021bfc01d54899a663fbaa43c5f127ba16d2a42c20b0659520e15583e0a903419c2eb547f894617429ddc68f277551f641b947b85c221e2a3ccd7d0d6551de183830514cd51d63ef87db03d609fa93ac82724e951ce3c79300a8e30364195546f878e367419580d91b1551b631a8612a8d721c443282b0a8d30f3c1e68068a8cf3e1498d816f0a7a01a2a32c6210c3e04f4a31c50700d1518644a85dd0b9d406e1e4901aa8bf2404649545d869a0d1c5b352218dbe488436a54599c72513ca2c545b8be61e8c7385459918e2314333923485070a84141545786f60ddc17f8301075a0eac62c4f6d903e3db474d5455922a42328c2d18506e5514e1018328a8a32324462944f902648d2a26c2790021512e42788f4a89321bc36c5447877e0ef40345445919a510e1e59441879201a2a1fc8c9118a0f2c6a4543d89e2318aa1dc8ff2625199648b866499371b9474287e7193538f646b8d5f1c7950e65479437936e3e02a1ac271072150ce1c693caa8630cb4837542f906a20dc007542da85a1c0c3828a24a85b1f6c3f082cb106a45aaa15c88918953aae0688eaaa853509c5c587731829509e3b5877917194c66607862b1805016602c9318a6430164990533380b24cca332c0590cc94c4e02c9312a65f0164997400980b20022919c059246548d602c92349a9301646a4480580b22012852c0592149423602c908ca43f016490f4dd180b237426a8c0591aa132b602c8caca28301648a04e0980b23822825c0592095421602c9084a08b0164822506180b24182821c0592085004602c8010801f0164007401380b2004a833c05920cd28a602c8a289c8301647204d9980b2366271fc0591c7d3e6e02c8f9aa03b016480e4ed580b23b5271cc0591c71389602c8e249b1701646c54d3b80b234ea706c0591c192a3602c8a8c9a0701646814e0f80b2383a636c05918d9328602c8ca099570164655404780b2011a024c0590091326602c8c9880d301640344c6780b2319a404c059101131ae02c8c6aa84b0a6493554238b1a163c640542192063feaa0fc78d10761294337541d80b201dc0078013002200fc337541b8dc61dac38c54198ffa1f7aa0bc0590cae194c034541581ba05b42da541381ba32c2a08c94d024a2562767c6e51d9d503e155821aa81b1c0437f8a68a8171be437d8a68a8130ab4197516980b2004c8b44f6380b21a843518f62a80f1f9c6e754058a7a14fc2dc532d80b2084491287370a7a4cb2a01c2271815500637d86f504754ffe44493c4a7fb24747d1533180b24cc2658c05924760cb465893fb85564fe60b983e0a7ef0abc1568330a7eb036458551c18d5e470472353f38c7a39329f8c05910121f729f7c5cf0bae17a407b485790aa215a8b5c059002645aa9f6c56527d7189c673861f27d3059c7b553e78ba64f9605480f6a7c7102c1c882cb11f540860cd9020a7c3222c446876316260b3c11c53df8b6a16e42f6848aa7bb016432e866100d14f6e46e93d99dc24e029ebc6530c494f563f087db059609fa9e9c0590022003c0098a18a79b1f6c9e687dea7a3222447687daa79f016441990430fbe23d49e6c70527970b2413f53c980b2196432d923521494c4602c931111894f1e0b8832aa78b016424291530e661cdc57f853f055a01a2943c893250d4f0e11387750e8d4f0648f92c8a32b22340cc9194a77f158422c8510a77b00642858280a777016428380690ca24ee609b8620999b1e5466653b786160c2452e53b5909e23ea62bc76b0c56162c62b4f6b83223daa9d9c6d910d61b5a9d8c6e31ca5))) (q (q (ReplayFast.packedGroup 6 0x56be1a5916aab5b0f7c30f55ab9906386273fc3df2a9a11843b48c530026003c77f848d14ca29043f38e7f18f229d444f87a322d1569670483df2a160b44200840b0586189430f814507020e2c03f88cd2b4956a661995a786762f4aad2c4572b1a21ecacf95a38d122492ad0c347178d567e450888e9c1338241ef954d08320f7c6298af38c4a004c0078af3091d565e33b868b2a5e23645488a8f1aca34cc44f954997ea30646138c2d27e6303a704d5492b2e382421388ccab3b246443d559787be187caa495970821566e97088ccab2f23a4462554987be1894aa4861eab1f07bc1275579815654ea6d5cdab137e221aaa4c0832b1e137426d82c305a25634aa583e708c21da443d88e90f1a1e9c3d195552b32555c21684272b2e1754445957921b207d4aa48b96ab2f02bcacb88e4ab3323a42085597aa760482acacc1d17f22fa46188c252072395c6095593a05e30c2ac8cbab17aa0d3c5c9558f891a124400b8af2ab1b135c29a8490aaf33c4c1f384610ed20ca40f795672aef39e4ab2557585860b44a3484272ae714d443d556f80ca019c1f0554b8996114c246550baa16560c00895732ade55d4aa5556f8df61cbcab7554baae6542cac18011081653741c088cd1dea187c33b830905860b441f384612a965434abb914d8ed21e948a6553394561c628a6d50f229a2364ab28a91145654ca8a6d14d175955de00c95772af1562e10382b0aaf31e8c43d8535091555de4508b0eaa9755ccaa594dd07022334a8595830022102c20083e708c21da4abb955528ba4c5c3b49578ab0b0d1c5ea557988c230ccaaa55778f1a55cca85954b2b060044380956f081653741c088cd1dea187c33b830908020b0c168801908c2122c033853510f655dc36081ef0cee0f9c3b4878f043a16d406e957920aa30b2abcd45d183230bc61388d91b263b3aab9d50b2a96560c00882c905a255cc37d872f090a121c3ee95791dea187c2ee807900220b2437d81ed060a5614ac4c6892b0f1e6caae558585860b44474868d0b1221eaac1c19b2b03064c310557faa42559aabeca2b0e3955ee0dd8068aaf300542da953b29b955de0f782c305a20f9c3b4878f10f6087449284272476559c46c9055152230646138c2d14563b3aab9d5732aeb1c14aad55738106552c00c801529ba051ca9d80652aa35514245554baa160064aa595510df61cbcab780110286066c3118ef50a0e55c63cc8488aadf0c24166956d84ee07b2ab4c40b081a0042aa8d54b2a16006423083df091a187c3c687a30336004420584012ad25542ab5cf1314de29b46b78cf10e3a54ac46e5569919a0e0431255518f4e1da41f38b2f2aaa0c24aa881ef0c4a0e04194906eaacf307461594ff185d55965c58c15182e558e95c95619dc23e22aa7cb9506ba2f5aaa5d54f0f32552aaafc1970ba155760fa906f177d556e16882c90fb955664db8daaaa97006424783df2a9a0194aa55557924621eaaaad531185d554678986770ed2554438e8a2719e22364aa9cb9517ae0d746175551aa423072aa7c01909120194297954b2a9b066c0c98622aa9700540a38624aa9335e41ab8b7eaa77058c0a3550b810a542c043953b0831551e0fa8bc0aa8330c46148f6d184554eea9d950b010a0054350861f248213fc2b0814702c65504aa2c4db0b69550e1798daaaa83006424586fb2a8216d278dc8971e361d9aaa0cce71d62177c718553baa16021c04280192a7613fc2b085630912136c7a884189ba7374c44f553f823a047c0b480e4aa7b1bac3a25403a8062e22a9dd50b010e02146298418aa73136c26585ceaa6f227c6135501aa022fbaa85c087061249041c6950b0df61cbc3cd87832a11542e00c950b0f46122c2978d40aa6b021c0428416aa673c4ca96c71d1c322e9c0fc8b8eaa171a6ca855529913e309c60c900f1859542ea8592412a520e3400c87690c3e13fc2b0850d0916136c3c687a70032122c18484612a5954c66138c19184230b495c8d931c3154be6178c31113e320c817552d9e26021c042801507ce4e9c2e885b5111203dc11e80dd03da43640f7906f184e3064610871d1b264ae2a90cf132a4254ac73c9161a2c2309aa95cc17103e3052a94c0190d42314c27f85610916136c7a8550b8d36542aa93cc2f18622fe4a838c12aa17549c00c8799091214bc3c1879b0e5e1bec18480872a16188aa93c3df1a81549661395239eda3082a8bd5171759548646b8a9114563594a8fc71d113e3062a8ec0872a11546e61795199cf23072a8bcc2f172a30740fc8e78aa2b0bb4a89c92510f554461138f6caa1f2e4c19e8baaaa1b1c0464f550b871a542611e81ec9e273c4c60b86eb1829541e31e8f58aa0b378c46c550391b2364c38c55018c7a3022a7fc6e51cf11d463a8888ea9fb188c1c088cca9f718f45e554f9879601a226ac4d529e714d42444f9b913617526e6c8d1001e004c4458889103a207c5328f9b29e6373413a80690fa2505c2e547cd8026003c0b8817311160d041958a5c8b9704f444a888b06ca188433b86890d3e172c2df800f243a45a4a7c8393119a1f3477f54f9801e00e4998816b02de45d408c835925e11f36a4e800f138e00740a683e7082e236420d8a8f152a34cc79294f9003616d406d80df0f9a4bc2a7cc63d1d1a22e435783410a4a5092a7bd49d0132) (ReplayFast.packedGroup 6 0x20c16882c31dea189c0a38d410f1a3bc26a0c8e310f523be476853b08c20f7caa5958d1c3e4d54248801709b62bcc6a08627033623bcab5950aabd7021c20c556b912a17544478e310822559e48a9116aa1723bc0cd8c6d2a16004c20a856b2a3f0ba4ace550b98da1da433b82d1059a4b4478982c305920f9c2088d03056207bcab3956b11b22a44515951e91df006400b88e911de231c91a830c9a8323b429d849109ba136c9aa8e1f2a960f7c1f384610ed23504a85819b2bd6004c3d19596abd71e8caf1c2cd05a20f9c3b4868925a219d40b8816d2aaa1e9c0909054aa1723b41ef8e1f238f005c6eecaf30c4d350600b8af30d3a189a579c1670326051a476c3e70ed2542c6a08af31bba1c8c397955b238e11fcac188ed2bd6575c04095e2abd75194310827507021f74aedc85d056123b647688f111de1f741c4888e91db5194310827507161f744768db4a38f35046ee87232ab62bcca8583e70ed2576c8e3819b2bae57ac3ce8479249157ae8e3819b15e635046ee87232ab6576ca8583e70ed2573caf4856b0026578e3cb95e6a38f37748e3861eabb737743918af31a8257ac47888ef0fba0e246da554d80764c5e01f8ce69d574cc41974ddda62e5534ac18af31bba3aacaeb8d412a160f9c3b495db08ee1e8c92455dbab06575c1f391c92bd218942b5838d00261f84af388892afd4c5e34e8ddc9d575534ac18af31a82542c168955b2bc657a444491c909b6132c75585b527ca331a6eed54d2b062bcc6a0950b08c23df463d94650c42187c03f8a410102019c13a83812392136c26b95eb1bba1f7437085b50f461e9c8b48a252bb651ac10c931706c229626eeca6700fe02041f38769103a1e8c6ee9168abd7542c6a08af318f63df42028a79068e371c53455df90661f72aa6caf31a82542c1f383df2a9a4d3c30f95e32bd223c42b580130cee1da424687a32bbd57a63ef838d0c49578e1688c3d00fd2bce57995831a821c8caad95e30831579e0079248abc7560c6a08af30e46556ca8595e316a623a4478868d0fba53f413f829d10f5578eaad86212056051c03193cb0fba20cc20c502ba056003aaecd5cf2bb212228e3c7992b9d2bceaf195830832542c6a08af32b06578c62a8013001e290403c803f1656026437184612bca23c4474868d29fa471c26d84810b6a576c3d18a68abb7004c00787691cf21e9c51281f922ea4cfc06f8a5900d20d6c8f78094a38f471caed848aabcb187c31091c92af25512af1d50b1a822bcc168955b2baa30f48e3888900fe136c26585b50152331aaf0c34d16e1420e44f8e7914da2ee48418c1c95e70f7caa695d515e6187c5a9856b26aa576e03393cc95e70f7c57955d980ce4f52aeac2d120da4f32924ca670cee54145344d419a821e5c92455c19dc24ae2924d50b1a821cbc92495d92b820f9c3b495d52bb6577433b95d71c12577c23e8625071a0e0409e806905d20ac2aefca692a0a299aaeecc7b1c12187aaedd5d52b82105aaeac4052ba9576604382c905863bd49a7862500fe0e0409e847d2b8d575e0078563269d575634e840b2b8231ec7048c532ba702541a39168aba356cc61755cba8d224de1838936a49335043cb9248ab3330a46118f891725562617994b0aaeb175c2e785eb11c94926ae595c10832021c77a8d410e5e4924445861f0c4a55e41969588a493572c6a0950b2b325624ae595c10832021c77a92491a821cbcaba83312af21892accc7232b314cee5dd933b16fd573e29784550911572e6a0950b0e462264ae555cda8d20cbaae5c69d2b3149269248410ab932efc5d482f306e9571e1588068ab8b0d445bc55c39dc22d3a924c69d249157060428ef52a9956fe179839d06e941fe375907f257156f60fa8bc2ab7741c45bb8ba906aa2e42adacbd125722f3a924c6210c3e064c9248ef4ab33223c310861f016638226a0d50b07ce11843b495831a8253740a28381119a382430f959908021014a81c6770d3652740099502ab333504a8594dd028a382430f8381119a0e2cac184612b32105c9458087058601fc22b95b4ab6f207c46f557daafa2a42adac68929fa009ca8955998c3e1da42058c5311de004c77f8a6514821b943f3871918f229d44478707113e1e2c7b1557f8bba40ea704cef508aa02026a0cd412b06382446694dd118a55e421391bb09b64724acc861e9f233e445cb55298ed254a29d2d3a5174938266a095831c12106416895b52afe0b0cadd55b386822eb2a81ceff1482299437287e72a0555feade8e091a82560c1f384610ed2106404382d1059a0b0cada94fd10f6247cadb84db0b5a16f42ef95b30092223496887ab049e07bcabf55b7ab0656daa94d52f11b22a445158d652a5156f67048410ab6f56dc2da55bbab725374abc91deab731afc360887aab6f55e4a6e55b5810e488aad9c4db07ce11843b494fd10f62294213832b2aba1e3caaa889f14de35bcac9952103de093c2ef8048ab632dfc1ab8b96ab5b30a4ad2c81f18455546a7e887b114a2492704c69d1c1153f626b85350b1138266a094dd032655e430f852f08aa55426a0ce0907be3504a7e88c511d25694aa68919082d545e10c82b09cff307461586e52a2d3506a8595a51cfe0f7caa687a3091a35040094e7f9cfe0f7caa683e708c21da4ad695970026003c8b4848d0f4e)) (q (ReplayFast.packedGroup 6 0x1e9416196192b3e0df6a81837cac4310ac476853b2c2f1e8c24856118d1615b2acbc42b11da14ec6ed5577a8c22254b0885d4aa070c0cb0b4ddb8f2e1e8c24548e7aaee239c2b6442b9bb61054afc950b2a061cbc476842b18da0f24acb8e0f1276105aacbc2c905860ac2215d5030e5e10546ed95f92a16114c22a88ed0a76565c32880690856189c1c68381056221ccb115597aa0623b429d84151bb6115422995f92a1611fcb108675027a189cacb84012c4f1a6c009562188165884009855d0afe189c0b38674abf3115c22a87e12ab630f41c68627033657e2afac89b0b9d55de20586a10025540e6ed845708aa10544769577282e58946ed957708ee23b4a0b85a908a6115400c8017082a11843b4950b2abe57d43d582e72c4e505c1de840107ce195478995030c4e0e3415881ef2a42546ab14c3411745589e47695771bb6114c32585a90caa542caaf9596abeb23b4abb8655082a376c229864b0b52542caaf80190a761e3cacb8401047257d2acbc9252c32105aabbcddb08ae115420a88ed2b2e31b4abb962584ea1f82abbd597082a23b4636853b09221e9c3c6958d1bb6114c22a84612a16383c1e496210ed2105c1f382c905860ac40f795772bc730646178c27172230848718bd2aaef3c4cabb9518ab2f23b429d84910f1a10546ed845508a65634b1087a709b618a423087692b2e3cec3138651071a01a463095e2ac4751ac158944f10ba584e2b68012abc70e041c695e307ea586aaf1c3e72aaa553c78983e72c26559416182b103de1c745138c7919e232e454295b52b320d747268b8eab2f10546ed845508a65634b1088ed0a76124426e84db08ae11840cd95972ab630f441a8012ab2f066c1f387692b2e578c00956218816103400986a1107e15b26edc8ed0a76376cb0ec79b0f4e122ab08c69b1ea9542e0cd950aaac7226c447830b2a970c2481d4ddb91da552cb0894170b5e105429d83e70ed2376c39787831d5658741de82e9056209d486c906f184e2e44ab18c20ac3b23b4aa586551bb61e0c242864b2c2232dc492961924a7584c9298416ac33021ca7e944e9bb723b4aa586552c22505c2d78cb7082a14ec1f384610ed24784245878d2c32100420183bd05d258746ed561f948239e45344ddbac3e09d46ed9516ac3f41bcaaa561da82e0ef41818eab24760a7c1cb86192c3723942e8561991da14ec24584d723c25844aa586550c9632dc492944f2c25585e1848218abe3223438295f0ac27105c0cb819b0ba15846b08879b2c25585634e955f19323d22b09c41511da32dcaa5840d2c221c8c242804b0c96101432b81c30b5e048444c869d1d6238c42e9561191da32dc29d95ffa3c2557e34e8f509d570c0c755554b91da46e6afe8e1e9c1b065c7aa437d87120df415848ef8d3a383220ac8ed0a7623bc391872f082a556caa58b532abe46e4209841896a700646ee8b530336004aaafc8ed2a96105447787232ab657fc325955f0336106265bc5a9196d557eaa5841511de1c8caad872f11da557c24285af0b5257ac20c81972c2255743c484b10ba15846ac3888b0659583e0fa93d2aabf00b465b84cb2abe1062aa5c41511de1c8c476960d2a9557deaf995f6ac1b185c47887daac172efc7878ba8ac13353c5e356079a6e227aac3c88f16460c1c03e554b882a23bc391955b11da22644478ddd1c1a16a4a0b85d3032e02c46ed803a9bbb005c2878ddc9c1b00b465b84cb1ea110564778797082910ae34586bd0d76513c00944159c1a23bcaa5819b11da1cbc29d842b2a961a2470688ef2b0e23b4477841508fe14ecaa586890cea05cc0b8872f06614e763288068882b552c47688ef0e4657fc24285af0b52383420a87850336225434d888f096217547188411222e10b49ce44159c1a23b4aff864b0caa16bc477954b0e5e14ec34d94fd03361e6c20a955d2b960cb4182807f0831383634e954a885731b420884191c1a340c21582c90561581634d8010abf7222c18283072075552e476954b2bf5580e5418a7d1aca33c444f88d7185d58060b88173065d57ae04295eaabf7580447695ff0b5e23bc325872f0a761e6c3cb955d0822572c1968af3060a57eab00c8ed11de1c8caff950b0b52195c24287831ea228b47588f750c4d57fe47788ed2bfb1e6401655fb9c12189aafcc56b0025376e13980110e0a376aafbcf0f23ce0dcaaf9c3a907462e62af8c0b500f954a65dc8d4f1799471e29d91c691df23b429d91e111de226434e85cf09b654a2477c8ef11da57c40cd86172baa1062af8c8ef11da14ec8f0952909b6173c2e88889032e556c20c55298a7612448e486570b5257ba6a0d469065523beaf8869b033623b429d91e111de16a4a9488950baa3d54168864b29fa3504a0b95f3082154a6af886771a8223b4477865507ce1184a9455f5a3c23e6c3c6949b268a4b4220ac415124a513e168944ea38f47248e3848aa70b07d45de8bb917822efc7c887e7270957ce48f91eeabe323b4477853b23c2195c2d48d412bde174477a81972bd557be2e88f6b0c4d350634e8d40abdb3bfc7b1956b802600440078a6514821f9c6f68e289a8323b46a0954b802e11546ee4d4191de542c47694170a76122c26b8d412a96103c486883f23dd552ea858ef5001e3772a85c08503263bd43134d4191da23bc26b8657010e) (q (ReplayFast.packedGroup 6 0x5a5e0628dd2ad2b423c5a248eb91d6187ab49cef50e9e1a8447c55398d3a226430f95392b9d5a46a4b81fcad1f374c0ae8f58a4d349a444f568d80f62ccc575568b8d12187ab44c0a900755a1e31e8c0aad0b5a0c28395510fba09bcb3256838fb60b2c3f05681989e2ee2b3fce21177559f63ef808704fd59ee425906cace308040f6566f9782313c6185667909609bc3ee562f828201f2a66c89729995866a9b8a82ab2f23ec3a7861ea377083419450bb8d12173a6c9d59729ba595c2da474f8aca3bd21b8c2a1065d025e3b4874f012e58bc7568d932c3a1e9c032852f091a58dc312965f2326233469d8677024640d48dd839b285e1f7c12d85df06e22d6ca2e8bbe96b70fdc5ad90bb06ed0dc65e18c2f17ae227c17c83e914de26dc1b84d938e9e590c26584db012e58bc8588e0f119a21646c98481237648d40b783db22260a84b3893f0a9ff0fb45d74d93ac5e59ba04bd4ff012e364c29d96192c3a557429d94691c3e505c174874f082a599c42c8436accf14ec2458e1f282e16bc88996670c2e59ec3ee88892a7159eea34829f0661599e83687df207e24a4ae64d93812e53fc3a78d932326141c1ef91c92c3a136cb33885d0fae59e4aae96730b6959e60da92f6ace7037c06b946900d2562c03e56678e9e364c8c991c909b6141cb0e83df29fe59a431085b50d1e557406f80d72ccd364e04b94ff0e9e11843b496732c3a1e9c175806500ce14bc24696370c4a597c33b90350b6a0054a1793d50fbe1b8455a85df0092563c6c9551ba1760dca841c3a906f1364ea8d9083177e306438e8d931c4159ce3a79673106e50bc41a9677802259d6512834b14d159ce3a7964309ae132c26d809729fe59bc24085b52cbe1434aa895e50fba59c6444966d8baa02a481d55e58b6a597c28695512cca09bc14e800f27a6555c53481f5267e4152aa8c7050fa751343ee4097a9fe1d3caa8853b1c3e16bca0b96190916587426b878d012e020caf296710fa61f5cb3695872a12222c56a5509860a081ca845671acc601f40a08627033259b418380b4acc71c1413987e0abcb249443d829d054a0a9c3ee888d065e557204bc9252cc621ec14e82a505ba0a9c3ee87df111a14341978096aaa353fc3a795e52c3a1e9c03280670a5e1234b1b86252cbe464c81a8015285e1f7c13f85b5010e0b84adc9550ac5b464c28380832cd218840cc868f016a58b4a8a5669826e0504b33d62d00d157963a796430996136caf2919307be16d434f862102c63dac2e855e58e9e5794b31c837285e20d4b3455e58e9e590c3c684cb09b61054b3784810b6a597c28696632cce1c143ec95e5012e08ec03482dd05a559be24783df00ca18943ed8f6b11121752b36c1f520e22efab35c837285e59a68b5916906ba0252b33c7dd2cc65134b32826f012d5996034827f01aa01fab31c0df01ae01a4889966194f228941ae8a68acbf187cb2b8624ac8747243d588311dad025e007916b012e45a2b16d11300f953feb1694feabcb019424785b501b6037cadd54ff8d3a58da820c2f120811d3e3a7962f2c86579426d9659091e019c1ef862500ca40d400a82850f1a1e9c20a823b032a1a6cb1188c510b253fab2ecc2f2cb70d2c5ca5659a9ba46ecb2bc1952af157963a7962f2c864724245848d0c4a01944668d3b206a34a405591bb15ba1e3c2df8ef08e9f5794344874eaca70cc483855a594de29b46b78cf11c32569446a500fa70a403c2f89054a70b2efc60c8c27185a1f9c7108d931c51403e82a933f20dd32c66788ebc8e9f57943a784610ed2403c26d84dd0f1a1e9cb2993850902557499f80dd19622b7408e830500754e1623096531c3e123c1ef80650c4a40d47b580ab0239403e33b84610ed24724245848d2a5e01949eb9035270a1e3c80753858ed22b749c2565586962e3ab29d64b20aa58c2b28d555113e29bc5368d6f19e2236446a96332c72207c70c8c22a01f58c444f8a6f14da35bc6789645201e2362b27c34916ed5936807964787ee2f02807c3f7201d57963a795e52c6e1e343d3964d12465864b23564dac6e11843b48f3b2b2e18a4ac996310b5e1204a9c888b20aa32c48375593983a30ac6189593187e3932b25cc2f2c930d345bd564789b6135c36a56459782308c8708c28a01f2ee48078bbcabcb5794b0c96438c3e565c1ef5641850a0b4ab1fcb9117a60d3c5d4563d97722ef47c886e50e3958ee2ec8d72ac732ee41f58bccabcb1d3c79d96370f1a1e9cafc8f1308c21da4a9c888b2b2e18a42d7842b150629f45158edf19e2564c99d95e52a56313ab1bd1c9091614ec30f563597820fac5ea5555977e2f4c1f59554ac672ef41f58bd0ac632efc1fb9554ac5f195470f474f8e9e58b626d84cb2abd58ae171887aabdb1a8435195ecac47003c0a356219f8a10eab0cc64b1c3d57e6616834b1725579670c871d184e07bca1855978c3e57940428ef4aa6f28ac6b28e192a6d53fe43882d2a24f449c44f474f882a1d3c8e4848b091a1eac03285350a764f5c62980290c3e051c007884105c221ec4708ef08e9f1e3444b88392392122c24688f511f6019403393d710e21a8c35081471eea0054007828505a61d3c44748ed83f253fa215d52911723934661441588561e5c4769621282e1054215959708ae57e4a8584530c9658642d49576ac33) (ReplayFast.packedGroup 6 0x39e4b81c1ef065956ae5e687e717a155ae397940d890e3aaa6e6c0971b3a009c20a84610ed216d406f80d71b9a1e0cad591c923261e3cb2195630e02503403f956aab570c0c2308481266201a41c88d5904e209d4136814314d255ae53980812ad5373601385b501ae037c04b8d9d082a11843b48e092b5614bc24091930c3e19dcb818a6900fe29040408a4f1d3e29b46789223293a40ec6e688d4ae07025c013876908c210546ce933f0b6a037c06b8e092b5614bc30f848100921eac8c9869b23715b666e18bd0ab570c0c9988069072209c413a8a69148229cc5278a652b563a7a8dcc203002208c4170824e9c131cbc2439332804f46e420a80971c120c0c01384db091a1c8ca83d6d90c3d009e013848d0f46541ab7cc63d17e5541e013848d0f1a009c2478519012e367424684151c124d3c18184610ed25be43d39507165e187c8c9869b002209dc1c8839b07765c04b8197052e0f386461f8e84ae0b30b45c9835d17a95c0e6138bd106ba2e3ab80cc1917160d745e656ff802255b482496fd858221eaa8ac8512a295bee470888eaa0f29a400d8a25149e01fc520802f138e29cc040807d14d61b8c44f863d2a0e29bc73c858d0b1e33ec6998d830b4e056c45c56f79eb6318ab30cbf1170a2f1c8718bf299bb2f4c1f69530804f025c1818723004e025c66e87232ac555b6ab6801099bb1cbc3918097082a38249a78d9d06061e643cd848900ce14d46d78cdd2df2598430f869b2dee2144824807eadef2494a6c951510f65bdc03f5661a69e2cbcb3056f9812e1054704968aadef0b040f656f1906653c2704c3030a5e0f7c998872f0722356475581450ec209d41388e08addb58e4ab24097812e5bb4b4387a31bb64724b7856f595223b7c99d56f3aa565a02b78c53b0bba597c2da56efa392597ab76c0972d0e1e8c24656eb87ee5592762c22707da3b12b22d64518615ba6b2f94dd1dea5b9e0429578adcb17f492f56df987e1c62b43c797012d57f65f888efad0e308a35fc62523263dd202fc891120e017a04bc0970d7e23bc32a95fc91df025c3c188ef0d7e32dc29d80970e5e1da43cc879b005a16bc32596df177e2e440fa96e12dc70d0c5e956e1ab9657341828a68a1eb43d46a756df8c965b7cb7081f52b615b86afd95ccadbf18a4b6f81f5113e2f045378d332d495b7eafd832cadaf353c6e48f4aacdf2074b3748ef882a1afc65b809711de121491156a5917257cc5cb8e45175d488e44c955f1f8e15a42584e93abe65a945cb46bf812e1e0c91196d7012e1afc7498c2f2ac3309c610881f177e1da43cd8e0f17222f4cab08f4aadbb3b7c7c44e93a4465b5c04b86bf119a3a4c24392352db71e6c8374e938f321da4ae7879b1c1e3a4caa756d98b7e223ab6bc09724461afc3cd88c5119a1e641cd872f0e46383c42c8b1f0fba14bcae7825b054248d482581650c4219dc8388bbf185e2ea45e983eb05e6546c8d656cf86a22d92b63cf4b17311afe91180970ed21afc3c1879b2d8e5974b6796d4ac8b56647709644ad9f41bca5f9054ad8f025c3cd87830f321afc911872f0ed25b1cb6796d5977e309c5c88c21103e5b4e7c496d19dc2313ab67d6c72b9e3a4e74996cbad965b361a58b8cad975954b64c81f1ec95b1e23095cf2d1630bcade947718622fe4609863d113e29bc67d8d330b4e579445c56c597620fac5e256c38be24cfab60c8d92c66207c36056bf8ba65ace2b384b0ad0b313ca7f88d6acef51a419455e5873602dc19755d9815e00eaae3cbc1176e18f45d946c197760fac5e746bfa446025c3978723082a1da43cd95d9090e4ab4ae386bf2cd61f74aa896c10c421b04a7e92ad2cd61f74af285bf111e5574ae596b28d83248c360566b906e50bcb3b46bfab8e025c39195d9255a488c3cd872f0ed21afca7e966aab8f025c39195d9255a121c911872f082a5ae4a7e95c72d7e59a4b4256bf90ba2164b4281890879571e3cd8783010608f4b5c9193124a5aec42e87d72b8e5a1634f8620ab8f0504ae3807d07ba0c140f6566bacd6599649296ba8d831b048f782a105d21b1421d46c184fe599417195b90b691afe956966b0fba5544b5f96c10c421afc2da9685012a4f4c1f595e68d7f1b0435f96baad835a64825826f2c455afe95695510fba52745339685057e09bc2da95b920965af609d8620ad7753643ee56b98d1e1884b34818910b2216c36d55d9812e1e6439195cf2bb21f6c3f0883523265132ae3d669026e1f5cae356b782c23dd2b59cb232d6651da956c50d25595ad613782db85b60ac2b59ca1907ee4922b58cbad06a62f5ab57c2a707c55ab60b28f74ad571434345861ead47188431286a11de95a6e024824eaa730de41ba82b704d1488eb4d86a30c42105404b9223032253340429539090a12c467352238d46021491140298d46021401486210a5e3bd44199668ad371054b4d868d2d46187ab54c00f02765a9eb338068ad4b0ebc5d756a38d1a242cb49969f906623e2b4dd5392d3e3154a7e80970e5e1c8c41995510fba5a8cb4d862111c221eca6c82e905c609fab4dc8330fba5544b4c969b20955a8eb4f8833082a3f1a818c16520615a7e20a869d2d3d5a8653a8a3927855a7e44c9596aa0f45a4008921d1dfe541c00d52db82de4b6ab4ec0d32b995a6eb339622ad33018c09d807f04fd)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4cc4a9295490a6a548a26bc02908aa18948c98457043a325409e84610ed24ab426b84750f4e01a473f943500320864ab9801304da0b7415855738ad647bc8388cdca55b1a2401484550c4a464c22b821d192a19dc23087690f5654bc956839b2a4a1a6c00994fd05c2548eb80887aa55b1da42308c952a5e1eac20a869b00260b84956551d8aba15ac43d54358736511ca91542d98665492a01c26d059655cc03452ad886e3fce6198cdc992b04f4397879b08fa01a434d801304da0b741589331077a5c4a508d5a7175108768c992ad2d06004a014c029142200a4739821c891b1c8c4474237912224147dc421d846e025c01380291fe632541d28625070a04f48c9934f0f2e1e8c3d28ddb091a019c29a83e5043a1a6c48f96ff111242540708f84992b1a741d2867719293fce11b8029012e10547f995dd2e220c24a1a4ff38d3a0e948c98677192a0c24af64fe7981a304c7edd4031ed932563c587a5269e1da45328a67149e54445124237805208dc508c61f0a5e376a11bc415012e3fcc11b45cb871e1f82265cc950fc108de0148797012e1e8c8e4934f0f4a2894013833d14b900a620a809700523f9c7f980271fb6132c20a809700523f9c7f985cb046e009c3d584d714213fce597861d1b99284650896431eff223430e8f7e9423284429794431fe620cc82487dd2a3a09d41df80689fe7284430e95db073209d413d87d700d20efc0b7951d2c5a575a265c029012e009c20a88e109963f6eb0e852f2c853af6b7894f11d7a5272470c3091fb5132e11b85cb0f56132c26d8fe70052025c013841511c218741ef83930b6a222cb3645cb8f361cbc3918fe70052025c01384150b9650b4184827d1fe607b2a16c8e10c3a576c1c948e1a69e464ca168a6906ae29722e5c7231fce00a404b8027082a2384508852f0c3a37342e595db861641bc53445cb9422187495685cb1b69284631283870fc1238639192ad012e20cc351868d20921f74aa894fd00fe284413a8db529e223841df96ba9b9b0c246e645cb873209d413d85cb00d14126351830b028a4a24aeb4fe78c3e14bcb0e8fe7004e00a404b946504ea18840a1861f0a1a105482483911b52540caed504998f632341de82ab2a3a1c14830904900214c9e41993269fcf1e6c04b802928ca09d439187dd0e5e576c01480970c3e1434310814328ca09d439187dd1cbe1cbc0138c7b191a0ef47f3951da0e229a2919c2ed10f500a6b87951d012e1054b8c83a50c4a464c014971b0f4e12344669233070e2164438971d2c095c7e1a98bceae3b08c4169571b8052025c01388cd07825c4e838963ea8632e3440f8b8e8053025cb8c83a523265c3c18484152bda50c4b0e80672a3a00a401380972e320e94312813d232619dc11b970f082a11843b4839b070e0f9417595492a4a1a6c008823105a65c0640e8f64aa9330746159707186150c6014951d004e025cb8c83a5232608dcb878309082a1da43d584db09ae50c41c88ff3153e07acb89543188c20e6ca189523ae0241c46139707185950c61d28625070e436409e91930cee0c2400a8461077a0874034848101ca552444481ed043e50c4a91961eaa9319dc44781e72e361a6c00882e305a6207446a8a8f1a6641bcaa4571b873619dc8fa842f2aae2074a87961f11aa5c1c5488de118315c6611b8029012e5c3c184951d004e105423087692c6e5c443d3827107220e6c1e483bd21b25beeab2950f2e0e587aaf6c39104ee5812014d70f2a3a025c20a96a3028600a43d391c918a60044420827704620b841694029812e5c3ca8e8237004e10543b487ab09ae00a475696a3027a0c2423095ed108209dc1c8959707ca0b74169887b03ce5beaacbc841121a58aa014c09706121054acb9711111209c48968028aa4b309c61697071831547611b8097004e1da4391872f2e1e0054184879b0f32012c014951d1c1e199446683c90796412cb88923f2b9e0394312838703da087c33b83092a0e0484b8c906f2a495c66b8b8c2eaa3b08dc391872f2e1e1e6c01480970612009c20a87692a3a0e9431291932e3209c41c883bd06125a2c34d94fd124a5bfab8cc13d209619dc184869b2ada087cb8c8c272a4630bab8ccf9928630c24a185717975a0d645bd4029812e0c2444780292a3a1a8434688e12e2b53f4b7f551d8612187cb888ef504e25472b89c69b2ad95c4630f86210a5e04f4034570f812e009caee83a52c874d3c5568a68846f08dc3c1878d0f1e590ab86c3c911995c26185888e91db0cec04a42378f06025c3c696372392464c3b480270f1e4d3c476848b00ce087411b561f984e0d045d348ed88c223b2ab5c5670ad61d9a11bc69b06121c04ab6823700213f9e13881ec91db29a452e8a41144a23b4532424984920b4a704c3ed179d373613e8398804f025c20a8303004e373429d85af282e4cc47f38eaa9b9b009c04b83031b9a3824ab584db0b5a228c245832d111e019c0f087a5042d55ae6e6878b004e4cfc04b8dcd1c121e8c8e4848b2c6e4f5c44a869b096223942ea5565979a0fb4ab24dcd812e009c181841508c2373426d85ad2ad64724245934f00ce587cb84970d00fe0a041c883bb20b55c3618187012a0d5c2e18183bb24755c2637e9506ac3f0c0c3b487ab2e123c4c19681ef0406587ab84c303165e29a45208a4f0dc6) (ReplayFast.packedGroup 6 0x4bbc95886b0a9fb1e0c3cd952d0cee1da4b65875109ba383c3cd9383972a0d0c5eb4c8b8792322a3a8c02909ba193c63681e50d421a8c47f94fd002621049c144dd805214ec95d86890cea05cc0b6817100c607942298019002e186420a869d0d3e1d4424884db09ba1e9c10b954906625572aa4d3210baa048407b47518d121a6ca7e952d0d3a079481a80290a764aec33a817302da018c00c86190cee10543b4879b0f06552414287512c85552e65b8c2eaa931a741ca82bf059621ec21a8924aa5f05f498353859e825a9295dd385005219542d481e508fe54b4229955f0cee11843b492bb2a5d549661f8ecea85b2ea46168bbf075254929c2c41500521864a0b922b060614ec990864b0caa16a40f2847f2a5a114c23087692abe40d413683950736511ca168925270954b60f284570052185cb419034996f0d1c5eb41e58052105404b853b03ca55c424741e58a7618649908cb7282e54b40f2922aaa5b0c241388398aa07552c246514dad42227a0f2c30b207500a6014845503ca187a81ac69b0d3e004a7f3c303111d3bbeb7c8c0c9ce70c0c1dd88a387220afc21b4249a88e092403441e583ca39cc4514d9385c610ea451c02908aa115c10e88a30d1207943d187a50f161e5c33b8019002e105423087691dde364c248806500ce55bc35f9035042e5a8caca8329288207d45488a2b2c79364e0f285dd03ca00a422a8457043a228c3cb8d929ddf247c31290312069228e0f28e730d1207943c587a50f461e5c33b802908ae115420a84610c4a464c10e95492a063bbc451888f06060e1445287692b2a17ac7e284392aca3f9cb304eef83ca1e5c3d19503005211548c9954908ae0874344878b0f4a19dc23095951dde22543b495652cc23f9c181959f11553f9e3b495651e264534a878e092a5a3f9c5138c790c7a33c45428e4d2db13bbe0f2802908aa464c2298017123e225477785d4aa0707942ee802908aa189409e847b00d2115c0f291930f4a1e5c2299502aa931a8411b8012aa072254abb888f05ba09b41c295030561512e46a881f2db10796014845503ca187aa24cbd116ea0d445d34c95a8921b5a0f2c02908aa005c0f28c950c4a464cacd538588ae114c34d869f29fa589c00952bba70a227c5378a6d1ade33c4b2688d8992b1a7464a505f912e512a807c8b30fce417a64ac4150052079422a8457043a5aec3128017206a0584031919325c2597c00c84610ed24aec64a878d0f4e552410b96532aa9325623084150052079422a919308ae0874312801725c240d40b096bb2576018c03284530ed21244b28878f2aa6403c4928c95010e20f4a7e96fd25a1403e33b900eaca319dc23087692ca255265e18c312a920e8c5eb56c188760b8c00956bb88fe006400b84550c4a40d4031828502c2464c97086770ed21e0c3cd869b00261d44b459643aaa65b2c5df8c2d17ea2f4c607863d21e958b66f19441ad8223523a8c79b0f060b8c21d88590ea1079634e802908aa18940f28457288223341c29036ac4f20f443d82c10ecd510601484550c4a04f40f296271b3a115c10e867708821da478994410a3211d423d962d078219946198ad716322d546138c2f184230645f28bf517522f4c607881f11aa2a445478a9514563c9465a880725de07cc4a692a5125d58b646681e4a88300a422a8625027a51040f2562788fa5106a2088cc83cb1a740f242db85b651aa26bd33107210b6ea818390849309b416d41e58052115422b821d232618940f2824909ae1154312838508ae40da26bc2490f1e216409e845708a6006420a940306060e4426b80670502569616392d0ab470fb45e955739b862f32a01d06f2197432c5d44249827a10541248387280655cc1dd95a2aae71da4230839b2a9250b4a23847508f655cc3d5540390e2216400c879b0d36004c3a8c23b05a5092620a84610ed21d44124952f06060e4412d87511e2611843b49403185a309c6108c191c321f9c40f8a2714861f02a01c30307221d44230876909ae11d423d87ab2b4619dc49187a912be067cad394032b4a227aa01cc29181a18f4a9b8a210d61135ea01806884931d444388859082a11843b484d70f4e1a6c009824900d211eca979573aae6568aaf6d3a5103e308c1d78bceab4f54ac7b255738cee248c3d49573185a309c5f28c21181e30643f38e56aae758a41a08ba7274a2e845d587e72a4718f476354359166169a124c26d04920ac226bc75100321eac10c847509ad500e13696268ea31cbc23e84d78d3601a4009826d28d50796014845508ae0874312813d2326105426b878f0ea20c0c0f283bb1cfe4ab6b718b909cff0d1c1a58b80992b004c176951c83cb115c1c881e5057e500a0f2c01903ca0a023a8c4d70f1e00a422a86252326115c10e8c95027a105473f869b002620f43a880670a6a58ac1f2475189ae00a422a91930c4a04f422b821d192a1e3c20a8e7f0d36004c41e8387070a01a4153875105a539fe00c821908ae114c73f80690a6a4ab441e887b057e0b041c8888b0ecd4ab600c8013050208e41c8888b2ad539fe22b81e505ba500c15841e58026547414e839111160794ab544d780521154312919308ae087464a813d082a135c1818e7f08ea01a4998839104da0a74a8e80129cff0c0c33b841508c21da43d5869b00260b84a0183910736)) (q (ReplayFast.packedGroup 6 0x207c7624f2f8c4e14c499885cd9ab20e5c16482808b8722240a281670c36050c03481c30a6e17342e1845f00fe0204a8a45cd9112552422f85cd023d1b36aae86cd18f61e6c014968b0c4204f40a1940306063fcc7978daeabdf23942eb55ed972a578e1b08b7aab371794ac6c1bd192955c68f78068aabb1b3463d87990f3600a4b458621145a04f40a1894906063fcc2eb952d111d3fce44487390426082c03484ff0a0601fc5349549144a17941b092f09ab730b466ecbd506a62eaa4a4cc3314211b364a4879b00523374326865100d21e6436685cf1ae628b431381452a5a223c1c58ff28d9b1934328806905d2248ca2386cd087d337632694470ca201a4444888b0e7208241098a9f1fe60e5c20081450c3659d4ac6845e92931e6cb8280290f361e64326865100d2136c4a493310606084c447832f0df21becb4485d7145a369c01f49498ed200a43cd87990c9a194403484db0c5255742498a2d2ae22a0c54888b92aee25241f38d5a9293566c2499571150622e41cd95771522189c0a28391111a0c2439c803f0476567c15284a9012e0b4c40e8cdd1292309266ecb4f1c123372acdc627028a09c4136803f2b1b12a404b55719dbe41c420a8c2eaabb193432880690f3600a42e785d70d961b242f2955d032e513c20b555daaba223439c88e5153e0aac1ca555d91ca48aaa96c6f90df600ea26dc88911161ce41048213153e0aac1cb8391028a186c0c98f990096136a6adccdd175a39145eb4cddabda235a26dc889082e01fc22f85c30b9a0474add441598422d3c61341e5a8d20ac204bc0130286189a014c029012e195401381e50a76136c8f0841489b71e0c0134097805214ec04b91e1004e079426d85a92be9136e04b80290a76478401381e5082b124426d95f4812f009c0148723082a16a423f9563012d1056013878703ca00a429d95cf0912005c229862702ce19d420a8f6b028e123e44d8d18882b189c0a195f50bca3dca16dd6ed1839009e0138d5b07be00a429d81e519ba196c24884db23c257bc0138d5b07be00a429d848f03ca3374313814318da0f24248958d23c210543d388c710b254b416d4cdd804e00a429d92bb004e356c014853b23c2079420a8f3b2aba00a429d80271ab6079479d865107be124426d91e119ba57ba9aacbd3075e2ea266ec0290a76009c6ad935507be123c0f28f3b0ca201a4b12849109b656348f0841508c2174431388e500321da41fa87a72aa608ec66e957110b237ec08284d720dd40a644a85d69ab700a429d8027257600a429d872f20525a1c22a84791ab6005c32d81e50c4e051c0c48f6b0c9e114c01385d72bde222c300959b01ca1e6caf155ff87ee48b2734cbbd17862eec7348baeabc7012c08b559ba46a0ca2679c81f19e5356e814968708a611540f293eb1ab54ce6113953c9ab740a4b43845503ca189c00b802902ce051c0c480270a7619d4034847908a61cbc20a879b2b36356c61e8c61103a216c42e82a10dba10ec99c55a5985e2efcb6b8bd2a67314ec0b386751ed618a42eb85e511164ce4afc832f2b4a5a92acdc62702ce051c041808510a214ec0b3867500d23dac2e885d70d961b242f2888b23de21ec99c82a7065e56eaaaecc930d96557aa7ec6cf087540a601381e5005214ec20a87970f361e64aae95cf09124aa400c8453264253f411d81670286004c034884105ba40a2aaec72f004e0794014853b0f32573c24484530c4e059c0a180692b3655741e4914110de2164a96946aab371cbc999555d804e00a429d87992b9e0794244862702ce19d439180692c4a114c00c879b0c5210543b4823b1fe655c440e959b18625664770955cab375694acd8bcf1c8a2e92ad2ca7d19e241c4ae895a311ad566eacd959f946a34cc8388ba91c8a2f4aacdd06f185e2e447c48c26ab27089c5c25577974e39145e855718c4e050cab895772052004aabbc57f2c2155c643982dd2c253fce49182e9288e10da013c02703ca00a429d879723c2518226bceab06060a7c26b4027804e00a42d4853b1fe657faaaac833187953f641f88f910de15b27f9c02908fe121420a80270b52488a013c0290caa505c2d786570b52079429d8629082a11843b494fd23c2173c444888b004e115423b86272bde58943d581432aaa3fcc1068eaa9fe73fccac9555d97aa308c7348c28aaab0b9ca238437072221bc42c952d84da584a013c1e5005216a429d94fd23c2173c44588890caa505c314841508c21da404b80272c3a4c840a2861b2a925894138959307220e6ca2396faa9fb00a43258655282e16a40f2853b082a1c8c39784850f3611fc04b952d0c4e05140a194fd1116552413881ed2a0608f449280872e29552601f803b0ba154b630d8a2d2642173a10cd44704ea238410c950385d2511c15854fdaa060c2c24652bb8f2e585a958c2a10fc141ae1138b8e9bb7511c1ca41e583ca00a429d87970f461e946ed84910096005c2d486570b5e192c44a869f20d63e4c07b923f0241322e5c1834317891d466088bb721ea2f2a26ec2cb2b490796a9687510052137495d853b03ca12443c687a71c1e39fcaf141e5aa5a1d4420a80290c32137463681e5206a322c15982890c9e4aec33b86290ed211e43c18e0f29fa2b5c58c8b55181e309c5fa8c2f18422f945e994410dd63b9c54a8f251686) (ReplayFast.packedGroup 6 0x136c39687fb0f361e64408880f1b322194434813d2b46511cb438ac5060631442e6902108025812562d447027a10dc0cd8401158a505c31292410026144a562c68915895a1ea23813d0c4205b421f55a3a6665c4a8a5d5a3185d2b1633b8769229630ac5628be8accb505c3105653abae2f9a948c40d0816003c94855d797b218f45ee55afabae31ea98bcf55262d4a46205840d2b5d314e9488c52ab5f56bc8b453978d424e5ab28c01307161424313540b907e21ea392c8992551136eb2887250df61be444484db0cca383c3cc879b2ca6502cb1f8d9d001a1954b4480cf0c02539ab29d6510e4a223426d9653078e0ca2b29c4db1c1e1e6c838565189b600a439c964d1c1e1e6cb1f879b09b600a439c964d1c1e41c23a9c30b0ea559366ce821318d9590eaad819b2c79589e6b28e9c9b97372c46b5613a82e16e2797c303028a3cbc63d55db893e117a924d6890b6d3af6310861f027a140c0344ae78c5213bc30f461d828a31ec91583930c4e505c9ce81730a6219d226fd39d0db6137c36c44db80521e6c26d86f729ca3dbc30e949d0d3e1bdca728f6f293a050c86c83030e72084c10586211b6a189c283850f00d24c84b138a668c3b136c37b8f6f29ca584c30e869f2c791876b0984db0dee1e6c01487690c3a1ce4109820b0d3e19dc37b8f6f29ca004c007924907ce227c5368cf11d7a04f41e28d588c3b1bdc7b794e515ce31843f0861d2c86066c6e695db0731590e008800f22ea0d5c512561389b61bdc7b794e50f3600a4b09963d0286432c18187390426082c31086271b6a4eeca0b85070a1e4c8433a8a692c4f065cb13563d801e45a2b09c4db0dee1e643cd80290ed25b6c39c821304160c0c37b8f6f29ca519444f8a6f14da29dc6998cf11e4a584c5c98eff0286189c1b085070a1e2de4034807d01e6589e0b880b4ac2f20748894f6f906e3dbab09d465273a18a41818db50dee539438488b511720a641cd93232c26050c3138d59072e141c20187d70b125992b09d39d282e18a43d68013001e48743e689c7005e43ac806867529e2146440e87f511ae2934b08c3fd12a94e76326939cab3f17941fa512da25a0852a97ca2d0bad4b060098f552581539628688350fb5136e26d879b2cb94326314941711721ac4144952e958b30943b48b950dd62fe4617889f14ea28e4a728a771e4a29bc6998d6518622c8456f8b5d0cee0d943448c131ef6432431e88b9116a1ac43f7930703462b14a124d938802364a8e6c64b0b610ed61da91cc89b7136c33b87990f3600a43b486892b3e0c0cb099611297219dc44f8a6f14da29dc6998cf11e4a2354b0b881f171a58761b08b72ac2f1a2433b9695162a2b4c6148be3181a3c1c2d885b90b7e035c44786f90df62992b09c76900521e6c3cc84db0cee1a24acf830f06ca584444f8a6f14da29dc6b28d3319e23c9446a88d92d2a4dd415e8825103e2b3c6118be117e2302c7bd88ef1d1a2d0c45c86b10fde2d7c0d19424ab3f567cb08cc2117225444613559fab3e2e34af6c3571749567e8a5889f14de29b453b8d3319e23c9446a9695103e2c545698c2917c62e3c6068f070b62177c1b08b74ab330ed445c4f0791b2235415e8629282e22e435882891e0d452e8a58ad716322d546108bf517222f946168c271752303c31e881f1eda23541118a91151e2a545048edf1a663c9487e84151d1a404c5a184970fde31628a5c89f14de29b453b8d3319e23c9446a88d92d2a0af49d29375103e2c445678c2317e2302c4a588ef22954dd646c88d5057a5a5458a8ad318522f8c5f98c0d0c7a4dd474646cd9056255226dc4db00525454af695990c42187c2dc959f0d9957b61818015028a31ec06b8f2f0ca6084c75555998606194ca0b933104260cbc39c85ab11125662acfc4db00525454a5c879b20a95666a9685d2aabb48aca0b4aa18c963982366d40b0e72084c10587610a0629a226dc4db08361b343cc879b06ca00a43b49515061e2a845ae8adf184a2fe46158c2f18262e545f48c31044e18f4375889f14de29d453b8cfb1a6628e479288b9116a1d1c3f6942502b605642d384b50d6d2a861dd8303061e106c1b2860315422b5c58c8b5518422fd45c88c2d184e303c31e86eb103e089c7c48f6d146a28e433f868119f634cc8198a931d1a22e495c87ed07ce0ff4a1283911886056c12d89e90b4e49c43e24aa1ad9a227c53a8a39154231ec30f8621027a36bc109820b00d2140c5128f8914c92a8644f8a7514723fc4acc8a771e4a29b46788a6f1a6618a445c88b521d60a6455083e725725952550cf7714da33c453a8a3907760c0c3848c510722051409e861b1b5e170c33a820b0a320a04159807f08be124c5a78b51162a1fd48068aa0aa2b1e6cb6d90caa52314240404ff38a12004a7bbc0671eed3fc65c48f891819170e37c86fb00fe3fc226dc6cd0f321e6c01484db18f6187c3108a2d027a5c4c2e187391d8b2224a9685d68b87084c105806909fe140c296807f2a29136e36687990f3600a43b484db0b860c0c44786f90df61c94b00867500ce3cbc0a2952d007e175a2e1c6290b8630bc6188bad17ae4a4444f45c38c5241c46108b91185a309cacf8f8889b7012c444888b09b61ce44a4820b1e5e05140a185c301ee18042e884931d8a57b46174ec5a8ba30845c88c2717a6))) (q (q (ReplayFast.packedGroup 6 0x406ca7c5767a46a233277dc74109b607dc3d584b30ed25d9c5658b49161a2fbc60d8efb1812540444f8a6f14da29dc6b28f7b1a6633c47928e8d117223546d086af053220ac29297309df72e2c3b4835d1df62f342c38acd19e25da446a57678e82136c0fb87ab09661da41a58aab15da2ca45c28b932ece2e2444f8a6f14ea29b453b8d651ef634cc9338a3919e23c947468f5b1b421fccb9857678ed25d9c5c08de31246161c56688d5103a55c432881bb25ee17ec82a5769903a1a2426f5767883639fabb2cda121362362bb1d1d521355d865db83ad21355d7e055832eaebb2edcbadd09b23a7191c8e94089925a0222ab8d01d2ae15d4ea3483032ea63142bacc83705c61004905843aaeaf4cc4181975587265d4e1c8813d2e7d5c6e69992672e551d06b8d8740aea3383c5e754ad8ffa281c13a83c918c21d4c52787050612539499194ad072d5d3e7078bc6ad9b383c5e547418e825b32ba6c1f10e2e169c7ac815b1d0149de5368cf114de34cc2c38acd1246137c40e885d106a20dc46b809907ce06d421d92770db52b363ff80292e791d063a084db03ee1eac259876906962aac5768b29170a2e4cba78b890cfe1a0444f863d14de29d45368a771a66499c51c8cf11e4a3a347ad87f318862554ba2974d125a27c4566574f8ed2227c2c386ab16521b8c33b87690c0629bc5368d6f19e23bccb9e83471702137c40e973311ad47e63f991f8ae9b19fc340863d12aa456c45c974b93e20564ba4c5750d6d5d1e33f86811886255449689f10c8615d445c81590d6d2b463818ad0ae8b19fc3408c43125a190c1d988b8844b08944159380ae870f9cb1a830326620e44470839304ea085c3b0832eae8314ac38c44df8b0e248c26f880123dd137e03481bb09bd5cfe13a8068ae7b1ffc283864d0a81499e6998d6f0fe2499ca0d573b806e00d43a357338dc629b46788a7514723d6c469818727021d0c01a9732ae730d5c596474189b607dc3d58c1517161d04707913b86862f3250bc7fd140e09d41e48c610ea62904382830911c253947b7839703260042503cc6d28c91d263278e4e8e831da444f8a6d19e2306c5f78b0d16922b2c3b48a6f14ea29b467d8d33147226a450388812e6e1d0460495010cfe1a0474688b90b3e168462182990a52285a3a0d7370c061d043a4913aae6f20ac7f647498aae1d223a0c883030e061446b8741067144ee3558b0d16921a1a503ca75147229bc6998bef161a2d2456587ad09661da4b9b8c092a0219fc3408e8d11720a64503882b00ea25646218a5313ba1fd4b90852922755cde33b858706ba0d845e68b710bf60fd2b9ac5070a815cce2a98686a6bb0edc9ae47498aa61d22731c6411cc55cc602b892d13f2310c2ba817f0d6947362f691cc9de71da42308ef3004d5cbe14f8edaae5b3a3431e8f7b22f6509445c572ba6be4aba0fbc1f72ca95ca64698ea2ae430014111849b0e8d3f0e23887f10e3107de83784db0f561da47e18b8d182a5c84b9581f72e515cae3b48de883ef2b3c5888b4d061e35bc6998ecf1c32393474281f70a4e057c6f189c39266270c72d88d511b2209493a909b07e20ee2b90cc151e261da4301889f14de5c84b94d729184547b6327891723d95ca6707972786ba2f3ab92c029237d5c8e7078e08ae431f9c33b8acf16222d346b78d3320663b3c70c8e4d1d0a0a540f886290a4e057c4a880571cb626644f79719193a1f0c413927504ce1a041d18c0b179e17842c389230da95c662a792709f871da440f8fc306965c647b250b791aa2a3c8198d33152228ac75f8ecf1c323a1464e8527052a057c2a690b724e15c66b8c971b9c1e39fab8ccb2915562e4c44f971594de29d45368d6f1a6628e46788ecf1c3239347428b4f1eb64ae414a852702be4852b87cd6f1a664deab82c5530896126a7e1c4db17161da47e18f88ae03248c6fdc1bd1bf55bfe2c385e10da95bf691487c4adf7192c98650ef905243bab7ccfc3169d5bb60fc8ece95cf40cc6998e4d15ce3272b6dcd0f0b0e17b4325930d192a21940c48161005206fc272810f0b65553e24f803ea263207c5e8472d9776207c5de44db89b61cb4898954eadb3035c2dc554f89b6553c6175187adb2461aaa7c79b2a9d461e1098c6d230d5b6615588030dee082c91a850727a95b1eb638b96aac35b2c82a4e69989e39a2a8ac9571525136e3969687101a136ca8a95610dee1ce4109820b18da4f548c3850724695586b6c872d101a136cab056d98e5a383c3cd8e7eadab17d461d521f84221bdc90f8738ad97036419844d38bae134c2e9564f82ce189a7abca6f1a6635941d492d30fca3d5a870c34117351cb687087fb0dee1e6c39696872a2a1ce4109820b27aa141c28780692d962e4453483070276034c05a80f12c9d5b2eb43951521c21fec37b873904261cb4105879b27aa143c283806906962894183813b01a602d40789054ac27037cb094f5793722a441b988d704b63d5ab2ec3a905e60dca870c79b21c25972b5dc64b2d854386396879b0ed243821b3c3ab075a0d9c884909aad47146403456a193d245e2870d6d521c2227a99dc34b16fd438653a8a6d147233c499d834b21c15a1e3958026a1c32e348708b8eaceb048cae45605872e1f4431255a3a88e18943e8850f072e1d4c1849674958b18642df85b08e5b) (ReplayFast.packedGroup 6 0x1d0431e8b5515ae59ac5478a951a663c948ea805713f23922b35c6e3181e1d0431e8b5516322b5c46a88d910565d8c5418a8714563c94bb64e49981e15d43574a4983ee308426d8c19172230b45fa87ab0dc64ab410c8c0f06fa00a4b158bbf0ed21d0431e8b5516322b5c25986770cfe1a04aa28a4907ee277403285070c4e3dacb6884d311121f6c58f966b103a217471a81891c915b46aea81932c79277637189dd1056334411249dd988625644ee96d086fb2d2c3f9837cada326543d6892d029a47541d68675150629f43108edf136a048cb90826906ed58ae18183bb2c565d5c62883910a0e576c0a1827b0e065394009562bac3a143441a8b2f2bd21f7c7bb94331a99587620084032c79292641a857d0946292210cc5870432248c5df961d0d1e1a2cb1e88372c5558762c38acd0ed2137c40e96d11d4557b6621857503461aca10cc587159a4cc4bab82190d1e1a2cb1e964304f61c14381875314d1576e597814514d14d86bab936116aa2c6456b881d1056310c496814d00d219d48898c7b14d11d063f88fc306fb30fc7464219a6620c0c10c8c7b1efa187c534850d0e0a09f47b78397028645a210cd39d04ea31843a9839714d2186c59741f789b61eac0fb874104322e2c1be8801203a392caed437d89b608645c5837d2bb70d5c5d155b1a82e5192ad1ce211771551e139958aaa8b1c0c28795da86fb136c10c874100521eacb6a8b8b06c22dc210cc4db0f5607dc3a082190caa1ff4b92421989b61eac0fb874121de0864400886510ce4074a0b837d09b61eac72581f5282e56c483891df827a568a725d4172c26037caa2437d8bda1b7c0b491de8433136c3d5874104322e34af680292c3908663b484db0f5607dc3a090ef06fa00a4725821917262e248378b2915da2aac2598e9f14de29d45368a771aca3dec9338a3919e23c947ad8da12e620a24a8bd61300d108663b484db0f5607dc3a090ef06fa00a47259743113e43bca8b84b314da33c4b9c88d5103a433c10c954714ea28e411286e32e7629bc6b78cdf2e8d08668778219237d5d0e3b480292a2e12cc44f86e30ed229bc53a8a6d1ade28e46788cdf2e76089446c83e72ea6591c5368cf111b229dc79297432d2a5d1e5378d6f1696499c5368cf11b4229dc7928d651ef65cc2ba1c3e72ea65ca67108bb6aa2f545c5c0835f16c25b548385727a026318aa8bd071113e1b8c5378a7514da35bc6998a3919e2337cb9d8da111b20f9cba1975724ce2d2c1ae8bcb166a5d8c5d751cd8c52505c45c8275073636a2725c02909b647343d5437d89b61eac0fb874121de19dc2ed837d1002505cb3287610b690df63b484db0f5607dc3a090ef1c962e3444f8a6d19e219dc68480292a2e0df45dd81f52c3b5b54b0e437d805219dc2ed90ef06fa511c40e885910ba20d441b88d701320f9c70081430ba64c842d8551789b61eac0fb874121de392cb938b8ca1df1ffc28385830902194c2a04e4b83ee1d0433b87691c962004a0b96650ec237b43718ef30b71392e01484db0f5607dc3a086771a121da4725889f17262e2487785db0d0219fc5948aed155629bc53a8a6d1a66499c51c8cf11eb6310c4ac89dd2a2e2dfc8ea892d15fe0a24034551799e21b8c259837d103a4e0446b87432e0a0cdc52f50ef96522bb45558b811d3e3a965378a7514da34cc9338a3919e247e47ad97449c971da46f18769113e00a437184db0f5607dc3a086771a121da453a8a392e8e392cb9486e314ea28e4b9d8a6f1ade337c69988d71d4a07d4aa39739172e2edc5a590130d0243ba752c8d7103a29d451c82250dc65cec5378d6f19be29dc79286772daa54ec31494170512545c7528093011e1adc5a25517adaa0d845bc4ea59abe34cc259926711723a941b08b6e9d4b1a0462189552e9624b2725cea506fb511c33b96db0432519417482752226545a10cd447282e392c10c82e906f95d1e3b48a7514720894371973b14de35bc66f8a771e4a34cc26d87ab03ee1d0433b8d0909660d745ea8bcb166a2d2c9339746aa7718847be96d90b7259a4a9d574fa6620c0c1f39754adb74cc418191bf1c97505c13a97710fbd34262f6864b1a1e4c3464a96ab1efa219442c892302c2062401496db037e55442d980d1007d1d060fb84db0f561da43a08d09171a305472596cd913e29b46789277ae462362725cc2317e22b3c5888b4d09661da41ae8bcf1c96227c60588ef14de29b453b8d651a6633c47928f7b1d1a235446c90eb0fe21fcc15e97309c97248c74e8a6f14da49dcb668d3319e21f94434885311b222dc9058e4aad9b248c2c38a6d24ee33c4347868b11aa026440e962a9df7382446c4d098e82136c0fb87ab0ed23bec684889f14da33c4b66536fa8864dbab66ce0f2ae534263fe80292ede12cc3b487492d9a2e1444f8a6f14da29dc6b78cf11e4a34228b5c00f22d534265c48b2915da2aac37188d51b4220acbb686290c7618fcbb3973103ea0a245bf8d0900d15b363a487fd00521da4b66835d2e9d5dc630d8396ad9b5dbc259835d113e29b453b8cf11e4a5a5437188d51056227c5378a7514ee35bc51c8f252e765b32bb7c7fd0a0e160c32c8540ad9b368437187fd2d9a5db4314976720e2527e48c949eaedb1ac4357817f12aa27c42ba84710a4a1c62bb5c5072ed3160c2a054f9aeaa)) (q (ReplayFast.packedGroup 6 0x51433a85070c4d53dea7b87530cea2904865c507165d342603382751a1141465378d331836442cba393a904ea34243148c7b0c425aac52081432db9342672288b9179a0e6ca81875304022902556cc1b0cee4ea435986cb2a0222e41cd94652c6209f413d8a41028a189c6a6934b13bb141c0b880688d9700a488590cb10e2248c4ee461d8cee4ea426d81f70f4e1da43658aad2b6209d4359861d18462e9444f8a6f1a6634243148c7b0c42187c5278da782861434b6e4d0980ce391445c8bcf0736540c3a98201149d187633b95b10d6609d4033861d0402540c619461d8cee56c435982e704ea019c14493a91a120514185861d0ea6189c1de82ab0a1a24942c4944f2696034411f969a9a1329ac52e802f003a271c539867f0d02227c5378a7514da34cc9338a3919e22b6680996f6955b19dc9d4864b1a1e5aac63d9465027a050c35996dd14ba342432586b305ce00a48858923077a10fc0de80e127bd1b2e0fb87a70ed21b2c44f8a6f1ade33ec6998aad17c22fc461188ef08de22e42cf85a7073602dc14d81ef063a41445d24aad8ed207dc3d384db0cee1b2c44f8a6f1ade33ec6998a7514722b646d38aad28c95ce600d863d14d52ab633b93a92e7209f413d87cd0cea141c313814515591f360b8813d0c4e1434516934b00fa00ec3e685d6a6970c2c30e934b001d5ce633b93a929ee19d428387df0fc220d441b88890c4e050c96054f78c52053409e817325d20e5c3a983e7111a0c24a728f6f00fa53da6d3c76903ee1e9c33b86cb113e29bc6b78cfb1a6629d451c8ad92752369ca32558f9ece141c3f053a98e06143ca728f6f012d369e181876903ee1e9c365889f14ea28e4371973b14de35bc66f867719f634cc56c8da704960bac9d4937d0a0e0ca41c38626a6fb01a499881710661369e371876903ee1e9c33b86cb113e29bc6b78cfb1a6629d451c8ad914da33c49be87a9077658c413e97390a0e369c5318039007a563c75b573987760c0cb90d3c700d158c61818f670722141c1f38f610fbd4df63b481f70f4e1b2c44f8a7514721b8cb9d8a6f1ade337c33b8cfb1a662b649d4827b04fa1b2c492876903ee1e9c44f8a7514721b8cb9d8a6f1ade337c33b8cfb1a662b64b1885070a6e189c43d883526f958c603496312dc704f431356318a1a1f5c2c49512a75319dc7b38507165e1f7c41a88370c4e4df60a28143243a3bfc4e38ea514f13d9e18193a900d12b667bb82e70d663df463d8f6717c22fc461188ef174a11bc2cf88b915b2169a7b3c27500ce1b8cb188f670e0a0c2494bd1132ce220749be4f6794d62974539801b252e29e2365c0290cee07dc3d387690d965d1c5f88be1113e29b46788c2308de442c13a82e718c23d9c63d8a4f0402444ca81881d1c12235a7b3c27518c2227c5378cfb0c52167c4408f668d9700a433b81f70f4e1b2c86597470dc6442c13a82e718c258c461956dd8e0a3dbc0085631a88e477c3d45581808614942624f679ece477e158875303de080475b8a62a19700a488586b3266201a486581bb1a29442e2c2973ca197277412593328d670f0c17386b28d9719dc0fb87a710de21644388923159a2774ba3867704ea444c63087dd0fbe22243658c7b1c932974684c35314f11b2e51686770d96173a4eec3032eae4cc43598069273a04f41cb82c92b02105a359c27509bf08341584219a46a23220fbd74303ee2e4426d8c1918421eac3b48c2d1c920864b9096dd08c258c210cc1f71c922efc61684db0432214c43488650fca2e4460c8c2116aa2b5c3d584b30ed2200480e87ff029a137c8858bd31a12303c0fa89dd033e1acc7258bf48d671b8c746863d0e820df453e8a87125a33c479289f30d6636842ba4d09977e442c5e98b91273a06ec97b85fb16ee27741aa8ba893bb0f3c21f44df829a2efc5c8867709be392c68481f489bf19dc5df8c2d0dc62d5458c8ad709661da45fa84df181e19fc340874106fa426c4ee44df8cee137cb714e4983ee30b426d8b9118321da4b9c81f7185a08643f28b9109b6306461087ab100240743ff8e49282e392c5d491df1d9a432c5e94e4989b61eac6108c19172230b4ba5814d0fca1b8c5aa8b1915ae12cc3b48bf52eaa303c746863d0e820df45418a7d150e24b476f8cf11e4a27cc1128da11c915d563449746ac0b0c0c9989604ae9704f40a687e50dc62d5458c8ad70ed219dcb328bf52e8e303c33f86811d1a1d041be8a83125a3b7c1128c42ae8f4e74a3255ed93e657b210cc2192e87383c0fb92ac843307dc5c884db18321da461682192e715b766138769237e18a472696dd15055ce630197250cee3084613881f2e632b9cb95ca351f115c966108c27103e2d5456b90b711aa3b8420a572197ea136c60c8c2d17221da456b8b1916aa30846138a9d8fce1b8c7c48a351ade34cc9528e191f86393423486471539432e61f8c4c843307dc10c90caada30bc44e9566ba0c229a438194a6ac570514185861d1a9a0e6434f827b001d4186382830920c13926621857502fe1aca524c30b0c3928de1f7972a843307dc26d802917221eac10c96d516ee0d6c5e990ef28d2176caa291bf0b6e505c06b82e92a8e29a210cc1f7185a136c60c8c210dc62e443d5876917ea4ab410c962b177e292437184b31c9220a46d08a3715213926607837d0dc6) (q (ReplayFast.packedGroup 6 0x1da43d3830f2c2e29bca49867704825dcc33f86812ce618f4b9c8bf116022cf455f8f611d4a188430f8bc703260624283946912bd59ce5378d330ed209043d39493061e5dcc8ea88b9116a0e6c14c87f12ce54ee69dc8f618e0a53947b08010aee735bc6058bdd158e2fb45a28b0914d61b8c933846f0392394c65a87f303fa49744c79721ad1e2542b0bca6f1a662ec45d98bb72b8e2eec72b9617117159be30e81e514de34cca4986770c5259bc45c83070736402680485072e41402618390090c4d5ae60f78e14a92700643819492acdf18745378d330c5222e43b481f70f4e0c3c0f281d5116a585c1d687f105320e6cb37867f0d0259ceb3996ab860a514ab39ca6d19e229d451c8a4f005e271c00e96f6acdf2f745638bed168a2c24535846f1cb6072487d8f58ac2f1fc45378cfb17622ecc5db8ab315ea2cc45dd846f1d4a169c733c15b2849075618780290cee1e9c120876922164e740348f7d1cce5af433b8029221601a40a6939d1efa29b46788a6f136e34cc3d6968b2d5618849dd812302ca05847a0960907d643a41d191f91e961fc41bb8375103a0ae40ea82692aa226644e3801d12a1582653c80951ec320dcaa84f4192463452733c14d14de35bc33b8bb117662acc5988bbb08de1b8c9338e7928360a5c4a8898f03fa0724b5e8a1883cb00a430e87ad0cee136c0fb87a70ed20a241738f4115962d2460d8bb92c12302433f889f14de29b46998cf123aa07947338ba31e1e4b4c32092f29ccf2ee45868b491596019c14494b90092399c31486412a765d8c7b04e67841a3b2ca9497772d6a399a0f2c4db1772306ca8081e51e1e2e8ab04cbb916922b2c14487ad0ed24f7c5f7889f14de29b46998cf12c122e8c78792d326ba19149795609a7be2ee41738063041a58247be96dd179a56047a59617148158263148ecb2a524e4e4918d152ee20cc4bb980e29e83018c014861d03ee1da47a0939318461b8c44f8a7514da28e467889392c120d045d5560980ce0834a5c960914e6572ca2e49398e06143c22f893920855826b379112a72719dc30e8f41005207dc3d387692d721884b0483dd015616e21eec6211efa0b9c0318067028e4e4cb34819303125ddc42c843d07b9582630f850d0c423df4173806300ce54ec106881d106e1f5c2dc94b9113e588c0248a7514da59cc1278a3919e25822b5cc4db0cee18747a093df051207dc3b486292d72227c5378a7514da34cc51c8cf12eff22e445a87f12efe19fc3408ad91e1e0eb45d28b2d155e2bc4b7b4ad995662b62bbfcbb71e1e2e8256ccb9715ea2cc456c8bbaad7318a43b4820d113e29bc6998ecb126e18a417380291d965dec381850f1bba2c7c21b94b928b94f7e033864b1a1e3df4b5c957927bd3d06144861d0cee07dc3d382410ed23d047bb889f14de29b44db977f15b62c746118be717ee2f043718eb70c42048cb2382f906f6297c0e6834124b95dfe3b481f70f4e227c5368cf114de34cc7bb8f7d00c65dfc9c986210c3e3dac0a08a2d285e5de4815577f85ce444cbbb881d073622e462795c683cb3ddc7be81f705ce019c3d3820d2efe188430f81410a1a50bc815858904de0794a89577faef6571cb9c91132efb2074627577b841a3b2cbbb9050aedf43ec5264f419e8218740fb976f00c619dc3d3977b0cee3df417380632efa248c9c987052226539442d88370db606d4008539380fa4e4abbec3dd2eee3922bbdc6210c3e5aac7b58141145a003ca17977984de1f7444485d6aeef080413982b0aedf19dc3b496dd2ede227ab6ec20d05ce018c033892328d25b74bb896b5066240ac071576f94da33c453a8a39041a19dc7be82e70ed25604828870504e60c148899671103a582610f88d727021b02ac0c20d0c425aac0558141001e50bc13794c70fb93d06144861d0f5a07dc3d382410ed218a4b048a511e825dba528cadb163a308c5f38bf717561b8c2378eb7113e3d640f98a6f14ea163c2c6892f21f633ec6cb8ddf14a2250c2d387f7018a5602bbac04309895dbe31482e70cee5a9445c892307365dbc381850f1bba5394b41843b036a004abb7c6292d4a0b9cbba81b50d9e5dccaab976f106a20dc008577585ce18a4b52892311720e6c21f5773836a1b3ca179556aee306f421f576f94323c3c52e56098ed23d04b0457438e06143c55156098c061da40fb82410f4e187414486ab061e5d7c10682e71d965d0c158870304de5394b048012aebf2b6c58e8b5918462f9c5fb8bc10dc611bc75b889f1eb229bc53a8885136e28e492e81cb039a4e04469855710560decba5c1830d0d5d0e10686ab05ce19dc3018ecb056209cc137905129ee189c286800f2c1305dcb6e973d2c12227ab9ecbbb1a9e2f3ab6ec923036a3452b04d6dd2c122ecab6ed63114ea28e4371973b14da33c47ad8ddf08de023434397331abd58c65d88d4f178953de183975ea0a300e401e824e8c3b19dc26d81f70f4e1da430e87e5100256c444f8a6f1ade34cc6848da7955a306a684c7e5116a18a4a324aad98462f9c9d88bf68f9b05ac36d461d8cee136c0fb87692752187460d87cd2b621acc5d1889f14de34cc684862918f6188430f8da714811f3626d861d183607dc3d38677275200a43b4889f14de29b46998cf1155a2e8c828950111720e6c684946529ee09f413d8a410f9a) (ReplayFast.packedGroup 6 0x499c7ad8aa1192a19fc34091d518c50d9e5368cf114ea28e45378d330cee18745a88b1515a6307c9338f5b06ce505cb328c7b0c3e3af409e814314ca01a429684ff00220b841188aad174e48642d9867706a62f4449185d90da92ab610185b90c930374b4d436794de18746bf83668c3b34cc6b785970cee1f9c57392f5103e20945a68b110c922f821b3c28914da33c453a8a3914de34cc5a88b1515a6307c5d392671eb60d9c2d9cc950cfe1a04b934367974e0b9c03186770c960d4c63d8bd1077a248cbb880e10bb216ca189c1d509b63c4c0fb87a70ed2180c1898acb16922c3460a952b17be305c60d8bef113e29bc53a8a6d1a6640cc51c8cf11d362d3c95c82bb0aa6125c0c38b3b0d0e26544f4863d1d1a22e43f787ed06ce13e4b7e44919bda2ab2189c4db03aa3c4c0fb87a70ed2180c189861d113e29bc53a8a6d1cce35bc51c8cf115b62c745ac8c2318522f9c5fb8bc1155a3a6c5a792b91d6e11bc73e87eb0921399e789824114de29d4baf8d6f1a66377c7338f1314de35bcbaf8fc314da33c453a8a391a6633ec1878ea52c2e325433f868123aa4fcc7468db116a22c5460f87f32ded3a961878a6f1a6635bcbaf8f1304821aac7528ecf1d0a393414a97329d4b1aac5378d6f2ebe3c4c5f18eb71ca607bc14b97728c3b075426d8f1303ee1e9c12087691d3a29bc53a8a6d0c3a35bc51c8cf115b62c745ac8c2318522f9c5fb8aad1d362d3c95c8eb708de39f43f596aa8c3b29bc53a8d6f1a66377cbaf861d1ccf38b47ab863d17c62e9c7299219276118765378d6f2ebe3f0c6998cfb06ca0c3c30e8c9527e618f47468db116a22c5460f8be311723a942378e67286932566058c0d158e2d14b8a461d861e29bc6b7861d0c8e32547abc7e725ea394c59c971517c132565378d6f1f8619dc9ce8c7b16a22b4c5f18eb71ca60a5c4a6898d03fa072475e8a648c3b34cc72688b917c60e6c75b81ef0c390c4e789828920120c4c56d8b1d16b2308c6148be717ee2f0475b846f113e29bc53a8a6d1ade28e46788e7d1d362d3c95c84918576072c2a992152cde45e2189c2891e26180c189889f14de29d45368a3919e21244a318c0b181a2d147ab4491913e29b46788a75147229bc6998289061e0834b0b97730922475431e8c9486270a2478982410c061aacbbf831286331c6c18c88b6aeff1aac1448603041a227cbb9c30f1e26090453784912e665d7e5f88bf3167a2afcb8a573394de35bcb9992f51ca62ce45f0971517c55cce3238a6f1ade3f0c5368cf114ea28e44db87e711662d445698c1f17c62ef472d894d2e663d6c65a8993131a47ac0fe82ff06e512466998cfb1c9a3b2c248500985123c4c804889f14de29d45368d6f147233c46bf946315b62c745ac8c2318522f9c5fb8e9b169e4ae473e8cb508de5aae15d81cb242a2cecb37d1392d1d518e716863d0c86325655f8c94a013180c8048b1d16b2308c614889f14ea29b451c8cf11d362d3c95c82bb0aa6061c343500985123c4c12086031afe0c4e44f8a6f14ea35bc6998e2d1bbe40249d888b70e364bd438c815f0626149c5008599167a451a9d8c7e70fe22d445698be317e611bc3238359125a25144f980430a8d40265368cf1174a2e9c5968f57ae664ae2716cd6f19f634cc72688b917c62fcc5d38cb508de0c742d34d7f841a019c999461d99f634cc726849197c62fcc2378e2c83ab19dc0fb87a709b61da40ea87e510ca219c400901d09223d5c60d8bef03ca227c6bf8c08892307543ff901d1002219c43287e50c3a19dc26d81f70f4e09043b484911eaf505cb32861f02c647242dc4491829a19dc24881e5113e29bc6b78d331eae2ab445a92d32b8d3d5e44f8a6f1ade4bd45368cf114ea28e46998f572c2e22dc45a83ab2ca6325460593b117d9325633f86810c7a19045f88b01167a5bda0f2d39d0db6058431041d58c3a19dc26d81e52926075464a941728c6599264ac61d09b607545dc8c1b03ca00a433b8769113e29bc699900917463c3c1ac86292a022dc488580690372179464a500983aa18740f294930cee136c804862128c7187c2838069026e04ec7b08a40a01307dc26d8769113e29bc6998c1b2926518ca8088b9073659bc1839008acdf524cb558a40a8c700a4885939d00d24ee4b5e8a4083ab0794014861d0f5a19dc0fb87a704821da472481d515b62c746118be717ee2f043718eb7113e29bc5368d6f155a0a5c7ab830f05e607cc5288a5f21f614ac52687f69eaf2fdc5f38c230dc63adc44f8a6f1ade2ab414b8a75147226dc67d846f17822d6458e8adb0f5a180c7ab8c110cfe1a048a890792d1e43b28a8c8850b1e49740e581cd2702234c415837b06e6253c0a991509eaf2fdc5f38c230dc63adc14b8b5915b61eb430186ab22165d7c034852b029a43b2724d4172cca187c28387610b7107563b4889f0c3a0794a49867703ee1e9c120876914de29d45368d33147233c40ea8e492cde18a4ae3946314da33c453a8a3914de34ccb9c87051ec205dc7ab867f23aa18f43208bf116022cf455f8b9d1eb62554b39d2191cb53d5e537860318162d14bb982f32e663d5ab37c8b9116a0a64bbf4e49a92600a433b910b273a01a4b5e8677277219dc52e8e492b360d6452c41d583ca187433b81f703aa59bcb3994638c42187c09d9462ace7))))) (q (q (q (ReplayFast.packedGroup 6 0x7540fb87690dc616cc77386cd113e29bc53a8a6d14ee35946b78d3324ce33c479288d91472235415e969519be5cec30e87a917da2f1c7bd91f9255d1b363b4889f14de29b46b78cf11de62364885974e8c3b1da43718ee706060c3c75b889f03de008c5378a7514da29dc6b28d6f1a66499c51c8cf11e4a3bcc7298f5b2e7623643f983e72e365d5cb96910b1b5a2f2a2d9c1f703aa1e9c3b4889f17b22ce457e86e30ed229bc53a8a6d14ee35bc51c8cf11e4a3bcc7ad8da111b20f9cbab910b04f3594cbb68bdc83ab136c0fb87a70ed2180c0ea8b1916aa308460c8be5185a1b8c13c8c270fce207c2d98bf50d9a2ea430e8bbf285a4b4c236846515062a1453e8edf12ae33c420a87bf11ae154cb5084f88c3b309c4038c21103e1b8c5f28b5516322b5c1b2861d146a2a3c20a8e9b11ae154c15d818700ea25544cc898e900f201c61f9218931f1f9c9148c9b0f820edc5238e5b14563a52366cc21103e30b433b86cd177e2b9c99a46cd9842207c61686770c3a2a3c46b83e714921b34a0b96651d7a5c4430f85b9028629a4a5c8761009213fc8dc46cd8606019c1069677229516ce6108c27103e306461687e716aa2c642378e5720c654c470c8553030e289c3438cb905763a6a13cc1d5185a19dc0fb85b3131e2ea45188bbf05e61b34a0b96651efa187c09185070a1a01a409b813b2c7a29a441b82e104f25c747b083e70fca52c2366cbbf1752136c60c8c210dc607dc3d38be516aa2c6456b86770ed20a2440093df181e19fc34086cd150628ac74a8e670c86269a733ca7d136a2a0c4d28c0f0d0219fc14487ad18422d5458c8ad7134e0bcc1d483f71c6a3e04b2e882b02a201d418f899923d51b3633f8ba9177e0bcc5aa8b1915ae19dcb0586290c821884bb186cd024655645474a31975219dcad8880105ce4ea46bf83bd2b51263e2d9867703ee1e9c26d898f282e3df430f96370a0e545a4c7c1d503ee19dc2d98981177e30b426d8c1918421b8c3d38be516aa2c6456b87690512018c40082e727be08340148c0f0cfe1a04a5c8b77131e2a0c5438a2b1dbe3c9474a8939134e069473386430d6e20742b78a309ccf0fdcb014a3180ce444ca8995cb14d1269e72d909b12aa20acb01498f9cc64754340867f16aa2c6456b86cd1cb62a444aa8edf105608b49c049818d6656c22d9c1d5185a136c60c8c210dc607dc3d38be50ed22fd423785b3131e2ea44c092190fe65b7a4c0cad716322d545df82f30dc626045418a2b1412274c74a8cb50b1e16340f9892f129a191c063911a93032efc17983a908de1b8c45c864513021c745138a3114be269c2cd831e93032d549ae8ad71cb6264c4b882f3075211bc3d686e31632180c4c081f3140a43ec4e989b92a72060c8918130931f07542d98bbf17ea30b40fb87a717ca136c60c8c2116aa2c6456b867704821da4301830f0d96303c0f281d50c061da40fb824109b62b5c58c8b55184230643d38be5185a2fd42d98bbf061e1b2c6078677131e3256a498c948d9711bc37187410c7a395c3f98e670d9a2a0c53e8a2b14123b7c4da86ca9ccf11bc3718a91151e28ac5048edf136e1b2e65a86cb0b3d3256014939d1929263e0ea85b3177e2fd4616867703ee1e9c031820d131e303c7bb863d0c42187c7b58a2d0bae2224445832907360a846338e5d903a38d24c7c289061e2efc0fb87a717ca136c60c8bf508de30843718b5516322b5c33b82410ed2180c1898a8314fa28ac5048edf136a3a5465a86cb0b3e274c32382ff2d211b2e92e858d039607349c088d30aae515c0c1915086270834173806305120c3c5df87a717ca2fd42378b5515ae09043b483131efa5b745e9958121d24d7c53487f112a20724889898f103a07f4abe8f4a8b6707545fa8c2d03ee1e9c5f284db183230845aa8b1915ae19dc3b485b31752316c60786cb03cb2194433880103ca4072365c6cb2e8d316e23786e30cfe1a043a0863d1cae39743f98a831456282462d4e5d8dc648649ae8e5b12aa20ac6f68a35151e39726f6c46f1ade33ec62d46cba7522ea40fb87a717ca136c60c846f18421b8c5aa8b1915ae1da414482e71afe0ef45e986cb1c8a2a0c5158a091d2a316a646c5a70b3e031c74046cba75218a431e8c7b191a303c53491131ec2216442d81430db6063491545b383aa2fd461681f70f4e2f9426d8c19184219dc35985b30fca395cba38c0e8b670c0c0fb87a703aa2f9426d8c1917ea11bc6168c210dc619dc3b486cb181e1d0431e8e570fe616cc5488a8f145628246998cb50b4e22e40f795e48d67200435946cd8cfe1a048ea97631cb61b3446b4d7f84ea1d4cbbb8a68992b442c03493b92d7a29a24c0c46f0dc64d740f98e5b21f6279c52f82f7124e125c4c0854f09f916ce33b93a90d96303c33f868126c2141c1b3d5db0c4d0c4e3148ecb1a9e4e4c5e941d589b61da40ea8313182a305c44f8a7514da28e46788e9b06664ae2189c1d509b63c4c0fb87a70ed2180c1898b59184630a45f395ad113e0a2e5378a7514da35bc8198a3919e23a6c5a792b90576154c59d8497132a27a473583f724521fac145871a86270c4c0ea84db03ee3a747898a6f1ade3bcc3d3876906ce29bc3d387690c3a29bc6998bbd0b662ab63f991ce8b671da45368cf114ea28e45378d3316a22c545698c1f177a) (ReplayFast.packedGroup 6 0x1da42288c230dc6227c5378a751ade28e477984fd0a95214e6e6885302863d822d9c70504fa329418490450fba143403187e52b6232cc34f81ef00f255b22a5c8d511b220741f390612c5629ca27ec50f127204f432b862488a313f42a583130112075426d81f70f4e1da446a88d9103a0f9c44f8a6f14ea29dc6b28d3314723c944c7845111aa207446c83e71a66263c830962b0b66293c518c7030a1e3df494690348b6723641f3962b11aa2074699898f2d2a35bc83082bd0ed21b8c66f973b1b4216cc90c85b10bbe28c4366c6cd23a128c61ac8b6e931f505c40091cc8b675cecb4a8ba114ba432428792311271152e04481d503ee1e9c26d876906061acc4c081e5282e01943ff850727ae1144597934f23262b142a094bf03822c6c44f885b14da1f7caf48cf1070e257c6e18a7889fb022426d81f70f4e192c7308451804e4724918901c83cb1acc0f2431383aa07dc3d3876917ce0c4c2288de317362ec45f08b3915fa2aec3d68da11a1111463d38bb117c22ce457e8abb2c4e28845418a91155a368446c83e72d8a28c45ee91d52ec619048bd431383ee022418987a721c10c4e3d383030d66505c0f287ff0a0e00a4597934f0b62298c381950683cb505cbab8f6700d20e34b099605004d02263d681d509b607dc3d387690c06022456b8b1916aa308460c8be5185a2fd43718ee706262ea418b8a8f11aa236440e81e51c422efa0f2c3e717ea30b45f281e5181e395c3f285b283cb0f9cb15868903ca59aa18bc46f0dc635bc6998cb51f8648649ae81f31cb625344f390fb09fa280417b892f092e1142189cc2d17ea152c5df907b17ea1b8c3b487a717ca11bc6b78cfb1a6632d438c81ef0fca0c5c34483131929152e616854b151e235446c881d07ce5d5c3ff85b3ac5659aa2a5c6b30ed21e9c5f286e308de35bc67d8d33196a07bcbaa8317981e18f445c85a707363852044c7ad03aa136c0fb87a704821da42d9854b01120c5c85f8bb8862f1eb42a586e3062e2b6c58e8be717ee12445e08bab1d6e0a5c179889f03e62944537852b14025dbc3fb43178dc61eb44c78ee7062e2c0459e8abf17662e74684c89f159b0bcc1d48a6f14da34cc4d189b724ce33c47878aad11b245e484d899502ba055418f81f32a710c5e3718ee708de3adc44f802314de29d45368d6f19f634cc9338ddf147233c4729808d2e7623643f983172eb62e5a4c7cabb15fa2ce45d88bd91736227c5378a6d1a66499c6788aad26ba5d922a5cb4d159e2f8460a8bf118462e9444f8a6f14ea29b46b78cfb1a66377c678921926ba235446c82bd04f2396c52b882d0aaa152c9d642799d2a22049ad40898ed2022460d889f14de29b46998cf111aa236440e83e720c258ac52087030a1e2a8c3ed87e304f640d468440898f5a1e9c12087690dc6022456d8b1d16b22f9c5fb8491175611bc75b81fb03e6294429587f7149a294c87d972081131b8c3d387690112227c5378a7514da29dc6b28d6f1a66499c51c8cf11e4a337c7ad973b1b422364b4a8279131e1ea45f68b9d178e3dec90c92ae931f33c446c8da124ce34cc67d8d6f0dc611bc75b8e53052e5c6c18b972d174109e613c8bd881131b8c3d38769131e227c5378a7514da377c51c8cf11eb6368446a88d901125cec40e8acd0f522e741a98bc6959b0f9c6b78cdf24ce34cc67d86e308de3adc729808d052e1f94b8d831717320baca2389232aae36a421d857f04f64b7218bd35d03e6396c87d8a5f062e168a044cbd917362ce457e8abb1a66499c90c935d01111b361ff89548b671eb40ea84db03ee1e9c3b485b30d9a2c745ac8c2318362f9c5fb849117821b8c7738eb7113e0a5c5368a7719e23c9446c83e72c6a45e45188a0318222d0c3fb46cd8b66075426d81f70f4e1da456686cd169a2c445678be117e22eec44f8a6f14da29dc6998cf11e4a2ab446a88d907ce0af436083fb146223bc605930711712b3618787a70ed22b2c5a48b0d17be2fbc5dc889f14de29b453b8d651a6633c479288d9235a0f9cb1c8a3118122d0cb964a31931e269a366c5b3061e07543b486e30d9a3b9c518889f14de29d45368a771aca35bc6999267147233c47928cdf1eb65cec46c9695159a2fb45d98c9b955a5d8a566c8d924ce34cc6b786e31ca61fccb8d972d2eb928c636685b303aa07dc3d38769131e2b34034814d1bc61b8c77388d511b220ac1f389a714622ecc8d68bc694631b8c2378eb7113e008c5378a751ade499c6ef8a391ca60234b9d87f3213628c2566cde305121b8c77388d511b220ac1f3861d146246b45e38af9166a2adc44f8a6f1a66499cbad4a3197662acc57a8b31175e227cb8d8a6e8c3b0b9c30e46cd8dc616cc18781d503ee1e9c3b48bb10d9a263c6f191ad11b22f141f389a785d6248ca348436931f161456646cd97b22ce457e8abb113e594c5ee8a6f14da29dc6b290f50e8234cc6788f252e5918761e68923086d16ce3b484db03ee1e9c2d98be717ee227c53b8f2514da33c460d849118461b8c75b829716b22c7456d87ad03aa3b9c46a86cd105630445a187f7149a294c4aa895102fe4bb22d9c1f70d66075426d87690c3a16cc44f8a6d19e2235446c881d07ce4184bab806529e21c0cb158a4e8c3b1da444f8a6d19e2235446c881d07ce4184bab806529e21c0cb158a408b67)) (q (ReplayFast.packedGroup 6 0x114444086e71ba63d6431486ad0c3e4eb4283849d2ece276c50d8ba488a31a042378677295a2eec44f8a6d19e229bc4db8cfb0ffa3adc228972311ad11465888b4d0cee1eb440e88d31c7a0acc15c84511efa188430f85070a1a59a404c445183de18a46368f590b4e444c44280b706f60dcc091839b063a35343138ba50132143c03e8307065d061e33b86e3062e227c53a8a392e7629bc6b78cdf14da33c46ef860303ca114424886cd11ae1d0c9c08187057618742a984bf08de3adc729808d03960a5c621913905ae3d62366c6770c3e141c28685890ffa5d9c31081231efa227c22886e3062e29d451c973b14de35bc66f8ddf136e1eb4458881d11a6155c41596690d9a1a043e1846f1d6e394c0468297129e24d462182d712ce295407f47c38c42048c5d98b9d05e656fc8c188ca8d9b2edc5d0921d2b7e0b84ace8bca8923227c22886770dc60c5c53a8a392e7629bc6b78cdf14da33c46ef86290cb624e424888d70e864e040c382bb0aa618742378eb7011a3d640e5927a8c3b313c5d944bf968a1a1a248cc6d05ce18a4371889f14ea28e4b9d8a771e4a1ff43d68603103a234c2ab882b2226124434084bf0b67024c04786b6897f31b414486290dc6227c53a8a392e7629bc6b78ddf14da22c4301894f126a310c4b38a5501fe2ecc00d809d0a962e741798a5f0b2a119424b8719097e15cc3fb454b98da196491a820d060e0ca207fc6e3113e29d451c973b14de35bc66f8a771e4a377c67d846f1d6e394c7ac85a70fee163c89c80550ae64e1c0f984c501fe0322248c89f14de26dc5db8b4517da1a1c2378eb703063d640f7888506ea0dec1cd938888a319dc371831714ea28e4b9d8a6f136e29b43fe87ad16722f745ec8bb10cfe1a04228861f0a0e5d9c5cd82f314be124446983f90e8624d44ef970489230bcc3108123119656fc8c64451976229b46788c6d189e0a24340867f16721b8c53a8a392e7629bc6b78cdf14da22c441589351886277c52a845117360bcc52f9705227236140e58f8b0e3a14a43fb44519b6e0d1c8c643178ffa4ea450383c905ce09d4bbb91df0ea6006a0f2c64f03ab245c656408989b61da430181d50112079460c9725185907963b481d50112079444f8a6d19e2235446c83f70e590c4e55d8b3917c6207c46a90b72b85079604481d503ee1e9c26d876903ca569c3b484db0a960c5c1b28f130c0611445a68b11159e2f8460f8c0b0fce3ae444f8a6f14da35946b78d33206633c47bd8e951c320c4c74288d5138611948e88827104a07cc4c989e704ce13e43e144518ed2136c2a583171e26378c46a88d91b42207c4158b51162a2b4c5f18c0d113e29bc6b28d330d9a0c4e3f98eb9052a22da0f2d5a7062e3c4c0f2831317c2307c5f887e71ca10c5ead68f648627378c789860311aa23646d0881d103e20ac1f38b51162a2b4c5f18bf308de227ca9b8a6f14422a0c6b7831726ea394c5d3968b0fca1fccb8d8bd105d6269c296955683cb0904314831303ca2f8460f8bf11c9a11bcb0c43139e262b6c58e8b5918522f9c5fb95ad092255042378eb711aa1fac3f481cb1eb22a3c6f6925c83cb378c3148f1311aa23646d0881f10560f9c5a88b1515a62f8c5f9846f1b9e227ca9b87f314de2884541971b1c5a4dd45e8861d2739022618981e5177e2944607876903ee1e9c5f281d5185a308426d8c190dc63b9c5aa8b1915ae02242cb87ad0c0611447108a91151e28ac76f8d33136e16cc7798e95155a47544a88933133228c45d485b92db2037cb2f89390a0e01a480e8a6904e61c14182929690a75b644298835106e560c8b44a3192ee0bccaa1965d13a6029c098859500e2001413448538b725b6406f965f203a24e4283850d2a7629a438296428b6735bc6998e95193511465df87690c52505c329865721ea20041738bd3005238845488a8f1dbe34cc49c960b041a572cbbd41e58ed202241898c2109b630643718a3115223b7c5158ef309fa0794b158a6910a611420f2c1f709b602241898c2d14622a3c6998769184230643718a911dbe28ac77984fd1542079441a88372c7a066ca6a41e587ce07dc26d8089062630b45188a8f1a661da46108c190dc62a4476f8a2b1de613f45508a510f4e16cc534814518f64c749a78d4d2bce141c2c4961d05c207945e9951317522b163f28c4c954318a4a0b88b910020b9c1cd8d7e94630c4c04481d511aa236440e83e72c561146830966b14d2200480e850f282e48c2189c1d509b61da4189889f14da33c4ad184db0626306c0ea876903ee1e9c5ef80890a96302444f8a6d19e223641f388d5103a29bc6998b0d16922b2c53b8f251e0e4184b158a3114810c4e3b48de314a211440ea8313011207dc3b4889f14de29d453b8a391e4a2a84b3f8ff714de35bc46c83e711aa20743d687690dc63bcc56296471b421b8c53a8a392e7629bc6b78cdf14ee3c94b4a8d3311b2499c5668c9b172e48641ff8ad8959b2edc5668ba0958b52fc2dc80df2cbe4074283953b28d241344af4aa1ad2a34cc46a88d9057a1da45508b11159e308c8648c0a954323546b788d9057a1b8c66f973b1b42591ca0b82890c525a54699926721925d8445c4a518112136c0fb87a70a95263e32585b10b72037c80e80692a760b9cadc454b8c965a2c8e48aa088a31da46f1808903aa) (q (ReplayFast.packedGroup 6 0x18ec87641e595762bf45f1881f03ca227c5378a7514da187c6b79033147213bc3df87eb19e2055a0f2c9172625061e78982410c0618a432c8c6d0c9e1954144889f14da33c418b96f301ff29dc7928a6d19e229d451c8a6f1162090430181e52e76061cb4a8fdf11b236845f18c0d17e62ef407f917883cb33ec6b78b4d16222b3c5f08c1f17e239f42378eb71bda169c0f78ba5016e48d4198418794da33c453a8a3914de35bc66f973b02ae09a453a8a391bbe29bc2378eb7011a3d640f288852e7635bc66f89b7181a2ef40c3867f0d020c3c8a84317913e29b46788a75147229bc8198f1306ca0c5c5a48c152a562f7c60b8c0911ae54f43a18fdf0cfe0aec24b8b3b092326544f48451a45239aa18bca771e4a29b46788a75147229bc67d8d6f08a2337cb9d800d2d2a3f7c5f18c0d17e62d0c2378eb71bda169c0f78317174d114667d8d6f169a2c445678be1183e2fc473e846f1d6e37b42d381ef174a0c5e05b8eaa801b29bc6b78a75147229b46788cdf2e76055c006826997e62cf40f2400d94ea28e4b9d8a6f1ade337c6ef8cfb08de3adc04685a71eb207bc05b8885001a061c0f2c81f0515061e67d846f0b4e30345d38ded018a11ac2b989452ee9055e59c8be317ba2f6495c8b4f1d3619fc3408e7d057624d44aa8e5b13be126cb8284692d1d02fe04488b103ee1e9c26d87690f5a02fc0f28c2118322f94371818704d22efc0ab831715222a547928491175211445fa8d3b2b511146515846f196a114438c44918ffa00a4bb3931110de5cd2228c29716322b5c17981f313a643ec52687f70d122d0c607431784d20c5a0abc65502ae2fd2134c7fd005209a436687fd04d251120c3c1f70f4e07945f284db183202fc04487fd0ed211445fa8187177e055c18b8a8f136e188430f81230a0e5d9c8588ba912322f4c1f595be862f2efc8d6912a82af11bc5aa8ad70f5a22c43148c6d0c9e0a246078e2115222a3c54a8a091b2e3c942d38b430d62055c8764187830e281a0f2c0bf011207dc26d8769062e079424e8bb9113e29b46788490893b1ff4014826926de019403385072e6a4d3c597885b14821c0ca78426998da185c30c854a83cb1e9c3b4826903ca18745dd8de3093918763b4861c83cb1da43d382690ffa00a40f28d3b119a23142dc886f02de227c5368cf12e6a01a41e48ff683cb1e9c377876904d21ff401487490d9a227c5368cf10ffa07945d991ad293e2f1a0f2c7fd0d361a7c0f247498f4e1da41348e4e8ddf1da4134861d913e29b467887fd0052235446c881d07ce1874a7c86cd8a0e150443788c48c3b22343ee8383119909a63fe8c6d0caa185c30c889f14de29d45368a771ade28e46788f250a96235446c881d1c1e2a8c36086e119be5cec134454b879209d4b12888d072d0c5e05f808903ee136c3b48317113e29b46788a17177212468d68490862f1da418b889f14da33c4a568bbb093b46b4ba843178ed21e9c2288749093a227c5368cf111aa207418b8f7d0ffa188430f85070a1a59a40f28e21176507962c4889f14da33c446c88d5105620746d08a771e4a1b8c53a8a392e7629bc6b78cdf1c42079225fc46f08d507965d893d31ca63adc17082972b3a079218bc6e3062d12763fe862918da193c44f8a6d14ee33c4792849d18161abc46a88d90ade2074a8f8e08893b227c53b8f2514da33c453a8a3914de35bc3718cdf2e760c5c134c64f2d2a31b414486290f5a22c446a88d91b4220ac70796c503ca46b48bc8bcb178e03fe4b18a0301fd0796b4a8bb717662ebc5a192ef255d02fe26d80bf1832308404486770ffa07dc3d381e51efa188430f85070a1a28b485888592cd23d84b1e8a69027602bcbbc806883cb1e9c5f2867708a22fd42378b5516322b5c12087690c0618a4636864f0512303c33f8681030e2efc0f283f70dc6235c5488a8f1456282476f89b70e3a169c2cf9381014622142c69151039624c418e80c712ee44ba0f2c67718da11445fa87a717ca193c60786810cfe0a2432c86290dc611bc5aa8b1915ae1ff43d688b104821da440e88d31056444c4a7893500ea310c4bb896714aa26644d080911c1e2f4c0f289b9137a28ac5048f250e3a1c642d3859f0fee028c89c8055270e07cc0d480c883cb061c5df82890f4e2f942288bf508de2c6456b87ad0ed2180c0f28ba905e60e742358373139209a4000839d2b7e10840d3813088d735bc5008ac90e3907960c38bbf0c0648d46db820d1c1e51ac5e9825b04de0be41bd837302460e846a68627026258f4287809d00f9061e17387fd27520f246bf40bf89b6022433b84510ffa00a40fb87a70ed2061c5f78bdf113e29b46788a6f136e33ec60a8b0d16922b2c33b8a1717720794604867f0a9618a463684bf05121b8444086ed0dde16847ac846b093a235c8bc80bf213512763fe881d294e12722a5c677142e2ee43fe861f0a0e5d9c5d1854b11a65a022a5c2f30c42048c46595bf12322f3225fc677142e227c5368cf114ea28e432d89392d02127663687fd103a444c520854b17460d4c248ce0f179911463fe80290caa188430f88cd1efa23142dc850710b21d84b3483c92af1061e3b487a70ffa00a433b87fd030e1954310861f0b6216e428385df2ece463a0c3c677113e29d46ef87fd030e2c445678be117e211bc0f28c0b0cfe) (ReplayFast.packedGroup 6 0x29b459087ab172a12ccba6951908d20c0411191cb1b0a155424d4301a1f60c04493472d801a12fc491864d273a51a417486efaee2592a366c5e10db913f63ff90ca882b0034ae8800d186212fc26d8c1d185e0c0c1dd86cd093a105481c8c1d184a1b8c617876927220ca224ecc250dc61da43148657282e3a7c5378a751ade34cc51c8ef31c9a30ac27e901d04ea12741cb46cd897e0eec1878365001a30c420d84db183a30943718c2f15be2d743b48bf90d9a105481c8c2b1bd235bc6998fc30e36393474282950c8e49aa366c00d17f212fc1dd84db183a30943718c2f0ed218a444f8a6f19f60d2c5ca861d8f4e2fa47328eb68b7f085c0f081dd2b1d12fe006954a89770d7c5bd449d8c360514b318a6688d7187c28386211efa00a4a9d885d0fae16e4b6c87612b16299a20acc7b1efa299c13e830911c20e5c0c9813d203a3d821a9cf61293a299c13d8752866b0c241cb431790ce1f346c542b583364432145c2c9072509a61798a5e83ef0a844448c6683cb0b8c41b920a83ab195471c90b1118a362c76a816529ba16e20abc5f12b19040e8c785b881ff3dac2eb40e18026487205fd01d106e41b2044d447080210ea013c20d049d003626d876903ee1e9c04480bf001a30845f28c2701fe195469d8bd302ae19dc7ef8f6d15222a544b78edf1e4a105434f80e10206009cb2c94dd10ca16fc77892e11c71040e3448c0f0cee16c42dc85df016e2ddc0d486b509760cd408140e18caa4c4c4328029119a36742d885b9079616fc2ef80e1030f3b44b844157811203fc32a80bf001a309c61081f70f4e136c310861f195a048c8e48865119a0e6c0ab8bbf2872061a0abc6550c4216e42d88d9d0bbe463a07fc0bf001a309c610881f03ee1e9c5f284db18322d5458c8ad71e26022412087690c062fd423780ff02ae19dc7ef8f6d1dce2a445478a2b14123b7c8198e7d196a38a420a81cb0fca1fac24b8689181e07540f28bbe83ab2d5458c8ad706ca36745d48c8d0c7e396c4c989e708a1055e3b484db03ee1e9c04480bf001a03fc5f28c1917ea11bc6138c2116aa2c6456b8f130482055c5df81d5181e061c5488a8f14563b7c73e8cb51c52105474d81cb0fd6125c0f2c1e503fa49744c491431401061e0c38bbe83ab2f945fa846f184e30845aa8b1915ae245c8f68ba905e6061c5488a8f14563b7c4db846b1c5210543f2849922f2232a0c3c81f1e9644aa0abc76909b607dc3d38089017e003407f8be518322fd42378c271842207c5aa8b1915ae3c4c1b28187181e055c7ef8f6d15222a3c5158a09206639f465a8e2903961f943f58d9d1752187c64684ef0c7e4e6c3e2415797ea2f9460780ff183211bc6138c21103e2d5458c8ad71e26090433f86810c42187c09e84ef1b1636745d481d5257254845488a8f03f63b7c81981571d361f1416b82b5188507561f3914b12320f046f841878cca022207fcbf5184e2f9460c8c2116aa2c6456b82410c5231b414480ff02af11bc78992b92a422a445478a2b14123b7c73e859f1d3637b40e5925c81ff383c8a5400d89b602fc04481f70ed2003433b95a70cee1e9c3b4815701fe34ecb1640ff8cee3c4c07f889f14de29d45368a3919e251040c388d911aa1f1c39682bd274a0fec17981d5169a2c445678c1f17e22094237846b1885075617988d91ade3f7c66f973b1b422d445f984bf22f103fe78986290cb231b4327828901fe227a0abc6770f4e1da40ab86551a764c4c4328d9d03aa5c7c5d241d5913e29b46788fdf17a20d4c5d341579e2609040ab889f0cee29b467892770cee29b4678818714ee3c9453a8a3914de35bc4588fdf19be5cec5a88bf31d6e394c34487e5052e30346ce8b4305162e9a0c3cbe11fbe2f8a0abc6030c521964636864f05120c5a006c0bf011207dc3d384db0ed2061c00681572a56227c5368cf12d01055e3b48365113e305c5ef952b182a2d24789860314de29d45369033147233c474d8b4f1fbe4ae415d8553092e2cec4ca89e90c3e39ac2779229051e1efa006c76909b607dc3d38089017e061c006815703aa2eea0f2c2f303e637b47418a0082af02fc006876909b607dc3d380891e26055c0f2881f04d234ec74e8a6d19e239a2134c603113e207c53a8a6d1bbe33c41348fde83cb02fc006876909b607dc3d38089030e2ef40eac621195a048c74e886514de23344db91c482af02fc006876909b607dc3d38089030e2f8c0ea81572d9107560fb87a7017e2f8c00680891a765b146798e9c82af2f8c40f8bb115fa2aec78981d5113e29bc53a8a6d0c3e35bc8198a3919e213bc0ab825f0f8900363b484db03ee1e9c04480bf030e3c4c120800d183e5b345f08c7b0ed207945678b11169a2fc42378eb7113e29bc53a8d6f1bbe39f472987e50fd636745d281f31bda1994605863f0d5a0b5c72d84c5128a43ecb4b8042801b02243b484db03ee1e9c05f818718f60034310861f195a050c432885910e223341e49443070e0e0444f8ebd09fe29b46788fdf14ca5c74008428b8fee37b4529863f12a10036044876909b607dc3d380bf030e31ec789800d03cb188430f8cad027a472443285b10b7236748d5400d8f4e09043b4860303ca199444f8a751bbe003440f826985162cf4237808c801b29bc6b78cdf11622d446068bf31d6e394c14b800d0c7e)))) (q (q (ReplayFast.packedGroup 6 0x34126894514625bc403483e1111a141cb2f832a946320cc889820d05ce2b64a7287dd0fb6599c150850f1462414256cc703298e033c8284945801a20cc014824b0f565dac03491130b7e285c1268769113e29bc6998945158b53943ee87db2cce0a8414f850f14622a865399739143528c6a7b800f0d46188250dca191a9e29e24a2c00d0f5622243818a1a8b7f092c0068833060616fc0328063027a5d5c7b39289081a57a413e95af0a1e55322dfc303049600343a486b3078625142df80e306551d2601488332de201a444485072e6a57a443788f48b7f092c01487ab2ed601a400687ab1066444c13a94ef18c2222450d424b942e0034126883304963ddc48685bf0e9205cc0b68d15158a1f743ed861711f24f2c2048f608e933ddcb788a510ce916fe20288f90c323142126c8ff0e91092e50b8f77001a20cc2df87ab049618041269493146205cc55087dd15b20c149e34c8dac622f9a56cc17304fe01fc18393c6954305cc44693c694633ddc41996f10cea222428393cd1f8d09361818ad91eee20ccb78867511121c1428387df04f609342068a31272e4bc41af8094849b5bc4381922284973ddc1259493154205c40b9816d0662080c1268117168703c401d4aa19eee524c41996f10cea0f8444687050a0e0ca419587df154224a2125c30304962b660b881730655092e1818f7710665bc433a88890e0a141c29b87df04960ca41bf8fc68497092c56c887a8b7f285c7bb800d10661e9c2df8b4302e205cc56287dd1db60cc25a1cf77001a5bc433a8b4314a3222428393ce8b7f1e9c7bb800d0b7e29445a1806526f92d0e7bb800d10665bc433a88890e0a141c3ef8ad994623f1a566cbcb1a9e2eda564c17316152b164468705042e5802550c0cf00fd294618196011eee20ccb7886751112160c7dc9232946323a4a19862694371a742f4954901e2134a50bc00d1387242c419868d1e9125beb2f85b892c7202432d8c6b1191251613a875292631964a2188c691c30b1c0f1823e91a7051404048cb8bea16c23fbc80911991f3623087208f8f17ec06c81b91fb11d269e493108ddf0834034461d954656c22a5d3f7282d136e2f494b909b611dcafd44dba9721cb4a68923a897f08c4a5444bb82d205ac195449d91163f24afd441596ca2d9c6a78b78801b003470784be82af20542a5400d82ae136c0068c1d184a1b8c6178769186210543d38be9093a304c44f8a6f14ea35bc67d8d3314723bcc25d861d17f256cc1758c2f183a1b8c3e394b90b721a6c34f804901be413437790391d7222dc0f7839b049e01e44af46ef8b72037c80e86ee8c3b18f42378eb71172169c0f7839b016e0c741988bac8977003420a87a717d2136c60e8769186230943718c2f093a227c5378d6f1d2a3bcc53b8f2514ea28e469981570cee2f5c30e84bb1786353c87486290fca40e4b5886ef8b725b6434f80df0f9912ee3b4800d09b630740ab84150f4e1274617889f14de30c461286e31ade2f5c4928ef31a6612ec5d683af1d0a30ac34d869f293a0b8441b827b158a1afe43d91770fbd12ee3b487a717ae307433b8be9185e227c5378a771e4a30c43718d6f1d2a1874a5c84ba8c3b34cc67d8c2f182630c456f8b5d17f218f4977846f251e0d7c91e894d2a4e169c4b2858f019112763448156882b0034618815709b6307461286e3185e1eac24e8bc3082a1a2430e86ef0fee3a7a30ecc13178630bc3b48bf90c7a227c3a48d36893b136c3d5800d172a30c461784150c3a304c35f849d21b10d4e34d869f06a5127660e8c250dc60c0c1dd8e9f093a1fde5378d6f1de646fa35fc15709b6003460e8c250dc630bc3b48bf90c7a227c5378d6f1a663bcc7268c2b21ae227c53a8a3906060eec81086bf027a051480e87cd92723d8453346bf86060eec8108d5908021a6ca4e461d882a00340ab8c2f12462e5486b868b0d1e5274235c4011ce51056006955282af12fc707815687bb2464467843f036e362a0abc4db001a307461286e3185e1da46188415178618740ab889f14de35bc6998ef308d62eb49698f0f0fca40e43148e491c360f72235c4db001a307461286e30ed230bc0ab87a7113e29bc6b78ef314ea28e4699861d082a30c425f87c70b72037c07f937b185611ac1e68e4881ff222c35f8621145a03fa3e3c6e30c52195ca0b8e4d079a46ec615893928ed055e00681570c3a10545e184bf09b630bc3d58b9503ea1bbc39695e288d74074235472d8bea4cfa377c4db001a07d43d58c31183a30943718c2f0ed218a432b941705d20f3444f8a6f14ea35bc6998a391de6393445a8c2b0fca24e4377954714cd1bbe06b85db0b6d055e30e800d097e30bc32586ef175a0d640ab8b7a8ddf5aecb24461d801a10545e18c3109b6307461286e3185e1da45fc86ef182618f444f8a6f19f634cc78788b90c3a2eb2377c72d001a12fc61786ef2b365c5a377c00d09b612fc39687c712461bbca3485850db606f4b2546ef897e0bac491800d0ddd1f1e49196ff0f551f0e1808e5a8e5b003420a8bc3186230bc3b486290e5a2eb48d1889e8e5b18a40068bf9082a2f0c61884db183a30943718c2f0ed21cb444f8a6f19f634cc45c861d873618743a4cc1317f21da4617889f14de34cc8ea8c1d184a1b8c6b78fc315be2d741d58e5b13b222d453a8a3919f6) (ReplayFast.packedGroup 6 0x21641258c7d11323f1c94884a3030e4fba438ccdf0f5600343a4885910e231ec63e88991f8e188430f840b071628b452c92c1111e173c07b8c53021a07840f3824e9a6f3bbc6144d09945a226452c92510b9d337e00688ff10b2242c3a4824b1e261da43148cdf1d3a3ddc5378d6f19f634cc6848d371a66354c6aec3471799354e72695849a6f0c0c1878c1718522d4458a8ad317a22fcc5f1923d1f864d7c23788b91cb625347ac85a7073643ec4b28c7d1132163c0e480c927c63cbc2e68a6501f22394a404d099e2634dc6848c29174e4a3c5e84d3798362f349478ba29a1334cc6b78e4d15b62c745ac8bf717ce369c5d587eb29bd337e432802910b21d2432994170f56003463e8899186652e41068eab191b16ac9f34749801a1a74646800d0e92337644c85bf09a64e5c95488411c1932360068749158931360428087107e103c47c430d802e006422e830c95cb588c0098eae958b1a7444c85bf272e4aa4420896f258129463468c93113216fc4b79615272e21042f092c092df1a740cb819314b2189a3a4c00d0d3a092c00688ff1216294474e8a6f1a662b646b7896f0e923c4c44c86210c3e4aa452c8193015e55e49708ac517ee306c3b48be7196a2b760f7833095b310acae395011dde1f9c8748bc727e62f2a528c96f0e92003443280290c92188430f8f6b14b125be125800d11fe18a44b78e9d14de34cc2158c291ade26dc67d87491e26226495483e714a22b163d395f894a32fdc5e08c1b163a2b6c18787690f5632346d3824108de32d43f585a70b3e07bc05b888524ba09941b9839b066125be125800d11fe18a43a48e9d14de34cc2158bd510ca00a4a5c835f16f11d2600688ff04963a745378d33136e294466e8621024610ac562896f0e912b16820900f2c51296644c84d32a5d2946699862908563372518c1bb0db5263e205906100fd092e125800d106628c24b7d5f3116d1d265cb8c4d175d092e006883315b2092a126c96f0c41092e00688330b7e003434e874910de0934014800d1066092c7be86212e6a263a125c24b001a23fc66e876904961d2431493849437003c0098a1a931f59a44b7d5790b711d26006824d131e1e9c34e88332b624ca413a87dd0fbe4c9c444850d081a4b02126c24b001a20cc3b48add0f4e09343a4890d05d621ec5288ac512de449c52c4ac5958a1a842c44a5180ca019c5284ac5906623cc47c888927a253948ab4a5990662434550868d1aa623cc47c904111120f9c203936b0fba4f4c77f83a923310f361e68a5892df193c858421d8e06143c10e4749849630ca126cadd0f4e0034419824d121a0bac202932b10f623e444486a10d1a455c3ed424d801a093447f8ac4849b092c0068ac510661da4485889f14de0934684906119be1d2409e896f04f6519435086a32092004c5728efe99bf20cc830862918be36a413d8d370d421a8c009800f19bd34de41990612752292466f4d099216102c20688e311d23d849d48d092b5e29cc572d73915c934263148c5f19be0c2c679cc95111d337e5728a72992b05147c7875295cb29749478a78849b20cc889827518c21f743ef850d049a102c2069175001e3bfc04a9739251d2b76006898f121a2b1641985be94b331b4756498f849641c24b7c7dd111a0e621e6c063106622249f882a1127509364448f7f2551092e00688331462003412588330ed200a452c889f0c9209344868aa1079a505c3a48a50879b192403386b3041a0f344c78d15066203740e0464980c6584a126c7a70052003412680670a0e194c3a4896e849b20cc03486b3049a1a74a9d424d85ce08343598833222629bc699824d0c5219241508c6118ce286c44680d7065919261069113056209bc11f8649065e0c1c81f850f14352966125800d10661eac8778ac514b22b6648685be958b392c0344a59801a093412587ab00523a745378d3321de20cc88996db158a29643148ad911ea23cc9cb960d0d462b7252cd6d521de20cc2dc8c552db254ecb2f86a30a1e58241af8a58958b22248d28ac495b318a400688332226093456c92ab25521a8c5728add8c2e1c0cb3d800f14352b66314800d11d2377456e8a1b943629ca562c88911161f7414f832884970034419824b146321942df4a1791160caa4a2cbe72ca658c2475c6b1159916fe34e8f488497285c0068833049616fc4868aa11ec225143d382eb10f623ac0328c550b1123ae419890d154223ac52883cd1462070468a4a51ade229440344aa188121a8c47c4945801a16fc014824b0f565daca34894511d6018ca498833042e33a43ee93cb04fe2b6403f888b2d3925162df802904961eacbb59469001a243450b824d10661da4ab880690ade21cc2be9113113e29dc7929055087e10dc0cf81b1080e3bfc009800f2e721adc90e48eb880a4cacba988890a0e23aa2dfc94500c600344198aa10fba16fca49806504962b147b086a32cd21882562d6991ab92a862df894500c6524c1258a17001a09343b48705113e29bc6998aa1027635724a2c5bf049600a400689452de201a444485072e6a21bc9e749458ed2003450b8945113e29bc69985bf04962b1464a8c550f4e3aa4300955e958b20cc889824d15893256006883322261da41268a17113e29bc2df824b111a1c0c6998aa115aa02ac6ae4ad99f8e00324a2c5bf0496)) (q (ReplayFast.packedGroup 6 0xcba564c5070c9a187a0e9c00f19b903fe12587a31b82074c12580ff1b8e2eec3d287a3159235cc0fa4ac984961e8c6b98ac883a7092c3d18dc104961e8c6b9824b01fe371c0e987a5172a2b2419e8bac83a7092c3d18dc104961e8c6b981d304962f0407f8dc70f4a07d4564c24b0f2e03fc3d287a31f91074e12587a31b82092c3d18d7303a5229623788a505de297c5138a05196a5ae42d148a588de0cac19480b703de33fa450c1db0079074e12587a303a622844528f9083a7074c125879701fe371c3d287a3112a37b47c885eb07c207d45d796cf172d0f8644a8b23159228b4313861f02ce3ddc80e83e1042e33a49ea4f91a16e174a6f6c24b0f2e03fc6e387a50f461da420d8fc903ea2acc5988b7f17662bd45db95c7172e3e445d8817d86fa1b8c3a08c5b1bda32d47738a1f146a2a3c51586b1044a23647bd835502fa25f27e4c89516462b2451686270c3e059c7bb901d042e524c9ea803f0156531a564c89516463cec814957515a23dfc31096890a0e3ddc564867483a7092c3cb87a504962e2c1a4911881ff092c3d287970f461da407f88a5123e219401481d317762e3460a8c1f17c2308c5e783a3069e5c1c5d2846f17e20d6c61d8b7283a7092c7e487a50ed2591407f88650052092c48e891f114a3f243cb87a50ed2074c2d88629205e2e545eb834f175a30ec1ad8b7aa05f5184249842b15063b7c5a78eda81ff03fc12587a31b8335ac84d946081ff432412587970f461da407f8c151816307c5f88be118461f9c2378dbfa7e630fc71441d384961e5c7e487a32b2a15dc78987a50ed22b645418a7d14563b7c6788dbf2e7637040e98be32d8a4ae20e9c1d3177a2d446618c0d2c661f0a6e0cc172c724ae207fc24b0f4a03fc5c98349222e2de207fc24b0f2e3f243d2876901fe307428dd6eb177103fe3b4824b0f2e1e947e487a31b8203fc5c18abb15fa2ce45f18a9d17d103fe3b4824b0f2e1e947e490c91b823c4c23780ff03a62e3c1a4912083a711bc44a87e7103e38648318a27145e31e401b84930932125c65c8a4313ca2a142e78e9b193a1f0474685eb03a62e245638bb70a362dba07fc24b0f2e3f243d287a30ed22f0c81c902f182628bc63c863d127a2a142d388bb016e0e6c1d48bad16160cac0318f7701fd37065f98bef170a2fe480497308aef2fdc5e38bb317e62fbc5fc90091b810b6e16d857717c62fa45e28bb1204237063f3917c8aef0b6c76d846f0aed25061a18bd08aef1f9c70c8dc1144e207c65c89408a374414180851b13e215da865c01701ed432612587a31ae542fe1fb8bb29ae722542f18d73216f173c84dca2d1efd41462b08f7ea0934e945d6502197c6207c5f4500faa563072804cbf3103e2fe27e4c24b120a29627e3c8170cb223127c7cc872c793a0e74188f89f171614a344f7f8c3e4fa43134f65880e1024b1e4f5785f20e8c87483e9295d3c1e40c82090e713bce10987389de315942894edb97a23b561a18b8e9da330340d48b749d7b0d1c5e84147810a005c28481470c4d3abe1558ea582ca01a274ec5272e813a0e32587249d03243c9824e738ad24fb2734c49f27dd399eaa896a900fd3996598926a9cc314345514e5198ce0a841f04e4f831a065c08f4e4b84060cc263ac50718e9392617284349c7b22649d34e399c3623ea716c53f0c3d386e0438085081d385647f81d4849700341258a58991b210420388f884973234006890d17a6092c704c79b10a5374e2068a4900f936b64088d99027a59926d3c6f729c9365e5f888ef2e7905860c481612c4532360068c8d14b1354e29886269a1345d41d493d299bf20cc3fd8648991b0034125879b121a39fa562cbd511c70d0c5c947258c4216e40c995788c931bdcaad87dd12521ce2125c00d0c922b14125461d98da205498a424b801a1a740068cdf001a1c94006824b14b1134e2868a512c9e31521b3c50d0c39092e006824b0c92102c206963d107e30b46108c1910ca242c60788e317ea0d9c61387e727e6395c5418be514561e9c5c88ecd09a62ea2471c86500520034471824b0c92102c206963d185a30641b38c27001a1da49d38d090c52194c7268a8314563b3c0f78a111d5652e46464d0998f6342430f43678a1a4ea41b34649801a192447f8a58879b23fc41987fd079a23ca324c00d19be1922528d01d29c9192600686491216294242cc193049919261258c21183200343248a5910b225bc3b48c2d17ea2efc5e983a3181e2d5458c8ad707ce1f0c5f287a710a51f0e371863d11722a0c5158fc314fa26d4504846f196a395c2cf85a70fe622142c6837506e605440e687c292df22647e346498c921da41258c2d18322efc5e983a32e0e11845e9833b175252e449cc34516ed19260068a59001a092c6138d5310ca19245e9485386862e42324ca3500520034419824b18423064371876911323f1c4b78f6106762ea432488531272505c5348afb060e035ca638d7f841a2b526a9c865005221bc4198bbf185a2f4c1d18d33136e353c31497350d3a22647e386212a760f9cb3a424b801a092c66fc90d14b1092e006824b14b13376008801314812b16a1d8c6d102a0f2449d4a598d3a3374562424b801a1a7412548718c325572269cc7d11323f1c269840b1eaa128c9f7801518f61d267bb8f2e849721c43d3800d0e92) (q (ReplayFast.packedGroup 6 0x4e467aa948ea7130c0ca37538580c64fd2959c76b1eb5489e3ba92b28d8f0c0c91341e58d8e0792269c6a109a5313647f8c4c844b1dbc112537daac241ba9bdc0672a05135e03384d6a6f316bcb744b538e062d4a9b7c8952ae94dae00c94c4a6c300649f0534f8d3a4faa05fc063017d263e425898e9d031a64740402785ca009a997c8152a3d420e1799082a177176485d4ddd9bba3df2995c2af28cd4a5644b92949897226c62553299112539a993c89727694c162ef93a2999b226c66650458e0a4112976c3652bfd3d7620d8f5c991b24346464f078df63c1a28ec51d2e314b8e18795a8a5c31a4ca7152dd860a5212957c087277949c628e927096af1bd45ab52a9870a5ab294bc1892d6d4a3e18193b6a4f711549714059855e016289bc803226d49de0d186b0a4a3208c116953ca46702442104da78ff6369a8fbc09f2a7140a644a85d323ee40a2918c45d0e0d488e5488a090aed450648890b10c9e488a26ac911228220347e388c50df231b415582a71f4e135443f52239f46448632c865b18da362c46382a7243909a613489112241487643f8a450b113f1e7e3880d1ba1482e4b8813084d303fc44a8d0b04d1238e5f396450eea2e4a16ac5d30dee1fec44787350162077caa44269912a03fc454891f04d10a468e7821104b2095416f823e84d309a414880ff1fa217ac7fc804905aa2f548e288e285ab03fc1488ff904d23f442f5804905aa477e5e591c51b830d0c5c442d581fe0a447e885eb1ff201241348dc123560b54360cbaf17622ef45e18bbb238a2dfc1f687752dea4ae216ac0ff05223f442f58ff9009209a46e091ab230618f48ef8bcf184a1b045b9973d074606a41ad8a89171a24fc16a51df81fe0a447e885eb1ff201241348dc12356460c31e91df1db701248e28edb07ee1bac40f92b92dae2a445e28b811dbe47b63ba8ea2a3bf03fc7e885eb1b8246965eb834516f5460e5d98bf117da2f1c5b58bf920120e8c1f58f4b03522a5c1ad893f170a0b56210821105a909a644a80ff1152247c14880ff1fa217ac7fc860323be37048d28fc91ea609a4897d18316dd09a6895863d2d4a2a0c5428a7d150e28244ab8cf11e4a36c4875944128921a04375881f2d8e44bc67888d72dae09a41fc8b3515f2163462189e92272099473551df81fe3f442f59126a39f082c99751cd8a761cca8d2d1a5233d4716108932f2373096412a82e1047d467e37b87fb0e661cd4ae7919e9ebb45247ae51ab8dee1fec39987352b9e084c10593d4a34b1bdc3fd87330e6a573c107820527a9468e108832ca333082c654518dad0624a43f0518397960d445d0516988de5c1a8a8c921115f17f44574291a2a20a428abc87f10fa20044285151923a03fc2f188ae8da70bac12b825903b6503c10d843f055a1b4a8a4c33b067e2d9a801c90920050a461488dc1912203fc4828751992e421c9cb88411ce222442f392c10326065c6e0862685230a443a8512b97ae450c5d65119978a501c5e84eaf8d960cac196956f1d5d1d4607f8895115a179c84d46cb8156058c0714291a242247c31486030d960a446088b09168a2edc6098bcb0ea22b341d183eb2dae155c53e882b136a0be46f6d74b06e91b2e07f8895115a2f3c2f5834516e50a4644a80ff052222b2149c76f1d9d0a467bb9121123e4fe431485e70bd60a445d98bc117722ec4a038e57177a1f94149912b172d0a4ea49889516462864183832b111e5a246e08dec852317ac2f39121123e18a43018291223244ac89381f517362eb45d58aaf15e22cb45cc82410eda1b2c87a42918bce448448f8291052630c456f8b2116ba2f5c60e922d17d2380e1d187c28527448448f85eb05262f341a28b708527448448f85eb052631fe5ea834516f10a4e890891f1eee4fe42f383f705222254314829304820b6c1d18d4f2dae2a0c53e881f141226d46d8857706ea048c63f8b230c4e28b428790292d1200ec183832a98ff408458a8b510f871db43e1457785de22141f0cc7f06550b6e371830f0c062adc59a8af9178a1db4a038e570d962f443f28e211646524c5488a7914560c1c9bc8cb48527448448f8f7727f2179c2f583e11c062c2c16d817101c6124c0549028852317ac2f39121123e18a45fb8b3d16022fbc5fc8bc70aee2dac5ec83a31a9e43d41f596d707c206a43b68a831512155c340882b048228ac49f8955084226740488293052232ca8a1c35116f544ae895912fad9e2eba895d127225657145ea512bad4a2a0c5048db1223a0d445748b69164a1db45bd8c5b21e944765e2911d16cd449e5b58bc706a22e7218bc6e3062d438e6048c1317122f2c8718c0ca24745245d0512181fe385a876c3cf02e2285a75ac77517150c5e237910a81ff03fc1258423062d244e00b8ef10c4d0c5e12580ff21da244c3278eb5062e2312876c24b0f4a092c3d1824b112a43b47c885eb220916765d6859d172944665e6910d97460d445b84c6f98de446a885d1e50b3d44160fa92d516fe0d545b250ed8496436407f50d7855a4fdc86b8328a1b324446db8c6d28a1435e05680e2a1933d54007953ea16f048ca1b509b912a188430f8a2d2ae940be166823e9f932de45ea8351175537b63828f7f20523aa42b4967c9b8328b48144d7380fa020403f8ae499ff5a0460e4ce988de2fa266ec2a5054e) (ReplayFast.packedGroup 6 0x268418188ad164646c464a8b1b0b82012453383532372051419380b493431e9407191b12255038e3d293130b8622544d08303115a46c44478c5b030e341c106820327ee1c1c032845d08b6038c195839b18fe466c33b91d114fa4a06678944aa3a322e445b8d370fce54028cdd36f0c4d44761a28bd498b70124181888f16462c6c8dc81ef18b6325433b869b0d3e17048cd93d123a2006c88e9280a7a30c0c527911d013147463708fe4a3370c0c53c8095223b051405a827b28693f966e18a91151e2a545158d331e4a33cc6048bdd1ea71db465a4cf38c7a3a3435786b10fca15bc0d4947d25e132561818b1b1646223c64a93d100fe01f49604c5b94e658ac0a28c951a9a1a7c03c8eff14bb0b8412b49a18b861e949898a5d23623d4ca6f912f0482268431e8fc89343316c4d08a8f1a6631beabb93f3298a2f3262dcb791756306c5ea8be72b5a03141f68c6f11ad29763d291b11ea61e948d894df0f4a46c4989912f0482297433b8fc90c7a26845488a8f152a28246998f250d623f945e6911d173129768978895213618a462f8fc913422a445478a091a6622d43f293a914ba391488e8bcc94bb44349478cf314b926864d08ab715f22cd45e28bcd173240343b68dcf223a316c3f98a0911b23684b0891d0a21b0c248cd49a1a21a1b8ca73948f0eda373c3a087f306a22cb45788aaf1341539e19d8b62a627244498954e5987e1c7a88ccbcd0c7a4462a62c8b51c8a55dc3f38ba2a91f0d445cd548596d22dd4a038b708b871e9444a91b10b8644ac45691c50bce01222e1cff90b85512ea258efaa6eb2dac19f8b9ca263173c2e9948f094653122e1c7a5236201248e285c31ea539562e785d3145a5212265c8950dee4fac3fd95cf1ede132c3138625206a00b22e1c7a5236201248e2912f09aa53943d291b1009247142e18a91151e2a545048edf1a663c9472a909b0cee539c35893751fca44c2a73cf5d178e18f45ea4e558c52395440f94e69cab18a49ba86810cfe3d745e38ab7166a2f145b38bd11732395437580c528461d143a584b70b4d4dd6b4a86b10d5e3f945e38ab7178a2d9c5e88b990ae239540d086eb018a508c2d384b50e953f960d48b631c8a2de22e1d44b0cee3f945049375178e2d9c5cc80c517a21bac40f8bc5166a2adca2586811dbe426c2e18629150e3c948758e552846169ca9e84b70e954dd61f688d7257241241a88b749fcb135454193750cee170e26a8895213618a47bb8c5f29de0f9c52485c31fca223c2eb9029061200fc3138453027a366439954ef91ae4ae4a73d5772b594dd65418a211fbe4dd2a72c8951f761e948d880490dee4fac3fd8db52b9e3dbc18487db047e218412b54e3975e2dfc9b98bb8a9bf2f1c1a28b6aa9bb1e7c8e254d583ea2eba3a4c74921353f96472952d01ee223c04181971fc953461408394a98b2394812c627204a1882a58d0350e0d115e27484571d4d52be5f994adab822d3aa54cc1f26e62e3aa53c20f0e75527e5e78b812a222f42a49c20f0e69523e2e785d308b25216472862692c7173c516861e9263258c498548188fa1ccaa3bd1e51ca951beb688a90a8db564c7b6546b8a1a1892a33c81d2679518e09e8674a893084419452859412274c2cf82fd05f64a124d0c3ed11ae357c8068dc310565d146218075151224b44d0893f034e0ecc9195445986256b4a1b54418fce4b32918c3870c4a48c4447543b85fa24baa1ac327072d13f6181870504fa50d4a7788350022050c1cb84fd266132560a28c952866189aa1bcc2317aa306c6189373172550d641b827b29dd31d663a8068a867141c9984f9f901e3e7aa16c063042632aa9fbd33100d204f42e6533386064cc4999832b0426036403453f58dee200cb26873900521cd29f6d22b05014c4e8909312a7d71e5c8d353e98d464f8e20688f6834b18fc0d286b0926324c44624dd3881a374a4c7c98f061605149444dd38286373404186a31ba64f862878096931f212c13d898f0e064f7e28787e28c3b244430e9312a7a3143441a8b1b194a0202528c50d2dc629429e7c08302861884313853118be3ddc33a839702e24d2c9e5851300320a029e5c50f04fa01f29d8d01d2aad420617c90809ec724349e593971ec63d949d853cb921a23dc9cb8f64a34f1bdc8d34ecb99f634cc5008ecb0aed459e0d49166a79343a4a7d88b4a78f248c17187fb106e21da369c6d32781450e8a18bd6a77b24a43ee53b990fa27864f088769e13101c78453b79b9238829dac891080e4ed2940c00f00264a029dac9052763210447a53ad801e004c0088a62a503004400d4fc78dee1fecaad44d592221e5c26a92811f8d3bf64888efc8bff1e8c2ff8e70a7470b941078e74a737120c0344d8f8b06363a8e0c0212381252e413894a91cf1424473525d861e497200fc08f003d4e4644d9390a70b0f3c9c2532b8e0657c2962c58b28d945ee02c932a9e2b226478a4e2b908616fc37e92c5168e226447986a700f60b243f1955b0a6601e49df8766922f245c6db8e3f28a12a3648d8a8d1c56340a847d08f22f5470684791c0a60f423c9834feb911a3faa369c9230da50d4e34e8352a69705149a548e7881a239a9c9c8892a11497617995f6a243193c8904e65956639924a3c02324b9228e20088a28b9b0c0c2e6401f803e251a78dc7011e35))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0xc4ca038349171d0b4e05f8ed9017e038c134869f0d362254169891f1f7a445c8828b23199e3e4c2de88e30d7e2234183807f0a1e2b44b41853d25751afe58d8ad5106e0b8c03f80d3203a413435f82c90879238e8b5834925e111ae5c9834916f10b4e07180bf112a3ef45528797233d08ee062831e83cf0b3c3f140e381c63b6405f417da0122fc2071c0bf01c605f448f889514c6079c18183bb08d6223c58794b083cf02fc47188eb01c605f433b891f222e1a7c44a8a63030e1a6ca8781e70476293c81a840105c62a741698c5b25b2022429f8f2098b7100462d8383086d316e44a923111452a76200881d05962a741cd96210729079e1848011111e1004171827703ce0b4c1c8881d07362a76aca8a9d11a9298e77b80be949f299c5318a2514ca293c3ba951092632fc4a368bf288b72b4c58a8b5118c507ae5658b0d1692318a0bec0bf123e23ac84d8f770c52038c471841b112a445c77b818708b60064184888f03c207ac6d7950f12620f9c201840101ee4b0481485d70ab6189c2498c99027a19d429f88750ed205f45f894af17f105f60be8ba7971a2e941aa8b7282fb448caca94ad15a62c545a88c17174e2e3c0be8be29263543c48f839107320e6ca23805926de14dc24984b10ad221d43b4893117e22fcc804959317de1f9c7f549319262305460f916917c124c6789959523a22a0c76f8747169e41aa22dc91f222e225416d845b111e24c420184012ca124c644a82db123e1b0496c80f72052175c31384a925525b0216dc03f0076175a071c0bf1db223ac47180bf123e038c49882db112a443488b926285b71a7c34d962b0802003a071c89505b6443407185070ffe466c9d4803e81c7038c84d48eb9c1e02fa471ccf9017d1c1e11f82568d830214041814300fa025c14085311bb50b6eb158145080610046a692c081c719d409e86272052143c01d40bf81c609a433b80bf21b20b6c4758797154a46c426a80470f2e3fe436088e323061c1c3cb8edb0c7a477a475cd310f46012c62d8c8b19e617ac7fb8a951e4a2a3c6998a9114122b146cb88eb1b832f1c1a18b8491d718f4a9488eb08de067ca6485a69a6322548d88eeb1a61365e6e08bca9a63316c679d4df1fee2a547928a8f1a6633cc683cb6706922e02679cac51b82105631e8415035223aa552c8950f2e46ac2f38aa485b702fc86c80e304d21a7c34d8677112a1e944568c6f0bce01248e28c5b1fee0b6c5478d3315b231fa62dcbc3245a30945fc8bd718262b7c5908b5d17d230c47018c1c85b7537c02491c51fee2a3c6998945152228ac59191b9041a07bc62d8d9705b62f2c60486e31fc90b6e7fb8a951e4a2a3c699824119e618f45d78bcd11720e6c16d4c5b9846306c3718f5289ab2f3c5c6835b16e502fe07182690d3619dc44a8c5b09aa244405f8fa31a0e196432d8c6d224216246c587a5118e0a9c43d881d2b7a07d4a718bba9a0f23244628d291b160594312830d0a25316e62d8c6f25aa0ceca6a4c6f8f4a46c262dd12b1f9244bc7fb8a8f1a665a9431e9126817f038c134869f0d3624448a090b10f4a31b430b80bf2c1d038e0718b618f463f5254ecdc923a1288e31e8c6e80bb1bec02e428b85160e5a4d0c5d30b9e03c424f952d00ba40ea498c7030a1e40d441b928c8e930e6c69844cb9e76174caa28b4281c7038c4d084cb0e0f2c1c5eb44cb8c3a132c4d080e312622254181888f0dc22a743a487070cee512c5488a951dbe3c945118bc7179e44645e54a2394462d82383c895030e0c0c447845b0e0e0784683445d90fe21d416282ec88b7117422d919a96c3316c5ef47498dc22a7437c86fb0e9219dca258a91152a3b7c7928b61179e2f145c08775293d2d865b08a23992a288c5f88bf327a22e1264acc0b17121dd47f84a238c7a288c35881a91da24f445b947498df61be43a4803f1d892d865318ed50cee1d2254ecc2317aa2e4c5f395ad18521dd475183ed2b81132e4d080e312622254181861d0996443458d8c950d361a7c54e94df160e2f3c5e58bc5179a29e404a8e57285e09ec3f2875328661f7a511ca2316c13b565ee965314462da254ed43714e63bfc40e827b0ea64cc43ff85070fbd26860718931112a18742f588ad0ed21e5c4d094452b2a5594b3095651daa2f3c55b8af9166a2e0454e8bd09dab559462d846f1daa302c60f93f3187e386276ad56518b6438c72b87e71da9316e5f0902126e62e0a4d0c303221a2c6c56a80cf207524c6071893117ae2e541a78bac926324c462d80e313420fb47cc8ba516fa2e6c8248ba7044e1dd4770c8d71dc23a6a7ccc351069e2d8262dc0e31f32316c5c2834f17393e665c0833d1731316e62d80e30c3a24c4ac8863d1f3219dca258a91151e3b7c69995771c8a2e945be8b9b27a31dd47c44f9981c617ac02588950b9e174c51680f30c4e04f47cc81c30241432632d8d8a9263038c4988b0713432d9c5c08355173124c64988895221a038c02589a10d361a7c2f58895221a22b445590c910ca09ec7b78c611d5240ec07885d4a6272f2c62dc33b174105f60fc817c934317ac44a909b0b9e174c7bb8a2d01e203cca6d803b0c4e1c0c09e94f09263244449845c3912a17063d28eea86a71f9c5d340e3912a1e9477585c30f4a225498980e3184a2fe46098c312b2a30745f48e570fca) (ReplayFast.packedGroup 6 0x5174a09888d285a258c7b9c347179d35ce32994170cae18a421588b9285a084c37d86f9073624dc6b94ec18ade3b02489c14515d6244c313855910f20a7415387529c731a742dfc0290c3e188451685be90b321644868e150c4223e441f8161049a04dc05742098df6082439a49638ed61dc45ef461d8022416a2dfc89912c6175c2ef88e486cf0b7489142d581ba0cc2151c2e704b20ab443c40af88725abc21e4029912e1a7405794cd054637741b380290f06337c2d482d486cf02bc715890d0dfa134c485869d299a0a8c6ee8843112e09a4b1b83670cae505c329901d0b121f74889955b053a0b6c9c8887915f606343c793052b750d9e39294cc8053533437e889718aa1884392819300522922151c8430dfa1a7430e836718fa4e42057c69d112e02bc37a88390f0625bc6349009149102be34e883912de02bc04190090f1e4502057c69d054620e44b78f73238e194ca0b85bf121a02bc44b82691c724e4403c85892176441416186ff1db621e481280ab055a0abc94c89372d3641c271cc69d112e38e2882c65321761bfc3a68513269d42ee4b780790cae1a7444b8767095a40947ba8eb09ee70a8c41c896f0d3a187c8e48724854720e41348e150d3a225c30e8c7d272212bc2eb85cf0bbe3dcc47293e501ee1884b3280150c52194c151909b0f1e41bc8824ca182824092057c69d112e58ec68790bb015e064425784ad194200fc871956912dd41c6838912ea013225c0429008a2d343843bb96288e571bfc380807c80531cac0145141912e02140c990250c4e006437f845924f11de63bc834b171544be7b1963e988f1bfc6238012a20b2f946138c19185a2e4489086e51c9a1dec8828a82854702040a286270ab21584337823905ce21e415782a2a24f06c421a51238b1221e2890cc2718321f9c61647798eee1de45c15119846a52d2882ca2b0e3641bc0fc8ba884d3224434e8d6b04d25182871cf7f0a2640940328f6aa1b308d4337509b86063aac1e1829f072d402647d8193204a189c22c8b129c73213471c4fdb9122241484c4f539072325a78fc1a916c9234e2fb8ca28d431a84424850d06ce189c38188d29dd7003c00980389d43386c20780791d4130ee06885b68a9717dc99f80dd0a9617dc61d80291159358e2f98d629c0b47243ef8727a3921c9c3f1430d881e23c40c98627061a409264fc7e5289d2a76203905e94f30c1c64f4847908e4c22539cca921860854033848891fb381422c8eb4917b143c7c646a3908e1f8a0a3c6270c3e059c0a3405f9a6e224c04b88bd0d4610349f49247299a017c47e8f5314d7050c20686a301063fc418186211fb63ddca6848bd812e34dc449878b120a08dc9cb8839283918762059326812f34dc04b90090dfe1c0437e861d0286066c835461d9a6e1e2c4498ccf1e3e187469b878b20121bf4380888d012e19dc44988bd028a426c043883d14d619bc03c8a9c94d716f44564a6791263baa45ec6f50e021bfc45e8a6b14ce006c5208a7914e618f4a204c6daa2a1f1262fcc6d18bd426e20b8ff0953b0b1c54e506b810601f41858ff0a09b329c0084f039e06235281ad72f072d40a611c956aa013025c69b88930f1640848048ca70d3e0042804cd37012e1a7c449878b204229248048fe5001e330454e500991261e2c8108017201140862b3856b0eb94026a528eb49fe34fb41cc4f1f8d12025a76ac2c505821d7a660c2c705961d7a04bcd371126330404b4d5384ea20043ee40979a6e224c30e80970e021bf476d814518f62bac3138f77010e13fc78f4aeb828a354c63d40979a6e1e2c6348d3711261e2c57583090c3a3b5404b4feb8eb221e27edcc5f0c4129c60328a7095d734dc3c5889315d620ec702875d0c4e12ac4694aeb8c3a025c69b88930f162924201819702862bac313830b00fa116468c4f1f8cea0a040b987529aa7354c78f4ed59492100c575cd371f324f3a524ceb500f232643af46c18f7e545446b40979a6e224c3c5861d14923b6c6348f53012e247c30e8a491a6e1e2c4498aeb1fca3b547bb86c11d6a004c25082e3107a4ee204bc61d149234dc3c5889315d63f9476a8fdb08b2025c313883d027a1d7c33a82c10a7e14dc43c4fe5807a00fc3b14ed58c3e18840a18eb508b200fa575ca491daa20c480e8aeb027a34427edc61d1eee34dc3c588930ec61d7441e8e5f0502050c7cc8c5f0729311e2558c469f330c0c64f4467922a119a7a9c3092a193c86009801105b53b6e37f870105b53b565248313258e004c008803f29465a32762c4a126c13ad63b18e5f0eb938162b285610eb92a96313814507162a944474e03a0422f82457c91d0f4a22ba6cdc56109c534de05f8d31912a178c679c91d1155322e365839685470a8c3a94c5b8dd61f02587c28b0ea60c2403f4ad18df21bec03f4aa58df21bec0404a9d8616366a531ce0514c62f7a369c91d0f4a1b4c457804894c73ad460a4a59873624c646c8dc9116d23ae3fd86f71edd1d460b4843e8d7f012412c451b8e6e0ab4399431385a6050c5248dcd00f90b4e041808527c109a64828e8e817f225405f869d120a29643a840e3880a23da05fc0bf1db20b4c07182690cee02fc44a8603123e383c7de911714c6333c3b4846b2b2a24c418995fd1a6e18f47ed43138a360c4c60f967f1b923932189c51b290a)) (q (ReplayFast.packedGroup 6 0x3a0c0b082831066505c32b901d061a022cb1e430d8afa14346b9408b81160252141c1030d3a20cc891816118aa40ac0088f7d262d058634e826900523a0c08190ef1066020c1418657282e40740b0974305ba3d8444488790bb63d442e984c724910a0e081898f01061a7431095790052176c2da424d8106021c44b94cd0dfa29220e1c2e910ed058680e96a6828321b415f87dc8207385401482691d061a740818141191a2434186848508ee120430e946910b2187c3138657282e0ba46ff8b1702c22bcc21d41418d3a42ec34e8103049a194c014830d0b5e149c0a0874f108220fc3138f7f02c24b94266934e82831a74081824d282e194c014830d0b5e149c1348e83028215f470d88fb1116395466e887882831a74081824d282e194c014830d08ee16bc29382691d0640940e180832a1640240a0818900fa23ec6628305040e4e4c141832e838711dc87190250b5e194ca0b865703863dd457292e51caa0b7426c88788a4f0c0c998832a861b00a408196d511950936014869d0c3e093429341038d3a09a40148e831c2a040c2428481061a3234486861d10b2187c3138657282e0ba46ff96232a163ca242cc90d0e9e3bd42be8dff10ea0ba440d461d921a00a42409447080a5a4c30f941705d210da186c8cb061a040c2d486570c3a4de401484770d3a09a47419713008a2164042857d20b641442754859a04a438c82d818925c91876014810308ee1a7413488590e9e210441f862715d6050c30e48598052040c240869d061a195c2d79105218e00a44b7840b1c7a3d52186c69d0052040c30f824d9c7a3bd2081c69d04d200a47418ed302060c34486824d107e216432b865315ca1024794485990b21882126c90d00522a841268657282e194c1748dff15c92c5e6508ae4861b0c34465c69d21750c3601485f502063b4c34e82691d06232c41f9713008a13b442f8899061a23da465c0291196194c32b81031da61a741348e83162e5c4c805896f032630ee50d8626962f00a42fa8ae51b3630ec7c641038d3a00a458b890d080a040ca0b82e9077a10da58bc69d21763b4c34e826900523a0c2fa8b170ca6441c7f98143081a4414313932111ee286c42f84e2a20f2bac0a28d9b0c4d3fce34e802904d23b4c7f951058286103499088fa9fe738f4ae94b178c3e188463d81431fe6366c0088513007e3bac2c18b169b3715f46cd50c7a0b642ee01488990bb644c282dc1c30bea046a805c5f5240d3b4e34e8c8d04d22522741c78d0495399e41c878d0cdd395602c94088d431a846e9800e987717d461d4d0f810a14347c64c5d86820d345b14ac9841e094250dc56108b24092465c0290d3a040e46581029017082c98f4527a37e00a2291c88911ed146e37a900a89a7149c29186ae86e330a43728c1a86cf128422f4147808e139a014c0290a3620cc40583710d3a09a43258d0f1592242c62a8f7d224623cc741963d111258dc3fd8e668053146c41980290d3a202c07f81470dee1fec6d390c10fba1cd443c82bf1251051e13483710a361a74419880b005203fc0a380852246286c32b94170ca62ea480e858910ea21e448682e7218d051e13483710a361a741e68c2d1066202c5df802901fe31743148657282e194c80e83670a1a134c0a387df11122ea412d8f6325560f9c92e436786ce58f262ec51b0d3a42ec405c3710d3a146c13495b1131e1a8440587259ba658f21b8c69d0a3600a413483710c96343c62a8f7d0c3e141c419890b0496448c47988890e4a42ec3fd8e6720b51c966a995b086e31a7428d802904d220cc1258e550e4a286c1b886f70ff6369c8d3942d1da61cd43ee95552cca399c4944a1b810a448c32b94170ca64074889858910f20a7415382a518c224dc03e43718e4a395428d88330d3a42ec32b9417203a286c0a3d113010e14340a380810fbe40fc06b892906e1286e28d869d1caa42ec32b901d282e09a4014824b1436441454181d318ba0262392ce55005209a4125851b10661a74883896f1bba44bc2588725032e339a897c83318aa143432b9417269e40742ad8d728e4b146c34e883312de00a444c87252581448e7be861f0c42141c09b901d2cd1441e37b87fb1b4e430439a87dd10f224a41708a9e9437395401482690496146c34e83cd106642ec3148657282e194c80e9113220a162450d890d10e9441628d88330d3a1c9447d88892ccd42ee7be963704991c966ee82c32c6e1c9432b8653203a448a82dd3bd0e69395601482690496146c34e88332b621a8403388011aa6162443c888905ce4a4447d4e398426441a350c8490a1a3294350410382061882405c65510165c326d6c88506e935ce3ef829d10f1244e2f891e28a3709a448988991ec6226413489130d3a00a45e9851b1f22177c49c45bf86a22ea228dc89904d2244c70a8c2d005230846138be50d3a092c2df8629282e194c28d8c190eda2844726830315063ac451593451d9e52e40f78e550b563aaa489c69d00522264489802911321a7482d8f910bbe38e407f8dad282e19543298d7316f20d7c5ea505b9b5a0c0c7588e390ca64cc444c94170d3a00a4134824b0a364d14a5c8e550b560caa6d6c8990d3a00a46198913991a243447b939708124b0228dcdad00ba244c16d86f908fe146a6b9cd731506359482d507185ce083412c505b913e) (ReplayFast.packedGroup 6 0x1bf425784a707ce3d9403d8bd302ee065c6a783a32246174c17c8a8314fa3ddc3008a09136a5bc407c837506e6053412d87dd0ff60a0c2d3809f067604c485580c8879b03fc08188990d3a0f347b18aee879b043407f963d11320f3467380f316ee3d8c1a28bd2879b03fc0818bbf05f21a74607802917ea0e04616863d11323d8c5e98d4f07460fa453e89b506ea048c61d43818d3a0f3434e83811132321a1c0c0ff0d3a2264086963d198a2ae2081c0ff021a132c08183811b4e1c921c0c10301fe132c44c8f630702239a081c4cb01fe226408681030e4a21242868d4d2556329409e8145071a2bcc534410381fe3064607802917ea132c616863d1132043434e91211ec6239c04288bd020630846e78be509b24fbc00a875282071a7408680ff00522fd4265889918323d8c47388bd010a3cec6238753002a1c049f78c690ed2040a45ecc19117a128c6108be50eda040a473c0ff021a1a740148a6b2c79132e07f8899021a1a7447f84ca917b12bc256963d0a13050c8124187902221e207fc69d01fe061c7398f49121a2bba0c3c0ff030e369c07f88e7030e22f407f83818702226434e8aa500ba14243a94c338dea1e0c3ae418781fe22640c388490a1a35349558ca5027a05141c6808115e74074630418781fe061c473c405070320fc4b7418781fe20fc34e88990702173c67380ff010a2bcc0c380f7021222f44b78f4911ce0c2444781e1065a30ca473c0290102314c28488e70c4e15eca314381917a03fc44c869d0ad21584254896f0c4e10141c583810ea6223c0f08c3495e700a445e869d1e7603fc042810d242612bc4268c47080a3c6c3a9c10d0d3a00a40408c7b1eee0a047978c5f0ea52bbe7398e1b12dd22f634e8899190e03fe07f869d021a226465688bd08122bca45ec8bd0d3a043444c8cad01fe31246e98ddd15de065c67384b113b25172577c0ff0d3a043444c8cad117a374ca6686fd1bba1024ac38c3295d708cc94a49d981e62bba45ec69d079a03fe34e810d113232b466288f7121a03fc68c80f328b903fe014869d021a22646568cc5194223dc4b789d9121a2bacad0885501fe22f424f90e30ba617a4a2e48bd917a3aa46d18732917b3dcc1a388bc93b31a740868899195a2764662c197032630ec6734cad801e3c82575c899021a1a740148aeb195a23dc650890d1e4229ae0a18a6b00324092656c899081a55a400982da99431a749414c8d8a1a1bf416c8e61163e2ad43af4c49906623ea579c90d2d3d2b960f1823895a339d40ed823e9437225c41c926c93b3225c41c88fa926f1c0456a48cb84221cea45ecbcb17aa2f445e693f31a6a3a7a293c63b1cb5133614f828089974fa47c7402b8e0208cc015428397ca11bc60c424d97da3124604410d8d3a00a40868d37109e325a086c28311323d8c1418bd30052149c5fa8c0f185a18f434e8899117a102c5df8d4f14fa26d41d182d11e920f9c5aa8b1915ae020c17c8375068a048c5bb8621021a37741268fc71c3e03fc610834318322e443e18be50bd2011426584ed10d63d82086c62708160b341688bd30106021c8128a1b099a339c2e780ff068604347508b90917b210447d44d9802e39a2141c28310961a74646896f1f8e3d241268f73119629bc699869d126e149c141884b191a25bc26c8f49049a03fc16188990106021c4ec8ad127921f947b095d510f222f48bb84cf01e25172568cc8d2b09276653b8f2514de34cc34e884b191a25bc7a4824d005203fc44c8bc12b8e2ebc6ca8bb70586020c0438f612baa21e445e91770ade133c35b80f11e3d136601495a0849b1bf412688652ab50a0e29389370d3a323457980ff1ee62b9414189370d3a2bcc07f88410052149c4b782c3191a021c1f395a1162e29bc69982cd15ca56149e487e510f226dc17c834b19422f2c5c0863d2d4a0844912873b04a62b4426c89d899430e8c88f4ae59ee6232c0148ae4962f0d1c5d74af380521a7449b8527108225bc16182cd191a021c44c8083099a438c8128ce72af2129c5508af30ed2329c52494a5111a04ec8b487790656520c1284af3913e2b965378d3315b25612550c6f51e59149e34e852693b322640148ea91f2218040788ce6931f083419748bd810622f403f45279e56149a49bc40b108225ba141c709113e1dc43b98c33068e0a0c5e248cb9d3e357242cccab0d43083c03445279082092c47f8527058621dc8648cac8c3b078410d4527908223fc47c439f873e24b2266c0170dfe1d9c22c8f8c86bb1e1437a8eb4861b10dc21e944728d20abc0b583e285072f345c082e104220964022945c84d318f4b5241c392c62f840b0c7771829040e6078be5185a44842378dbf184d03d64ec849a81171e5486c40298052022c346890b2df5022e0818833005209a474182830cae505c80e808b121a070a045c283282e040c4198657203a444cba181610d3a00a48778e15011603d4186807d2cd20c1c06b80b5032e23ec4448e510fba24a449b430d811600a4081883304d23a0c14194170cae4074186911302c20254b1e8eeb06ba41c48b540f5811600a4081883304d23a0c14194170cae407418691132e8605848778e151ba61a842938eeb007e16bc2d584e881170a0ca0b81031066195c80e91132e861a74014808b00fa22642ed80f50ba5022e08182690052))) (q (q (ReplayFast.packedGroup 6 0x11bc5e68b710e922ff277ecbc516d22f6c3a4c1a9253a1ac405b8a1f0e920caa4a2ceed08de2f145b4916712893bb65e68b7122ce54a266bc59f0b1623647fb805f19ad3abe6088bd5186246c42f38b7919d206a43588a21143a2824678859f235a162c5e0805f180939a62ee91d69c93284c5418a910c1a183c8478cdc98ff414c6184ad99bce13243c58893199e39a47d088ad11ce46c42ee85e715a2012402f916f2b8e31fc7578e4915b229e687f84ad14f1392653e8cf11c4239246094eaf95a2017c31486770c423abc9b78307294931fe47388930f16333c8d88c7e9da71bfc229925a9d4333c49b44e7b97f22a0c5438a091e4a167c35b87530ade3bb2739cb7917aa30c460281a90cf635ec9b44e698f16224c66791b11ca929e63c5889321fe1bf45918a79007d39565838d069c9318f4a6f4e2d868a2dba70acbed049a167a709cbef1c9a2fca6ffc1672069379e3c588931a15377640e96849ba748b497694fe9ae740e46184d0f97fa30143f38c008b474a742d18ce997ce11bc60d4cd787da2f22264c893099230cc3c58ce90dea0064105910310aa439c7d18ca88993335c37a878b19d2082c39b88930032229c26490e71951335e674820b22061e2c37a8cab060a580442a8cd701be3e12674cd0f095a1bd43c58893186633a46b94d9b97aa18d45e34d959daa38726b9c6f524b230ca6b4c08705d90d764498c3310760d72687c78b0dea224c53c8fe499d335c442a922499cf48ac791839299bb22d445c8521198b054ca124ca18da64f9264cc28b082d03de2ee80f70151317e314931a81ef03dc6244c55a37601a2624c5dd112a47ec6b540f78bba03dc369c0850332368ca3040f7a7ca03dc2da80170cce122a054c8950b6e52ac05480171ad65acc2ea4527895a122a11dc30f2ba212cc3a98bf9183a28243698c13047607e40f981fb172a149c2cf8c550c56224c69b8c068a4f2fe45ae8b2115be162c87d8c0712de17ac5bd80c5223618fc293423b941230745fc84b30ea61b4c6098c49134a28ac65a8e130eda2e54612889318aa22142c58c0700be25bc5e185eb16f608ec1d488e7186131562d1859f018a18f45bd8efd1861312644086e50b3e30ac314863d26ca30c2369c4b30ea630741878c5518922f5c61286d30f1645442ce4c558836450c457834f172931265fc8a0914561cf4371876d1a6e32d460381f90b162e5445790b516f52d4e24b849918892bde48f8d6895a33cf46028c110c562fda450c69128fd1d9692a86f10fe9171690b82f50fea15e63798a0083cf2ad40f3421b808a312417594e11cea01dc0d8821b055639242f48e4e8437011401e82eb29c239d41198579036201a410d85c51142128423c84e70eca03fc21f819702de045a3b2c86b15ed17160668b528af3019403385830436120c6cc8feb09cd13a62c18579107614f443c44bf911a117a01ec5e90079115e3718eb885bf3a7c6758d8481df01145688256807b03bc022811d205a033c0d8803d05be12fc2e8849f2a910b7e01e80ef28fd00f6022803d0f4e419201ec0ef205a06c4022811d019e12fcaa7804501de40b40d884bf1bfa047406782df08ae00f225fc203097e004201ec04501de047406780dd0eca00f466687a705223a9a22bc0190eca3e6c2ea8899112a1aa400691b929ae1bba16fc0d9036e3f62077c7a701dd042e013806881df03cc2f480ef0b8a042c2518f54821717a42e2810b05be39d410180f1093e172416d40ef81de17a402280dd01b20414383968908ae127c27447078032080c8e78de70022128c7534457ad1211d4a34806905ca1c1a077c5e9008a1e548b78c4901de3d5425285c509d613a406e96890abe11e422b8d8081df1e54022916f0bd203bc0cb81b100fa3f6425080d909d613a429a8c53a8d239240344c49846a0b7c12b4579894a15e42734c47921a3452383c7070eb7021c04182df04ae01e421a45c5808a3f6427584e9036e14d4217d469297601a2085c045142e042c12b842f0bd23f62085c5c511160cb41228203142e350402281b10866042c2f4811c821701140858c47046a1d6c03b857909d5311e11f82cf2009171602281170b8a3f625a9c0ef03623fd257bc6f50f0e1cca579c1ef231a1b8438e4aef8abe15ac36e4aa58142056c62c4a6b8b2e381a3cec79d0be64ffa534c0df0bee505409044c58b16301a00fca0b19f6377c50f84c5003e1ada532c0f12916529496849c38ba603cc656496fa50e34da473c8931cf5201637b88050e72084c10593d50a6201a245ec6f5206d213e7d68fde8ea72fe46748c1c82070a0c5fa40298206270c014472590022bdc43b469d84261cd2346c7892449132e3f687ef12990f36009800f00222992081c3cd00521a34081889919263d246628cad19321594b0a8ce70c4e17944724451932e27ac22843cd80521a340818c9305a23d221c0c897109e23ca086c6f52995040e485802881ff06c421e407b8f321622014c69d00f600a47a98d3680f71a741c083cd021a03fc08187252c7a01ec673819709951c9644c8029255621242868d4d18aa343c09d8f770cea38b49e644cb906625ba03dc10d01fe58f403d83cd0206226434e8f631066448c5e98c4916a612c44ec893880f70f3407f8c0f00522fd41c08c2d0c7a040c5df8899021a1a7430194cd1086) (ReplayFast.packedGroup 6 0x1aa204ac0130022003c04a8097912a55fa04ac0950f4a23b204ac0110026003c00d835d148211bc4718095007e01dc5278911123a241477f80e1293a5ce46908a151a6e025c337842b1432342472e4d218b163b749b44a4f9a4223b64718095068645aa1aec0110026003c00d84b311c600fc01c835d0f2e026469b908b0b1623b48ba91c51e523bfc31a8f2d27d60f345278cf70dd645ac3ba84b3012a004c008800f138e007401788e7103a3a8c51a8cfb1a664a94500859f26be22d417d8463125e132a527c0130022003c48e890501c2527433d8a4e9e5b0044009800f003600fc1ae8d372116238c47691750f2e00e48e28f291dfe18d42c5809508c2122429a853d0b3e019c502845d19e2247448280e126d25272794c7971222203479484890a6a019c22e4f298e6622a644488a891db23b4471c0770026004400780391e52247c88b88e29e531e946714abd8be62bda2fcc5f91e511e763ce8abc9e531e8c9174f238b0e1392512ca251d5b0d1c04a4a25913e1da40098011001e00e403b8ead01321dcc6718a249d5b004c008800f007201dc1a58f2c94b72034756498192323efa416c777113e29d451c80110026003c18e8f231e5229bc6998d6f138e0074017900d130219043218c4300ea24b452d87f3116e0a546598ecf10593c8e9598f229e5320a4791cf230131260680680110026003c512831d0eee227c53b8f2514ea28e45378d33138e00740178e4d116a22e487583cd05321fc479180992566310c983892d0cee19ec80991d5142a45d44c08a18863b1ddc44f8a6f1a6633ec6b786ab001e0044009801b2e7211bc45c8f590b4e0e6c05b829b03de0c7419891749e47003c0088013007e3d5403b889b05b637dc33b92f111aa2074337878f06c245aa775c6ab001e004400989c7003a00bc775807700365ce47918dc311b2403404a83fd1e523a7c1a580991e5b53845124f2994de29dc6b28d331e4a3dec74688b921d653d2791c0130022003c5488a8f1aca34cc44f93f325960f32739cc1115a239ca790cac51e3f22546914f1b8b6e14ec7c24efd82e619ca76dc5350a761b6a383c5e9008a03cc0788707007d3b465fc863d18613abe67491c31809239e9dc88e7293100ee07980f1209a00ea73dc89b0eba52dc76d49e19b2a3b5441e89e08b93226c2e481991d6929a61cd929e8a97177453480dd0a960474090891524ad39a644986f524b2429a732cb37227a384e079949a9c0f222c06f930e9bdb0f4440692729aaf14ec19796010b5e19b20dfc6d50dba05b40df4cd789ea20843df4c0180b205cc381853b08aa4ac4034476588fe16e402c87388e1b2d040148b5c800734cc67d858b253e22d42cf829902b614a472d893300ae259c4eb8a5519ae000c064831518021d945004003800602843864cd799f6162c2cf852913fe11bc23187f518020324050809f14021ed49624c0199f6167c29490fd0b8a249a53cc003013e4b148f8854f8a9e13ea4a2c67b11a9152e44a85f714d2152ca5c933f0a7619c2473c58900ce0bb246dc0630ce11d2633d90f488572b646f384c90f16224c66791d71fb6239c734874911b625142158e132362179c02494df14f219ec5b68345179129e65eb8c0716f62f0c2c581a91cf6353a215c78b1126333c7ed91b1234a1e2c47391b108562de43c58893199e239c88e439f87420e7a215c8db14f21e2c4498ccf15b239a426491d72362179c02494df08562a0c53e8a2b141233c46008bcd178a2f44237911b0dca1f9c71480b70e3e1decb4281ef17022074a63832d22de335a600c78b11b646c4600834516c929e63c5889314f1335e18394b29803239c46d878b1126333c2648de715b2475c7ed8e690e92251433f86812362179ca6f86031a9e0fac1d18a8314fa2a1c5048cf1136a3c942d9834515d22dc45b4846f0b3e169c7a588850b1e0dd46ab8372928b2f2c6098c11159a2edc5418a7d0746282467889b5128a180c50483eb168a2c242f38e15110a3d2c6af8373057237b24a2cbed17f6179c2c58e1491b71d2473488e71fb6475c56c8de709920c0c02f85e719ae251460888db17d925164a28e13116a2a0c5158a09180219ec7038753238530065f58bdb17fa300488d846f0dca02dcb81871e9c2730c433d8c04928b35cc33d8d0e8e9313244738e690f16224c56c8de7199e1d245f68bc717ee46c45b581a90d62287c6998d4f1c26335c5d947498992239c734878b1126475c7ed8ad91bce333c75787491796304c2f388db21ea2eda46dcde7099230247348ad900be335c5fd8c0d0b1639346c48e148e931e2c4498ccf0992379c56c91d71fb6239c7348eaf0e922f5c8d885e716f61d4c0d486b11442287c5048d330b3e353c2c58bc300be301a3a4c78b1126333c2648de715b2475c7ed88e71cd23abc1878749140a33ec5048cf1143e2a0c7bd86b10d5e22d445c85250532236c8d8841515f22adc8478e6491b71e2c4498ccf0992379c56c91d71fb6239c7348eaf14122a0c45c829919f6287cb4a8a05139a33c402f91b119ae343c4a2858b0c1a13d472687b1161a2b2c5e68a3711b5335e37e8f98928b3b445e847498f16224c66784c91bce2b648eb8fdb11ce39a475791b10bce1d242d38cd7016e2a3c69988b907360cac1818305060e10aca5290fe8e932514181805f1dfa)) (q (ReplayFast.packedGroup 6 0x222c1944deb88060e42677c403001d3236893800e98ab175c2e984a70c0123f60cd8f3081031bd4996407f8102095429e853f2db201fc3809036864b1e3c677407f8102095429e853300fa1bfc738407d80fa01fa12ad05728d23152040c88d11160c14183878f1fca095469d808108fe14f491c842f01ba0c946f540818f1e222c1838305111a3f9417580810a6614fc1b385b901ba0c9435f40819a761e3c12a8f4f05d648e44458307060a22347f29469085e01a406e9071009212841b3875d11fa2154646407f810201fc0074e71a94a117a646c43f031a0c3212acc8d064a0c1444580df01ba035c37e8fe51bd6095403482e504b2012425083670f931f243ae4deb8a7a11dc03480491bd5095644586fd108e14cc97d845f06ce1d640248254991b1bf43c78e711116211ca028c8c9ce30cac6a080590a7a16e2646cd4110624bea0d7cc2f191a06bc3ff901d069a56cc1a38b7b17ae06dca348d14835f20c43c78c8d10ea06bc37e87db227a4d22646cc8d185e246465b4c8d913630c40d789251e521fec60e87e50f1e304c41886fd185e2cfc227875d04663cb45f48a4114de34cc7f78c071e5e39c45288c8c9e5f304c60e8be9148229bc6998fef180e003ca5292a726393cb641891289e531e3c1758eff035e20c437e887911361d742ad913d0b113bfe41886fd0ffe21e429687da835f30bc77f81ae9e2b04dc3124eff924632da393cc69001d06be61781af05d632da13fc7ff0b0a21d20d7c78f106230bc43b900510fa15fc2c38f15001e06bc5f487fb183a1ddc3fe8c31100240743f288310dfa1c9c3f18eff21fe222c9dd8c07113e29bc69988b7116a0e6c314863517f216e406f8163175a0e5c8ee41af8f1e20c443e857f10ee407478a800f1002401437e81af11361d7a0d7c1af046609fc65b4f158dfa226c59f427f810609fc784d447080610ea77fd3bb277d3bae5fa863518053b2641e883b001d3ab6252903c889f1bf48fe41d79372284c541837506e6183445d81d7089e148414790969ce3021cab592f92041397637e90429c2330b47818c2e953b243c54e4dfd8d4a1a9c2538dd18116003a684c0df00d1338e17d82fd125e13dc83948e38bf601144714cbb8b16401a656c53b02e619c2383c49f0e0d322e4e68a7c949f01143d08211265a473c8e28e1111160c1c23c8fe494831ddc44f4a258c5e220469989ff116a1ed43064a198d4e1a940074a15911622aa15ec8d5057a23624e3c79f200523b64ca892b025a54e2416c90721c91b0e37b8803079b2314399853b1ba10d7670d88f50ad623da18ec53d0b610b6e2378b6885230cacb978c8a83a722542e940e18b6216d429e876081330c0c1e388c71192334c6a4881902ce580410585cc80ef22544848f091e2a025420486a7210d00fe3f688b48073134c2cf402f8ee63e2200dc3c71e6d004e40186f72341003e006916b012a0d2cb1e400d801a003a008c29d04a5003e04a8ead2c7900360098011001e1b0c070801b293a003433b867b142a32b444d803e801b004c008800f05b6003450c8fcd14820c3c94783bb005e1b0c07080952c7a006ca4e92d71dfe28945368cf111b23bac1f390570382257a006c0952c7a1b0c070801b293a003c0098011144a29b4678803900ee313c1fb8e21103a347c33b8a1527220034671402f8d86038404a963d00365274007801300220b6c96b8eff144a29b46788241007200f49d6831d1432313c1fb8e21013220744168d1f005e19dc1e681d3142a4e4490f968705210c7616d803d275a003c009801125ae3bfc36180e1012a58f47e6970b063a290204ccc4f1c42207440f86772722026216dc0951e6a58f201fc01b012a0034175835c805f222c0098011001e236433b82da803b43ac4be86b080370044009800f007201dc00d876919c5006e04a963d113e01dc36180110026003c01f801b01320bac733890d0f1e20e49dc401b805e00749d68a6f1a6633ec7aa802921161b0c07080110026003c01f88ed25e22264663801b215e45d496b8eff253e0e6c62348ed9eaa06862f4902c805f00749d686c3033e29dc7928029211603840088013001e00fc7aa889927de331c33b937f003500765378cfb0052422c36180e10022004c007803f1eaa226400e92f11bee006c315858b0b3e11bc0e982eb0f360d7200ec6c3113212cc04a80130022003c07c801d0c0240ea00ec02921161b0c0708899195a19dc53b8f2514ea28e45378d3300260044007801d005e0bac47683cd24a234ec77f862f1fde22e4358829903424c1a476c90d14ee3c945378d330052422c0708833211a3bfc3178fef0d5e1f9486946c3812a58f40098011001e1b0c97095490bca32ea361c0110026003c36195490bb2006c47693ad012a58f452780990ee20bac12089c7003a227c5378d6f19f60d74125879b211629042c586e31ca611bc5008cb506820a5c2cf968f05f618ccb4846c391a2248c04a963d1a12179436192f106b245d47a08ec91a71342604a963d0026004400780391eaa37f465dc34d25e1293e0088013001e00e403b94e091db0044009800f007e00e42f088e38b0e1e9c27545f985d61e9c7d9435d80260044007803900ee095a04bc6771c4102560098011001e025c04a93ad0f460044009800f007e00e42fc8f551976179c69b85d11ce2) (q (ReplayFast.packedGroup 6 0x479e8f3965ca40f176c9e251dd836a1b6a835c133016931660108c589da700a49294aa580422a9266bc0191da51d4600c8750858b1bac66b4141858a050272ec13f20d5210e18291dc828b20c472e40d790863b5a03ec0d700f904e609c807c826704cc03e413f827e01f2066c0cd00f90346068807c819f033c03e40e5828a01f2059c0b300f902b6056807c816302c403e40ab815601f204ec09d00f9005e00b80e48293005c0a44015802a05228fecb870c6a2e126cdcd9b179147ee31592769baf036c3308dd6a3d30c2c6da51e39792162c5e35067a0ce173a8efc89114324f8c04a416b82d605a419751dd841607b257dcafb163601f28ebd4ed17e1471e7688c12827704ec03e51bba39e034c19551ad8ba6175c2f084b086170c2418551ab8bc222828d2c881116a166438c51a18a7e10e421b816d055201a28cfc0db0cae16d22a5c04b0a96445a763c62f1d8d466e041900498b3183c3068151088a3162464c8c9079231ac72088c49193232433490a4a333101421c46d191264d42078c0f12915152e2f5933f0a961b447825195895a3e32734c019095a39a28c1c3cf086945de0cd8a489a3718ac237877b1a3545d63cb88aca28b037492651318be648da894c895215f17746914f879fbe2d3c33b849328c134064468f871a01421619f8b6e8b7b187c8c985bd20133b243374ee59dca16727aec57d09d53b963c98fe89d8717f4943459d8b3a3cbc69b459d9a6e224c7de859d1a0f10ac69b42db911a0c1416d4d018dfe1c0403e4819895a2c4a166d43f1c82206498a423d859a08f267bc5eb160d332641986931e911d463cf8750992b0d445b64ba7912a3ef40fa4b07912a33ca49ec7a519ed212e352883f1e912126424884b001d244641f8200915333245fc47518df6530a2cecf5d22922e62233c79f23624024a6e44238cf63f7a183c23319990b6e18394a524b509a65ea8bc704d22f2a0eac4f5287903de8ba80f7122251640ea91290f4a2e141a48b6a81ef075489487a501ee2e145b58355173903de894878b0f4622a407b41d5960e075444a85e31a0107565839567127a1d445838ee522521e8c3c587a5174e075482082f108ce3b0c5cd86292411075689487a50f161e8c7728751174e24f437184230b3a07548988b071222280416d8a350c5218ac8428c9517b924f63a8914485b722a489487a31dca1d442cb81d513f6442c49e824d05b645123a8d129160e1e9445489110ea1198e3318d0285b7165c23782db17b642bc5cd4b07a2ea44a43d28d0722ea44a43d28b06a2eb244488b516986862f223a8c3d10ea2231a772cee522521e940ea916b1222445c1a491689e6b3cd45f5517197fe162c5f8516b970e162c5c2516996d6162c5b64ee5a2d217dc4888ee4a2d3244489487a30f1622a4a2c80f6a17f42fc5fc514591522e8c45491290f4a0cf45c54b7da28a2df28b3c46f1a41450e19e8b8083ab44a43c5891103aa34da690c62b1a4145065c3834916d944c65c3833d173d44be042808310a144a64888e16816b02d403e472ba32a1caa891c8f5033623ca88fc409087544760b392e9072607a414044c5898a2fe2889c3f72b6d22a64888797115220343cb891107990b0616782c110ed441e0de8923087d3e7e3cc8f9ea20b14fc156901d1b32206a87ec2e3080e10f2877cded270a362a871c879086221d286ecb8f0fce2e2a86cc47f0e71434e0de85fb0dbd0b6e16d8b6a9d17197c745505b860a416a829c37b20a6184a864c3d1218f246c467482d8bc620b285dc0d922e142d6256810ca157006437d9198961711f4034475187a2362c40a88690ea22c2a79fc6f51e7d429e1768878a1330c14183807ca10f421c1eb83d91a92422a843c901210d422e71f92ce9aaf355c466480594aa1fe204cc09910064c44669800902e62012843c8c71192206471f40d381a601f234ec8190d3941ce717845ca0af131ca7946978d2e415a832c8951fcd416e181830727aa115403e40138a76004a82bc699001d414e4fe89bc961f2c3c14581e906170c2c03e50518e5216e281dc835106e003a81cd1e9116940d64499098a05b1e9c128502b86060e5a665c845199540a6814830306560c0c145889501561b2c2ee8b1b221a40ea814c30306520cacb978391072e064c00788950156058c36581490bba1a6c9f350258336003a757c0db02e616d24e5c5f7139533263158c06998b162c5108a1f141234cc4ff8eaf1f5633249ad88b5253e183c5a48cc4a013170c0245005872e0e440c98416a0074d5c9b44ff3881a102c0074feb968e421c82f86a7001d3df617894769d8f19ec7634da782ce01a206ac0d500f931ee7be8c7b00f912ee9a08a7a838312ec0e04a078b164a742cf935b018602ec951433584fa0cd2475c6f71b4e1fec4758d530fb61f7400794f1279631ec503817126953f9641583f911ad3f6631791e91fdd28c64918a308ddb1bb486e42018812101c007401184020044b384fbf89423eb623b84e29f3356946164f918dfe12b47c7d5f50d223e367cd85c92be93dfe9ee948c9eeb1cd43998213090e01a27b9c0df0cc216d27b1d029001d3d562c590809ea71bd43c387c89e770ab410b47c9a0423ad2040c789010114ce37e8533277e1f2279ac67b17d93cc660e8c090cf62ff2797c79323613ca697a8aca9ce3) (ReplayFast.packedGroup 6 0x424645890dc9df330543f38c1e915f247c84845ff8ed24bfca144415913a03e45a48acb161a22c42f58ef9278222bc9648bcd24f217fc482928d1a6e54046b98d0f082a4da296cc635243d3be6458912125b235cc48285eb1df14b66458912124fe22c489095650ed246c22ffc895271622c484a85ff120a247c3b487a52aca35ca96bc0290b3b34dc215805f0b3a4b3e0fa81a4a5970ba49ee52b592463b2495a92aaa5831024a4a52bb92461a4434a92aaa5630d345ba52ab9d92003c17188768af30bec2bc507b84060c927c5c635243e29ba078c89b1f36173c07980f10f913cc629b85889e5f1e3c5ba803b095a2d245658b0d116246c489083472c522f3484c80cf036202d408d81932c5e065409f85df0bca343c568949517724a3490f8d731e6241ea646c8b10f1e1f94764800f209a08d459f82e11e5e0944446887722420d1cb148bcd019e083419583bb084e590201dc4ad095e226c01d448f96ea226c3b4848f01e63b2440c866f04662d0a247cb7511621da43f28c8d22420d1c2478bcd1ae6243441c933c991b17ac7cd448f96ea1da43f283472c522f34175848f1246441c7c5887e891f226c24786770bad123e1758b750fca123c46c88d51c420f9c40e8bb91cf619bc43c83bb0aba08d4646448f91362dd46fb950124f24a345a48acb161a22c43f28a8f152a487c7928d0f0d5e123c2b792a99d9221e2953c2611cd54a8e1758878a4f34a8c604513ba276305c3f9845aa2771fbc3f381eaa1bb49e489d90dca5471f9c6065293890216da948c5fb25ed4a3e3f387f316a2318c60f528d97e61f9c5f7528397c61f9c5ef5279972644ee89d9279069649fc890513b958a437489d90dd0fce25021a9c353174549e623590dd06922dd65ba87e716e149de4919469087210dc0dd927385d201a250dc90d107221d42ae8a1aa047243441c8405204549b69368191002949b6aec81910291498e2ec84af0b9d447e0da911ea4bb0fd4acb869680b71abc358852500b5496629d848a9b4336844149292a4af07cc38e4ce190523382929c44f0e4a2ad291ec78f05d64cf443c89232691470634283f111b146be0de89231a7132be0d28bbf068e2ebc0d28bbf06820d3499d8b97007a2d920d2d1af034a2ebc6578343250e2dfa657c5eb16ca32bc5d791af834a44463c58893199d32be6578351172d42f648f90949b8f4f742dd4caf88560692529cb2300f9076e0ed821493af17f44554415a43e2a3a0d2cdc7175e294c20a8bc3112206943cb8cae882b371c5d790bd176e275c5d98d37176a19ec9b48a911412105285ec1a51f632254724c5e3197d371e77b81a4997f1e5c65f49d7a2522dfc6e3891f13ad371e85e81a49a1b1be403e4cf38f4a439a4fbc895212906960d2912916fe06942ee88951f26275e1a18bae834b2eec69b8bb513ae2f0c6798bb917662d940d2858b0dc62acc5988af501ee49845e08baf0c6a27dc45a935f23f21fc44a6892d250a2a448ff8ff72d0a1a1468641a5976e18ac33d8dc708362eec2c586e315662cc457a81a5201a47fc15e895901ee4a145e08a2115063dec92b8e49208251da0d2c67b0c56162c5488a8f152a4a144ff92a51e4a25d48f881a5245a04ba6e3cbb7175e4d5c7fb4cf39a6e275c5e18bb3176a2ee493f8baf112a17ac6798bb70c564da45488a0923623eac3d18bb094a70cec5cb49d7a4ba2ee469b8bb5176603dc5e08635120a2ec423788910b162eec461859f0fca1f9c5028bbd139a371c419867711ea183427795d524a527563cb91b08007000c5e045ff8bee22b22e2c5f71e3d15d63d38fb089a733c480640039566162c31585a11172056c2cf88b50a522cc414c895114a6396c4f3897115ea183c306809f088a31640978a79030205e43f387b10d622ee450f8a1d19e223745e18473177e1714001835f284911ce3cb8f1c882b162c315859f08c203dc5e0842b177610545d8846f17721e5c9f58bbd0dd622548d88ccf16ca2ebc0d486b11442287c50e8edf1a6627fc67888b50c1a3f7c3d88bc31f4247b45bf44158d56162c07b8bc109662edc3178ab3166210ac5dd8415140a33ec50489cd143e2a0c7bd860d0d5e22e445a85210a8a0a64723441581ee2f042c58bb70c5e167c3d184b30bfe105453e8a87139a3c9430686af09a611142a2847313aa15d220acbb91782162c5db862f0b3e118494e84b3061e2acc5988af5117222d414c815b0fca14a402b94250e66275c20d88890df61be42399111013a001420a91af18b117fe07b8bc10b162edc317859f253a165c2598ab31662496483c8469175e27dc726935f247a396c4b889e714f227fc50f8a8f082a47042ff91ff178529e62c5860f0c1a29e4097807309f527de5d986350b162a0c53e8a8714122734792929d0b3e11bc2388bb124c6183c306809f02a24ff45db91fb0d5e04bc2a289f6a4c7498c9fe8bb6a4c719ec5e1925d920a3e8a92ccbb3085634dc5da86350b16495c5418a090b3e11bc76c8bb0a4af106c31a858b061e2acc59888b9116a39343f88bbd284a056c0a985a1140a27348f886771b8e2f0c33d9261176d494e35286a727a5492665583cf2d95320e3bb8a41190638a2923c0b70169318e93392b318c548c60bf81aaa45f1a040bf86b0a45b1a0478b521f99f6000c94e52138dfe1c04b445209a5a6))))) (q (q (q (ReplayFast.packedGroup 6 0x43720b0c8b10142448424781611ae60c5469b8d0f0cf6498493c43159162028489082bb912a17747c941619162028489080e3923e288a050c4910cee028440e926f092202842ab834d16ea0c5407189631162058493c9283113e29b46788a75147229bc6998cfb091e4c546b9900f25661a0489d86432026475445c8353262e056cb85911b251902862488677069a2dd42478f13062a038c4b188b102c249e4941889f14ea28e45368cf114de34cc98a87450e86124c24c80a11ae60aec959868111ae1f9c3f9913b15a62d448098b3b06a6262c9cf970b1d6e4a32050cb7500522264050928d0bbe173a248c34d16ea0c540718963113e29d451c848f1e26124401484d301422074420928d0e8628642ef84931ea1124618a80e312c622c4941889f14ea28e42478f131ae6338418a80e312c622c40b092792506227c6b28f7b1ae60aec2478f1314ea28e4b9d8a6d19e229bc6ea8491251d134e18a80e312c622c40b09279113e29dc792889d091e1f94014890d1a1e18bc357856f10ea21ec17587aa89230c54071896302c249e444f84d314d90aee60b87ef1692227c5368cf114ea28e453790331a660c542478f131baa4c54670952b1d362d3c7ef92b91fba0aec24b92151676475424840e3891e0c54071876b0bfe50a20bfc49f08ee402a071c89f01c622c46b984b302c249e418a848f1e2629bc53a8a6d14ee359451c8cf11e4a5cec8ec817f182e2d247ef8e9b25722d3c34082bb126a277cb828337866e28020bfc16124f222c40718d73062a476469984b31baa4c543f387f316a2391c0bf8c630c86056445c4e47a5664764723868118c6255432189f12e91391e7bd8e470d6917feaf0803d2c51038e486848f0fca40442ff889f091e243477c889901c64c5c0b09279116200a4687862f1e2629bc6998f0f06a63cbc71e928d0b163b2a797c899121a3cba808c8991df224342be8f2f840223da77cc8b1121a1f9450c82e3108221dc3d390dc9963248c1758cb09bf74f749864cb18b0e4e522afc63920210c562478ef882c34ac44918161251a157c696806705d20c54bb8455f9162157c86e48f1a3de4f722afc7e5124606f41758d392a3a5dc40cd800f289e161418ad46906820d4a0b0c1bd1246123c3f28161062a1da4a1485ff1a724cf42af82d111e2214218ac1610cee06f407c89230fca22c418a8d0f0142161c2fd925d1ae632c453e929f0736345486e4cb1916233c446a881d0bf2437218ac6771246227424787e5116200a4125868f0d1635cc00782e3113e21dc6588a6c82c306f407c8923113a123c3f288b11bf64a0c0b0889f14da33c405080291ae6092c18a806705d24b8443b8089103a313c98b431581f202849ce85e50db1028694188b1091e058444f8a6f1a6633ec7898dd51a1e4a7c31a858b253a49a47ac815b01420c5423780c9182e2d244b284ca9a5b4f744894c898afe4bc2511c891276a212c6448094891f22c424791210f16224c69688b1091e448490f891d24f2247cad58f2f1ae64a3421592d71446343c750cea114f9487e458848f206a4482797c8b1091e3f6c8904c8d92163ee434b88f2943750ac89e47599136498a247c48f0b7b0d1cad5448fa43e49e44588c8d107235cc40e85bd010a4c7c3ac848f21ba0d34941821b16e91d660bb9315116229bc5368a1b1a6633c46878c4f11aa235c98b867f07ce0ff498e913b20260d4a247c8b1191a16f4520889f2c5243741a6848f1e5e1d6483d521f8b7a4c7c3f28923036a4244175887f0b0a0d0421f946906a533160da892310c616147844c8da63e22c43f28c8d24f2248c66246998d324b02646d31f0fca22c46468d73121a331699e90dc991b22c46468d0f0d5616f4042931f11621f9486e834d05d62dd443c821b2692162429b9192991b1aac2de8085263e22c43f2862f143643741a6834105d62dd41a98879043615bc2c4928326b214d45208a1f161a2b2c5a494b9243e4a3250dc67b0c5e29b453b8d6519e23c947bd90eb261116f6646800f0a863b243f2931f1162286c6b985bd1a1e4c542578c690cde1c0411c92f50aba39ec9584c8d9d921f9498f92b524f222c450d8d73191a4c5c2de8d0f0cf618bc20d82e310f215bc9ac90dd069a0d0411a8b7506a639b4b859283198a4a3250dc90d14364aaa646c8b10fca4c7c95a92790b7a343c764867b1c422a5479292790fca22c486e82eb10f215bc9ac45bd8fca4c7c95a8ec92546226c40c932125064244175923d10f216f45488d65113e2904af0834d191a12bc24745bd916200a46b9909111364c5c1fb8ec911b219dc1a68b751cf612bc01d800f0b12174c11a85370b794c863f2931f1162129c86e8ec905d6022c43c857d001d4a8e3f2931f264e10040078ec926424b942578c690c4e19bc3808559254608e2993c7e5263e4ad4764889b10324c841858393288e438c2c193490a6e1892990cec911362064072870118d2413298fc8b10f1e437298ec14318a14c2698a900d26114c5e5de87e717714c563f887ed182d4c3e3488695001d4c2615e913aa60b3b2403c866ea5ff387c36a4ad38fce1fc458a8b5115a6326c5de416192c6058297ac2eb0fca21e4aab876924f218bc33d889f14da29dc6b28cf11e4a3dec15e86b102fe44ea978c90d28154b9634f869b001d4b8643b8a4510a1) (ReplayFast.packedGroup 6 0x2b42387cd331e1d1b4669988b10bc631fa35fd1750016268c69983a911620bcc44488911fba1e7c87292d311721f94314873503de0c7c19d80b717ae16d449091c680171afc005833b0da2450c373c91d19e51b4635f800b123a17bc9e089f7061e262c8b646bf80160cec35f8bcb067a2e243d289cb21091afe35f87971fd2002a35fcd33075222e4969852b202611244db82f301421eb435f8acb25e60fdc8c046bf9a664b4c05087ad075222e4295901319ca002c19d844924321b445618bc912a224cc4cc89670dce07bc0fc86bf170d1b9e2cb89b713460ea4179831f067e3432368cd3325a602841d488b90c52002c4d182f30da2457418f46d19a664b4c1d488b90c5248643d6852b2026339422489b705e6008c0f9870f12a224cc4cc89772a72048c310867707ee4204b2e80a723d609a60388130801734cc0058d3704d21b9c6cd8e072536247c3688c089c0f09a448f8d330dce1c240058d37075222c470386fd23a1381e0058d371a661e2c38486e711260ea4458836525a647443f288311c0d366e3738269001634dc4498d33075222c41b292d30fca366c38491d10dfa20c448f878b1c0f494c3ee4d9b9a6e2fbc48f86d09a5f2dac1aa8b848dcf09a400586e71a6d09a6005833b1a6622c4187836504d2379c69b400b867634cc458800b1b363c3a005cd331a5e002c373c9212069002e19d8d3300161b9c5fe8bc91a5e381c19f8b6c9c0f1e5c8a84d2f91622b3e5688f0e8dcf002c19d86e7178e2fbc3cb91731a5e2fb2373cd3307524a7a005cd33075222c40058acf17e22c445ff91d722e222ec3f387f10fe611244db89a307520bcc84492170dce1c3c84b9539224a4e62005c33b11a234cc1d482f30dc628048f1800b17d6381c8b593c1017e3c3a703c9a31ade07e43b7829b063d002e6998f0f123e162c4db83a911620bcc187836515a2181c05f837527820f9c8fe800b21ed17f637e8e06889311242fe8b3d068249745aa46bfa7821e9417585f70be61afa92ec91f13ee0cfc59251b58f1e4cf2761ca751bbe02322fecd331e1e165c4d1863d0c6a2d145a0834116aa34dc2fe80c5164a3b0c19e8b288bfb165c69b806f00da01ac028804d009e0ea4179831f067e2c942fe91b503d607e4594879322a2112619d8b3483a31c3c0e84447888e11225bdc2e3124606f4883843d00b2513a4b7c0291fba497469b842b12de17ac0148bad067e2dea92ec02922523f7291bc0e5072d026e230809aa43f0c2c1cb5215abba0e9431251fb8f06092a62ac89b18a9413e2ed94b9237e16dc57f804700fa01a424f904ea3ef0e6c63f45538cfa47ea2a6c49b0a9a154c30651e78dd20bfc52f4c7f98fe22e46184f1582e605bc78a850f0169477e32581430d1e18828b3c0d10b6d44ee155816f00d13346112882b07de334288dc7f1268e3f0a6e4cdc914f5427e2c0848309d941ae9b1906a8acb1bdc89b8803231a1ccc93d848308f2021c4948564a12303542da508b86762f5a828c30b111d3b167629098a09f14dc272501188fe47a2805c0dd1a913f769c1927f1fb92d462ee889528c217540cc8b509fbb2e541a48b7a960f17bc5834fd181a216d2765cecb14693eb60da8f0889c3064c00a400ba2a206f421e843929d60a9c034817302de1b7c00584e1009515963ee87e10aca14427d2c6f524493e8e03e832a9ea7223438086ff00fa24da20ac5dd1f0a10542db4f2f8b162982783c12301693be637f870100f93b964da8a269cd317bc92f4e47979218bc5ea4e0d8e4616da6cfc21d09fa0f9c6cf8c7a98bf0d0c5e747858f0a39a256cc785213d02fe2ee85e31e7a02fc56c8c5f1e7a3b9405f4e0790621f726abc0d301693546384889d209e1dac0d78c249a931d941098d510b6e0cac23f90988ecb0cb43b283309a1b032c00091f6843b5d5c27e85070ffe194c312821d01c91d9644687652131205e72083d7102d22fe37d8d0c902f19a47208d490426205c197888d21b2426240bce41042619a46a485af1c0d0b361668303102e390432a88bf0426355c1978e078e723c1c6864817860636746a4881701be381c7559051111d375631795989a47226c59b85e901e63d4cafa4d0f8e02223a67ac8991e9223d42058a1899271a5c9f1800e98bf07d402f81a4982f179c91b40ad815a223a3a6c74d095a2dd684c888e96a34f94865848b0b6d2cee998902895a705bc1ca4a2387a6422a483c2d11c1920b648385e3144620b43498841107e216c00786dd031a324a511c90711221a4c4794a07836a003a4c5c33d06922d8a3d1c635140d17fe8f38f0e8b7b2a0c548900d12950c566b78d330e3222d42308c5e814322c41a9912101422dd418a9283091f1e8c8d840a181424a3418a928311620d4c89085f30f463f42050c315250622c41a991210f46179c67a88b106a6448405095ab0b7a35cc24785971a6e343c31a92790cf606a43589281143916f645883532242241418a8fa325050fc61f88fa48aaf5bf46b344d3893e3eb2248d4bf29723ac420ac53b26890c56458831522420d4e05085bc862b0284ad58315068a2dd211bc905046e212c8ef431591620c54687889509660284ad5848f082a17ac24883531a4622ac2a58905123a4a346b9916724f11246050833b2b550c562478d3722524242050c8b10142448448f88951ae2)) (q (ReplayFast.packedGroup 6 0x134028879316be1db413480930c56007c7d548ad84d22ca40068cf916a91e4e1348b29001a2d5444987931f7a2cd23c9c269165200345aa8793112622b40068b550bd62c94215835116591c3644b870c9347129c691496f901a340c74548a98e02459a452cac91a59200e32e91f48e1b242c6468fb9107e324a373c2eb1cd91a763d082110a930ca44468def2131023e3d093fe811b04e4034400d801a0d1c59a400d801a0d04596400d8dce2d141348b29001a2344386834d164a00f459c854916b20234047877701b20f3ca748b488a9324341e88d6d188d02363178549113d0036006834d164900363738b450d3a09a4594803d1672200ca34800d16b202343bb808f16920844b65400d85d62464554843f2bd606dc0d88589001a362ca2748038dce2d1434e8269165200f459c82eb00ca023c0468b5907a224644098437087e0f74af581b10a6e513c006408f84d22ca43b487770ee22d245a68d991f4902360478093113e29d453b8ddf1e4a023435b84610c7a52e459e469d84d22ca401e8b3900de01b40358051009a013c7e6970b03d61a7459e46e784d22ca41a0834d068e2cb45928b35037a0bac49191af220e0f9c1cd946907a20eec2c28b5908122d7436786db0cee066c4988c9f08311b3e314853f1e664e32204c585124643f42048697001e1b6c29f92f082c3248c1758a6f14da34cc67888d711aa0f9c69c9277086e06d41cd903b116e058435fc79b1b191a763bb889f08de3b0a2fec0dd18720834a43454994ee3c942d9426984d20d0c59a891f222e15222cdd0ef118d159623b85b085b7222c16d454986922c92262d059113d11263fd85fc86f344dc1bc869d10061ccc8c685650a5e573c720976686f34fd48c3426986962d5211dc4770b6d07e62dc846115e5074645b8cb3234a0eb41d591e72d21057684c825482ab152435840bf836a1b3c81d9556815f09d41cb40a38146178c05740a3814602be78f8fdc814729ac2f388951fba3ef40578bd701462a0c07b8c31238e3912051cbe91fba028c11d40af8bd62eb45f480491a0e3f745d68bf91826301c26288a901ee1e942158c25238a30747d5876d0dc628244528a8323ed028e187879f112a46c47de912a801702fc051800b185e0c3cad940a380164b8c0058341163205740518023089226dc69983a925a622e414b852b015e0fdcb2e81cd02aa09040fc92f30f6e028c0118d3325a60ea445c852b052e112472d80bf05e60c3c35f8a0103ea43ec13441559a664b4c1d488b90a56028c14b8023089225340058b1905e607443738379140102be00589b7075222c4179830f06ca05343218155181e0dd449181bd07ce02ba1bcc0a31a664b4c14b83a9117214ac224802312a226644a6898d126625dc4db82f303fe3a14a9c80a7026201c40c089f682bb002c1a0833f16ed0306aec85d6817306f4883857f148a21f453f805910ad028e4d182f307520c7c0108449136e34cc96988b90a56057405c87090146030449992f312ee259c2cd835914021edc1b983790302027c4b781308b37112469983a911724b4c29589a305e60c7c01080b90e12057406092f3014602fc00589b7185e28041fb87b72cb903061a08d3300160bcc4db9181017e0fdc61740a393460bcc1d4831f1a6622e40ae92d3089226dc2cd80a301820a3c8c083790302181c098897512ca2b3a060c0a30b36057429580211266259c56740b993460bcc1d4831f1a6622e40ae80210172166c05180c1159f0cfc06540c19a660ea445c92d30a5602fc22489b705e625844b38971126648641479181183a0de41fd8607026102e64d182f307520c7c69988b902ba4b4c29580210016112450080c106b202e458c8c1924aa59ca060c2f31a664b4c05087ad13460ea418f800b061e0304b148c1892df4a7c06540c19a660ea445c815d25a614ac0108449136e0bcc90c9217126625444bb896713323434a9c8635018109a63559146818334cc9ae83a911724b4c4db82f30b360304500813103025974aa1826915c51b9e69983a9117218e4969852b089226dc17986e712dd27de8f5965c92df074450046bf889234cc1d492d3117218e435f84ca817f02fc69992d30fca27dc4b787ad01422b3c485830f20de0bac3cd8c8910ee2104007840925791afe2958449136e0ea417986bf0dce2802567cd3313ee0ea445c8629017e00a40058eeb12160cfc5bb81bd122643f434b49f780164b8a35fc6f30fde1afa448c90b10821a5c291883f001e1cd4448873893972c6456b8c448403242c47c8201191215fc174842927ba1b6a203c8f511e6101c34b496f8016272c4b746998d324ad24e5c0bf121626dc419920f07ce101cb2e869704b64c94479498b8dee577a4b7c341184d224648581b51db600a442e885b223e1b6c36e85a91df91c3e3cd933c8d7f26dc86f87b70d7d1b9e30390f1039a420a368c34118051afe84b8378817f00a40058d33075222e41a090688017002c05f8d3325a602844db86d1075222e431486be83a30a5ca4b81d08d7f2244482945b106623d41f3965d04b6381498d400b8da21afc0058d33075222c47ee86e718fd1b4635f800b1a660ea43688c07253e2fe2368c6bf1a6622c44168ace8d7f002c4b740bf8d7e1b4401480bf0e1d248681091768da30ea400586bf0da220b4458870f0bba) (q (ReplayFast.packedGroup 6 0xbac1614035843a2c4437a8783220610c40d68ec9112600d41aacc69218100d6019821d16221bd43c1873308fe440c5ab88ad15f200d443c835505d601a410a8357a13246ea0d6c43106ae00cc10e8b110dea1e0c399847f22062d5c4568af9010a430401a889306b22bc40d68f7486b322b457c80331126258c576820f00d206b60d68132806b0874588878300662d5c4568af905be2c64a34944721c62bc457a883903ea0d6401a4431843a2c443c1835700661bd4399847f22062d5c4568af905be2c6495a81b5086201a444980d50266521ca348ae906b22bc2449c20504162bb44b18af0826703540998174886322b457c81b512460ba4155843e86af00cc10e8b110dea1e0c39985af0b5222b457c803305be2c646a48af106ae0d645768035806a2ba21aac2df1632087458887830dea50b41078af106ae2bb210cc8ad15f234ec019c2df163210c410c82df163227dc5808a751bbe087458889e515da29b42a48afd06aa2c344d4803286ab0b7c58c8031006e0d5210cc9e515da0b7c58c889315fa227c3bb8b0d13ee00d610e8b110dea1e3c16f8b1906822bc4108924880672794576821916420b7c58c803500664c2c1a08af51f9a2bc2449c9e515da0b7c58c88ad15f200f444948ad85be22b24f2c2df06962c624d7cde31a3d086616f8b1904320b0a4b1c2df06ae2c62480caf10d870b7c361421985be2c6410c889386822bc23c9c21d0f1e2c4210cc21d1622086416f8b19086215263ca8381894e17a40784219960208640148b050b160874588889705be2c64018803715fa15242cf8a0b1bbe13043b48777161a1bd4108883900a230ca10cc029160a087458886290c5618d45848b1d0d262404a2f88c507022d1c10c800f0a72063436d4549843a2c44230846f1e9e2c321aac777227d0b7e2a48ae906aa2be416f835b15d90b7e10e8b1105be350a1aac21d1622224c7de854915d208745888aed06aa10ac5784549a22e0b7e10e8b11123e10ac57c833b15e1087616f821d0a921da470b454985be225410e85490dc62834586469d91ea3d24aad8a188a935cec2a48b0d1476279416f821d006200dc34e8d2715fa28cc89f8b008d3b2bb410e82df222e0d245744549843a0b7c88b8ae9112a3eec1a48aec85bf2c6416f8431869a2ba216fc73d006a00dc1a0834706962bc457c8aed007a043c57e8b0d12c636146758a40843b29ac10e8b19006a00dc21882df161910c63c98af115321a7457e8549042610c44d78479090642648dd8068935f26bc4868b2114d6087458c8037234e5be458a44318f262bc434e8afd135e29ac10e8b19006e51a4218880f0b063e7c43c86e1103a33b22a4c69d15fa26bc3c98af1147a152254cc00d0e12087458c89af12322c744868b2112462c24535803515321e648fd8afd160a19ec317889f1eda29bc53b8d651a663c947bd88b5117243349d745498f262bc434e854915f91a7610e8b19135e24345908a6b006a00c401b889f14ea377c51c84c11ace11848d38b14821f0844175879b239e09641288a7f29d21a748178049021e257a53fc79b04220bac12c91cf28d20f3c4078cab0e761be4a638483019e0122535c9af0f262bc410e8b190ed21dc43b9876b15fa2bb458682110d3a28f6a34880f204d27de1a38af8935f2be410e88ac91db176c8db48ad868e2c623c9c21d0d870d0458c421d8d8624145908793161a225401a803715e2247c48e8af91612087440f8b15115a36143b6876f15fa170457648ad964200d40198a3d147226bc54988ad26162bd2456c303112a1cf4886888f0e0622b49b48b04915b34dc6cf80e500fa194c84d9416843b03dc58e86e30e7a00d401b874b146a28e45498f4b11ae23540d283e70cee19ec5828d3715ce087458a47938f2e46c4574879315da247c1ad8af88f271cf4361846715e11b0e19d891f15f1002610880090e7516ce006862f1fde22e4306860f053214840a992f285870d2c57642698df61be48b341eb85f650ea0e5c78d1c3a0b0c69e4093827602d2037c27d04ea04fc09a850500d1004e3fe80f7123232f45d48013039601bc04988c683971ff448c88c710621ff437e87db1232323c68140138ffa246465e80f71832231466986c31a061e6c298801280df03dc3fe891917ca231c07b8919211a2fd42378c210dc61ff465e8ba907822efc70782f300d6162c0e5806f05d6297c5c88a271e01072e07b83c1177e340c707806b123242345fa858b0ffa32f45d482f308de308437185852632442a037c00d01ee0f045df8d031c1e01ac48c908d17ea162c3fe8cbd17520bcc28c839b18421db423786e30f5a2b5c58c806f2b3a30bc40e908914be221c51a8a27137e33843a187450e3a125c0e581fb212e23b48bc83748127340c3fe80f70b060cf45c887a7260101be1e98d03078224643fe88332b2e323ca3a406d8f4e4cf2035c0f71805014639b84531951013e2158b9e803f191483b400d801a2d5444a8269165242bc00f8b45115a2cd43c9800d16aa2cf469b8b410c5616cc5108a1f01ee28246998b59253a353c94f8e45016e2cc41cd8b2d009b0c0c195401f803e003448e8b54803f22b459a800d16aa2254035806d009e01bc02680510f2609a45948d271f7628cc59c81eb167a34dc5a0801f168a178c964401f88de01ac036804f00de) (ReplayFast.packedGroup 6 0x318c32a83c3054e0aac1cd819707ce18a404180b50b56558c769823f205a2df46ad938d211532060a188710c420c2cb32922b0a12065c88680b50b56174a631c14310e259941858413245521c6284830b033606644388c6323251426042869f0a1131fe6168e851831318e0a183932456141c6e68f1500d1316600c8083282e0a048c985b91582140ca21816f288e0f9262bc6f90df648da623c0e50c4931162cd8a5e98871fbc3f6894a97af465c0ea4b5f8c2a1844564863112992d7600780790592210a5accb430ba52d561058dae96a7069c0d18b4da416252a5a4d1f926be252a5a2cd6d1a2905ae4458dbb04223664b00816b0db50076510801c96835cbc3ee4b3d9ffe2fc2586ca1315062a44307860d1c422c3259cc92712952cde07b8be6966b11bc65a8719052e2c22598cb25151d07ae4aa894a83a34c8c8024031806207aa006c00d03a1272e00689ca965b00349794b29801a41f2592c031001a4b6202dc031001a016a2dec031001a16f20eac00d00620752590c00d0062318a58ec031001a316258cc00d0062338a1cfc00d073d2c56018800d16a5075e018800d03ad1e8e018800d0f452a96018800d15492c46018800d24892c360068cdc96130034b4844cb801a132a582c03125090c060188300960300340188c9a95fb003493547c3801a00c43e149478062251a57cc031001a57b2343c00d00621a1a51bc031001a28da57ac00d00625d12579c00d0062515a1f9c00d00620fca578c031001a425a576c031001a49d2574c00d00625042573c00d28492b8e006942295c300c400690da959f00340188c56959300c48784aa980624c1a54dc031001a360a54cc031227129ae01890fa85af003416b4a3d806200348bc4a3b806200348ad497d806225f2506c031211d001e0188006925700c449549f7801a00c485949e58062003485c492f806224ba493c031124d258e018800d18852566018800d12b12556006803112a924d6018800d1269253e018800d129d01d6018800d00e924ce006893292a300344a84057801a015a4a6c00d129924b6006892c9297003472d4903801a3412480c00d0062252a456c031001a38ea449c00d19011e4e5d18bcd069e2e2a38ecc5f17191b0e1dd8dea86e33b3c60d8bf706e233a438e41478bf6051a356d3dd1e89166e17c8bbe8b0330bc5df8c2118321b8c84045398dfe1c049b144c3a1320ad2260c1b101e6046a218c40107290fd693685d486b32d0c08d42c38bd239942538a9b1f361c045a1421783c2033c37c82168477243401483bb06063494202823b206206c40a48015056b033c195423b8776466200ec031057a3dec00e4003976a2ecc0018bb6843b17d411d923a806b0d2c01a4219a13217d410e40358bd200c4006803d006a00dc5c48aab01f208ec5c28219172a00a45c3916b056a2e4c16183591f16227a1acd099111a1da47628fcf28510b0e31582ef0fca3fbc8038a83141235942cf889f0e161da45c58ec5171a1bac3fd8b8e856b0f44481859a843300f411d8b852132223410c8a91151e3594699889f0ed23b14a1484790e661f948778e8d172508661818b7f0432388201bc5fb037a00dc97b423ba132087606e823a843319dc24e40378b0e0fd45bd930e806b00f426d8035006e0ad410c8b931bf20ca49c280b7040e01a41ac889f14de33ec887803d0586087429c853f1712246c8694359807a1da4218942884330ad401b803509b60d6410c8a6f113e1da4218c7011136129c6f2876284330d64380803d1a66086445a8ae106a5086610c8b8486b300f45c58b8501f22e34a138e9f0dc629bc53a8a6d147233c41ac8029172a368410c8031001a2e2c0148b951a662aac45c88b505321f941a98f6109fa05dc5bf83ad18c50d660068031170a2aac96c8b86856b00d419580cf016e00f401b803509b6227419481ef2e5e085c79d82a5056a2e3437f84a106b23a0c54d4359858633ec537889f0ed20b7e44d925a858745ac5c38b85043a4a742d08b89172618a486442b597163a7c371876b14de3ae467d9107171208747078c6121b908765c28b8722d642b201bc03506520cac1058213019e00dca38411389c6044c27340378df23e7a01ac4db006a51a401e83d117260eec5bf83cf073600dc5418a7d19e236646b2889f0ed2120c17c87330dc2274c8b585830052438cbbe8b94806f2e1445c86290c7a47f45c481bd0b0217ec7b84035807a0f445c9946907362e1401a8b8f006e227c5378d3311720866314863d171206b60de9290806f1da4a1488310b061ffc871403597161314a148e65166e484c49b403185be2c644568af9006224041a5834d15da00f45744033856a1b72018c2df163208745888031115a2be401986c315e201fc1614031915a2be457e803500622c244918033043a2c4444d85d9006e06d434a86d91006174c2e793dd0cc203cc0cb84ad05d210ec245936328d23c442db4037843a2c4457e803500622c244568af9256a1e3c4f28aec80632c3416f8b1904322c744568af9043a2c445208a6f1a6600c45908029121a38ac58283531fdd00c616f8b19006629045368777006200dc53a8ddf098615bc260846119e229bc6998359035a1e4c576836112c62ba4a5c8af086b3086458e821d1622207441888d5162a1ab472641ad915a2be416f8b1910f2)))) (q (q (ReplayFast.packedGroup 6 0x107455b8aa88b874da45e2448f8c7a2a3c6998547091e013a2a3c597117234dc02f842b1d25123e31e80a3151e34cc11e87ad117222d414c89ff152228242c5867b0c1a183c290815309aa3eac5e290f5091e069226acacb1659123e2cb863d01462a3c699867b0c0622e41cd8a951e4a2a445048fab178a0ebc7748b9b16d231bc1484301960a2562061cff90bce01042e187910b2e34dc02780a3091e030c1808ed90f250df667889cd15610c0633d863d112a3e4c5e685471dd9030e2e18791091e179c44a80c315ee1352061c0410b861e4424785e70146165c69b804f0cf6162c31e88950dc60c041878f93210206942a38ab716ce2e04586837d1412007c2d08b05018625322a3d36926e22a3c0508d3314d240a2180c6e300821e4405185971a6e013c76c863d0602151a3c8c79114cd0c062c5863d06023df45b345478cf62d8c8018b98860318f47508e4480832d84020927f15c9010657290851742165c5b78bdd158e225474b842b1f7a30241268a631a6e302c5c4804f1e7a1b8c020858b1c2a33f44618a05141607bc0f887f11bbe36bc2a39227034a0c044f84ae5a6262b945e58797236238b2572c30f1796165c2158d371816013c79e8ae5014630245ee876d0dc6446c2c58597049a2b1c70a88c319fa0c5c5028a090fe6073c6788a8323fe47049af8b49161233444aa4ae5920a3e845c4911706b62dba0e3c67b1af638820b4c169038d29ce07b80e395ca038a31bc13f0725132654789ff1522282431b85a102a2183a235cbf715a23eaa071c4c90bd611ac65480e319f210ac7e440e3995213242f18a731a6e038c44a8fbd1ce532a62f584c9899232a49438b9299530cf45d5842b0993038c5398d37009e13245fb8ce918622254455891f123a2f546908c1094e7177415d8f2093ab2bb44a547859aea334a264cae50f2e34b468586f5099227547cb87850bba32a453981df1179275668584c913aa3f22685c797236222543cb8ccf0f2e342a696c8950f2e31bc7de8d2d1a17225468580e31e42177469b8e729a5b22547de8c6f09923f22572c5e724fa3c823d2c2c715c9038e0718f1d0f4a2b12693c6f91a7d349637c84550e650c16182934c99e7203c8e64ca1932a258a64ac56f0a812fee4aa8c42922323dc48888f2946f12a47da47c99e72226c253869f0f91227614f8e408cd319a46c54269890a09a46c84751847e238441b87dc8e83011485d9144894b12947ae41918312064408f45c5aaae15fc2c28fad001d0a46181832b06525cbc815919b0d96058c00a8149019d02ee1818895077636bcb728e69052101ae32181ea809f013c5c39169009e247c88b9140809f2274035804f017624f456845c18f4a342a027c04f0b8a2db2027ccf3112a358c07c80bb0c52013c25fd31b19423e12027c04f123e0cec5e442298cee355205dc0bb22522faa05dc7a5017646c45b640bb817612fc60240bb912a02ec2e08bda81770cfc5cf875117fa22545618fbd1ae23e842158bc9123a028c5ff8bfb0dc6373c3b687410fe602ec5108a1f143a3b7c6998cf11b422d2451b83f111ae20ac4aa40bb9b9e1fcc3b686e30e8206a4237922d1dd2457c64a85a70b3e02ec061858d1296249c4aa83ef105608a4691d3d911ad32565028a0919e22a0c57a8a3726851d4687c8751123e2f223a8c79723621d423cfca9f22591d465b6875106b62e1a3a8c79f1a4634943a88c95173e08446938049085646e2693c79f236132563cf91b11929349644a88d3068a2db2691c79f1fa912fe44e806a87b312fc18541b3860649920b8c17107b20caa08cc1b325ce046268ccd03218d172689e8f3919b61e3441d85c883ab098c12f81d4922b245484a4ca199423122687c085010612c400c823e9a1b066c89946d38da63122682c53b23c22d42676c5f7201533ae4f3894a99c71a9471e4cdd810e20fc8534cd392aa41d246dc06711b532f61828d0e8e9b226c3a64c9f80fa16d264dc39f06e90d9e37f83669927199c40984812ed1323660786770cf63aec601476581ba08443b24c8188ba48746b4858890e3121c4384c63912a17bc65f4c598dee1f6a152c063030e0a946554c3b81be22fc779806896fb1e648aa4ac1833238c2508c6f90df6033a438c80f0e751d5e1018dae89a34cc4145424b9d3e57820f6c083028607b400c875704960c0c7f8819b032e1884b328c3b0ca6426c2d585d084971d5c0f680190286092c32a91930c4248542818c592886462a125c7570286020c12592e518765182125c0290eae13448ef81ed0032050c041892525ca599461d88711116226c897824b14220e5c80b829d10ed28463ab84d10052477c0a1808325ca30ec438889b049644bcb328925054e0abc43b48719a3203cca2e8a108eaf07b4169850f0e06464ca0b82752c4a0abc560450991162234250903c89a307b400c81430106100c2688ff111161a7c61d85090316175a284c40302861a7c31086531bb6599414e83bd877a10d2268c40303da050c287919327ae505c13a8dda847b028445a41ed828621c431086552cca00a4185922b0806142413a919b054e0aac02c91df032e194c041808518c6249464088890fba2df40f68757049608f48ab921d0bb61744268825896fb14240a188712cca09d43108029061648ac201919b00b2320444487dd103a) (ReplayFast.packedGroup 6 0xbac35f408d8b0e1e6443a400d801a3012037c27b04ea01bc0078501255e0232368c341173d10262008cee880f04e41c943538fe224b204dc897121e2a747408407109a003a006c6d1013600345f58bdf1792013c601816119590c9e6a58c9e843b0c9c2da4161837a17c44018f0528d23d0410e804a801b026c368804f18060d1c1a6834b17922db45c38035037a2f6c8d782eb1e8229fca348bfd0b0a10243bb8c07170e0bac04d892306a62ed4368830f009e300c561889f14de29b46b78cfb1a6605842fc887d10f62f6c3c787e504f200345ff4161903a05823e6c34717910d4e0278c03195a1b4404d8353009e300c1a38bc9037a0eec7a04353809e0a6c601409b809e300c04d829b86962e1a04dc04f0da2300c458835317d62b4414d8bfd04220d1c1a68bc916da27143e68a6f19f634cc45c88b507361f94a74809b0e711f36108804f1806227c3b4924885371b440278c0305361ddc5ed804f18060d1c1a68bc9007a2db214dc04f18060d1c5e4804f06a62fac601889f14de34cc67d8d6f11622b4436888b907360a6c2378bdb007a32b214dc59f0b4e02dc56e829a86a7013c3688c0319822f6c1a68b6d0eca03745fe8a410eee29bc6b78d330f9a1f941a98cd111720e6c19594bb111a416ca5c4cd18c5252fa3e6c0dd116a22dc314839b05aa07bc3e685b899831b440278c030e8232b61a68b6c99531b8c6d08b208e8300f4396c5f50e821cb2368cb9f009e1b42652c2eb220d293e10889c5149d321e4858a9e98af056c57e4c4d8bb21a4c68e8e8f1ea12f7e027834718051c4623487110062297a5d3cc2500522ffa5b1c0cd022d1e1e3c386f5240d2d266608280961b20c443c4af78b6216d424080d500d12b966b285b300392b8617588311dfe0954284815c8c930bac21b8d15267a063476441e9a0be1a5a058ceb1113223ec3ee83890fba1f6c32481e9145a11fc05885d695b3426457d4a0d912e2a82292ca2115062a447bd86af116a22e4506852515cd2b2e37e8fe6958f34cc4ff935284d317d413449f793a627da55dd51d18992ac6a2c894895531034205800f107e1ff45588c870ac62aa43ef4ab18ffa22243ee8aa986fe231a54fc89910963ee40078a1927c5299e2538e66944b3cbc5fa410b8afe161449189a728d234540c681bb00f2042a501c96d01d91cde108932d0e6e426423c8049249d271650894c6920b0ba4784486d8df6223454f821518ae236a3ddc799090a17b42c3879109da083c02347918bda4f748a9463381b2284465545e789fa31ea2e1c4f10c6618322d9ca771e4a29b4678922e8b3b10d443684388aa3069c6aa454785ee04ba290c20f22a913ee00786a90ba64f9447285b50b6e32b4145403f8c8200fa26ac9051155123e51a8a8f1f0d11ce020833b178d074e38086ff019e24da0dfc1bf0d2a1b740c581d2837f003c34881be88c71f74906887a88b7003c2bf86912b3d107600b8b4286d311bc180c77b1c510106698804082f31bdc8324021804a00842d2404181863e844829117008201dc72a4041818608dc0d281790052013c2c580410c7a0c0478980a1208d0c0623980c282f33f6c061c5970186167402740c382f22a547928a9114122a3c2c580c3008218f42cf87970c7a028c69988b50cf6162c4ff860d0a4222e414c860f02a61f94384802508c2252c2d98fa70e6625c451281e10df2274c04e8369025e3c5c59241798082028c33d858b018618f40bc83010b3e11849f58ef728950c0602080c302f2162c31e83010fca3d3456c4301814619ec15e88d511b2162c31e8fef1fb229f42a889cd0c1e06044b189731c421684160c09f02a204ba0bcc0a30cf6162c31e8a051412273454188b511720a6430781530fca183429084ef11b2235415e8181103a1ec42a88c5908b5030e0618179083a013c1608041014619ec2c5841b0c7a0c045488a8f141234cc4ff88b5047a22e4306860f0a421eb40a9829909aa3eac55d8be112a21b8c4e289d321020bc41dc43018082028c33d858b0c7a236446a8e2107ce20740d28301140a28244e68a830c1a183c45a846304790c0605180410cf638840d288d5103a23641f3858b0c7a123c1808a131506183430788b508c722e427781230fca0e6c7864301808218f4051867b11aa123c3d6900d057a162c1808bdf182a4d6c8ec859f12c6118c4f48a0309f618347ec89fd0fea2a1c14c88b88603403433d82bd0b163eac55d8be10dc64764180448f9c063eaca9542c18082028c20e804f0cf6162c0bc80c30c7a1cf421582c1150629f467889cd0c1a13bc24780a1201a388476388d9057a2b842a887bb12b2274c6d28b18891f247c3c588950dfa33e441890ff089e1f6c3ff909d1b2a08e465292ce8583247c3c58895116a08f43f28cf91062113c43a82c1269208e40f187de883b165c02f81a502f2341c5d34179818601042cb8179009e34dc247841d179a0cec2158ba2891f34dc5e2833b08562e6a20ec0410c7a028c0618179009e151c5438f2514fa26d45418a090b2e017c6e981a5091e11bc87596851d0e167c2d388850b1e10741d1837506e6054415c813112e6258a20ec0410b2e030c0bc804f1a6e1e2c2158b99236245220bcc48f014618f42c5867b2ae6170c7d58a0519f628244e68a1f1506183c35888b5117205e414c88d9057a)) (q (ReplayFast.packedGroup 6 0x275c40e90290bc62cec1e287ff0b0a488443d81bf057e0e2a05dc16314e6010404a8b85017605e20b1c09501ee038c02081990f522e140b6816302f30cf45ce416d8f2e225402e80f701c6010404a81990f521fec37b87330e6a22540bc8db502da08521bfc7a5277e1f8a148d489151d07b637e827b258e14cc351416381ee038c020809503321ea402f8303077636bc195972f20560e4436186cb02c6052427080ce833308dc07b80e30082025402f8ad1178e028c79a8dc3151e34cc7228b9d11720e6c54a8f2517da05e40cc8c6f1dd22daa0ccc09500be0a420abcbc70c562f2a070c7a51f5e0e5206ac88d18e1025606a8095112a44340708157033204e41bf41998bba2bfc0318065112a1c0c23b847f08aa114c5a896830baa173c8cf80db290e419c079856b0d51055e0708895221a035404a815700d2334c0cc81ed06ff0c2c3ea905083db2254070815700d2334c2ee8b1b0e0611ec282830307b228dcb41938f093e003c0798d6b031e31bc025811e833302ac58d87030a0a172a0abc0e1112a44342ee809504ea055c2d88f85071a05b6446830b08aa58920abc895012a1774070816d079209d4033815724562234185962518c2116433885cf0d7a22aa0abc895012a1774070816d079209d4033910d070a0dfc0ab416d84ea0e441ca888d06165894630845907e903862ee80d5012a1f2c8bd8395203a018c97480e081ab025444a906101aa09d413d81ed001a0e3c446830306160e0c2ee840b0fca0c740348aff08ee11fc22985d50b9e2d440cc930f01b646f40b68e41261e118444a80e318de123c7b1871d15061e4c53186e32a650c7629f831c88171f6c61e850515fe01a20b6d455112a104c23d8c3d081601a448f85b502da229c4348434882716c4581853f0a621f6a205c89508f630f4034891f25b621a4453438f912a025483080d504ea2c6c44786fd071e33042ee8565097d0e3e04a838f0726035413a817300d2334c06a8895012a418413a8e41071e0e4c0b980690a76223c37e8b1b14a603442d58ce7157a02a21c7c0d5112a02548308b1b04ea04e40558cd300d107b613d827503da56c4a0b800f0ac64904623838f1635035604a9061112a03541bf888d27be0c2a1bfcb1b01ca0e6206ac09520c2225406a837f071b2c6c055839886ff0dfc06a8095111a0c0c18587e308aa16c42fb938f231e2b4a1bfc0d5012a4ba41c5901d20c236a43ee93312886511c44687030156339a06ac37f01aa0e2e29f85310fbd035604a837f25d203521bfc8950b6a16e42f990111c0903560348d53012a01a444686f7203603540abcb070ce103562da85b90be6381204ac157012a0e3444a838b1636035407280ab0272064c424901d0fbe0dfc288927b0a6216e21bfd5350ac6325a0abc895012a0e2c06a888f163603946da81392bb202aca2a84090bba3e1420a8cd3114219c206ac8952219025644a910d158622542d680d516361c0c1c485dd082621243f1845508b2142c98d9461012a1aa435e8a14812b1034205809481ab0c2c44a905101aa1f641cb81571192510c460852f2635055e2ee830b112a414406a87d9072e16b45878ac309f629c42058a19277e3d4206ac89520a247a406a840d0816003c0ab88e906fe5a246b5437f99c610520abc0d50f9e33d206ac7cf112a414418585ad2a6a13ec0ab8e4111b6003c0cb932b01aa20243fb837f0fbd236e164828b18d61f7a27dc5ad2a6a22541858b0f15862c1c46d85dd082613ea46dc30b01a2330405a88db032e0f9464c47cf8b5a104c42445ad8f9e16b42138a328f9f102444a8b1b0e06142c1c488350fc516b62048895061647a4828839704ea1f3c3ec85ad157a1052669c5dd1e3516b644a80d52d1201a46b5855d0ace16b42d5966c8b5b22542a085ad2cd92c3e44a830316362c3c1dd8cd194a60caa587c89506062c6c8868fe714a602d40cb8b0f109233441bf832a99a340ac3ef940526612126424928a961f1f6481593310a6214bc2dc4ac3961e1024a35850d0ca6505c313944704ea2b0c1cb888d1cc12c3e44a910d03da00a420b928b161e1894287905119821bf444a9131097d2c3e44a94172e86414458786fd00b241b430b85dd0b9e44c451643e582e60f92660c5f71fa132b64b8894a862b1dbc18a448f9fde22dc5d083af17950c5618a848e991f40640344c718e061f3c09c8396985f032c18f4c07834a2efa602c0a3185d2ce627b84f11671300e17382b097ff24b47214bfd9cde25325efc7fb1b712f6e3828d2a979322fc394940c976b17d48db47cd968637da027c1a702a900360278c03001a1f325cfccfb1ade167c2d388810b1e03244b38933052a0a6438f4aeb8e022baa4c3c007130d2e1e37c90d8955323fc54f49f191ea323c63843cb906623fc3fe893b155223d4a2183cb1112323c82146d191361d72006c04f1806003436849c18fb64d2443c43b989b22d0a14dc299138227c452683b900aa056c0ac829b0fe901361dd804c81831c1438187d90ac61584060902a8537169c2378154801b0a6c0064b4595da313a488c899121a244450c884126052446486889912210a6e0278c0305360f4648c83d1168926061e8898096db2ab45904af791fe34f256ec0a121d115962b28af68a431e842904ac385a2066c2b5800e953b248c80f8d188d7f) (q (ReplayFast.packedGroup 6 0xce41a680ec82830104a2e893917a5000e00180b192163322001c2bb0dee20cc3fd87db09de09fc014889912221a7447f80b106464d2417b8315010e0b240a0927b11f621e433b87690006177c209400380520034568889f14de33ec69989ff000618342c591e31a9e2fda18ac8330ff609fc37b87db05ee22640148a1911f60c5493d8cde862b226441988fb0ff609fc37b87db05ee244470d42f7913231f45ed827b001e286417b40b190661bdc44c827f062a23ec05883891d6102c644c8833062a23ec7e387fb0dee1f6c13f89290e6a1ce488087990162573a18ac7fb10661bdc44c869d11fe244415d87db04fe00a400687ad0cee2864352827b028249ec18a8799234d0c56277934910f21da43cd889f14de29dc69989ff1e4a0d7c5bc8b6516ce0c546a7435f958a1c2418a9607116a1844566835f0532054c3578ab7178a15cc59643158c5e365a15dc0410dee20cc3fd87db05762ddc44c89110d3a2f4c1bf831500821bdc4888bd304fe0afc14e82ed17be16fa1bfc0290a5a1564437837e85771bdc41987fb0fb609fc15d83238f3200a448883230a5a15641bfcd250a210c8e2f48879057e0a74176804509d613b4251927a8577010437b88330ff61f6c9a480291132244434e8bd311fe30b483482bb1432050418ace0910f10aee44c86f710661fec3ed88fb05763f1c603840d17b6003c17bc50b0ac20b365a185d68577010444c883311f624446428c2d17a60e8c17c83e7005200345f288b9150629f450489b506e6096c13f8c191c0a3eac5fa94b9129109fe3fd898a846f11dc22f42258a6a41742c4421585ee2ce20d2c30b0c6d01be3ee806f0fb5058e381974318e903de0cd81970c4e277405a40e3a5ca3534528870301c9030e0208ad7177e309c0968129167102a61e1826d2055028ea5c853b247630e4a5e933127f501de3b5877117462ed45cd405d878e0b32020c0c30576030c93f8163008234c40618077061e106c02e81a5112a2afc5f68b6b01ee247c74b8ccf1ae210ac0718b3d17de1da45c28d3717e23cf405480a31e6a3b9c2928a2b1dbe3a545a58225276e01740d291d5160224b446c8963152a3c9491640a99222030a03bc0772222030a03bc0c300ba069444a8077005234dc7de80a918c607d2054c0c300ee00a469b88951f7a01740d282150152192c0fa4215818601dc69b88951f7a00a402e81a50bde07d2054c0771a6e0104259805d0b6a5bbc2d8407782c6085435580a9173a2fc4061805d034a225413f8bef01ee038c56883a9046e01dc05088bb150628ac7668fbd170908de0b180a9173a08dc10a427f82c608540548b9d018608dc90889c71a5d08de02e81a50d56030c44a80a31f7a35e2054c2150d5608dc05185dd001a030c02e81a5112a02a448a80e322e64f0496a40a980ba08543558237014600342ee80410966069444a80a9097e3124369853b2196122c65180f701c645cc96a42378bba010425980c312120c8c87380a9097e4594682421582c608545f682370186225485e4237a10a2e8210ac5e3160e058c5ce80c327820cf45c24041842a2d845ec8041166d085615d80c283a72bc40e0416d80520032061c1d3018603dc071804129bd030e06188951ac605b20ead099093a127c5608cc6818744a406141d398de05b20e0cb5f0c5a18420dfd5f515823e6a0ccc7c103aa1efa0bcc88d03a505b644a8c17018703dc071804101863702088c67f1dcd030e0b680c3022105b649e8b0714e601045c28bc719ee0d6c5b5411180ba069472a854b03e9030e2ee889509a902ee0ee84cc812b04440e0405f9942099a02ec05d018605b47bc80c3012a08dc05180bb00be50c40b68c5f0186025411b80a30176017ca18816d103e250202fc16d00be025402e80f701c6028411b80a3018602ec789817903322f4418a8b80833305e407b80e300be025402e80a1017608dc05180c31e260fb49b994a91b96235c3608aab0c522a44547851f26360cec5158d332066118445b91f90f821c7c0af81cd161105e60b680bb01861c720b6c2bb00bf025402e80f701c6028402080bb046e028c061805f02fa2fac5f78ec72cc249845f640c3a25222542e081630f522f1c02f800d17da017404a80f7046e038c05180a126e1017644a8e4902da3fe402e805f0176025407b823701c6028c0618f3517e62fc45c28bd92b261dd47b6416d82da017405d80f708ce038c020937482db1ae40bc816d14e505e644a85eb197d05b644a85eb1946010402e80bb17e2564c5c28bd9017601045f88775012a2fcc02f823701463cd47b6405d912a017400c86f908fe05b467688d30f2e430a0b6c5dd00ba11fc2db8aff0df222547f3938e80bb225402e816d2d1217742db830b112a12347f4416d8bba02ec44a8d6b0baa159c3ce84b081771e2c7f480bb02c7010453940bb94e63f6c45880bb178e017c00680a31bce2fb45689369151e34cc2158e45173902ee3d48b85115e2f6405d877b02d902ee05d80f701c6379c02f8ad101463cd45f6842b173a1ea45c2809517e62afc0b1816d9dee2fba0b1cebf2dda28ac2de40bb880a24247f5409582c63ec40b188950b82058c5398041012a017c05d8bf10dfa2254418891d0f1609fc3ae837f0ebd02ee0b18a73008202545c28bef105a028c44a891d017611cc5e38b9d26e6) (ReplayFast.packedGroup 6 0xa9a2a5d33b180d14cead98c048a3f114c82b450b8c3e0032280c623001905ee0bd897c89fb189c00644fb84d212142fa8aff1b31133e2eb855b099e12c2270c87910ea0b8c18944dd96863192056c0ad0169135637e86d0899b092c1a68b72897f0e74a8d40418082458224ec0411561123e0208a24891b0104b0f447380822522233c0412805113e0208c8c8857010463f441f8082311220ac0410b35104e0208c54881b01044e5440b808216021fac04123390fce0208f98835f01040d743e580823842081c04102050a0e020828287b7010489043d980823d921e9c04122950f2e020935487930104b70438f808257221c6c0412c150e2e0208e36871301045c843858082303a1c1c04115ad0dfe0208bd286470104613431380822492184c04118590bde0208be485a7010430042a780822fd20e2c0411751058e0208b7681ef010461040e38082306206bc0410f55024e0208c0f185a2fd431e8003180a106c06b86770cf60034049881d20763e64189814307ce189c310938d0a0e1f5c7bb8f6726a9024e02080030836303c6168bf501ae301433d800d0d0219fc33b863d15ae038c5418a7d141226d407b8bbf1f320fac1d1832302c6048c31386210126141c7bb81c900d205340e289630572166c1b941c592e62a64098809f0b41058e0208bbf0b360dd2049c41b0c4e3444310850721323ddc03480d301262d0c0a040f7838a0a9c63d816301ee3ddc1f28d1106160e4a153c70517b6411413e83091aa604f41cb805928c903de63d81631eee0f94688830b01ed071618185e709fa3ddc0b186270a0e5d5c99880f682c704f40b180e481ef35341458d1101ee003a071c041181e000c602867b001a19dc6168bf50c7a2b5c7228d4f11722ea460383b10606179c27e88eb1eee30647318af50566038c007831302860b4c07b40d7800630146e1804117ea18f45478a951a663c9445c841f0d61029630686130306029206acbab0c5e2e82060c3b30aa100a603e8c9f24b216da001c0c1068e03041918041005202c41538c2d20d2000c60c837f01ae0304419800d01aa2efc6a783a3150629f450489b5038a2f947d58bf50b360fa41a2837316ee096c70294b8838b01046169069038a1d0449c41c580822efc6a78a7d18421b8c5fa858b18890356020837f11320354060841b054e02c4419802917b631f435982f70cee23ec7f9838517ca128c9d3857d09b20e0c2eb866b0ada0714b4495d90a0201a49988174870b010406b830f005202c41538c2d20d230840018c19181e2b5c1bf8241018200341c483b307620e2c5fa858b1cae1fc41c2438b80820a9c61680c10052003400180b106fe3064834889907120e6c1818b1b19a10e260208303083622e45418a090716050217bc041106603541818a9f005202c41538c2d20d2035c610800318320dfc12088990182106c00682f711f63fcc0a0838317ca0e2445c8a8314120e2e7d5815b17e90e26020830f181e0e6c1d983b124762fd41c487f11cad0e260208ad7129a150c3718c0f17ea162c1c28bff0d5e2c1451043858dc61db418b8fa905f62c221c1c4a30bd23d4217bc029001a286417b827b25120e6c3ef8123117213bc645861086ff03041afc41b1cfe0d3e020885283db010495640d781aa20cc014889701ae2f6c9638c7d292207b43c7823916550b1e656812e83c7033c7fa40d781aa035c41986fd0fba225c014834f156a0b1c0f18067277e4be487f434f8082035406b86fd112e0a9c05880c116564a5422784590ed20dfc5c8834f06be2ea21bfc41b005200341bf889f14de34cc1af8e9319ca433c5c4437f97260d3c5d5835fa1323ac206ac029100203541af88971c562194299844f156a0b621afc04101aa1f9415380b10182000c4198029001a0d7c1a38c2d18322efc610831507461b8c53e89b50b360d0c62283e91722162c191837317ea52e43a0825b1c090d7e060841b02810c568748fef176d07b637e81ec81ab030480e87ff01a907b60f6872681ab226418a832306062c8c06a888e8647010420d8948862b010420d933112910bde50c88e91ff9030602082a7018224445e942a790660f2c47f87fd216224ec15383d305ee340a153c8ff21620c543fe83cb106600a40b983db054e0a8455d93f10e06389ca0c43158ffa23fc1e588331b6e231c988923505ef27c429893cc8577010497140c18082030448892e284ff1ddc2378f5881830aec4888003179a09fc4198b9901822f3c44b8aca818300a45ea8e470ed603047a1415b814652fa060c029001a0d945ea8e4711321dac5cc8303156e1f943f887f317b6581c74f839b15fa29bc53a8a7702b6056417b8d6f19f628e479286770cf219f494e86b711f62f1c2b78ff316362bec671809d14a603045e2832f0ada07bc24992b71126361217bce9f1aca3dea15dc0b112222f2a13fc9110576000c058827f179e2f343bb8f2d17890aee00180b104fe2f3c0148bcb1c8e2f5444f8a6f1a665a945ea86fd112e00a40588bcb106600345378d331fde1f943ee8c73197a426440c84ad29421e3c26e823884ff2f343b586e3175e00a400688d105f249a45e68baf1796391c5ea8ab70f5a16442c982f90ed6581c74f83ad075629bc53a8a6d1a6628e44d48fef0fe2252c496896914ae249c1158fe11b0a155441783f300e2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1b9413281f3058f08ac4ad42378b1618ac4e9913514260fe41fd8bd70c19032e1b2841480b71c241ed82a71a76016a061c9bf06f501ce20a915880b71c241ed82a705fe30143f2837f00b61954466839b00e6301c1f582370b7216d406580c2846f0aec11b85b10bbe050215dc50b2cae003211bc3a51dea5b9c31040cb874a14bc8e4874f0c425d9c82e81651f39030e32a800d089e048ca1c88d880e719546ce847280b70dfc38483db054e0c8c17f8c050fd61fa41c287e50cf6030c15d805b07de237454a8f2500e6032c77482b3001e0a9c603816308e636741e383031cee390414f84e281970e14602867b06fe0fbc46e8a951e4a301c0658163054e54d42398d9d078e0c0c73b889d1fad0856564894c81970dfc774838480e7301433d83ef11ba2a3c81989ff1522301c19183830c5218c46ce8933129a07144bb86310dca01cc302921b042a274a039c0710f8a098456481c10a8e274a02dc2bb0e120f6c15380c3180e0e1417f8c050cf60dfc19187eb0fd21b941c187e500b613d446a8a91151e269481987c500e618a431888cd1b3a24cc4a8839b038a259c4cc826700020bd40e6831f06a2032a039c3230cf6235454789ff09ea01cc60383830c1a184411b8593034e0b1a11bc32309ea150c33d88d528f22a3c2b889ff20660bdc30887c50246096c2d594430a2a0e5c446830b093e08da02dc2bb00b60a9a179c1a7034607aa02dc70907b6030c603838505fe301433d837f06461fac1c187e505e635f402d42f38c5236740e942bb86460bfc6028827104a1c241ed82a70186301c3f583d3070a301433d837f07061f9446c8a951e4a074c6ce862900b5074e15d81c481870e1417f8c0506fe127417f8c0506fe0fac1b283850cf61c241ed83230fd61fa437283830fca26dc4ff861503a61ee430580c30c521824466839b06ed074e17f8c0506fe0fac1c2867b07060c8c3f487eb0c2a2374548903313fe26dc1b2870907b61b943f287c50f76098c13286290c62074c0e088cd125a1104095836f06d6258c179840f0a8648d417b8517192518564ff89b70cf6209441387b30f621a9c318892d12c604ac30a888506f5030e30780c32269182e442860b06f51eee3e2860d04ca16440e946a7904a209c3d88611025604a40f5454d8842098c048449593fe26dc8cb81291b59103e3f487eb129a24b4372837306ea1ee4131826502562bc4564896308ca12544c142f3980a0dfc60383eb0fd61fa4372838507060714179840f0a9a26dc1b995bf0f66181c89a454d980a0dfc603849d0709103e1f5840f093b2a3c748440f85e626dc4ff83732b7e22b4132859115e10bfe38483db11fe0bfc1538d3b09390bfe1c2816d0c561c242c5832307b623fc3f587e90dca0e0c17f881d108220e441f80f7001e22643538911153e2ae41bf8c07082a0f9c500910b110e274c18b8a350e2611a44df8a131b0e3f842a68af11936276a17fc8ff05fe19dc7a442ff870a05b4315858b11fe1fac3f486e507061f9444c891119ea23d48918c07081e1eeca278a1f21a9030e60382ff01851eee4ff87bb09ee18323ddc9ff140247c417f8af08acf213461985670ab652542b28783285a33720f4c89703d223da3c8c2cb050d178e3c885e31b3209a23c8c7bb0f2220445be47cf922211ca3e5c9ff0af2298417e8b3901491f2631a858b158d1eae44f863518811e8662e91af08cd1e762c59243253d1e5e21f816f0235044e23a8583022505e637a81788eb308d4804474985f21d220ebc88303ad0dc63d68370814b221405240c18c860302324c78f0c91168e2c585a283ab176c0ea469d80c61a72346c0630d1901be5ed806e8d531bfc454461f911a187a2f9c89b0be519c634887588b97226c2e546038c0619c2339c6030d5119b630186728cd7180c33640158c0600520a4c60302911896301866a8a2b180c28a45118c06144228bc6030a2d052e301814a801b189400646218c4200323c9d62f00190396072800c827704ec00646178c2e0032329c6530019195e32b800c8cb7196c006461b8c36003209bc1370019186630c800c827b04f400641438286003232ac6550019140e281800c8cb31964006469f8d3e0032347c68f00191a2e345800c8d131a2400646518ca20032327c64f00191936326800c8c97192c006450d8a1a003234dc69b001913fe27f800c8a1f143c00645078a0e00323c5c63514f11b3e29b86ce8e93221458c43718e120dc2393c5e913411c7654688908da7021c4f046d191624742361ce6316010866317874883ab08640ea44c98b16132235cc7a715c111ae301846a8d471f2486240b9924602e234ec17322391a3615790d68ccf1f9c6df4637ab420a9a316c89b2169189e3cd88588b87162c2e144578ed6115a271cdeb2335051e0a384e289d31e34274421b8f2a086a311c0251621187e37a89368047008c584461380ce426a300c703146d12963c684a48bef1bec5ae43798dee0de22f9c6ff294117be487911e89a7176c26945eb8dea3d4a2f3c0592341178e2fa8dd68bbb223482d45d590763ab22e5c6fd199517063d093a28b7f1bf442345ad907228322d5c6672409166e6a88c048b031bec42143078e020c1a2b9c89b103115b66c59104835f000c0d745658dea1a322b1cebd0645158687082f68aab58a40714551a02a) (ReplayFast.packedGroup 6 0xdfc00d82f1038a05b407c838306462c9451a8a1f0b2e22c4312862b110a220c17780e30fca0d9417d82fd014a4a742cf80b708c2468c4058d27168602d409c8899111e2a7c1c483810b5a03dc1d388e90bae1c9c24993c305ed0e9e4058d27168605b426b8069074e19dc35286af0a2e32521d3c89911f6175c393883f1d5102963f78a0514122734541935f18862ce44b880a487032264a008fe68037005407183090702006c20a436b80ae2012093c41506d60bbc00a80e30fca0bc40e28daf07762d5499984c300ca0e9ca1088cd0302049c13043a785e2071400a80e306d636bc10983bb05de0cac7e682170fca2d54261933308fa1ccc1c483a7054e2214441838506460c2431e823b180a3b2c0d343a7882a0dacb85838185e20712138c6530cae01a4109937b04e23aac5c3807c86d70054071841505e2071417fcfcd045f0e240e9c34902c5069e3b4878303a5054633d852481d722145488a8f14123b7c69985a10b3e359c45c84431549030e277850a802b1f9438483db0186301c0a880eb05e200540e2414991ae209c0d3405b8cb201a200ac0c3180e1c241ed87e51b3a18a41e382ff00b603ac1e9859705de0ca4195817103020984365822f00d219640a48015019d0986815828b017508be17e82fb05de0cac194837f180a0e141c1829f040e401406782b3088224ac91181a683a73e2407b41a787e2357c4b14181810602ec271412782921962075c70907b6016c19182ff180a1f9409380f7025e074c02d818105fe3014093804101ee030c60383230e120f6c3f587e9070a1f94075867f11be2a4454789ad1dbe40cc0d393db0672359c3b6876f01d2124c17b838902a2050423985e9008a047c6ce90bb247e17420d3cc05070a19fc2c6858f008203dc6038323070608ac535892f1296265c31f9229192215140a8837f034e51e2075c58d0b1e1f94372812f0fd60e141c1822f0d02237c547903301d608ac497845081d70e1434088df152226b40bb93db06721db43b780e901d60bdc1c481630bd201141a891b2845f04bc1c18ae32b8216343f486e51ace3a6c3b687150936276c4ef89e9153224d427c82611922256c525418185fe301409380f70e120f6c06183230dca1f944e98a9125723014603815107da0dfa0a8c9191ff504be1c2867b0b1642a2093c0c300b60c8c17f8127070a162c37291e50c56162c602867b0fd61fa437283830b42274c50991f102a224cc4bb858b13a6284c548860d23e21ec404f812f0302237a093c70907b6030c603805b0b2e1f94054812683a70d441e940a9913636741818cbd111e196c32c86ff00d2039430980a9019e484c2278412824f1c241ed87e506a2074a092c91907820dbca3988cf10763cc2065c78d0701030e384805b06460bfc60283db0fd61fa4372838507061f9406581250cee19ec340867f07d607141b58127134a150c117896304c6274c372858f0b1a0e9c02b893313de25dc73581310186292a1d3c58d0b1e1b941d3912506e607cc4dd800712ae27bc735422f934a0b5c496822f224a07cc54c4543934a1b9441389d3222a163c2a14127838a0c8c1c189b9148e049c1b98547074e2752093c1c506ca0c8c1c1826304ca258c496814d074e0e3c09181270c4213f42068659088201a42898ef10ab24cbc0e9454786f61f1409184ef09f9150e1c18963081a24b40f9912487d730141c2867f0d0219ec06583230dca0e0c593837f07d612fc07b804125722a4454789d3222a26dc819858f0a86098c132840c8a870dcc73583a119d512fe602837f070a19ec33f86810cee1c2444d84bf213212b42eb85151d9203cc0a04515895a226c589878f06bd12fe44d8cbd06fe0fac2cb83850706223c37f82f50826175c06780b502461e4ca4882b312c62554179839f133a3e044db89c9068648ca17ac89b111e1bfc65e95d92426188456a865b0cb248d44c78068824b0c8c38483db05fe016c065812505e9127605b8f06889f1a7c34d800e881f1b9489a436b87d60dfc1a8c919067b231c46286591a0508be0638a09134a169438b9124824b1cf460287eb0fd21b941c187e507ee0d440e2836b081e098c3d9913511be163c54c8a6b15222a3c4b58991129626b44db83a71f020cfc19e8125045e03b419c440f86d607141fb86e50706103c22788df103a0dbc233444f95222a3c88a89b7254a249c1b983a71295103e1fb836506fe12fc7fb436b838a0fdc3728383000209940f990810b160dac233836f07df0cec1bf436f923246d21b5c81d1d92237c0bb8a91151e26944db9125169a0dea1a8c7eb0fd21b943f2835104ca420400083f7070a0e0c2c58b271c420dfc5478a95136e3c941b9837b073623343148b530d610d461fb87e506a2209441387b321020e0c2c7858d14d624bc4a58b2715d20dfc1d08b5a86a30e141c1913511be29ac54a8b2712963c94977837e85eb1f9419187e90fd61c241ed82ff00b6032c60286e5070a0e0c07b804122260fdc5488a8f152e44d476f89b7127e0bd41878b2706fe4dcc1a882c7153229ac4cf894b0742069c2a68372858f099416343518e2a3f844a342f58dca444c54792a5136e2a4476f89a507ee44d454b87eb0fd20e0c0e2833d07120bd4535894b074e44947c0833f06e61c54092816304c64f6c6c3821f162a0bdc373847285eb)) (q (ReplayFast.packedGroup 6 0xc4c3f787ed0c7a1e6c09782b305c221fc073856f07363c0c45c867f150e0bcc793412f870a0a9c4688041064603dc0718113018e0c240c3879b0c7a0c4c97082e7050204bc1cd8130830f038c3cd8222825f2344097813187a64e32097c3cb06064012073c79b10fe4b8443b82d105960e541c8813d111a38bc31340c78dd6039c3cd8223018e19dc2278fdf05c22a3c819812f0262196c32c88c100d2083c1368c0282632334006944309de349429687c5061621e412d82d1073104be30c80e5119a1be4a409442818f1e6c11180c7027a039437c8d250e66189c29d850a818f1e6c31084fd0cb6196469285131de201a42ac82e7030d03163f2801b00ba0c8c07b82a703ea0054071801b00ba023c0898323054e03dc0488fcd038a106c1208041070a0c243758383018a2a3c95c91d9201a0ff449a895512c627bc621935d076e031c5418a85134a44544e98957063e2a640e68e6a818b18f43f687ef070633ec6998a6126ba310c265892d14d6283c06292b923b240341fe8962818b08ac1c18a91152a3b7c7928fe11ace1e0425c84b70b4e1abc35b80c50d022ca2048c01501c6006c02e808f0226010407b82a7070a0c8c6038091189e2a3c699812f061218f4087838c8123301c12086eb11a2038c1c283830fca0dfc1048c4f11622a445478a97222a274c4db9033127e02441cd839d05320e8446681c50cb61964108806918060dac12d910881230fdc2c7837306ea098c147826514d624bc4ce8a4d12ea02443fc842100aa068c0984209861218f41f9412f8fca0d42089c32301ee04bc153408f811e07b2073d43f118e1964a21408f811e301c1c4832301ee1bac020805d054e006c00a80e3070a089c07383e707fe0ff40898ee31eda3a6c2c5858d0cfe28d44b1903313d239ac12d81b308cd044e00a80e3011e301c07b83890eea044c17b41f5825e0d42089c3890692119c0b183bb06064ccc1958a111f3d039e1c480f7044e0c8c95c8a910692119c76f816307760c0c7c48d6716aa4ccc19587690eea124c067811305ed023e1c4832301ee1bac020805d054e006c1c283830fca023c1fb81ed06a20c2431e907f271a313cb6983ad152e090c62182c714d5023e37583830b1619ec31589d3110e44d411b8a1307f60fe414b828f23e2183409684f709ea240c4ad840c80bb005407183230fca0d6c1c0805d180e023c02080f70612039c08781c5027f002c99a40e787125b4c3ba834905ee09a40b1408f980e0c243c38b570f060fbc047815d05d607140058a8f0f061bd463490c12efa21e2047d103180e2344047820b03e9023e60388d10f061bd444d83ef24b604340fa405d87020d6c00a80e311a21f9402e86f50f0e2d5c3c19103288e0fbc44d8c690812430402f808f22061e0c10481dd209a01a409a8394811f226c92d808f010604fc05d8394811f3b24270949080bf0c2c3c186f50c4e088c203405d87020d6c00a80e300360e14191804100ba03dc18487ed0fde1f9402f8389011e0bdc13484850f3236445be85db11da011c073888d0df622fc204879e80bf03dc37583650b2e0e0c3f2810f0f3607141f7830b00be088c04e80e5056e2a44547827113a50ade46a92b90cee0f9c31083930ca6511a138c6eb0fda1fbc69990332026310c49989930b2a1134225855684471bec66a405f838a1fb43f7859707061f9451a8d3314c2404c02f8c43000200144cd408f8dd60c243ba9339147227442cb838300be0004002808e80bf28e454988d50d02476495c8a3520661bac1b2822300be11343e242238dd60d941c18a35147234cc8198a9311aa4ae48ec86770d02017c3e28e6b09de27bc285805704e2404c0e2405f856e017a047c6eb0b2a261c4e789ed0446472c7b68a350d0219fc81992a712c5017607b86eb0612038c1c287e50c5e108c5488a8f1dbe34cc45c8a610dda0e6c2c9808f071201748f682f680bb12146c88b7d0bb6017443685b0811f03dc2118a8f1a662a4476f86eb01c60e0c3f2810f0f3607148098c430996249c50781c907da0fbc18583eb011e12cc19f83b902c61ccc2ef80d1090e16d46d380b4811f090407182f70f02176c0478cd887df1be423f873287db043c0e2806700c614841078627170e0ee41f5cb43074d0ee699485df074f0cfc0b143819a760d6a1bbc6f50f12524a1adc01506b60dfc071816306ee0cec0e2437786fe1d941af41398f3604e21adc0f902810c461ad837e827308446dc8bc90e75049e32d805a81d7039405a401b824e006c0a0405d8bb612148df880b15fe205c82780670c05006e00d82a7024e0bbc00a80e30fca105417881c50eca037402e826901d60c4ca5c84871d561cbc1098c8081d703747588bc9253102962e989d90771006e093888305de0054071838506460e0c3f2801b180a029418480eb0c5214ac315863f119a22f407b804106d60f4c147839b25722a3c4db90330f8a13bc006812306ee301c1e3847281d7005405283090036301409382ef01c60c8c1e980eb140a33c495c88bd01ed03ae44285a1062207142bb83c70829029600d8127002a0c8c3f287ef0fda0fbc4588313070a18f460282ef01c60c8c0e280a501ee01041e980eb271a0e241cd944881d730141e982fb044e03ac95c40a58aca1bd43c1942d18d211744d190c08037105400a8385024e) (ReplayFast.packedGroup 6 0x30141fb81530c6a07d454881a3075a313c7108d5f1886209c342895482a73014102830907b6039c20a8c0700ba005419187e502d608dc3c192b504021bc437987af0f6e1bd43c183f7189e0a9c1c187e515222a3c50489b706f60dcc0a988b30e66310c2308927013e1692100c1770706221c4e989bf152208041fb837b06e6054c5a28c42846f05ac6038c0507ee0c8c20a907f01ed05cea3485852b3d05ae00a805d054e1a244408c07180a0fdc102830907b6039c20a832307061f940b582371112226c020826d0a1618842778123047205cc0a68c4314d609941bd92fd0f8905ce7b5817284731614297959f0e66058c3cd826882e708e431381730ba109b6326865100d2189c17483890692441c0b142378d12248c11b84fd0c421934328806904720ba42eb85cf1c02179436490cb1de247ba11bc689124608dc03281bb0ca21b6428585e5047257ba11bc2371ed607142eb85d30c5a043c0b9c5e5045d05ae3448c0707ee248c191839b02e6048c0b28f6b06ea26e476f816b046e174c0e285e514fe08ba134c349071105ae344888904d2161432694eb1f3e05ac28595cf0712069c399426980d2189c155826882e71a246038309064613f4310864d02e651a411c83e3038a0aac0058a35041e222431382699956090e0d38388841f083c2e7423988b246a211bcf6b0ba6083e2f283a6840b039c00a8923082a301c02e82a706461f9410280e307ea0cf43f282370b16083a11bc3f7180a288c49d420f93a62a4444389bf0fd61fa41c187e5041e0dec1b9815302560e6c4a5893b168a3012107c20112223012100c9d315220802102c015151a039a100c7b3189d07d62c5911513a61bcc3db87b515e2414a0d1c9b91522068a073c473002a039c48b83da83470dd41b9812b02521ecc131894b11be1a0c4aa40e7980e0dfc1f4841500ba0a9c00a832307061f94073910301ee023c37583890f3636e448b8dbb04461cec44686f9061211841d181a302da242c1ae86350b1627dc20f89d30cee28144dc852311e616941ba89070939068e1bf830907460c8c07b86eb07d2301402092b91c6a1e745478629136e1a241ba818782461882073c21103d9023e1a1837e80bb039c047805d06fe0d7c3b2814081cf11cc02ec08f002a061c02e806500ce3dfa02ec1870fca023c073805d002a068c0fa8b870e721cec37d8e0d2d124ca20fac2ab2276371a0d1c9230346058c0b08fd308cd068e2db8c3b067e07120c3c5d90029039e00a85d9011e121c00a892300ba1f940738187180a07d464485ef0346003c397884110ed07d649182e905c64f74034869703761b620d1c923191217bc1ec800f0e3a10ec47c86c52b2d061e243818701ee11fc17b832311a201040d181db07121dd47c48a39152607d43918201040a16bc1e48466840b248c1028209837a074a102c43b0db20f9c72c420192460ba443993dd209606ec36f41f5890e11fc39a86fb03ea0ba49ee909100d107d6491887725c20b44165843b056255ea0edc9231fa61e6c175870f00924b8416782528347234424389230e5e1ca40d182eb0e1e189c97082d12001068e39788d1090e11fc49181a310ee4b84168843683470ba4034835708cd061e4918783256a06d40c3936727b9061e95a81b512464aec36c40e786460054047848712de0c2402e87e5288e51a460381c500162a3c07386eb0f5e03dc0988c4f1809045e77a850081cf1f940738c050d2604c408b8f5082631e0c34c41179b4620fc10040e7890e25bc1849469038a511c603800b151e28d44d5892305ee1f94710867701ce03a42e985d11136124c07b8da3278615a4387838881cf0714491930b043e119c19f879b05d622940b1408f802a1f94047405d802a1f9402e808fa5be0f6a02ec5e30029006e094812b17f5005602e8c051222017460280150012023c3f2889901c60dfc0a082690bbe0d3c3cd83ef04462d0cb5f87cc80130dfc02e8c0502da005407187e500360c2447f8a5b1e6e05cc3358a9f1a520d0c1c4879b0011006e00a801b00ba301404780e701c6045c0e2832300ba30140b6808f003600540718385054e18ac2c5837f01ee1bac3f2835f04221cec097c4612215045e1bf879b06bd039e0b682a706fe0c8c07b86eb075e1e72047c01501c61bd402e8c05112e1f940738783220616b441c87331866045c2ad808e822f0a9443c824503b5039e00a80e300ba30143f280c58aca1bd444b8783220616b441c873304163ebc11c8c330ace3b5443c808f898e430202ec0e7002a023c06281c501c601743f2888b2132044e37a878319ae1cca073c015011e22f407140c580ba0c3c233405f836e2d8a02ec01501c6023c06287e500ba039c1f380910f121bd4634800f07ee301c08987330e6a045c7cf8479288e017a08bc7890466024437a8c69001e0bac2b282471cba12b47c682d3224e06c407983bf002e045a089c89b0f121bd43b184ad064a081472e40e78fca038c04882a7018e0e1431e82eb01c61f942b281c50f121bd4634800f01ce207443c91892181039e9c6839b0752301c2019127074d031e07187890dea0c2448c83cc818b005404780e30fca159423940918f121bd441e823505c219bc43c851f0e65023e02e82a711a2006c00a80e3070a0c8c1c187e501ee01040478113012203141bf80c70612))) (q (q (ReplayFast.packedGroup 6 0x18a400584ef0a0204f460342c787ce0fdc21a9447180d0ade76382ab00810246007879b1d9202442708b570b110ac628687da85571bd463442a58f361bd444d8b3f001e03cc0ce85d30bae050c09b85df095a53ac0348489294d0a76034813d0c410a3e286868b0a150a0606d86ac84e317947c8426d94da33c433d862f15c9099e283850a8493248c68183d50782362c33185852bd6513c8128a9c8107020c043889b1491090e44d85e50ba5064607981b11c9e064434f819c8473351420e42378dce1e9c17582cf01de20ec10d42098f4e0bac043857d255203ba102c1b11d91080662e846708e61e84b8088e31a1a1b9a0eec91905d64c044098d8b1a063f020edcc5d074e07120d1c92f13e9054e0728620811b019c031866c81131934328806880bb06d4764401b92461afa00ac0150fca017400d8089011a02ec0d183bb03b6054c0ee82fe82a71934328927302a5076e7e683890f06076c0e981dd8776248c0de8117081210e20edc3bb0606248c0b6864d0ca201a41748213220e573412486cb266e171477888512a3a13f20d1c08d002a006c05d87e501cd054e4918a4510fe1024a7e41318f36090a097c1430d1e188208bc57f0d161b6a073c1c51246119c19f879b05d6058c5228409235d02ee0468089003600543f283db0c9e3a22046c4730112006c00a87e5060602ec1ed808d0c9a1944998806904260ca2046c7e5002a006c04480bb07b605b4184830307a60dfc1918c0500ba0a9c1c1808d0d1222f4310850b01ee010495c8a91151e3b7c699935f188629ac0e48fe101ca1da4692408d8fca005400d808901760f6c18180e7011a02dc1978305042604bc13040e786461f9400a801b011202ec18487ef07b605b418183d3180a0d9402e82a707060e6c9988585022e04c479f880b0a82039c07b80410a0641fc9c680e505f6191c1cc8621188635844c981478566099a098c16d07a6301419184830a5e11f400680e5041616048559103043e1da407b80411dc1045e998858502da301412d838701ce14bc00640e786463cfc2a080f7008213bc3758c6d257102363f280150036022405d830907b605b41e98323180a01741538383011a191c26580e704b6045c79f80f700821bac83f92b900622a3c2209033028e1f14277800c822f0c8c0b680e706060f4c098814705163564a9a8d61022d051e18180e504160ca2098c16d180a0e0c22086f908aa114c0188db9001a41fc3d2814301ee1e0c80440e7860605b41e98c0507060e4427183972a6a17dc0728441006241fc07b87831e7e114c982408d8fca005400d808901760f6c181816d011a039c1c884e3072e54d42fb812f827a039403485030b0a11f42a040e7811a1f9400a801b011202ec1ed830304b6039c8818f3f03ba098409e8b0b01c9039e044816d06120f4c1bf8323180a0174153838301cd02363f280150036022405d830902da0f6c18183d306fe0c8c602805d054e0e0c04682130562440c12d80e781ee0104375907f25724e3417d82fd15222a3c1d98a092066310c2d287c513ce249c27992708177193c6ce40898036022418486650029023614e82dd2009022602e82a70b16006c1b2801506460e0c3f280a10fde18d40738c05025e0e2409889230112310c4b880bb011a06ec0da92b501ee089c3e58a351d36359c3ba849305ee161c43f814705d24e6a046c015011204c419183830fde017400d8365054e162c050863501ce30140978389188625c405d87e502a6023495a88b12576074c20180831246567c2f285850db21a74336408d86460d942c58635180a0e2405d8923070603dc0ed82270f96511c51a8d931d361dd417b808d10a2178457740bb87061e0c0d380f70f9628d2044c0e7180a04c40a98015124604bc1c4805d054e0c8c3f780a11162162c00d83830fca053405d80f70dd6022403485850346076c3b48799034e3b8c17b8a3505e20bec67d81c50f460eec0b18d93261e567a0edc585064603dc3758923071230142c5838310fe21d4171912f001e15ac2b48edb028e0bdc3ba8ee31f120bec51a959f19f61e8c0b141a384120e22044c14d00ce0ba43368209011105ae2c38f468113248c0448f0925c21714007885b2a3a1b6a05dc14d002a04c449180a100361f943c192b5036a02ec4828068817704c400a80a10fca006c3c192b5080606d4041892322063cfc05d847d1db60c2c9504153802a248c050832307061f9440e80410f064ad443b887502ee0ba42c28aed00d20534621413183da04be0738c050142017400d80150fca1e6c09780410dea15940488c69038a003c19d813106fd04be050879b01ce301402e82a70c6a006c00a87e5025e1bd42b2809118d2003c09883d307964e32098c79b12460bac0da8d8d1e1104be050879b01ce017415386350b16006c1b2801506461f9407b812f12460bac6588d8d25c2511c6c981db03761a82097cc050fde0e0c1bf83d3271a235c1d98a8f188625c43e540e78036321c00a401b80ba0a9c00a832307061f94603841501ce08141ed830902a605b409886350b1603dc375848f13f628d44fe801b025e0bac0878c89038a0f6419f91af02c504be153816d0b160e241138ee30e961da43ba849305ee161c09781468037208441187b100364b120a9c323040a0c243f687ef082a301c02e82a70706) (ReplayFast.packedGroup 6 0x2eac02f88b7253e22e4314852b0c8e045c2049041172e53ac041889f2a0a29bc53689b719e23e041b9918111ae357c0c182b903d5020e1a0847304021584491805908ce1da43b88777267a2e942aa8ec90dea3cfc31381370d1e573c280405f950629f46b28cf1113e235c3b4946680b3076c23384730fca017c2aa82eb045208e402c856106821ddc5d5808317423a64883408380b2119c1a087cf175a11cc0ed823917562abc02f855505d608a42b087770fca03e4120841b148229bc1368d6f1a6622d445b8e631d1a18a432185510106118423280a7203a123476782950046253400089850af1029e06d85b881071c6439086e9052a008a02cc47308ce076c11c805f05d608a42aa87e505ee0c240838059070a020c053816d000612341fa80b1054e3fbc5418a2b01e102c602f81db014e000c1fa8059070a11cc2338239061205b43178107038a0bc47db40a780b20e14083847308ce076c11c830900be07142aa87e5014e02c42a840a788e6119c0ed823900b214cc04183850612071402f82eb04521f940ba87ff203a06dc06d82c703c224c446c839b07522a3c60394890cae029a0f0c6770cf6195c28591c90b7505d6239846703b608e402c853301060e14083830900be0bac11482f7038a0e0c2aa87e501f2106c24683f501e2289c5178c79145633c47928a850b7a4864731901311ae0ff41ff8a3a81e338a438f87690eda07bc07b825101e208cc11a84ad29220344260408380b20e14083847308ce076c11c830900be07142aa87e5010602c631e8e8d150628ac504859f0b4e220418d871e8107177c153405983b611cc233805f0aaa0714178810712460b740ba85510bca0bac883805912460b748d781bd04520bdc11c87e523ea4ecc36f881b288e066c2bf88670162106403c8251281e0784041868901ee162c371876d23b505d60de85f110060a04034410788ce076c02f847305d608a42308103020e248c0de91070be20b744018059214601a2083c05f08ce076c23982eb0452040c2308239020e000c91c85df03fe05b2083c47308ce076c02f81c505d608a4081838505ee1554236846104720c241c187e501f2106c29982ad10ca177c15b81070522407424683f50546201c0668175151e12d47ca900d0d6a190c59442a38bbe11843b684bd01ee4d6444d86a9167e113c165429180ca06dc06d82c70b7623641488656820f017c23381db08e60bac11481030bbe0ab4432886b10aa14cc1c2846105ee155433b867b059603dc3b68107092628b40ba901d0cae142a083c5df0ba22bfc18e929900d2041c15142cb913603c401d85d2856f017c23381db08e60bac11481030bbe14cc0e2838505ee1554236846104720c241c187e5143e2874699903319e2486445a90131fde403402b862913de16ec06d901d091a0fd448088d50a3a1efa156c533055a11cc23381db00be0bac114810300b2118486842ad88e6119c0ed805f038a0bac114810308c208e418482f70aaa1f9421f84371f8206c41f3901d091a0fd415680f725721db40668a8e855b177c3c7889b0d5231a4524423985d6362c48c82ce845301143d3936d055a09620ffc31d0c0616c20bac1db02ea0c2402f83f5091a07142aa87e508ce11cc29980cd146a2a3c5a780f70f1e226c35480f118d22cfc256803b001e174c260867701a223541198d1282eb19a486840cd9ade34cc18c40a7827a0cd40ba80cd0a1e003202fc7fb08e6119c15b80a718ba0d043e781ff175a4e944068bab047236640db814d101e12344138825069a106c165800f02ee25f402f855108ce0d0423982eb18ba10d43d0839b174218f411482f280bf086c9b586f51b321e6c40e81970336226c73d8573296a0144123805e8597029c23383410f9e07fc5d693a5103a226c88c42398bbe366406d81b702363abc57f859d0e62065c03c832483ff029c62e81ff0aa208e427d856084731fec24681ff0aa2029c1a6834118ba0adc23384731b3208e41408ba084731f3c5d6880d1756366406d814d0fca106c1658ec70cae16e43988ef508fe0c94119813b001907fe0ff80a706821f3c5d6847318ba0f9c1fb8b971b3206dc1df859c83ff119c053834118ba07fc23941a18bd201140d0833b0242003c11c816f0eb507fe3e78bad0fca0bac4068bab11ae372c547863d1a662e8445b839b220d029e15b870908ce11cc0e282f1067e058c17f853305d620346cc880f0ff60c240db82c7091a05340b183830fca09041a88409180e002c1d492d32b12482454789311506060c12f826504c6235c6af89a512aa258c3de89611312274c0ff8a99014e30ba1a8c1b705d61f9421a843d07360efc42a88b71262301c53e8677241233c4179825b11ae003c0308040867703cc0d042ff901a11cc15b83d908ce0bac407890d06190bce0d8912701e60abc752819c85bb0b9415797708503018c14042cf87aa3f0215bc7e508ce11cc175879b101a366440787fb0f9e0adc16781c5070a0cfc05c8162859f119c23982eb18ba0d0405c8ba0856f14cc246814d08ce1e6c23982eb010e106c15b8c5d06820d345d582ab01de1584165caaf174a4e943b88f0b14de29d45368a771a6640cc51c8cf11e4a00fc45b8c5b24a240341468a3a856f0714184833f02c606dc15b82c70d360aac07b804125721bac6e58a8f0d82)) (q (ReplayFast.packedGroup 6 0x11ca035c06b0fb5061e233801d00b2076c08d847281b7036c2a8805f0682020c5d583ad08ce00741cd8aaf00b2076c07c847305d6441c5d0863d023615840c3855508de1ddc520827f14de220488d8b9e830f007423981db0682119c3e78bad01062eac06d855100be0e6c175910700b2046c44d878f174218f40c383ab05f20fdc55786f50122449c49081931e7e4304ae78879161a23f440e848d095a313c6e587ed005a2a440fa8500830f20ec43c81338aba156c73d411b8436021410440db88ce0d043e78bad07ee0d94041801d00be0e6c02c81db08e6036c2aa818703b6119c00e878f06821f3c5d685610eee541433b85df0595036e17591070f1e2d5c3c386f507de3cfc3138223036e036c21a95eb0122065c09985a90235020e233834108e6076c02c805f0736020a0bac91b2ee2233c1728e3e803b0d045d2805f073601640ed846708e60bac00e87690ee21dac2b08555008a08dc2e080ef0eb621e40db858300d100761a087cf175a2e9400e848d2092227c53a8a6d147233c408bc1172a79007623383410f9e2eb402f839b03b611cc17591071742016407c841b0f5a00742aa879b0dee020c5d5889f14de29b453b826d19f634cc6788f2523b24034b9b80d50aa20fbc8d3822301a2121c31386572379035649a8a5512aa18f4746829905361fd48ea897d270d00763d6846706821f3c5d6805f0736076c23982eb220e2e845578059083600742a8889f010629bc53a8a6d14ee2eac67d8d3324ce28e46788f250c7a3a3495991d9201a1fcc4aa894b075a0a6a00ec46706821f3c5d6805f0736076c23982eb220e2e84557805901f2106c69d889f175629bc53a8a6d14ee35941368d3324ce28e46788f2525664764806895501aa007440e9381022f0ccc46b40d5916a115c3218295147500765d08aaf01f222cc3f9801d129619dc0a683ad0bbe2e5c053d04500ee22243818b5880ef1f6c6a9806b8a0e01a202fc341155e1f3c5d6847300be029c03b80d50aaa045c5d08175174a20ac4148d3b113e2eac5378a6d1a66499c67888b7117240343f9806a82eb03542aa834108ce11cc0ed805900be029c03b8187103a0dbc91e8bab098a3b5c246411788ce11cc02c80a7103a4e8406a8555014e017c1a08aaf08ce1f3c5d684730f4e1e3c2b08ba5105234ec5d5814f022e2e820a7ca4114de29d45368d33147233c445b88b9201a1fcc3218b20822f017c0ed85df014e119c1a087cf175a1e3c9d287a708e60bac06a881d00b206f4aab9107100615fc757806905421f7c8e490d10c9614443818c66820f4c3c4e140d588ce1e6c0ed805f00b20fbc233822301a201dc053881d068211cc175887712322eac44f8a6f1a6622e431491bc80ef029c40e805f08ce0d0402c81db08e61da405883ef0446034403b8ba50f0e0ddc37a948705d60d5443c40b18ed20d0402c81db08ce11cc2aa87770ed60bac43c8561174a15f410d40a780be0d0402c81db08ce11cc08b87690162029c2aa877704021582053c5f1037a0fbc11180a701a22eac08385b48163045c3b4805f08ce0d043e78bad00b2076c0588bab02ea34cc4db88b90c5203540a788d5152235940d583ef044603448de41ab8682076c23384730aaa1ddc74f8561174a061e02285f5094a086a0a7c05f0ed2119c1a087cf175a01640ed86770c42177c0918f81172e054c2aa876b029d054e1f7822302a505d61a08ba10ed2119c3e78bad00b2076c5378a8f189e23545cb86770cf6177c0ba83ef04460c2c5a180e501a202d20bac7690682076c2aa8e9f029f0b2c5d240b18162017a08bc11708e6227c5368cf106821f3c5d688d707ce1e8208bc89f14da33c402f83410f9e2eb402c84731742313c5cb811717560f0446689450ca9045e1a0889f14da33c43e78bad1742313c5cb8a771e4a29bc6998aaf00b2076c07c8473083622c445b88b911ae2354806852b0c52035432183fd0cee19fc4aa8a3b18861fcc310848d0aaa050c81d86f700dd041e3e78bad27ba0b9431493dd1c6a4e345cb83e7077902c669d8472814f246c32f88c480bf154423383410f9e2eb402c81db01f211cc20d82eb00be441c5d08083175618f445c8a8314fa2a1c6b28cf11e4a227c8758769016219dc0538b97020e10d4893819f0d6e15bc43c82371d9215847858ba4820f119c1a087cf175a11cc175805903b60f9c2048403271a082440e856110f23c2c2ad8e7b1749029e45c8a7d19e240345438f25136a0fdc17c8e351f020dcc40e82b910f225542b789790d6e053c0d5408385d6441c5d087cf175a24641ee843f0c52067c514833d038e2e5a02fc3410f9e2eb423980831742017c5d58d0307822e5c1fb80a70ed2227ca828a6f0cee19ec4db865901e3061c7c040a788e6246423383410f9e2eb4175805903b6077499e8d8f0a6a20742b088d7152235945208f0b0aaa3cfc5d2405f8aa20d040418ba108ce1f3c5d6847305d601640ed863d11722a0c53e8a871aca33c4792889f0ed202c402f8561019608dc077806d010e10cc0d0405f88ce0d043e78bad1506359444f8769116201640ed8473096629047858555174a1bd402f8433084e31a405340b191aa3b0435740a78cee19ec152405f85d6017c99e83e701fe3b22041c55106822abc23387cf175a01640ed84730f42248c0de83e70492) (q (ReplayFast.packedGroup 6 0x24612782510f4e0122038d09928a601f2036c88d0e0a1c0c7d140658a0e1f8202fc329111a426439c82bb08f2573a02cc6351975014e0378c50807f04f405e904501c9007691e8ed6802f48f43ed400b88e62444036846708e60bac00e81c500b2076c299803f00260c2404880f700a606f46528923235e17941cd80170aaa017caab85850afe511c00580bd0d1212c436c820f011219440fb400b85ee1db437181c5180e002c51a8ce113560f9c178838301f2019404e89b9137a26fc51589d313fa2a2474a858b054e02c4038882b030d02c62c880f9016202e40bb8685001e0b243ef84ef2392184431490d08173224c4ac8a03261502c609581290c0e258c45d87f3125902760e28c07001628d467089ab07060e3cb2e812b04b6061c3ef882b0a222564220896d112603b498540658b2604b46d5405f8bca46bc65282eb207620d44838695080613042e8959f29d644ec687885b04a1005e2f291af124606f404882eb0f361c3c02f93c7017240ec483930f098217443cb80170961014e00e847308ce076c02c806d007e024407b801306121eb429982f705d607141c18385016201943b4879b0aaa1b8c08880ef00a6027405380cd201a258c49692190fe607ec54540cd80b202f400e847300260c2403681c503b62a445478a090016301c5ed830b1686039405a80b701a215440818d46817b143c38187da814f0ff4415822d1a4502768098a7d19e25cdc8098a7d19e240345438f2505e21b8c54189d31dbe26945158643076e0534088896312b2253c04e8677014e4adc18f8cb5017a1652053c9950f5a0e0c0f991eb15320a9c2ef80a7180e0fdc2ff409d8dc60e0c71088d9180e0ccc5ed80771b0a1c0c24b8f95013a495c49740538dc6044418482f1070618bc33d9173019a014c1db855f07ca2a0c53e882b13a633c42c98591201a10344b1889303e6254c4ca826a819b19ec37180ef022203345418a911baa403415e81ea819b1b8c0778a2b019a1fcc0fd871a819b0bc437189d322e625444a680cd13322b24415826b03e608ac4ae40ef9cc630fc74a40cd8cf63b1c46a80cd15210196175806510f1033676f86e30eda1fc44e98fe10429017e3cd805e818f100c89340b180260e14184881d207620d409f81b101e6301c2048435073602c40ce81430c5e19ec1f240b1870a0c2433b869f0c5e0f92032c01306120bac0e2934901620194033857b019a301c09f881d018d03361758409018e40ec42f80fe818f1f7c82188e10dee187412840b1a692487442f87df11c2094462c8a8081230bac3c7889b00aa43fc77f909d161900fe299806d003a01640ed846708e6005401f8055070a031c0928309019a024440e8ec9107a3b1c0798403089e02c2048c47308ce076c02c806d007e031c066805511361e3c17588790ae604cc20480911cba039e3808f68812304943c782eb01221024826800f086a503c11a8324819b0154092889b0f1e0bac0d88ec9236a21e42b98433085a0c2c066855d209a19cc0728392819b1e3c76488791cf60b2c257909d022a0244033936c818f11cc23381db00b200fc02a801d002a14cc0368c07019a46d410280c6819b0fdc1c2878f05d6071448c8309027e0ea4ac4917312622074091867710f248f473d85010a6e4272063c533003a301c1fb847308ce076c02c803f00aa0e143c7848d00da0bac0e282f1236a21fc90e8d39087e207476493490a6a53ac29b819b0326434445885010aa2031c33d858b081d01563c782eb235e4e8405c8ec9120e1a54121403f8a66007403681c5008200fc603813f003a01640ed846708e60c2402a81bd02ea09248d7405588e600741848919180e119c175805903b6033421f843703620152066c01d070a11cc1848919091a03dc2998041002a0e0c02c839b067a0fdc375867b22262a3c4db9033092a3e04095819880ab246421295eb0832233c798944e807f0074239846705d600fc5148308807f14cc00e804101ee11cc00a848d00da0bdc0e2805903b603e420d8467019a038c3cd803f01ce0e1201fc0cd01c60d9437582f107063b1c02a8a91151e274c6999033076a404c01f88b51d1a1f04499895101de453c4cc8147089d015676386eb201a476446b8fdf06660ff433b896312aa27a44bc80ef116a2a144ab87bf1a66476450f8a352a7a359c25c84970d6e48c402a84f881df18a431e8153054d0336375876d019a28d4547811680db119c23982eb003a071402c81db006e046c3d382370dce01b40ee838501de39d443c88e1046240bc48689190412160c29983090342503c0f0801500823b1c09f8c07072a0e44072888b02fe13642a886772a4507863ef8da9180e45cc287800b0fba2d0c5478889012e133a0d0c7a70b8213ec03481b7034107760d8833a8357223438180e5072d067e85b800c830f3f843a28743045a2c52083c5e5020d036e2f2930f04e2226c5ac40b18286067202fc3ef044603441ac401d8682036c5cb801d00b2076c233847300be100c20484af05d61e3c76488790aba39ea041c6fd108a0ac202fc187068206ac5d084670f9e2eb40418bab003a017c1cd805903b603e4239841b03ba10d4893819f1d921e3c43c923d0ade078444f80b1055602420f0ca7704da3c9435b86b50c5219dc28541dd88ce0bac23941ab80be0e6c23381db194a) (ReplayFast.packedGroup 6 0x3cb46124099ab42162c1a38bcb179a19ec0a495050e164202041c9ff0dc20e2c8c8860c80d7010c118818700d60dfc1c28c05054e301c315858b26d20f1c1818a9114120f82035cb17196e01ac18180090ffa345c6ce83c7008608c40c38153028230d41958171040619ac06785310e0608140a2875110c2020c7368a9103863782041c1172ae6081c567821480d732dc1278043830e0024021806b010611ca02dc83100b5020e37b87fd01320de43cc8b1f0a0e573cbb38e39013d010e021800a80d700243fe811300121ff401f9443066a01ac0418d6104f606acaad4083a8860e5413a809f119901ae3fe803f288602a427e82750a1e487a021c08307a6301400487fd008601ac6038153028204c432c8507119a0e6c0ab88d9033e2a3a0abc677049104c612187fd246a5d9c32d806905ce05fc10695470652300c067888d11c2143c58f82508227196410040a98492188404fc65b00d1020e65b8473001208c40c3804300d618dc6e98347156e2f2c5e68baf179e1dac74f86e305f2029ca82926914da19fc340858d0b1e26a41a680b880d71ff401f83c71b3a40ac32d86592e7d010e00487fd046220c437e8083249602f43ee8507213248d4bb3865b0c2e186c035807704e60a7c1378411065e003c067968902d20672004c1130462061c00482a7070a010c40680a90b1618ac602867b06460dfc1c183d311b234845488a8f152a118450489ff206615e47928f3f0b4247c42e1860d0aa603dc020809f163a13d427b86eb0f8224ac12e8962807318ec01c40a98016044c1918c0501522a440218edf02620dfc406834f042236e444681410c660cb2054c113180a0dfc02182391b86010433b80a88293162c68f862b1db9045e5f69369178d02a640687831e7e22f444d82ab1dea02a2089c473008602ce406834706962e046dc8211138a5172054d0f303be1bd4406850b09fa196c32c80b30c4e044a02dc89b1541013e0c395a08087010c02783f5030e08c41c282a701c618ac2c58c050cf60dfc1c183d311b242045488a8f152a282458289ff1e4a16844ba91f10aa60b02027c043180a02a402080f701c60fd41918231030e002402d8187054e3014118838506fe08e40f6937315222a3c54a8a2b20663c9462d81410016163c1c1830f02ae301c12f8265128e2a64659871f13e61db42388599009e188a02dc043180a02a402083f500b60714602946f0471016e0c3823100863014004832307ea02a407b8041180a038c1bf818704724dcc5488a8f0712274c81982ef082a316c1e3815704b60e5c09e86cb03d6077402d40a98016010c0c382a7022e226c07183f5064608c40048c0506fe02a40fa8c070292370c5488a2b0282032c17b828306d238a438f83890ed207bc15086ff095a15cc59f8ec9089e03cc2eb414987a6061c15381f51136221460280e304620e141bf83830cee0a4454782390292207454c826506860e243c7857321320bd42098fe3019e0a0c150832b03de0e6c38f8ee506e50a4633b8187054e07d444d80e31ade40cc14880cb050638a438f876903de0a8425685731c26175a150d099019e0cb2148c2310cee061c1bf841305ea239484c84fd0a2a13bc97541178016010c118818707ea0a44602837f1b8602a408b8a908523002c0218231180a0c8c07183f5030e0a9c1c2837f07060a440548a8f07a61054603814914be274c50289b920f212fc1cf825f06e50a46054841514010a064fa815482af0c0c1e3832b27120ca406c86590ddd010e65b8231030e0a040218347178e2f2c5e68175159e0d2c1488bce80870a040218231030e29bc5368a7719f627fc6788f25057a0a845e38bcb17a22f340ab85c318ee1abc2d987848543010c759428180860a041a38bd1179a213c5e74281868e010c150828085230a44a2e42a18462061c5368cf11fee02a423942918a922e02021c043049f19ec1274043830e093c33f868100863c4c1a38ab7178e2f445e68bcf103e1dac74f8a6f14ea29b451c8cf12a7a56d457183368087093c3408677068e11cc5e88231030e02a45d78043189e2a446b2828182ea09ae065945c80872f345e3881d15da250c1a6834b1cfe0504021878f0a9239ec0ba8bc5092629d43bb846f13c5093e11881e0815307d405483c71b1604f436342498cb2099a121d3110cb6196491a90a484730f4c46b42378f1e118a118c917001508a634485ce8117129c045930f1895088e347800e843704ec310406b901201aa10acefb1849083e47f8f2b10721e3c5a38a191bfa0b849dc407580ea424a104cc090eee2f720c3c18708e5081e6e18bca840b1c0c28287da8403141c006803f807e050c81d41ff8b72472400641fb913231320b7c16f02ca07cc2dc41f7839e008a0fac89b1979075644581d483e700341d2862083d7362c6ce41dd865e081c0ee41e1868e2f2a0eecd7f065d076e19380688363140c03e41a1829602d20c3c141297a054a0bfc3d7297505d61bf8bcd14822f120a9c35f1cfe0dfa0a6c67d12c501ce0398c06827f129c2f0889b107a1e342c3857301162ccc27584dd008d049615388c305ed046e187800a822f10544e941158a1a142a07fc79b119503b6050838501c60c8ca928e8c81a30a9c5f78b3d1d71033631a8dc50b4502c60dd842927610276326808928d20ba440080bf087d))))) (q (q (q (ReplayFast.packedGroup 6 0x2ab41a082ef86962e220a6c653240900066b78dbd1a660284789823d0002053460e4001823634cc45b83ab075a33c46b7859706b61c6438d8e9d05de111c011894b14be00044cd437180160374a5f86570ca610ba1b7c00b00da0dbc4458e7104aa141c8c6436f801601b4175888f164642643a8850f231a0b54048436b8ca6113c133435d8236307460481518c5e05421adc00b1a6635bcb878c1f185630340ef834086b318f41c2429d8d120224133829c81c3038413d843086af153c3c543539fde0d4a1aacdb1157d0d4e53d8bec86a304bc147800e86870eb495f43419a6647547438ca883d3242c41c889703d22484479433f8c5e2fb20b5cdc911a901ae34a81b51246176440186d925963c2200dc33b003601ac01b804680d705ac2f085e30f32161c49184eb213e128c170800f05c601aa19ec9232e0206f46c9930e803705ac2f085e31246006c17585f905c206ec577806a867706d449185870d2a1b3219bcbbb0ee22ec20b5c5e10b0e248c97b86d503764c3c6cc82e302d50cce11a8a5c863f226c2f28f8f0076049a18dc7750dd65cac061cd33206622d43df862901850c663448923037a567c2f286d90b0a15fc0449447081247ca189c9230d125bfc18986511b310c4e49186892dfe05ac1748088861f1dcc3b88b8282e31fec0b8430d90620762185c89b167e113c6348409001e050c27e86210d3a14c41074309802a01041e98dca85ff195c03442f5981630340178b8885e7195c329806885e3354c64742ed810e20d42e242378fca005479681bf90621bf496387db037e4d2411b41c195da3fb44aa41a58382072a070c6fd113603843b385cb0be6524420481a4819b0bac3c781ac80130024066408d80120232172c0090c050b86004866c8127002404942dd801211aa167c00908550b1e0048370858300248e342bf80120fca15ec00907c90ae60048ce8856f002476842b1801235ca157c00906190ab600493f88553002472842a580123dda151c0092b8d0a860049646853f00244774297801255ba14ac00924710a460048ada85070024614427f80120c4a12ec009061109460048bd4849f00245bc424b80122fda124c0091845090e0048c1084630024618421580122f9a107c0090ce9081e004881a840b002460d41fb80122e4a0fbc009178107b63f98352809f248c02741eb8ca61ffc10041e5807e0e4c1458409089e143427e41df8fe622dc14a871a833f176480e866103760efc0d593b2809f1764325868912264c34027417f81ae05c6491903b10ea21dc2bf8170817f055c9ee865d10020ba40bf80bf1e1240ea0bfc58711e2055a019c5ed0f1a161c0bf819f27ba0abc154887d1d9206d401941dd921607ea0dfc1bf10e907663ee872510ee0afc17641cb8f1e172479c84a719b614e43ac844e838b143c3f141c18bb6002479686a31e72336c29c92130b6a16dc76486730a7615f4301923910f106fe9a487da835b1f940508b0d10623bfc84e84d4830f1e3c3f280a110624e82045c78f0bda161c7df8307030e022a0d5c9232eb24c3a0cfc9230f1a05fc2c3916327b9067662787c1051a2bf20c3ccdb26c63b22035c1bb00d505fe3c685ed035a59e40238ec9094a3ecc0b8c2e3001d05a62c3878d10e904f6322911a807f04f480e803e82af17842c396ff0dbe0794987412d825a227a0a2ce7928360a5c0fb4131921620e4001878d0bf6161c0e5887d10ea1a5c1548e250da9036e44d88310f1e16fc07380da825b2c9453741278d12174a035c3bf0261002611880088027102400781b5087100260b48013001237b4005401382e20024009814502e20fd419180e3180a05c4153838502ae0e241c1800b024e01ac315858b0cf61054603807313a6274441388251426170c8cb88ad0c1a183c27b812d0256103454d822103b105c60a28009001637b4004800b00d62604093815706962e2c5c48b95171e2e145bf867b0dca3d52035c0091302246403540a98b22164c49589e5167202a40e041699a7600220abc00b07a200220a6cc152a5638cc125414592220022093c00912320cf440a8d8b024e382a098c409087504860db80d9024102e617c86e31fca49a4952858d0171031622780c4822f162c315837c82273be481b40c5822a18840a1800e81672ee45d98e53176102665db8bb9176631dc5d8404f8a161884516961a8087223c25681be8013010c3e7800880870024001804f013203dc004816d008610540c382a70166421c1c2862b0b160dfc19186eb0686442c1c48461101a03fa04cc0090166421c04c40b38012000c02780e3016603dc371800902da061c1538917070a18ac2c5801511860bdc02181ed083e28142d080b711fe51440a085e9008a42ec92640b38012000c0278917070a038c0c382a7001205b400a83f511fe212c57b8f2b0336083c03c838914ce346c17b40a98cf2053204fc8e52d12184c2e6404f8166013a04cc80d0189013e00480031aba002447f806b1d7a245c004816d0dca013c2c58347175e0d2c17c8b8124d2083c041c76b179d01aea2883c70606345c6c5960102ce0982021caa90013002c00480431b66054a021c04300121ff41188187001601ac04c837f070a301415380e30cf618ac748858b2102020c5474099a5da02645fc8c13183a162c315859b05f209fc9348be90dc6) (ReplayFast.packedGroup 6 0x3c4c0be900f1d6e380a06bc92306f502ce00581731949025e0058923013a0a3a016cd6504da05441b08aaa8003002c20d800120aa03e401a830f113e596c177826d0016000482a8035061e227c5378cfb1a6605141aa80b323aa025c3848a6d19e23a1c8508677005a042445a80d70fda5952084c63d06962e1206bc8b5070e22e2068c00b28e2018c02f402d801641543fd86f7005a017ca34937d01b2082c8c68a170551025e005800120aa00d4187889f14da33c453a8a3914de35bc0598dbd012e302c60483411825025e005800120aa00d4187889f14de35bc6de80d71a6605145368cf101f202cc8ea82af214219dc13780d1103a025c44481d5270a141c034901d05d22702068ccff03ce235a04bc00b012e045400c8705096207542e785d70a0e03cc08494692aa20cc43f281ef1d1a034208ac2a9022a07520a2c00b00960aec2ef933f29724e140c886290ca647249a28069047a40ec5514001801602cc087814501f200d400081c3113e29bc6b78d331b7a0d0c0968185055e42fc151418580160a6c2ef933f01ba52e444686290982472411e88b520762a8c3f285dc828b1334b248a6f14ea29b451c8cf1028a059e1a68b6e828b0d347438d3323aa2dcc5538b7123b22db2000c00b023600040878241016603e401a81c3113e29bc53a8a6d1ade34cc51c8cf1135236f40b38c0b17da30241268c1317ba5ca43718da124ce474c05c8145166a0fdc0c2822b0671059e005810f006a070c44f8a6d19e229bc6998001016609bc00580b3000203e408780350386227c5378d3323aa0abc850867714da33c44db816711120a941018e7107360f3c80e83be854b002c4458889056a142c87682a5203a4f5215ac00b0a0e143c0678d40855f046c6b78dbd1a6633ec6128c1d05821d4c5fc86e303be4a942d38fc317f9059e005810f006a070c44f8a6f1ade36f45368cf11a66000405990a10cee19fc0b382af103a33fc36188d6855f002c3828019012e075425885070b9e175ca3481091c95059e00582a909fa142c31482a502ce22e480e839b27aa223438182b48553143c51682cc83ab13f42858167208504563818ea90599025e043869b0a1a13f408a82a502ce4074a3a40018016043c12080b306e21334b248a6f14ea29b451c8cf103aa070c0248001012e222c591977d0389079e33f86c2838b002c84c850f111a0bac81f81c50fb62a8c0f382c90ffe0abc4328256812f002c12a8653012e099a0eac5db03a90a8e4d78bec8537002c2ef8255267e14eca5c426f8142475411e88b7056e18f4777864107563a1c55f82a883ab002c17580350f4e59240a782550b06120418e84d310f246fc2db881d0c5201c41cd8e34829f075400540b38016046c20d8bbb15662f0c5db854b021e0d346578bb916ca2ec419b86e31d3e04440538a6f14da29dc136814f1ade33ec6998cf11e4a0dc4137900d17660a8c05987ad12aa0a6a0e5c00b0b92072c2f54033924600ca1e0c27f20e632021dfc8b90546313c1fb82f9103a46121dec00b07721e0c16fc6f50c5a0b7a1dcc00b0f061bd42b28737042229fcb658d9880b71e0c1d38449156a016a1dbc63929a50ed60508d6f1a6622dc66183b507462f145e68bc70dca394a1dacbb90dca02ca19fcbc50eee2f32197d5010eee575a02ac00b11361e3c03f94b9297e177c02a80dd0a760b2c2609345204219ca154cb45129509be0508f29047a22dc0af8bbd17721b9474e826e84e7002c80e889b10621bf43c78b3f18d2039c2b992fb001e034c835413b8c6a0cfa05ec677276502ae00580bd21321f6c28387dd026e01a4154827301560cba09bc0bd026e554409d401d9062007200bc00b10621bf403f8016875f4e1400540ad8016226c41886fd0f1e2cfc07390ff0ae6524484c93630f2602b216cc00b113620c437e8b2315b217cc2b9850f0f1e1e9416c43a98016188428586cb026e141c21743a780161bd4a1643a5827607ca1d0c00b0b0e17ec527804520e213b429e82068233002c2c3878d0bf60114471916f094a12841d080cf02310e86764947b001d01762fc805d1e8104fe625813f261d00ce005803300fe32c21cfcd3506a50c5618a8fef17950e76005890b0b0e1e9c2fd88e3008a15d4276845320e21a5c6fd92fe87330b7410a4397a99e002a1cac03500150e3e0968b6a84df046c5dc81df15f9086e00587fb0dee02f45ba41778d121aacb428ff71abe207441580bd0fba1f6c34385070a1a05dc007944d04de022410d8068871b06f42f2811e8717223c2879098836315040d885b8870f0eac4a58b4516590e060059207117e23b2187c30f17c21df45c64213801605c43fd892328d201a410982e91c725ad4aa395cf0912114c98793372b9a222c81f85d71c0240ea0b8c799067605c2107c50f27a900b600580670dee141cb4193d5089e0064405802d0a15017e005946900d2083c109800b00be0cc20a8c11b02a10aee00585df201507e600586530a0e0aec0fc832c86f7002c34480352dfe32c4346808886f3002c49180a105d6042c04e91dd06b50dde08d929f18ae4a720d1c1f1244e068c961437580161a2449181bd0bca027436c435b8fca028481d887a83b7002c106820327ba076a10ec00b05d605842ec89a71be234e42c2865d063a08740da8df52aae397c04843419a66)) (q (ReplayFast.packedGroup 6 0x3be49498254800300240008dd3196e020404340db868e0cfa040c00b1cfe050408c878f030a179413880db02ca426404083b5151e3fdc33b82ca8233002c3c787c7023240741d04087801232dc6e9800104fe002c1358e7f0f1e06140a0889b02fa021c04085651e9e08448e790990fca114c31983310076175c1cd86771261021e06b881d1062028404340d78016226c3c7857301ce426406780d7052e0caa06bc78f01ae21f443a82e704e6081a06bc1330b11021e46b8dcb15220cbc6f0406180c2307202ac00b28d20bac43c8589010e57ac143895f036e137c03440359aae002a016c00b01320bac1dc878f00fe1ae4050802d28d209540ae8d010c92222c250850908ee217c3b184e70f22091c6018d09066100b60058583090221e440e8ec70ca606c2004c00b00124154b2d8035009602f40168923037a179406b402d80160024000802d0f06473c16f402d8016002417780bd20aa00d400081792cb6152c44d841b0ef2015444f8a6f14da42840168d3319e219dc13788310716075202ac00b017a012c82a81790a9603742ef94bf29724e14260811d0c5247240fa8ec901d2410c532821f00a902f61a581fa80ab08f4541802b935a4c2a004c00b00021e3c1dc82eb00560024491813f0092042c199825910fa21fc98788311d920a542b691dc8013002c015811f00020ee4af0809905d61e3c02a8049035a5384199825903de02e41698fcb017a003c0938f9b29820022093d3630a72465205ec4af18d257d4370844f1d6e016417c8bb080130b4c2098f9b089e12b4a488009032a491a05cc00b017a02e41908e31032e062c4af40bd80161e3c44d80b9111a42641908c69095a003c2eb88fd031e257a05cc00b00fe0bac1dc878f1136095405a8755111d02d600580850ae621e403e80290a6e08942dc4085907615ec43c4055801600ac08f800107725784b2482eb0f1e226c2538f2d034a02847e58055111a426459f8d8118d23ad440e88fd010a104c0c5918312be314c1cd84750da20d9c54284ef0a06255c64e8ec71819021633b816b089d01560058fcb094e047c1dc809905d61e3c44d8055010a02d40cb9363031614e48c18ccd18a64cdca6b82470659021600582eb010a1754a0f93e5298e350412384e880ab104c33b8f2d094e1e3c0508055016a1a7c25d816b016e2074395913c816b3b246e840559e5a0284042883b0afa1a6c2b9887909760a5405b81a08057002c00083b9007a02cc02a802b035e3074158806198562fa43a98c828057002c3c7809900760ee4175802b007a226c030888d21322cfc2568573001e43fc47e85d7103a449c33b869f073623545488a8f141234cc3688399040900ee44d80f300762d0c7648b1280c3002c01e80f901320ee4120889b00c207dc12182a1040a092c10a82b90eee29040a4950514ea29b405686770d02377c67882830bae313c576849312864eaa04cc00b046641ea030c00b07720bac01e878f035a00ac44d80991d92003c2b993b90b7e08d4067832506560834213828500c1026644d8099095a15cc2eb881d0cee1a7c763816b17d90266005803d019e02d409181930f26449c1a9839b150629f450489b51f020262015c00b0f1e226c042883b095e31a4099802b0ae6135473d888d10f22d0c06780b50d360a540a54055801600f41dc805506e10016592815117d900060008dd3196e002c0c281411cfe02e42f280050f3608444e29225285a18cc1988cab0fca0e6c15681b9017a24c2002c347001602e473f8141030a05942f28241069a2ebc55b8bcf179a2f1c3b586e31d3e0be4096800524d229bc53688e30f4e35bc6998cf10e0e4694ada81270fca22240bb4165801617942fe876501ba52fca5c888b21321ab422985cf05ce52ec33b86950d7a1aec1ad8a58817306140be8165017106161a3825082cb002c0be81411cfe1e6c6d98211138a30dca16863319560cc423081e102ca0ab40f981492b4102e631b8347069a2ebc55b8bcf179a2f2c3b58e9f0c7a54145378a6d0b6619fc67889a9017105f600581411cfe1d9408a872d0bbe52e4445909908a6173c33b8ff7152205d66b2834702e905ce7fb90f5152235940ba4005978a046c44f8a6d19e229d451c8a6f136e34cc67d8d6f175e2f345e386e3196a09e455691d319522cd41fb8005039a54140c18af280f71f6c3ee81d90a0e143403d94d882b70ed46f4411582b6002a000c001022a047e1a6824e822b002c000823103ee09241ca821505420d2c0fd810f040a02cc371877101f208c414882431e1604444d78a6f14da541467889a90d020dc405c824a82131a2c11140b1801651a44d38f412bd60b4450340018016000449180b120aa596c01a85e5037a012c06bc11f01e6116c171843f087a0e6ca3483e70d9e47d2058c00b0002043c05880b32c9202447e5858b0c6a035c0e18f59004a0d341c740d78c6a0bac49185870bf20cec658835b103a05ac6e5867707ce179cb7f4091801602cc17589230bb23dcc0ed821d012257ac8178079003206d4401815c8167002c2f281bd235e3294059819b083251a42c28b7b23e902c6005810f00021a24059804f01ae01241bc964900160004024810b021e070c1758923113e29bc5368d3319e222d445b862907361b6c6f881b507ce57ac20c88d700f20b4404880b103de) (q (ReplayFast.packedGroup 6 0x34e069800a80fb01f400540cf819e002a0fed099001507ee7b9800a83ef3dd400541f3a056002a03fc07f0015079e2b2800a83cb0954005403d807a002a0f1c42f00150786346800a83b31c1c00541d18c3e002a011c11b00450436086800a839b184c00541bfa0e2002a0dcd0ed001506de3e3800a8363136c00541af82362bf20d6ca170015009e013800a834b173400541a1ae16002a0cdd6c30015065e755800a832b4b740054191a98e002a0c7d46900150636a5c800a8317046c5734185a662002a0becf19001505de591800a82eb3f34005416b9ab2002a0b2cf4f001505266d7800a81bf037c00540dd81ba002a06cc0d9001504ee628800a82670ca4005412d82360d8a08cc11b03f90416198800a81b70cac00540d58606002a064c11b0191031e1e1800a81830f1400540bd8776002a041c211001501ee101800a803b000400e8c87017a002c03d801d00060284000816d000a0c0c065849101b604ca03dc01d00060284002816d00f639fc005800500020c0c396923b03863a6203dc0a100ee04ca01ac00b04fe0c0c37b803f1ede01ec0e8844f0fae13f200ec00b00020c0c00e803500cf002c10889c5072d00d60028e7e803b001473f80bd0016007407c8001060600d42fe808300ce2b7c60e8be917f21ddc0964067800a036c0058001060617f407c889f14da33c403380c10c6a031a060c00b0f1e000418185fd000a2f1c6e1867701a9020e01a801d0106046400280768107002c00083030bfa0464033c00501f2227c5378d6f1b7a2c94ad040358016007407c80010606019c01a8c1d18262fa431787772c0e031c1cd923b17f100d6033800501b6019c00e80830276001413f80f9000204cc01a80c70fca06fc06040838016001400083030229019e00e80050106002c002872d027603e403380c78b16052200ec01d017b00140c2401d803a02f406380eb0385031e06380eb8f1e1a2406ac5e50595031e0058001018e028434485e51c46227c1cd8a6f1a6608f431480650c4228b411485d11ce2285c082820d0ec2161436b40c780160c0c359803f011200341a8850709a102f60058001060600742fe80450f4e17ec2c3907109da02241ef80658d12142a00ec005017a031c65b801d01b600d60008365113e29bc6b78d33068e059200ec001006a036c00e4035801600fc032401d8016227c5368cf1000200fc181801d20560a2c6ac83e71ac2105c46b84fd032e207401a40c780160014000830324760e6c99881eb0142036c71140c18386227c5378d6f1b7a29b46788a75147234cc5e38bef17b22fb459e8bf123f2398c67083f11eb62c8457a80c0817b001405e80838a9201de1a38083179900d63ec850f0fa200d403b40bd800a019c44f8a6f1a6602f40508e8d03c102f60058001007e02f4032c27d066a1c1499887ff00c902f60058001007e00143968303003a0a2c6ac8d61082e063427e81970a1e078a033c00b000a1cb4ad0402faa021dac14f401d8016227c5378d3300020e6c99896070da21ffc3148200800b002c000823b001600041dd8303003a512405e800b003a0004999830307760cac5aa80cf08fa02dca24970b083603e440783951e7e0c3c0178175113e29bc6b28cfb000a4a7455f402f8016007400083bb060651241ca933306562d54067847d101e3cfc0338329042e5c2c07c8503111e117c24981270b8e12a40c0850b0812003c31481b30566096c18c800b0002049c187830307760cac05b832903de1c2420d889f14de29d467d8a39018e581c2d385770b420094440802f01aa2e9c8a68b9481ab046c4408a771e4a29b46788a75147229bc6998cfb05ea16cc875896301aa2a645a7897f04422e32017ca7514722fa45c18be1005e2f8a063c001170a2fe45f8802f024e2fca030ccfb1a660dda00ec01d017a002c000801d04765c2c1dd80f9072a1de40ba816a803b002c000970b0776106c07c803d194a1ea40ae801d052208c410282150572090c3bb8a4114de29b453b8d6f19f633c479282dd02b60a0c71482c70fd639f40f78331016e169c31f82d7129625ec918900d1aee070200ec00b00020eec652815d2e1600f43d480f9060605ac19782090386031c2c5801d014208f4030837d14f90076005858b00020eec18181af003a0df43f28a7d14f5031e005800107760bac063803d01f25c2c652815d02d6070c76480990ed200ee00583030ae600ec06780ea82d7227c5378d6502d505d60de89231b2610e4201845a82d734cc67d8d6f083600041b2816502b637cc002c12d000a2fe20b2c11b014208f43688f292a02575c0af8eef0dca077c74a8afc82bb002c17583bb080a243421b415b8002049e00583bb06060792000c1270282049c73f800b02b61d9410889c5024e00040b6879b1b7206146558c370fca5b2c230839b02ba18d445d8a831412470a0aec1272b41056e0938e7f024e057406d81850002000c0ad800b02ba049c0c280a102ca158c06d80dd0be2521c2da85b7297618a4230839b11762a0c5158e291ab905960938185000205b418a817515050576005800100060e743a08549024e00040b68185014218dc789834700b20be45d7415b824e056a0a5cbf10ed62fba0a4cf59004a04b2099c39f113d049e4888000810f2e141b08b6a810317647bf400980161e542ed814f0d46) (ReplayFast.packedGroup 6 0x2a440008021000a038c5418e63148e03dc3718323002a010411e82cf0c86046a012c00d017a0354111814903ca036c32981eb048601c40c08095047e00fa006c001070a03dc07186e3180a301c20a800d054e015c259804d07121dbc113802b15222a3c76f89d31a663a8c3a3858d004a20a407a40578002001401082a70c7a0fdc07186e305ee040c3b68e57022203bc18b87c3014e1fcc2c783ad125a25344b18965201a2a4454a8a091e4a169c91680c8809b00040028021070a0a9c31e80e3096600f40b1804d00ba2a445478a95141234cc79291d31d1a398c55680570e2627e42d3810102a9017600080050c7a0fdc0718e8723b2235c415873f126a25544fc802515062a1c50489ad1e4a4c2c07d80fd0b4e11c40aa4025800200140718e63004901360008005004218f407186e3014e04f40158a91151e2a5476f89d31a663c94012922d14d645fc4aa402b800a000401080e30dc604f405383f71d0e476446c8955126a277c0128a831dbe274c57197051b09009600080050042038c8e98aad129500360008c0501ee00341c482270692058c011c001000a037460381b10bbe0514025811d150603a4015400d8002001401082410b2e301460383f701ee038c371802505ee1db40068323002a010495c8dcb00462a3a006c00101ee038c01282f70eda0dc4024800d111607f40bb850f038a40ec41b869f06d613f40c792970326257a006c001180e038c0f286530a0e1ffc006836f03f2048c1cd8a27136a3e02012c14f029a0792010c0010705001612e8001810e05fc02680210dea00943b48083195600040f3880f032e031c00286cb0182091c1d3805d26d6069202ec001009a00840f38083101e065c37a80250ed232ac0b28479060e034a026c021000a00040269023028101360ff804d069a01da026c001004201343d480bd000a035402e807d0c6a021411e8a7d2c92045c0b340859e5a008203ec04d02b6000405e800501aa052406d86cb049901de012800516e21ddc5b4404d83fe0214010c1ff023e0082017c0df040636640fb402180ee0094a14800102ba00840129429000202f40e1800501aa00bc491833b1be210248d593e501b500be012807d009a052c002802f047a34d42664021800a01f40268001004a50a4089814b005e106c093858b099a29bc6b28cfb1a6600848e183530e260d7203ec025040a1dac124407780ee0092026c1ff004a070ca1487690002035411181e5009a160c269807c804b00940ff811f800200140ba9054818b1bd43c182470ff602bc13f830c807f194c281850a806b1fec37b8f6f048e00fc0578035018a113c27e8531030902062ec81fb0101031e041879b027221c46cc80df032d02be14e80c7015d039605e80d50f1e0c2c04c86ff0292039412641139246077c05e824e815f035401f80af0539028606a822303ca19741214025804a021e002811e80f3067c02680df203900463c7889b0bb23e440fd802903b608cc38080e7194e0044129930f27ba218443186d4804b0014012814080c309dc0d94025822600940bf8005025e0284711889f14de34cc11e815f1ade3ca400080bd08360d943c787a90132018432281af05120694365814301ca06b476486ff16262d243af84ab00f206ca012c0250f5a00140898001010e049a070c6fd017a01bc5ed80e0804b1eb408980010f5200940934113825e02140bf40cf91360354033811303ea1bfc07280ce810b000405e800501aa1e3c0f282eb00fe02143248409124607341c9419f80a6102402680df05e1005e11a8016810f0094043419d81aa07ac01f8185051607cc062827505fd02fe0cf80be825f04bc0bfc00520a902fe035817f124602fa012c58b0c6a00041b2889f00c2581c7ac8a6f07660ec40128cfb1a6627fc94e88b50a52015c49989ef12ee48042228356825f04bc0ff4061913e29bc699863500c222d2097c1cf014200040ce87a90f56073c050819d1e8600043d480bd000a0354314863d02ce248c7a0868900ca04bc45181bb0c42003c36584ff03c5093e68a82eb002606ec80e82ec839f00040ce87a9039e1eac0ad41df880209ec0d941cf800206743d4841b02b601862c5863500020d9444f96071eb229bc14c80250a520182011cd33116e057c6b7871b03be3a740118933229e073c500419d833a07fe002945c833b07fc0028001029207bc0ce8f131d72578211fc95f0d3610220cec00101aa07943ff819c83ff02843f28005033a05020e6cfc512bd0676000800501aa02f4175822303ca013403680711ede11ec282845f047e180424f8409009237c458f825682431c444ac40cf839a0bcc0ff406781aa223a00ecb2f019d0016002800101aa00740338e7e80170484005409f813e002a08dc11b0339044e089800a849b098400541398272002a07fc0ff0015027604e800a80a7014c005406d80da002a0fac1f5001501c6038800a849752fc005417982f2002a014c0290015028e051800a812b025400542479b66002a121c327001508ee3a0800a8217042c00542358d72002a026c04d001508c6565800a844b3d7c005416182c2002a111c757001508763b2800a842f32f40054215a976002a0d9c1b3001508463a6800a841b0c14005420b85aa002a104c72d0015043e087800a840f17f40054203917e002a100c2db0015)))) (q (q (ReplayFast.packedGroup 6 0xc6c17b403f8002001406a82a70c7a3a346e58a8507ce255c901402580020034003810f0712301407b8c07004a0c8c00a8041007e0e1418982f70eea5b4a01fc0010042001437582a70c7a3a346e58a8514fa255c67887c123b209941b68a3d1532401a012c001000a0084603800d054e001c08783890e1230143d686f70ff610541fb8025189e2a3c1a48d33136e058c8e9918106ea0e147468b2d0a32017c068806301b207f40ca820e804b000400387fb0dee00340878389103a086c3ed888b0a1a141c012868906ea084c32881370c41009600080d103a500360008007057600340b1401d834e1dd41c082f6801b0004003810f04d1001e0038141000e054c00280210002003407c802501aa001c1bf80f701c61b8c6028241040e0a9c1e98037007e1a143418047003a2c941918a8f2571011e0008005054e038c37182f702061db4053895912c6263402396df14f5011e01080050fe607b49af83b315061e7451582fb023232d200ec0d5040e17942c387a711c601140db84ed03b2127c80e83df003a047201fc021000a000415380f91662370a01bc001000a03dc34480af0646005402092b901862a3a006c0050002009406a800706fe038c6028385006e18bc33d800d01260374125818d022a14ec0c282e51bfe065a01bc001004a001c1bf80e3180a03dc01b8389008e024c01f404780020e2407b819d007f01049b94037800200141c2802501aa001c1bf8c0507a6045415380930c7a00540208dca804b00940038152804b001c0a08001000a00dc15380250d56001c1bf8c0700620e8c07b80e30dc630142f284150f3a1a2401f82f70eda029c023804d0c520afc6a7882914fa1a1c4da81831f01013600080050d121794603837f051e01943108a2d0a1e048c11485d116863d5c44480f300f61f9481d80aa808f0004002837f180e0e8c7fb90f5151e18a44db80f0807f161c3d388e3008a13b422983df1c3e142a01bc001000e0dfc6038031004a050406e82070be2066ca4381fd0b6e300410a40258002001c1bf8c070062024c012835e806300040028c05002a01048be4025828200040028c0706fe30141c282190002001411d8c07180a092c0c686290146472415f8173111a207433b81d4800f00140008007009a0a9c2c5863501ee038c0128037007e30140188047002a0172023c001000a008408182f7054e162c31a80f701c60e243b786ab0dc6004c0b1805d009e3ea48e187f105fa015c5054013817a06ac0ef89232b3e15fc00940318002001401082a70b1603dc07183890ede02f41b286e30b0e0cec19e85e1008e01b4191801500823e247718a3505f635bc8198b4b1c321f04230846909ca00c42518997028e003a036c5e10676161c05e892303be06ac0ab800f0dba023425181bb00d214ec791404d8002038c0038025006e00fc6028001000a03dc07183890ede02f406a80bf06463e2451a8d6f052607bc099403f800a000405e80d5124603dc0898f411fa637c400a81bb081200fc15386350b16013402ec001024901363488923196246acb7f856d02f900fe2ec80a0806f00040268389000e00fc153858b180e009407b80e30dc6301420a8227140226ac1a4930b02c603a401b804b0719015e6ef81a2809b0004003803f004a03dc0028001054e162c31a892301c6301420a804d0cee013c2fc8cb12dfe14fc058404f80020a9c18b82f6809b000400280210b16038c371841513a6284c31a8c0700e647c440e8829105604a409585f912c60bdc0f68f82807f0004012816102c602441344025800a008400080070836038c60283850c5e19ec006802506ca035405e803f054e045c5028a7d1d1a398c3f98376807f00040d0816304d202f403680792076100c09d818912bd00960008007070a301433d8025054e162c205402b8002001401080e318ee009e5048150804b0004003802507120d240b1818d04960ebc29d82e4804b00140108001180e038c00383850c5e301433d841b01ee090420a840b07ee38842c9859115222a3c4d68d332912398c8ea8aad03da252c4d9892704560ce409680fd038d00360008005180a0c8c0208ebe800f0004002802101ee038c3718c05001a0094153803f015e0c8c00a8041004e0e243b78f89146a28e46b79033254a2a4c1498e190f7e1f040f8846904b6001c0d989ef07ce147446f4027800202bc0208015064602f406a89231fa6228c0848001000a03dc07186e300560bdc08180490eda38645138cb914863a6c3df821f09de009c04480648057248c658802b2dfd00fe0008025001a301401f8389000203dc071876f054e013419180151f1228d41a48d6f02c60da401b82f6809b00041ba81d2807f00040028021180a00fc02080150646105401282a7001a03dc07186e301661a2402682f7020601243b690630216476c70c8499092e163c5138cb914863a6c7f087bf043e24bc01389eb011213e451896a2809b1a2449185f92dfe1934058403f804a0034491809d01661a2403280970c42099c1d4850f11ca55e40c781ad235900ae0f08088804b013c006c001000a30141c2800d004a0a9c31e802b151e34cc093823c805702f40938001000a035407b8323002a010411e92b9150a0f9c4ab839104b6316a012c001001a0e1420d80e3180a03dc01283890ede06741918f891dbe) (ReplayFast.packedGroup 6 0x1d7490981908017001c3c6803d0585002600480070f060e9c040800700121e0c006800b0402146a005c0010012002c1bf821d068a058a006c001000a002c1c2837f0012001c3c183a70f0e1bd4602800d26d22a3ca4487e503ce0f02006c00700122d5c3c183a700d200bc32b85b908fe00341d2816f0419003600580070012031402d400b800e00243c1802f16ae063c10683bc8013002c0a089110012002c0a040098012001c019800d001619c42ec806b0812003c00880610051004625690cb1f3500260008005001a3014003838500120dfc13f823726e2072c067400980420014000800d017a0e14602800b01c6001c44d8231064600541fa80110cf63fbc7639489150629f45448825104e2a3c4e6900d11b225641f3874913a62b24004838903e208844ad825b0365002600280010042001c005800d017a004444d82310646301400a83851d8e2094413867b29122a3c806895907ea3fbc54188d914fa27343a489d31592072440e80d50f1e0794175807f001202d2008c89b0462033c03381f519b61bfc04f400d8002002c0b1801107120c4400680070066002c44d85d903ea00a437f804280230034003878f0016022c2ec8f91009207f4008400d801a0004005822e801b002c0a08001000a001c3c78385180a0bac04c802d00920ccca7080b904b1002e006800b01aa001c065824b031a3ac429d86ff0915002e0068007001604c42f888970d26092c0c685cf0cba149a005c005000200340018015064605b400580e3000e0c545418a2b002e0e24065818d05ee11841804017801a002c00388390f1e2bac10485df0ae600a2006c00d0016054a006c0070f1e0034103827103f90036005800d01aa0452006c001000a002c104838506fe001c60383a3001a2a3c6998add19ca0b62006c001180a09fc0038ddd01ad002e4888001000a06846038161070a03740038c0500160744006862f0cf638845478d33291222e411e87e5073620c45a0820a801b00040058c0501ba001c0e881a1113617242ef84c10046012c08e82171d92087c532400b800200140b08007180a06841c2878f05d60264016801700fe00541b88ec7103a02d402a400780020014003800d1216002c1bf80f700060c8c375801502da2a7c60383a300320a9c45b858b083e29f200cc00703ba0036005815300020014003816d00060c8c00a800b06fe0e1400d800d06a62a0c50482a7003218bc04191c3253a118405b80ff101e065a00cc001000a008400f80070006005407b80e3070a002c00d82a71cae05b42c583230c5e22d45428957058a2a0c76f8a2b14fa0dfc00e867d00320e243b7829324a2048470c401f8002001401080070006005407b80e3070a002c00d82a71cae05b42c5862f116a2a1c7928a8314120dfc19186eb02c606a400f8b05050100660028001000e000c00a80f701c60e14005801b054e395c17b87a702da0c8c1bf801d0cee003454f88990bd20114052801900f63a9c12c81d910c231f48d9401d800a0084375805905fa0bec2c5862f116a2a144ab82c5150e3c9453e89cd15063b7c7ec85c309ee24ac4ed8af90936208c116874a8037002c0a98001000e05b40018323002a002c1bf8385001a035408a8140801b0004002802101ee18bc45a8a8512ae0b1453e89cd136a1bac6038415083e0e8c1f48f5706e604a412f826504c602a2005c911000f00040028007003a00341538635180a0c2401f800780020014602801d004a00540208ec7070a03dc19186eb000e043c1c4800d054e18d42c5800b00360bdc3ba8ee31f120bec51a8cfb1a6640cc45d87c10f7e0a3427884f7154a4a72012c007003a002c006802512461fec37b80bd044a06ac013903b080606d4662813b08761b6c09a885d19e60b82013c92303be014c2e28409085215fc17881b90db500960008005004202f420d82a70c6a162c06a8365180a0e1433d8117140a29f450e80391d1a4a7c358815903150036000800b000e031c1c4800d011d002e0008007180e002c1bf80250061002e00080050042007401a82a70b16301c60280f700160c8c00a80410dd6105420f807313a629f43428a47076e0662005c001000e043c1c4801d006a301c60280f7006e009c0b884150096089c0e98001000a248c15386350b1606f42f2800b009e19dc36c959f0b0a0b82013c001000a00843d682a70c6a1c2460283850cf63b1c01388d5057a0a6417b8a95075a2cb479290cc806f0004003810f0712007401a82a7180e301407b803702e2012c026404f800a00841fb8923037a0e3407480f32616116c4d589ad05c6280421f839b03ad0136000822703a6011e0028923037a0e3407480f32616116c4d582e31a6629a421f40378042001400080f7180a20ac4148007021e0e2420d801d006a0a9c31a8c07070a19ec0a889ad044e388498581c7069213240bd402780020014010838508360a9c31a8799234e118401391c2806b0004603800d06fe00fc0184025848e0d3a00ec0050002001c60280f7004a011c01a8323002a0104375801d054e0f4c6e5803706b100760008c05000e0094023803500820c8c07b80c7071208e45488edf003a3e22023c001004a0dfc6038031004a00fe003824702a500960028001001a001c0878389180a03dc01280bd024e0c8c00a80410dd600fc1c286890626)) (q (ReplayFast.packedGroup 5 0x2a84619887d11ce0914028400f800a000400380030012002c1bf8093002a0a9c1c2863d116a29f46788c050dea44f4006c81d0471002e003800307721e0c10088bc800700140008009054e001c005858b00220dfc009800d00061c34007400d800a000400883d3180a004c1bf8009054e002c31a8007002e4b3445a8dcb0cee2a0c40e8a1b1412003200bc0050002001c44d801107a63014009837f00120a9c005863501c61cf43f280bb0fce1bf44188f2d002e040c3418685238628145048cf11506235c6a788b900ea301c1cd82b300de05aca9a81070281005e0008005054e370c3e48a8e80270004005800900220dfc049801501c6005c17b800701960502008c0070022026c002800101c60024153800b0c6a001c008813f0206470c5058c7900320bdc5048a8311760e6c00d838906d20c8c0e98007027e006c0258923220e06f41c6801305c610e407984188037248c003878f05d6329468a8049036a042c764887c8023001400080190016038c00482a7070a006c00882f680370014000838500320024153800b0c6a162c07180071e5a244419183f5180a4fcc02c867b1d8e29f417e82fb2072209c4128cf109ee4034206401980020014003841b0032061c1c481d3000a000405d8007083600640c388310fca0384603892302d2012c0018c050dfa002c00482a7071a011c079821f0b961f4c5324019800202ec0018c0500120a9c0058007070a00ac79682f6802f000400282a7070a00461a98d8918ed003608191c2801700340058140801f0fd4603841524862b72006c00d0016001c0758152801b002c0a080050002002c1bf8009012605b415383850c7a08f453e8cf1150628ac00a832304fe301407180071136032c17b810304720da4333881d07121da4073803b01ad002e000800b001a058c1348007027e0034024868912461e3c175810b037e21fc43e80891d9206d442b400d8d12248c0de85e52b3e1b642c28089031e0ba4883400b800200340b18269000a0004005800d00920024081838501c60a9c003878f05d6033405682591d1a0fd40f794e4801b001400080f90012002c08182f7070a038c1538007113600341c481790ef6199c1918831001e4b44108875e801f001c41881790f4a1f8c3ee8507203a20040c780d926ee0412006c00500020e1400482a7001605b420d8c05000e090406680ad1d1a0c8c0728a7d180e33c4627900d15da26c4096400b8002002c0b18269000a00040b68c0500120a9c1c2863d000e3cb411e8a7d19e24034191800b150e3c9487581c1147e129c44d878d09661cf412080e50efe301c0768e21189e07bc33b881d0826) (q (ReplayFast.packedGroup 2 0x301400380030f061bd400482a711360f4c007858b0c6a376446b881d186615cc086400f801a002c00380030f061bd418f8140801b001c006800310721e0c2b981fd11790036002800100160dfc0048093002a0a9c1c2863d116a29f46788c05001a001c0018783001609fc004889b0dea003c36982ab2182) (ReplayFast.packedGroup 0 0xe000c37a8783001a07a400080050016))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1.H1 := by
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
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
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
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
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z539 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z571 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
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
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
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
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z966 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1008 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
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
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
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
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1164 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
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
  have Z1401 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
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
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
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
  have Z1747 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1844 := (m.upC 35 1 [39, 51, 3] (by decide))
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
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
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
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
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
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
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
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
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
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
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
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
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
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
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
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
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
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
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
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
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
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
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
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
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
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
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
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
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
  intro h27 h28 h44 h56 h58 h59 h61 h64 h91 h105 h107 h120 h122 h125
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u92 := (R u28 Z1375 28)
  have u43 := (R u107 Z2170 107)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2458782 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),(R u120 Z2783 120),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z872,Z3703,Z872,Z872⟩,⟨Z1562,Z4135,Z1562,Z1562⟩,Z2275⟩,⟨⟨(R u71 Z310 71),(R u57 Z2926 57),(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R Z1053 u69 69),Z3875,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1730,Z2392⟩,⟨⟨(R u28 Z539 28),Z3293,(R u28 Z539 28),(R u28 Z539 28)⟩,⟨(R u57 Z1235 57),Z3957,(R u57 Z1235 57),(R u57 Z1235 57)⟩,Z1881,(R u121 Z2529 121)⟩,⟨⟨(R u7 Z700 7),Z3479,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨Z1457,Z4035,Z1457,Z1457⟩,Z2048,(R Z2673 u56 56)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z2818,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R u27 Z900 27),Z3760,(R u27 Z900 27),(R u27 Z900 27)⟩,⟨(R Z1611 u64 64),Z4155,(R Z1611 u64 64),(R Z1611 u64 64)⟩,(R (R Z2325 u105 105) u125 125)⟩,⟨⟨(R u1 Z376 1),Z3083,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u70 Z1091 70),Z3900,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1775,Z2422⟩,⟨⟨(R Z579 u92 92),Z3309,(R Z579 u92 92),(R Z579 u92 92)⟩,⟨Z1300,Z3977,Z1300,Z1300⟩,(R u6 Z1915 6),(R Z2567 u58 58)⟩,⟨⟨Z746,Z3550,Z746,Z746⟩,⟨Z1484,Z4055,Z1484,Z1484⟩,(R (R Z2140 u44 44) u58 58),Z2689⟩⟩,⟨⟨⟨Z161,(R u120 Z2841 120),Z161,Z161⟩,⟨Z951,Z3795,Z951,Z951⟩,Z1640,Z2343⟩,⟨⟨Z431,Z3200,Z431,Z431⟩,⟨(R u71 Z1142 71),Z3918,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R Z1823 u44 44),Z2467⟩,⟨⟨Z619,Z3341,Z619,Z619⟩,⟨(R u28 (R u27 Z1379 27) 28),Z3997,(R u28 (R u27 Z1379 27) 28),(R u28 (R u27 Z1379 27) 28)⟩,Z1952,Z2607⟩,⟨⟨Z787,Z3598,Z787,Z787⟩,⟨Z1511,Z4088,Z1511,Z1511⟩,(R u107 Z2203 107),(R Z2722 u61 61)⟩⟩,⟨⟨⟨(R u70 Z275 70),(R u120 Z2894 120),(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z1017,Z3835,Z1017,Z1017⟩,Z1693,Z2368⟩,⟨⟨Z468,Z3243,Z468,Z468⟩,⟨(R u120 Z1196 120),Z3938,(R u120 Z1196 120),(R u120 Z1196 120)⟩,Z1844,Z2488⟩,⟨⟨(R u70 Z661 70),Z3412,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨(R u28 Z1395 28),Z4015,(R u28 Z1395 28),(R u28 Z1395 28)⟩,(R u71 Z1997 71),Z2643⟩,⟨⟨(R u65 Z828 65),Z3653,(R u65 Z828 65),(R u65 Z828 65)⟩,⟨Z1531,Z4107,Z1531,Z1531⟩,(R u107 Z2254 107),(R Z2751 u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2787,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z878,Z3710,Z878,Z878⟩,⟨Z1570,Z4140,Z1570,Z1570⟩,Z2285⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R u121 Z2936 121),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1057,Z3879,Z1057,Z1057⟩,Z1741,(R u107 Z2409 107)⟩,⟨⟨Z557,Z3297,Z557,Z557⟩,⟨(R u121 Z1260 121),Z3963,(R u121 Z1260 121),(R u121 Z1260 121)⟩,Z1889,Z2541⟩,⟨⟨(R u71 Z714 71),Z3488,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1465,Z4040,Z1465,Z1465⟩,Z2059,Z2677⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z2823,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z911,Z3776,Z911,Z911⟩,⟨Z1621,Z4160,Z1621,Z1621⟩,Z2329⟩,⟨⟨(R u65 Z396 65),(R (R Z3100 u92 92) u122 122),(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u70 Z1099 70),Z3904,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R u107 Z1783 107),Z2432⟩,⟨⟨Z590,Z3318,Z590,Z590⟩,⟨(R (R Z1317 u92 92) u122 122),Z3981,(R (R Z1317 u92 92) u122 122),(R (R Z1317 u92 92) u122 122)⟩,(R u6 Z1924 6),Z2577⟩,⟨⟨Z758,Z3572,Z758,Z758⟩,⟨Z1488,Z4060,Z1488,Z1488⟩,Z2154,Z2693⟩⟩,⟨⟨⟨Z189,Z2846,Z189,Z189⟩,⟨Z981,Z3806,Z981,Z981⟩,(R u1 Z1650 1),Z2351⟩,⟨⟨Z442,(R (R Z3207 u122 122) u125 125),Z442,Z442⟩,⟨(R u71 Z1150 71),Z3924,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1827,Z2472⟩,⟨⟨(R Z628 u69 69),Z3372,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨(R u28 (R u27 Z1383 27) 28),Z4001,(R u28 (R u27 Z1383 27) 28),(R u28 (R u27 Z1383 27) 28)⟩,(R u7 Z1967 7),(R Z2619 u59 59)⟩,⟨⟨Z792,Z3615,Z792,Z792⟩,⟨Z1516,Z4093,Z1516,Z1516⟩,(R u107 Z2214 107),Z2729⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R u120 Z2898 120),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R Z1027 u5 5),Z3841,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1701,Z2374⟩,⟨⟨Z474,Z3247,Z474,Z474⟩,⟨(R u120 Z1204 120),Z3943,(R u120 Z1204 120),(R u120 Z1204 120)⟩,Z1849,(R u57 Z2497 57)⟩,⟨⟨(R u70 Z670 70),Z3422,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1434,Z4020,Z1434,Z1434⟩,(R u71 Z2003 71),Z2647⟩,⟨⟨(R u65 Z835 65),Z3663,(R u65 Z835 65),(R u65 Z835 65)⟩,⟨(R u27 Z1535 27),Z4112,(R u27 Z1535 27),(R u27 Z1535 27)⟩,(R u107 Z2258 107),Z2759⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u120 Z2792 120),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z886,Z3735,Z886,Z886⟩,⟨(R Z1582 u91 91),Z4145,(R Z1582 u91 91),(R Z1582 u91 91)⟩,(R Z2300 u61 61)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R u121 Z3026 121),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u6 Z1069 6),Z3883,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1745,(R u107 Z2413 107)⟩,⟨⟨Z566,(R u120 Z3301 120),Z566,Z566⟩,⟨(R u28 Z1272 28),Z3967,(R u28 Z1272 28),(R u28 Z1272 28)⟩,(R Z1900 u69 69),Z2551⟩,⟨⟨(R u71 Z723 71),Z3500,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨(R Z1476 u125 125),Z4045,(R Z1476 u125 125),(R Z1476 u125 125)⟩,(R u57 Z2081 57),Z2681⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R u120 Z2833 120),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z925,Z3783,Z925,Z925⟩,⟨Z1628,Z4167,Z1628,Z1628⟩,Z2333⟩,⟨⟨(R u65 Z408 65),Z3158,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨Z1105,Z3908,Z1105,Z1105⟩,Z1795,(R (R Z2458 u44 44) u64 64)⟩,⟨⟨(R Z602 u5 5),Z3323,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨(R (R Z1321 u92 92) u122 122),Z3987,(R (R Z1321 u92 92) u122 122),(R (R Z1321 u92 92) u122 122)⟩,(R u70 Z1940 70),Z2586⟩,⟨⟨Z771,Z3581,Z771,Z771⟩,⟨Z1496,Z4078,Z1496,Z1496⟩,(R (R Z2164 u105 105) u122 122),Z2703⟩⟩,⟨⟨⟨(R u6 Z257 6),Z2858,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R Z999 u92 92),Z3813,(R Z999 u92 92),(R Z999 u92 92)⟩,Z1661,Z2359⟩,⟨⟨Z451,Z3211,Z451,Z451⟩,⟨(R u71 Z1156 71),Z3928,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1832,Z2477⟩,⟨⟨(R u6 Z638 6),Z3378,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨(R u28 Z1387 28),Z4005,(R u28 Z1387 28),(R u28 Z1387 28)⟩,(R u7 Z1974 7),Z2629⟩,⟨⟨(R u1 Z802 1),Z3623,(R u1 Z802 1),(R u1 Z802 1)⟩,⟨Z1520,Z4097,Z1520,Z1520⟩,(R u107 (R Z2218 u105 105) 107),Z2736⟩⟩,⟨⟨⟨(R u7 Z295 7),(R u120 Z2903 120),(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1035,Z3860,Z1035,Z1035⟩,Z1710,Z2379⟩,⟨⟨(R u107 Z504 107),Z3257,(R u107 Z504 107),(R u107 Z504 107)⟩,⟨(R u57 (R u27 Z1220 27) 57),Z3947,(R u57 (R u27 Z1220 27) 57),(R u57 (R u27 Z1220 27) 57)⟩,Z1860,(R u57 Z2505 57)⟩,⟨⟨(R u70 Z677 70),Z3441,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1449,Z4025,Z1449,Z1449⟩,Z2016,Z2655⟩,⟨⟨Z849,Z3689,Z849,Z849⟩,⟨Z1544,Z4117,Z1544,Z1544⟩,Z2262,Z2770⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z2797,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z895,Z3756,Z895,Z895⟩,⟨(R Z1586 u91 91),Z4150,(R Z1586 u91 91),(R Z1586 u91 91)⟩,Z2306⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R u121 (R u107 Z3037 107) 121),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u6 Z1077 6),Z3895,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1752,Z2418⟩,⟨⟨Z575,(R u120 Z3305 120),Z575,Z575⟩,⟨(R u28 Z1280 28),Z3973,(R u28 Z1280 28),(R u28 Z1280 28)⟩,Z1905,(R Z2562 u58 58)⟩,⟨⟨(R u71 Z730 71),Z3524,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨(R Z1480 u125 125),Z4050,(R Z1480 u125 125),(R Z1480 u125 125)⟩,Z2122,(R u120 Z2685 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R u120 Z2837 120),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z945 u91 91),Z3789,(R Z945 u91 91),(R Z945 u91 91)⟩,(R Z1636 u92 92),Z2339⟩,⟨⟨Z424,(R (R (R Z3181 u58 58) u61 61) u64 64),Z424,Z424⟩,⟨(R u7 Z1126 7),Z3914,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1805,Z2462⟩,⟨⟨Z612,Z3333,Z612,Z612⟩,⟨(R (R u27 Z1348 27) u59 59),Z3991,(R (R u27 Z1348 27) u59 59),(R (R u27 Z1348 27) u59 59)⟩,(R u70 Z1947 70),(R Z2592 u122 122)⟩,⟨⟨Z778,Z3593,Z778,Z778⟩,⟨Z1502,Z4083,Z1502,Z1502⟩,(R (R Z2168 u105 105) u122 122),Z2710⟩⟩,⟨⟨⟨(R u70 Z271 70),(R u120 Z2890 120),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R Z1003 u92 92),Z3823,(R Z1003 u92 92),(R Z1003 u92 92)⟩,(R u65 Z1679 65),Z2363⟩,⟨⟨Z459,(R (R (R Z3234 u59 59) u61 61) u64 64),Z459,Z459⟩,⟨(R Z1186 u56 56),Z3934,(R Z1186 u56 56),(R Z1186 u56 56)⟩,Z1838,Z2484⟩,⟨⟨(R u6 Z647 6),Z3385,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨(R u28 Z1391 28),Z4011,(R u28 Z1391 28),(R u28 Z1391 28)⟩,(R u71 Z1988 71),Z2639⟩,⟨⟨Z814,Z3642,Z814,Z814⟩,⟨Z1526,Z4102,Z1526,Z1526⟩,(R u107 Z2250 107),Z2745⟩⟩,⟨⟨⟨(R u71 Z302 71),(R u120 Z2908 120),(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1043,Z3866,Z1043,Z1043⟩,Z1722,Z2384⟩,⟨⟨Z527,(R Z3261 u125 125),Z527,Z527⟩,⟨(R u57 (R u27 Z1229 27) 57),Z3953,(R u57 (R u27 Z1229 27) 57),(R u57 (R u27 Z1229 27) 57)⟩,(R Z1874 u5 5),(R u121 Z2522 121)⟩,⟨⟨(R u7 Z688 7),Z3469,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨(R Z1453 u61 61),Z4030,(R Z1453 u61 61),(R Z1453 u61 61)⟩,Z2038,Z2662⟩,⟨⟨Z860,Z3696,Z860,Z860⟩,⟨Z1549,Z4122,Z1549,Z1549⟩,Z2266,(R Z2779 u56 56)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z2784,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z873,Z3706,Z873,Z873⟩,⟨Z1563,Z4137,Z1563,Z1563⟩,Z2276⟩,⟨⟨(R u71 Z311 71),(R u57 Z2927 57),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R Z1054 u69 69),Z3876,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1731,Z2396⟩,⟨⟨(R Z549 u44 44),Z3294,(R Z549 u44 44),(R Z549 u44 44)⟩,⟨(R u121 Z1249 121),Z3958,(R u121 Z1249 121),(R u121 Z1249 121)⟩,Z1883,(R u121 Z2531 121)⟩,⟨⟨(R u7 Z701 7),Z3481,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨Z1459,Z4036,Z1459,Z1459⟩,(R u120 Z2049 120),(R u120 Z2674 120)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z2819,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z902,Z3762,Z902,Z902⟩,⟨Z1615,Z4156,Z1615,Z1615⟩,(R Z2326 u125 125)⟩,⟨⟨(R u1 Z377 1),Z3086,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u70 Z1093 70),Z3901,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R u107 Z1777 107),Z2424⟩,⟨⟨Z580,(R u120 Z3310 120),Z580,Z580⟩,⟨Z1301,Z3978,Z1301,Z1301⟩,(R u6 Z1918 6),Z2570⟩,⟨⟨Z749,Z3564,Z749,Z749⟩,⟨Z1485,Z4056,Z1485,Z1485⟩,(R (R Z2141 u44 44) u58 58),(R u120 Z2690 120)⟩⟩,⟨⟨⟨Z162,Z2843,Z162,Z162⟩,⟨(R u28 Z966 28),Z3801,(R u28 Z966 28),(R u28 Z966 28)⟩,(R u1 Z1644 1),Z2345⟩,⟨⟨Z434,Z3204,Z434,Z434⟩,⟨(R u71 Z1144 71),Z3921,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R Z1824 u44 44),Z2468⟩,⟨⟨Z622,Z3351,Z622,Z622⟩,⟨(R u28 (R u27 Z1380 27) 28),Z3998,(R u28 (R u27 Z1380 27) 28),(R u28 (R u27 Z1380 27) 28)⟩,Z1958,(R Z2615 u59 59)⟩,⟨⟨Z789,Z3602,Z789,Z789⟩,⟨Z1512,Z4089,Z1512,Z1512⟩,(R u107 Z2204 107),(R Z2725 u61 61)⟩⟩,⟨⟨⟨(R u70 Z277 70),(R u120 Z2895 120),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1019,Z3837,Z1019,Z1019⟩,Z1695,Z2369⟩,⟨⟨Z469,Z3244,Z469,Z469⟩,⟨(R u120 Z1198 120),Z3940,(R u120 Z1198 120),(R u120 Z1198 120)⟩,Z1846,(R u57 Z2490 57)⟩,⟨⟨(R u70 Z664 70),Z3413,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨(R u28 Z1401 28),Z4016,(R u28 Z1401 28),(R u28 Z1401 28)⟩,(R u71 Z1999 71),Z2644⟩,⟨⟨(R u65 Z830 65),Z3656,(R u65 Z830 65),(R u65 Z830 65)⟩,⟨Z1532,Z4108,Z1532,Z1532⟩,(R u107 Z2255 107),(R Z2752 u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2788,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z880,Z3712,Z880,Z880⟩,⟨Z1575,Z4141,Z1575,Z1575⟩,Z2294⟩,⟨⟨Z315,(R u121 Z2938 121),Z315,Z315⟩,⟨(R u6 Z1063 6),Z3880,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1742,Z2410⟩,⟨⟨Z560,(R u120 Z3298 120),Z560,Z560⟩,⟨(R u121 Z1261 121),Z3964,(R u121 Z1261 121),(R u121 Z1261 121)⟩,Z1890,Z2544⟩,⟨⟨(R u71 Z717 71),Z3489,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨Z1466,Z4041,Z1466,Z1466⟩,(R u57 Z2070 57),(R u120 Z2678 120)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z2824,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R u27 Z913 27),Z3778,(R u27 Z913 27),(R u27 Z913 27)⟩,⟨Z1622,Z4161,Z1622,Z1622⟩,Z2330⟩,⟨⟨(R u65 Z399 65),(R (R Z3101 u92 92) u122 122),(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u70 Z1100 70),Z3905,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1784,Z2435⟩,⟨⟨Z596,Z3319,Z596,Z596⟩,⟨(R (R Z1318 u92 92) u122 122),Z3982,(R (R Z1318 u92 92) u122 122),(R (R Z1318 u92 92) u122 122)⟩,(R u6 Z1925 6),Z2579⟩,⟨⟨Z760,Z3574,Z760,Z760⟩,⟨Z1490,Z4061,Z1490,Z1490⟩,Z2156,Z2697⟩⟩,⟨⟨⟨Z190,Z2847,Z190,Z190⟩,⟨Z990,Z3809,Z990,Z990⟩,(R u1 Z1655 1),Z2356⟩,⟨⟨Z443,(R Z3208 u125 125),Z443,Z443⟩,⟨(R u71 Z1152 71),Z3925,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1828,Z2473⟩,⟨⟨(R Z630 u69 69),Z3373,(R Z630 u69 69),(R Z630 u69 69)⟩,⟨(R u28 (R u27 Z1384 27) 28),Z4002,(R u28 (R u27 Z1384 27) 28),(R u28 (R u27 Z1384 27) 28)⟩,(R u7 Z1968 7),(R Z2620 u59 59)⟩,⟨⟨(R u1 Z795 1),Z3619,(R u1 Z795 1),(R u1 Z795 1)⟩,⟨Z1517,Z4094,Z1517,Z1517⟩,(R u107 Z2215 107),Z2730⟩⟩,⟨⟨⟨(R u7 Z285 7),(R u120 Z2899 120),(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R Z1028 u5 5),Z3854,(R Z1028 u5 5),(R Z1028 u5 5)⟩,Z1704,Z2376⟩,⟨⟨(R u27 Z480 27),Z3254,(R u27 Z480 27),(R u27 Z480 27)⟩,⟨(R u120 Z1207 120),Z3944,(R u120 Z1207 120),(R u120 Z1207 120)⟩,Z1850,(R u57 Z2499 57)⟩,⟨⟨(R u70 Z673 70),Z3424,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1436,Z4021,Z1436,Z1436⟩,(R u71 Z2004 71),Z2649⟩,⟨⟨(R u65 Z837 65),Z3665,(R u65 Z837 65),(R u65 Z837 65)⟩,⟨Z1538,Z4114,Z1538,Z1538⟩,(R u107 Z2259 107),Z2760⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u120 Z2793 120),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z889,Z3737,Z889,Z889⟩,⟨(R Z1583 u91 91),Z4146,(R Z1583 u91 91),(R Z1583 u91 91)⟩,(R Z2301 u61 61)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R u121 Z3027 121),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u6 Z1073 6),Z3884,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1746,(R u107 Z2414 107)⟩,⟨⟨Z568,Z3302,Z568,Z568⟩,⟨Z1274,Z3968,Z1274,Z1274⟩,(R Z1901 u69 69),Z2553⟩,⟨⟨(R u71 Z726 71),Z3517,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨(R Z1477 u125 125),Z4046,(R Z1477 u125 125),(R Z1477 u125 125)⟩,(R u57 Z2083 57),Z2682⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u120 Z2834 120),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z928,Z3784,Z928,Z928⟩,Z1629,Z2334⟩,⟨⟨(R u65 Z411 65),Z3178,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨Z1110,Z3911,Z1110,Z1110⟩,Z1799,(R Z2459 u64 64)⟩,⟨⟨Z607,Z3327,Z607,Z607⟩,⟨(R u28 (R u27 Z1327 27) 28),Z3988,(R u28 (R u27 Z1327 27) 28),(R u28 (R u27 Z1327 27) 28)⟩,(R u70 Z1941 70),(R Z2588 u122 122)⟩,⟨⟨Z772,Z3582,Z772,Z772⟩,⟨Z1497,Z4079,Z1497,Z1497⟩,(R Z2165 u105 105),Z2704⟩⟩,⟨⟨⟨(R u6 Z261 6),(R u120 Z2886 120),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z1000,Z3816,Z1000,Z1000⟩,(R u65 Z1670 65),Z2360⟩,⟨⟨Z453,Z3231,Z453,Z453⟩,⟨Z1158,Z3929,Z1158,Z1158⟩,Z1833,Z2479⟩,⟨⟨(R u6 Z641 6),Z3380,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨(R u28 Z1388 28),Z4006,(R u28 Z1388 28),(R u28 Z1388 28)⟩,(R u7 Z1976 7),Z2632⟩,⟨⟨(R u1 Z804 1),Z3625,(R u1 Z804 1),(R u1 Z804 1)⟩,⟨Z1522,Z4099,Z1522,Z1522⟩,(R u107 (R Z2219 u105 105) 107),Z2738⟩⟩,⟨⟨⟨(R u7 Z296 7),(R u120 Z2904 120),(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1037,Z3861,Z1037,Z1037⟩,Z1716,Z2380⟩,⟨⟨(R u107 Z507 107),(R Z3258 u125 125),(R u107 Z507 107),(R u107 Z507 107)⟩,⟨(R u57 Z1223 57),Z3948,(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1864,(R u57 Z2506 57)⟩,⟨⟨(R u70 Z679 70),Z3443,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨(R Z1450 u61 61),Z4026,(R Z1450 u61 61),(R Z1450 u61 61)⟩,Z2022,Z2656⟩,⟨⟨Z854,Z3690,Z854,Z854⟩,⟨(R u27 Z1545 27),Z4118,(R u27 Z1545 27),(R u27 Z1545 27)⟩,Z2263,Z2771⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z2804,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z896,Z3757,Z896,Z896⟩,⟨Z1587,Z4151,Z1587,Z1587⟩,Z2311⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R u121 (R u107 Z3039 107) 121),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1079,Z3896,Z1079,Z1079⟩,(R Z1768 u43 43),(R u107 Z2419 107)⟩,⟨⟨(R Z576 u92 92),Z3306,(R Z576 u92 92),(R Z576 u92 92)⟩,⟨(R u28 Z1283 28),Z3974,(R u28 Z1283 28),(R u28 Z1283 28)⟩,(R u6 Z1909 6),(R Z2563 u58 58)⟩,⟨⟨(R u71 Z732 71),Z3534,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨Z1481,Z4051,Z1481,Z1481⟩,Z2124,(R u120 Z2686 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R u120 Z2838 120),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z948 u91 91),Z3791,(R Z948 u91 91),(R Z948 u91 91)⟩,Z1637,Z2340⟩,⟨⟨Z425,(R (R Z3183 u58 58) u61 61),Z425,Z425⟩,⟨(R u7 Z1127 7),Z3915,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1806,Z2463⟩,⟨⟨Z613,Z3335,Z613,Z613⟩,⟨(R u28 (R u27 Z1376 27) 28),Z3992,(R u28 (R u27 Z1376 27) 28),(R u28 (R u27 Z1376 27) 28)⟩,(R u70 Z1949 70),(R Z2593 u122 122)⟩,⟨⟨Z781,Z3594,Z781,Z781⟩,⟨Z1508,Z4084,Z1508,Z1508⟩,(R Z2169 u122 122),Z2712⟩⟩,⟨⟨⟨(R u70 Z272 70),(R u120 Z2891 120),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z1004,Z3824,Z1004,Z1004⟩,(R u65 Z1682 65),Z2365⟩,⟨⟨Z460,(R (R Z3235 u61 61) u64 64),Z460,Z460⟩,⟨Z1191,Z3935,Z1191,Z1191⟩,Z1839,Z2485⟩,⟨⟨(R u6 Z650 6),Z3386,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨(R u28 Z1392 28),Z4012,(R u28 Z1392 28),(R u28 Z1392 28)⟩,(R u71 Z1991 71),Z2640⟩,⟨⟨(R u65 Z821 65),Z3644,(R u65 Z821 65),(R u65 Z821 65)⟩,⟨Z1528,Z4104,Z1528,Z1528⟩,(R u107 Z2251 107),(R Z2747 u125 125)⟩⟩,⟨⟨⟨(R u71 Z303 71),(R u120 Z2909 120),(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1045,Z3868,Z1045,Z1045⟩,Z1724,Z2385⟩,⟨⟨(R u28 Z530 28),(R Z3263 u125 125),(R u28 Z530 28),(R u28 Z530 28)⟩,⟨(R u57 (R u27 Z1231 27) 57),Z3954,(R u57 (R u27 Z1231 27) 57),(R u57 (R u27 Z1231 27) 57)⟩,(R Z1875 u5 5),(R u121 Z2523 121)⟩,⟨⟨(R u7 Z691 7),Z3470,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨(R Z1454 u61 61),Z4031,(R Z1454 u61 61),(R Z1454 u61 61)⟩,(R u120 Z2040 120),Z2663⟩,⟨⟨Z863,Z3697,Z863,Z863⟩,⟨Z1550,Z4132,Z1550,Z1550⟩,Z2267,(R u120 Z2780 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z2785,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z875,Z3707,Z875,Z875⟩,⟨Z1564,Z4138,Z1564,Z1564⟩,Z2281⟩,⟨⟨(R u71 Z312 71),(R u57 Z2928 57),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R Z1055 u69 69),Z3877,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1733,Z2398⟩,⟨⟨Z554,(R u120 Z3295 120),Z554,Z554⟩,⟨(R u121 Z1251 121),Z3961,(R u121 Z1251 121),(R u121 Z1251 121)⟩,Z1884,(R u121 Z2532 121)⟩,⟨⟨(R u7 Z704 7),Z3483,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨Z1460,Z4037,Z1460,Z1460⟩,(R u120 Z2051 120),Z2675⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z2820,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z905,Z3763,Z905,Z905⟩,⟨Z1616,Z4157,Z1616,Z1616⟩,(R (R Z2327 u105 105) u125 125)⟩,⟨⟨(R u1 Z385 1),Z3095,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u70 Z1095 70),Z3902,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1778,(R u107 Z2425 107)⟩,⟨⟨Z583,Z3313,Z583,Z583⟩,⟨Z1303,Z3979,Z1303,Z1303⟩,(R u6 Z1921 6),Z2571⟩,⟨⟨Z752,Z3566,Z752,Z752⟩,⟨Z1486,Z4057,Z1486,Z1486⟩,(R Z2142 u58 58),(R u120 Z2691 120)⟩⟩,⟨⟨⟨Z187,Z2844,Z187,Z187⟩,⟨Z978,Z3803,Z978,Z978⟩,(R u1 Z1647 1),Z2346⟩,⟨⟨Z437,(R (R Z3205 u122 122) u125 125),Z437,Z437⟩,⟨(R u71 Z1146 71),Z3922,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R Z1825 u44 44),Z2470⟩,⟨⟨Z625,Z3352,Z625,Z625⟩,⟨(R u28 (R u27 Z1381 27) 28),Z3999,(R u28 (R u27 Z1381 27) 28),(R u28 (R u27 Z1381 27) 28)⟩,(R u7 Z1962 7),(R Z2616 u59 59)⟩,⟨⟨Z790,Z3603,Z790,Z790⟩,⟨Z1513,Z4090,Z1513,Z1513⟩,(R u107 Z2206 107),(R Z2726 u61 61)⟩⟩,⟨⟨⟨(R u70 Z278 70),(R u120 Z2896 120),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1022,Z3839,Z1022,Z1022⟩,Z1696,Z2371⟩,⟨⟨Z472,Z3245,Z472,Z472⟩,⟨Z1200,Z3941,Z1200,Z1200⟩,Z1847,(R u57 Z2493 57)⟩,⟨⟨(R u70 Z667 70),Z3415,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1428,Z4018,Z1428,Z1428⟩,(R u71 Z2000 71),Z2645⟩,⟨⟨(R u65 Z832 65),Z3658,(R u65 Z832 65),(R u65 Z832 65)⟩,⟨Z1533,Z4110,Z1533,Z1533⟩,(R u107 Z2256 107),Z2753⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u120 Z2790 120),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z882,Z3713,Z882,Z882⟩,⟨Z1576,Z4142,Z1576,Z1576⟩,(R Z2297 u61 61)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R u121 Z2943 121),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u6 Z1065 6),Z3881,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1743,Z2411⟩,⟨⟨Z562,(R u120 Z3299 120),Z562,Z562⟩,⟨(R Z1263 u91 91),Z3965,(R Z1263 u91 91),(R Z1263 u91 91)⟩,Z1892,Z2547⟩,⟨⟨(R u71 Z720 71),Z3491,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1468,Z4042,Z1468,Z1468⟩,(R u57 Z2072 57),(R u120 Z2679 120)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R Z2829 u56 56),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R u27 Z916 27),Z3780,(R u27 Z916 27),(R u27 Z916 27)⟩,⟨Z1623,Z4165,Z1623,Z1623⟩,Z2331⟩,⟨⟨(R u65 Z402 65),(R (R Z3102 u92 92) u122 122),(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u70 Z1102 70),Z3906,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R u107 Z1786 107),Z2437⟩,⟨⟨Z599,Z3320,Z599,Z599⟩,⟨(R (R Z1319 u92 92) u122 122),Z3983,(R (R Z1319 u92 92) u122 122),(R (R Z1319 u92 92) u122 122)⟩,(R u70 Z1935 70),Z2580⟩,⟨⟨Z768,Z3575,Z768,Z768⟩,⟨Z1491,Z4062,Z1491,Z1491⟩,Z2158,Z2700⟩⟩,⟨⟨⟨(R u6 Z255 6),Z2849,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z993,Z3810,Z993,Z993⟩,(R u1 Z1658 1),Z2357⟩,⟨⟨Z448,(R (R Z3209 u122 122) u125 125),Z448,Z448⟩,⟨(R u71 Z1153 71),Z3926,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1829,Z2474⟩,⟨⟨Z633,Z3375,Z633,Z633⟩,⟨(R u28 (R u27 Z1385 27) 28),Z4003,(R u28 (R u27 Z1385 27) 28),(R u28 (R u27 Z1385 27) 28)⟩,(R u7 Z1971 7),Z2623⟩,⟨⟨(R u1 Z798 1),Z3620,(R u1 Z798 1),(R u1 Z798 1)⟩,⟨Z1518,Z4095,Z1518,Z1518⟩,(R u107 Z2216 107),Z2732⟩⟩,⟨⟨⟨(R u7 Z286 7),(R u120 Z2900 120),(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1032,Z3858,Z1032,Z1032⟩,Z1705,Z2377⟩,⟨⟨(R Z496 u43 43),Z3255,(R Z496 u43 43),(R Z496 u43 43)⟩,⟨Z1210,Z3945,Z1210,Z1210⟩,Z1851,(R u57 Z2502 57)⟩,⟨⟨(R u70 Z674 70),Z3425,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1439,Z4023,Z1439,Z1439⟩,Z2005,Z2650⟩,⟨⟨Z840,Z3666,Z840,Z840⟩,⟨(R u27 Z1541 27),Z4115,(R u27 Z1541 27),(R u27 Z1541 27)⟩,Z2260,Z2761⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u120 Z2794 120),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z892,Z3739,Z892,Z892⟩,⟨Z1584,Z4147,Z1584,Z1584⟩,(R Z2302 u61 61)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R u121 (R u107 Z3028 107) 121),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u6 Z1074 6),Z3885,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1747,(R u107 Z2415 107)⟩,⟨⟨Z571,Z3303,Z571,Z571⟩,⟨Z1275,Z3969,Z1275,Z1275⟩,(R Z1902 u69 69),Z2554⟩,⟨⟨(R u71 Z727 71),Z3519,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨(R Z1478 u125 125),Z4047,(R Z1478 u125 125),(R Z1478 u125 125)⟩,(R Z2086 u43 43),Z2683⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R u120 Z2835 120),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z931,Z3786,Z931,Z931⟩,(R Z1634 u92 92),Z2335⟩,⟨⟨(R Z417 u105 105),(R (R (R Z3179 u58 58) u61 61) u64 64),(R Z417 u105 105),(R Z417 u105 105)⟩,⟨(R u7 Z1122 7),Z3912,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1800,(R (R Z2460 u44 44) u64 64)⟩,⟨⟨Z609,Z3328,Z609,Z609⟩,⟨(R u28 (R u27 Z1330 27) 28),Z3989,(R u28 (R u27 Z1330 27) 28),(R u28 (R u27 Z1330 27) 28)⟩,(R u70 Z1944 70),(R Z2589 u122 122)⟩,⟨⟨Z775,Z3589,Z775,Z775⟩,⟨Z1499,Z4081,Z1499,Z1499⟩,(R (R Z2166 u105 105) u122 122),Z2706⟩⟩,⟨⟨⟨(R u6 Z262 6),(R u120 Z2887 120),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R Z1001 u92 92),Z3817,(R Z1001 u92 92),(R Z1001 u92 92)⟩,(R u65 Z1673 65),Z2361⟩,⟨⟨Z454,(R (R (R Z3232 u59 59) u61 61) u64 64),Z454,Z454⟩,⟨Z1163,Z3930,Z1163,Z1163⟩,Z1836,Z2482⟩,⟨⟨(R u6 Z642 6),Z3382,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨(R u28 Z1389 28),Z4009,(R u28 Z1389 28),(R u28 Z1389 28)⟩,(R u7 Z1977 7),Z2633⟩,⟨⟨(R u1 Z809 1),Z3633,(R u1 Z809 1),(R u1 Z809 1)⟩,⟨Z1523,Z4100,Z1523,Z1523⟩,(R u107 (R Z2220 u105 105) 107),Z2739⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),(R u120 Z2906 120),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1039,Z3862,Z1039,Z1039⟩,Z1720,Z2381⟩,⟨⟨(R u107 Z513 107),(R Z3259 u125 125),(R u107 Z513 107),(R u107 Z513 107)⟩,⟨(R u57 Z1225 57),Z3951,(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1866,(R u121 Z2516 121)⟩,⟨⟨Z682,Z3445,Z682,Z682⟩,⟨(R Z1451 u61 61),Z4027,(R Z1451 u61 61),(R Z1451 u61 61)⟩,(R Z2034 u56 56),Z2657⟩,⟨⟨Z856,Z3691,Z856,Z856⟩,⟨(R u27 Z1546 27),Z4120,(R u27 Z1546 27),(R u27 Z1546 27)⟩,Z2264,(R Z2776 u56 56)⟩⟩⟩,⟨⟨⟨⟨Z35,Z2806,Z35,Z35⟩,⟨Z897,Z3758,Z897,Z897⟩,⟨Z1590,Z4152,Z1590,Z1590⟩,Z2317⟩,⟨⟨Z368,Z3052,Z368,Z368⟩,⟨(R u70 Z1086 70),Z3897,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R Z1772 u43 43),(R u107 Z2420 107)⟩,⟨⟨(R Z577 u92 92),(R u120 Z3307 120),(R Z577 u92 92),(R Z577 u92 92)⟩,⟨Z1286,Z3975,Z1286,Z1286⟩,(R u6 Z1912 6),(R Z2565 u58 58)⟩,⟨⟨Z735,Z3545,Z735,Z735⟩,⟨Z1482,Z4052,Z1482,Z1482⟩,Z2126,Z2687⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R u120 Z2839 120),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z949 u91 91),Z3792,(R Z949 u91 91),(R Z949 u91 91)⟩,(R Z1638 u92 92),Z2341⟩,⟨⟨Z427,(R (R Z3184 u58 58) u64 64),Z427,Z427⟩,⟨(R u7 Z1130 7),Z3916,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1811,Z2464⟩,⟨⟨Z616,Z3337,Z616,Z616⟩,⟨(R u28 (R u27 Z1377 27) 28),Z3993,(R u28 (R u27 Z1377 27) 28),(R u28 (R u27 Z1377 27) 28)⟩,(R u70 Z1950 70),Z2594⟩,⟨⟨Z784,Z3595,Z784,Z784⟩,⟨Z1509,Z4085,Z1509,Z1509⟩,(R u107 Z2201 107),Z2713⟩⟩,⟨⟨⟨(R u70 Z273 70),(R u120 Z2892 120),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z1008,Z3830,Z1008,Z1008⟩,(R u65 Z1685 65),Z2366⟩,⟨⟨Z463,(R (R Z3236 u59 59) u64 64),Z463,Z463⟩,⟨(R u120 Z1193 120),Z3936,(R u120 Z1193 120),(R u120 Z1193 120)⟩,Z1841,Z2486⟩,⟨⟨(R u6 Z651 6),Z3388,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨(R u28 Z1393 28),Z4013,(R u28 Z1393 28),(R u28 Z1393 28)⟩,(R u71 Z1993 71),Z2641⟩,⟨⟨(R u65 Z824 65),Z3645,(R u65 Z824 65),(R u65 Z824 65)⟩,⟨Z1529,Z4105,Z1529,Z1529⟩,(R u107 Z2252 107),(R Z2748 u125 125)⟩⟩,⟨⟨⟨(R u71 Z308 71),(R u120 Z2910 120),(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1048,Z3873,Z1048,Z1048⟩,Z1725,Z2386⟩,⟨⟨(R u28 Z533 28),Z3291,(R u28 Z533 28),(R u28 Z533 28)⟩,⟨(R u57 (R u27 Z1232 27) 57),Z3955,(R u57 (R u27 Z1232 27) 57),(R u57 (R u27 Z1232 27) 57)⟩,(R Z1876 u5 5),(R u121 Z2525 121)⟩,⟨⟨(R u7 Z694 7),Z3472,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨Z1455,Z4032,Z1455,Z1455⟩,(R u120 Z2043 120),Z2667⟩,⟨⟨Z866,Z3699,Z866,Z866⟩,⟨(R u27 Z1552 27),Z4133,(R u27 Z1552 27),(R u27 Z1552 27)⟩,Z2268,(R u120 Z2781 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2786,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z876,Z3708,Z876,Z876⟩,⟨Z1569,Z4139,Z1569,Z1569⟩,Z2283⟩,⟨⟨(R u71 Z313 71),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R Z1056 u69 69),Z3878,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1736,(R Z2404 u43 43)⟩,⟨⟨Z555,Z3296,Z555,Z555⟩,⟨(R u121 Z1252 121),Z3962,(R u121 Z1252 121),(R u121 Z1252 121)⟩,Z1886,Z2537⟩,⟨⟨(R u7 Z706 7),Z3486,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨Z1462,Z4039,Z1462,Z1462⟩,(R u120 Z2054 120),Z2676⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z2821,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R u27 Z907 27),Z3775,(R u27 Z907 27),(R u27 Z907 27)⟩,⟨Z1617,Z4159,Z1617,Z1617⟩,(R (R Z2328 u105 105) u125 125)⟩,⟨⟨(R u1 Z386 1),(R Z3099 u122 122),(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u70 Z1097 70),Z3903,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R u107 Z1780 107),(R u107 Z2427 107)⟩,⟨⟨Z586,Z3317,Z586,Z586⟩,⟨Z1312,Z3980,Z1312,Z1312⟩,(R u6 Z1923 6),Z2573⟩,⟨⟨Z755,Z3570,Z755,Z755⟩,⟨Z1487,Z4058,Z1487,Z1487⟩,(R (R Z2143 u44 44) u58 58),(R u120 Z2692 120)⟩⟩,⟨⟨⟨Z188,Z2845,Z188,Z188⟩,⟨Z980,Z3805,Z980,Z980⟩,(R u1 Z1649 1),Z2348⟩,⟨⟨Z440,(R (R Z3206 u122 122) u125 125),Z440,Z440⟩,⟨(R u71 Z1148 71),Z3923,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1826,Z2471⟩,⟨⟨(R Z627 u69 69),Z3353,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨(R u28 (R u27 Z1382 27) 28),Z4000,(R u28 (R u27 Z1382 27) 28),(R u28 (R u27 Z1382 27) 28)⟩,(R u7 Z1965 7),(R Z2618 u59 59)⟩,⟨⟨Z791,Z3613,Z791,Z791⟩,⟨Z1514,Z4091,Z1514,Z1514⟩,(R u107 Z2213 107),Z2727⟩⟩,⟨⟨⟨(R u70 Z279 70),(R u120 Z2897 120),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R Z1025 u5 5),Z3840,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1698,Z2372⟩,⟨⟨Z473,Z3246,Z473,Z473⟩,⟨(R u120 Z1202 120),Z3942,(R u120 Z1202 120),(R u120 Z1202 120)⟩,Z1848,(R u57 Z2496 57)⟩,⟨⟨(R u70 Z668 70),Z3417,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨Z1430,Z4019,Z1430,Z1430⟩,(R u71 Z2002 71),Z2646⟩,⟨⟨(R u65 Z834 65),Z3661,(R u65 Z834 65),(R u65 Z834 65)⟩,⟨Z1534,Z4111,Z1534,Z1534⟩,(R u107 Z2257 107),Z2758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u120 Z2791 120),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z884,Z3733,Z884,Z884⟩,⟨(R Z1581 u91 91),Z4144,(R Z1581 u91 91),(R Z1581 u91 91)⟩,(R Z2299 u61 61)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R (R (R u121 (R Z2945 u105 105) 121) u122 122) u125 125),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u6 Z1067 6),Z3882,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1744,Z2412⟩,⟨⟨Z564,Z3300,Z564,Z564⟩,⟨Z1269,Z3966,Z1269,Z1269⟩,Z1895,Z2548⟩,⟨⟨(R u71 Z721 71),Z3495,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨Z1471,Z4043,Z1471,Z1471⟩,(R u57 Z2074 57),(R u120 Z2680 120)⟩⟩,⟨⟨⟨Z88,(R Z2830 u56 56),Z88,Z88⟩,⟨Z921,Z3782,Z921,Z921⟩,⟨Z1627,Z4166,Z1627,Z1627⟩,Z2332⟩,⟨⟨(R u65 Z405 65),(R (R Z3104 u92 92) u122 122),(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u70 Z1103 70),Z3907,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R u107 Z1789 107),(R (R Z2456 u44 44) u64 64)⟩,⟨⟨(R Z601 u5 5),Z3321,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R Z1320 u122 122),Z3984,(R Z1320 u122 122),(R Z1320 u122 122)⟩,(R u70 Z1938 70),Z2583⟩,⟨⟨Z769,Z3579,Z769,Z769⟩,⟨Z1494,Z4077,Z1494,Z1494⟩,Z2161,Z2701⟩⟩,⟨⟨⟨(R u6 Z256 6),Z2850,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R Z998 u92 92),Z3811,(R Z998 u92 92),(R Z998 u92 92)⟩,(R u1 Z1659 1),Z2358⟩,⟨⟨Z450,(R Z3210 u122 122),Z450,Z450⟩,⟨(R u71 Z1155 71),Z3927,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1830,Z2476⟩,⟨⟨(R u6 Z635 6),Z3376,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨(R u28 Z1386 28),Z4004,(R u28 Z1386 28),(R u28 Z1386 28)⟩,(R u7 Z1973 7),Z2624⟩,⟨⟨(R u1 Z800 1),Z3621,(R u1 Z800 1),(R u1 Z800 1)⟩,⟨Z1519,Z4096,Z1519,Z1519⟩,(R u107 (R Z2217 u105 105) 107),Z2733⟩⟩,⟨⟨⟨(R u7 Z287 7),(R u120 Z2902 120),(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1034,Z3859,Z1034,Z1034⟩,Z1707,Z2378⟩,⟨⟨Z501,Z3256,Z501,Z501⟩,⟨Z1216,Z3946,Z1216,Z1216⟩,Z1852,(R u57 Z2503 57)⟩,⟨⟨(R u70 Z676 70),Z3434,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1445,Z4024,Z1445,Z1445⟩,Z2011,Z2651⟩,⟨⟨Z845,Z3670,Z845,Z845⟩,⟨Z1543,Z4116,Z1543,Z1543⟩,Z2261,Z2762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z2796,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z894,Z3746,Z894,Z894⟩,⟨(R Z1585 u91 91),Z4148,(R Z1585 u91 91),(R Z1585 u91 91)⟩,Z2304⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R u121 Z3036 121),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u6 Z1076 6),Z3886,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1749,Z2416⟩,⟨⟨(R Z574 u92 92),(R u120 Z3304 120),(R Z574 u92 92),(R Z574 u92 92)⟩,⟨Z1277,Z3970,Z1277,Z1277⟩,(R Z1904 u69 69),Z2560⟩,⟨⟨(R u71 Z729 71),Z3521,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨(R Z1479 u125 125),Z4049,(R Z1479 u125 125),(R Z1479 u125 125)⟩,Z2117,(R u120 Z2684 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R u120 Z2836 120),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z937,Z3787,Z937,Z937⟩,(R Z1635 u92 92),Z2336⟩,⟨⟨Z421,(R (R (R Z3180 u58 58) u61 61) u64 64),Z421,Z421⟩,⟨(R u7 Z1124 7),Z3913,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1802,(R (R Z2461 u44 44) u64 64)⟩,⟨⟨Z610,Z3331,Z610,Z610⟩,⟨(R u27 Z1333 27),Z3990,(R u27 Z1333 27),(R u27 Z1333 27)⟩,(R u70 Z1946 70),(R Z2591 u122 122)⟩,⟨⟨Z777,Z3591,Z777,Z777⟩,⟨Z1500,Z4082,Z1500,Z1500⟩,(R (R Z2167 u105 105) u122 122),Z2707⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R u120 Z2888 120),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R Z1002 u92 92),Z3818,(R Z1002 u92 92),(R Z1002 u92 92)⟩,(R u65 Z1676 65),Z2362⟩,⟨⟨Z457,(R (R (R Z3233 u59 59) u61 61) u64 64),Z457,Z457⟩,⟨Z1164,Z3933,Z1164,Z1164⟩,Z1837,Z2483⟩,⟨⟨(R u6 Z644 6),Z3384,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨(R u28 Z1390 28),Z4010,(R u28 Z1390 28),(R u28 Z1390 28)⟩,(R u7 Z1978 7),Z2638⟩,⟨⟨(R u1 Z811 1),Z3641,(R u1 Z811 1),(R u1 Z811 1)⟩,⟨Z1525,Z4101,Z1525,Z1525⟩,(R u107 (R Z2222 u105 105) 107),Z2742⟩⟩,⟨⟨⟨(R u71 Z301 71),(R u120 Z2907 120),(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1041,Z3863,Z1041,Z1041⟩,Z1721,Z2382⟩,⟨⟨(R Z521 u91 91),(R Z3260 u125 125),(R Z521 u91 91),(R Z521 u91 91)⟩,⟨(R u57 Z1226 57),Z3952,(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z1869,(R u121 Z2519 121)⟩,⟨⟨Z686,Z3446,Z686,Z686⟩,⟨(R Z1452 u61 61),Z4029,(R Z1452 u61 61),(R Z1452 u61 61)⟩,(R Z2035 u56 56),Z2661⟩,⟨⟨Z858,Z3692,Z858,Z858⟩,⟨(R u27 Z1547 27),Z4121,(R u27 Z1547 27),(R u27 Z1547 27)⟩,Z2265,(R Z2777 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z2817,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z898,Z3759,Z898,Z898⟩,⟨(R u28 Z1599 28),Z4153,(R u28 Z1599 28),(R u28 Z1599 28)⟩,(R (R Z2323 u105 105) u125 125)⟩,⟨⟨(R u1 Z373 1),(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64),(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u70 Z1089 70),Z3898,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R u107 Z1774 107),(R u107 Z2421 107)⟩,⟨⟨(R Z578 u92 92),(R u120 Z3308 120),(R Z578 u92 92),(R Z578 u92 92)⟩,⟨(R Z1294 u58 58),Z3976,(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R u6 Z1914 6),(R Z2566 u58 58)⟩,⟨⟨Z739,Z3546,Z739,Z739⟩,⟨Z1483,Z4054,Z1483,Z1483⟩,(R (R Z2138 u44 44) u58 58),Z2688⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R u120 Z2840 120),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z950 u91 91),Z3793,(R Z950 u91 91),(R Z950 u91 91)⟩,(R Z1639 u92 92),Z2342⟩,⟨⟨Z428,Z3198,Z428,Z428⟩,⟨(R u71 Z1139 71),Z3917,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R Z1820 u44 44),Z2466⟩,⟨⟨Z618,Z3339,Z618,Z618⟩,⟨(R u28 (R u27 Z1378 27) 28),Z3994,(R u28 (R u27 Z1378 27) 28),(R u28 (R u27 Z1378 27) 28)⟩,(R u70 Z1951 70),Z2601⟩,⟨⟨Z786,Z3596,Z786,Z786⟩,⟨Z1510,Z4087,Z1510,Z1510⟩,(R u107 Z2202 107),(R Z2721 u61 61)⟩⟩,⟨⟨⟨(R u70 Z274 70),(R u120 Z2893 120),(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z1013,Z3833,Z1013,Z1013⟩,(R Z1687 u105 105),Z2367⟩,⟨⟨Z466,(R (R Z3237 u59 59) u61 61),Z466,Z466⟩,⟨Z1194,Z3937,Z1194,Z1194⟩,Z1842,Z2487⟩,⟨⟨(R u6 Z653 6),Z3390,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨(R u28 Z1394 28),Z4014,(R u28 Z1394 28),(R u28 Z1394 28)⟩,(R u71 Z1994 71),Z2642⟩,⟨⟨(R u65 Z826 65),Z3651,(R u65 Z826 65),(R u65 Z826 65)⟩,⟨Z1530,Z4106,Z1530,Z1530⟩,(R u107 Z2253 107),(R Z2750 u125 125)⟩⟩,⟨⟨⟨(R u71 Z309 71),(R u120 Z2911 120),(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R Z1051 u69 69),Z3874,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1727,Z2390⟩,⟨⟨Z538,(R u120 Z3292 120),Z538,Z538⟩,⟨(R u57 Z1234 57),Z3956,(R u57 Z1234 57),(R u57 Z1234 57)⟩,Z1880,(R u121 Z2528 121)⟩,⟨⟨(R u7 Z695 7),Z3477,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨Z1456,Z4034,Z1456,Z1456⟩,(R u120 Z2045 120),(R Z2672 u56 56)⟩,⟨⟨Z868,Z3701,Z868,Z868⟩,⟨(R u27 Z1553 27),Z4134,(R u27 Z1553 27),(R u27 Z1553 27)⟩,Z2269,(R u120 Z2782 120)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2458782 ok2458782)
