import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1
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
private def s2474030 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 62129722499121) (lf 155653) (lf 155653)) (node (lf 6644097059) (lf 3424615) (lf 6644097059) (lf 6644097059)) (node (lf 9298010295745849426076) (lf 139654889193596) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 136903762043081)) (node (node (lf 1679533) (lf 210015244501054) (lf 1679533) (lf 1679533)) (node (lf 8560118009301034123428) (lf 12482723845) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 11953868503918561476612) (lf 69825498701855)) (node (node (lf 7822230220957885309060) (lf 3326223) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 12819226791) (lf 12482723857) (lf 12819226791) (lf 12819226791)) (lf 1486246156249423938) (lf 15839592612)) (node (node (lf 2214830107) (lf 3162431) (lf 2214830107) (lf 2214830107)) (node (lf 12416622745) (lf 116560715481146) (lf 12416622745) (lf 12416622745)) (lf 62128917192781) (lf 68727060930637))) (node (node (node (lf 1597587) (lf 132507057660081) (lf 1597587) (lf 1597587)) (node (lf 12148056227) (lf 3441009) (lf 12148056227) (lf 12148056227)) (lf 12819325087) (lf 9150562459341049888920)) (node (node (lf 1695879) (lf 141304358969585) (lf 1695879) (lf 1695879)) (node (lf 129205167038635) (lf 16107044869) (lf 129205167038635) (lf 129205167038635)) (lf 56630687899719) (lf 140202699612375)) (node (node (lf 18143619768341) (lf 3162395) (lf 18143619768341) (lf 18143619768341)) (node (lf 16174686377) (lf 16107044881) (lf 16174686377) (lf 16174686377)) (lf 6241755211) (lf 130857454854342)) (node (node (lf 14832345237) (lf 3408201) (lf 14832345237) (lf 14832345237)) (node (lf 16711622809) (lf 131954818023496) (lf 16711622809) (lf 16711622809)) (lf 8855446076609906966672) (lf 139104396091597))) (node (node (node (lf 581639) (lf 25233924152) (lf 581639) (lf 581639)) (node (lf 127004935774371) (lf 3473785) (lf 127004935774371) (lf 127004935774371)) (lf 12685090993) (lf 68725987057749)) (node (node (lf 1812111379) (lf 9482770506747171700960) (lf 1812111379) (lf 1812111379)) (node (lf 4094009381) (lf 12080021511) (lf 4094009381) (lf 4094009381)) (lf 8486466154191170060422) (lf 1585320401457348688)) (node (node (lf 88520954929289) (lf 3326247) (lf 88520954929289) (lf 88520954929289)) (node (lf 93089501971846011145191444) (lf 126454038577176) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (lf 14832738501) (lf 16175145161)) (node (node (lf 12819112095) (lf 3391829) (lf 12819112095) (lf 12819112095)) (node (lf 105015911211163) (lf 128657222615126) (lf 105015911211163) (lf 105015911211163)) (lf 186922681532436) (lf 61030076833871))) (node (node (node (lf 630801) (lf 208915598639164) (lf 630801) (lf 630801)) (node (lf 26940786647049) (lf 3473791) (lf 26940786647049) (lf 26940786647049)) (lf 5033730115) (lf 139103053766861)) (node (node (lf 46731190542357) (lf 3383707) (lf 46731190542357) (lf 46731190542357)) (node (lf 3288719399) (lf 15704342535) (lf 3288719399) (lf 3288719399)) (lf 119310502125705) (lf 8302034753247350751392)) (node (node (lf 10404224882845128286226) (lf 3391797) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 104465954029718) (lf 136350717116456) (lf 104465954029718) (lf 104465954029718)) (lf 14027448519) (lf 13355938164705535475754)) (node (node (lf 123705863954589) (lf 3211615) (lf 123705863954589) (lf 123705863954589)) (node (lf 12685107381) (lf 138553498501216) (lf 12685107381) (lf 12685107381)) (lf 188022327394326) (lf 140203773485287)))) (node (node (node (node (lf 286727) (lf 13577312605488510795824) (lf 286727) (lf 286727)) (node (lf 11476967587) (lf 3359083) (lf 11476967587) (lf 11476967587)) (lf 1432179320012783646) (lf 136904298930389)) (node (node (lf 647185) (lf 141304358887615) (lf 647185) (lf 647185)) (node (lf 8560118009301034107016) (lf 14227767301) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 13758931139) (lf 12913288357932668928030)) (node (node (lf 47830836371475) (lf 3227925) (lf 47830836371475) (lf 47830836371475)) (node (lf 1450033) (lf 14227767313) (lf 1450033) (lf 1450033)) (lf 120410282221763) (lf 1892455)) (node (node (lf 4093911069) (lf 3350935) (lf 4093911069) (lf 4093911069)) (node (lf 2039993) (lf 126456320278586) (lf 2039993) (lf 2039993)) (lf 101553901350691461298487312) (lf 16175177963))) (node (node (node (lf 73733) (lf 9445818464107210014928) (lf 73733) (lf 73733)) (node (lf 12148121765) (lf 3539313) (lf 12148121765) (lf 12148121765)) (lf 17114325167) (lf 122610379350219)) (node (node (lf 927837191354318982) (lf 17249067249) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 129205167022243) (lf 16912449541) (lf 129205167022243) (lf 129205167022243)) (lf 98531217785703672605851654) (lf 140202699579599)) (node (node (lf 31338296188951) (lf 3178785) (lf 31338296188951) (lf 31338296188951)) (node (lf 3557187603) (lf 16912449553) (lf 3557187603) (lf 3557187603)) (lf 7315529805) (lf 130857387475110)) (node (node (lf 2214846491) (lf 3539273) (lf 2214846491) (lf 2214846491)) (node (lf 34638710399019) (lf 117661971955796) (lf 34638710399019) (lf 34638710399019)) (lf 1745091) (lf 9298240007368015970476))) (node (node (node (lf 1630343) (lf 141303956054201) (lf 1630343) (lf 1630343)) (node (lf 11745419427) (lf 3219847) (lf 11745419427) (lf 11745419427)) (lf 17248526513) (lf 68725718556749)) (node (node (lf 10109040946669330530323) (lf 3219847) (lf 10109040946669330530323) (lf 10109040946669330530323)) (node (lf 11611234469) (lf 13422362631) (lf 11611234469) (lf 11611234469)) (lf 44535120453641) (lf 1585320401323032608)) (node (node (lf 119307817394325) (lf 3457321) (lf 119307817394325) (lf 119307817394325)) (node (lf 11363464594523139899412) (lf 138548666662936) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 1695823) (lf 15638012073)) (node (node (lf 14966579355) (lf 3539285) (lf 14966579355) (lf 14966579355)) (node (lf 103366643761306) (lf 139652339056726) (lf 103366643761306) (lf 103366643761306)) (lf 14564368581) (lf 69826438291535))) (node (node (node (lf 368669) (lf 141304224653501) (lf 368669) (lf 368669)) (node (lf 10920724715757726105608) (lf 1105925) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 13356277955) (lf 123709890928797)) (node (node (lf 86321931657363) (lf 3326217) (lf 86321931657363) (lf 86321931657363)) (node (lf 4228243499) (lf 16643981319) (lf 4228243499) (lf 4228243499)) (lf 128107668906181) (lf 9445746396616225063072)) (node (node (lf 120407194837147) (lf 3522869) (lf 120407194837147) (lf 120407194837147)) (node (lf 104465954029718) (lf 109963242962996) (lf 104465954029718) (lf 104465954029718)) (lf 14966972619) (lf 131407546245291)) (node (node (lf 10805813401) (lf 3375457) (lf 10805813401) (lf 10805813401)) (node (lf 103916399665325) (lf 136354877866086) (lf 103916399665325) (lf 103916399665325)) (lf 14564384967) (lf 140203773485231)))) (node (node (node (node (lf 9518817198302440767492) (lf 132507192107217) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 29139809902627) (lf 3178861) (lf 29139809902627) (lf 29139809902627)) (lf 12819325087) (lf 136903762026649)) (node (node (lf 647199) (lf 140754603065534) (lf 647199) (lf 647199)) (node (lf 58827831877675) (lf 1785861) (lf 58827831877675) (lf 58827831877675)) (lf 14295834821) (lf 140202833862875)) (node (node (lf 118207768879251) (lf 3227927) (lf 118207768879251) (lf 118207768879251)) (node (lf 11216124826914795126800) (lf 1785873) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 129206509461699) (lf 1612349146651181126)) (node (node (lf 6241624093) (lf 3227973) (lf 6241624093) (lf 6241624093)) (node (lf 12416622761) (lf 138550948364346) (lf 12416622761) (lf 12416622761)) (lf 123709085573321) (lf 16980484331))) (node (node (node (lf 1122437) (lf 9445818464106941382832) (lf 1122437) (lf 1122437)) (node (lf 56627600613411) (lf 3473779) (lf 56627600613411) (lf 56627600613411)) (lf 12819341473) (lf 121510733373595)) (node (node (lf 401425) (lf 17249050873) (lf 401425) (lf 401425)) (node (lf 1053944579064422562) (lf 139271) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 118211393167559) (lf 9371954918371161194654)) (node (node (lf 10330320810210796666888) (lf 3326241) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 33538930286643) (lf 92369177608216) (lf 33538930286643) (lf 33538930286643)) (lf 100344827939109294114947140) (lf 15638257833)) (node (node (lf 2080595991) (lf 3342667) (lf 2080595991) (lf 2080595991)) (node (lf 34638576115755) (lf 128657088397396) (lf 34638576115755) (lf 34638576115755)) (lf 1761427) (lf 62129856929871))) (node (node (node (lf 79791760533807327459983364) (lf 140754200232120) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 8486285992611741450374) (lf 3441021) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 855787295642878112) (lf 12839492374438441746460)) (node (node (lf 10403111059) (lf 3285391) (lf 10403111059) (lf 10403111059)) (node (lf 12685025453) (lf 14362001415) (lf 12685025453) (lf 12685025453)) (lf 1477220814650114056) (lf 123710025179297)) (node (node (lf 7969714099905612644488) (lf 3195179) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 103366442524836) (lf 109962437656616) (lf 103366442524836) (lf 103366442524836)) (lf 7449747535) (lf 136904835670185)) (node (node (lf 8191210140627843104918) (lf 3473751) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 33539064504349) (lf 16107913328) (lf 33539064504349) (lf 33539064504349)) (lf 14295802005) (lf 140203907735787))) (node (node (node (lf 1286289) (lf 140754468831420) (lf 1286289) (lf 1286289)) (node (lf 92919941079177) (lf 1089553) (lf 92919941079177) (lf 92919941079177)) (lf 1630403) (lf 139103053717661)) (node (node (lf 99516339658901) (lf 3260685) (lf 99516339658901) (lf 99516339658901)) (node (lf 7449600047) (lf 17046683655) (lf 7449600047) (lf 7449600047)) (lf 7969930299079227113608) (lf 7181459523)) (node (node (lf 102815008776339) (lf 3277113) (lf 102815008776339) (lf 102815008776339)) (node (lf 66524279119913) (lf 123157382692916) (lf 66524279119913) (lf 66524279119913)) (lf 16040845519) (lf 129758144315562)) (node (node (lf 8264866511433774596240) (lf 3490145) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 139100906021021) (lf 136355146301546) (lf 139100906021021) (lf 139100906021021)) (lf 14430036119) (lf 9372026984762366017710)))) (node (node (node (node (lf 1204359) (lf 132507191877809) (lf 1204359) (lf 1204359)) (node (lf 95119098552483) (lf 3309935) (lf 95119098552483) (lf 95119098552483)) (lf 2089151) (lf 136903761928345)) (node (node (lf 1433745) (lf 141304359002361) (lf 1433745) (lf 1433745)) (node (lf 10994736874783114616866) (lf 15435874309) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 47833655337027) (lf 123710025162911)) (node (node (lf 14429642899) (lf 3424537) (lf 14429642899) (lf 14429642899)) (node (lf 132503030849705) (lf 15435874321) (lf 132503030849705) (lf 132503030849705)) (lf 1053955576194228418) (lf 13208364209366475784230)) (node (node (lf 14832345243) (lf 3211591) (lf 14832345243) (lf 14832345243)) (node (lf 136901614280873) (lf 14631370824) (lf 136901614280873) (lf 136901614280873)) (lf 132506252353741) (lf 139104127639725))) (node (node (node (lf 1105927) (lf 2039929) (lf 1105927) (lf 1105927)) (node (lf 10847144904496058220550) (lf 3375481) (lf 10847144904496058220550) (lf 10847144904496058220550)) (lf 17248542905) (lf 14698504347)) (node (node (lf 1450129) (lf 141303956250849) (lf 1450129) (lf 1450129)) (node (lf 7315234859) (lf 10200743943) (lf 7315234859) (lf 7315234859)) (lf 127008023044291) (lf 1843297)) (node (node (lf 10330428900450345582600) (lf 3162407) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 29140480991253) (lf 116558433779736) (lf 29140480991253) (lf 29140480991253)) (lf 15906480331) (lf 136904835915977)) (node (node (lf 6375596055) (lf 3211601) (lf 6375596055) (lf 6375596055)) (node (lf 11584834534455803985946) (lf 139652204838996) (lf 11584834534455803985946) (lf 11584834534455803985946)) (lf 1744981) (lf 62129856897071))) (node (node (node (lf 7379382255801213173892) (lf 2072701) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 31339370061863) (lf 3359103) (lf 31339370061863) (lf 31339370061863)) (lf 1153025970560958624) (lf 123709890977949)) (node (node (lf 46730922074131) (lf 3449251) (lf 46730922074131) (lf 46730922074131)) (node (lf 15906349229) (lf 15033171975) (lf 15906349229) (lf 15906349229)) (lf 119310502125765) (lf 123709890961569)) (node (node (lf 7969822190145161560200) (lf 3178801) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 846777897163456660) (lf 123156577386536) (lf 846777897163456660) (lf 846777897163456660)) (lf 7449731143) (lf 61030211084331)) (node (node (lf 53328528777241) (lf 3195229) (lf 53328528777241) (lf 53328528777241)) (node (lf 68723570810925) (lf 126458870415456) (lf 68723570810925) (lf 68723570810925)) (lf 52232641372183) (lf 132507192058063))) (node (node (node (lf 1417349) (lf 2089087) (lf 1417349) (lf 1417349)) (node (lf 128104984289445) (lf 11274616837) (lf 128104984289445) (lf 128104984289445)) (lf 46734143692867) (lf 53332690001999)) (node (node (lf 6641530511650192507012) (lf 3211535) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 16040468655) (lf 11274616849) (lf 16040468655) (lf 16040468655)) (lf 8560262142083443753096) (lf 15906709669)) (node (node (lf 837756402579759250) (lf 3440955) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 1405189058262892568) (lf 136351522422836) (lf 1405189058262892568) (lf 1405189058262892568)) (lf 62127843434569) (lf 62129722712141)) (node (node (lf 3422855203) (lf 3228003) (lf 3422855203) (lf 3422855203)) (node (lf 16980091053) (lf 138554572243056) (lf 16980091053) (lf 16980091053)) (lf 136903762043093) (lf 9372022478413690945710))))) (node (node (node (node (node (lf 286725) (lf 1657386792662171728) (lf 286725) (lf 286725)) (node (lf 3422904355) (lf 3457383) (lf 3422904355) (lf 3422904355)) (lf 1564735) (lf 119311441666201)) (node (node (lf 918828892453732484) (lf 1720444884026638398) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 8560081976655523119240) (lf 12483338298) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 112713432342723) (lf 69825364418639)) (node (node (lf 1237015) (lf 3522835) (lf 1237015) (lf 1237015)) (node (lf 16040452263) (lf 12483436602) (lf 16040452263) (lf 16040452263)) (lf 1486246156383641666) (lf 15570862244)) (node (node (lf 1946378261) (lf 3211583) (lf 1946378261) (lf 1946378261)) (node (lf 16711622837) (lf 117660227125306) (lf 16711622837) (lf 16711622837)) (lf 62128917192777) (lf 68727060930605))) (node (node (node (lf 1597603) (lf 141303419314385) (lf 1597603) (lf 1597603)) (node (lf 99517413531813) (lf 3457393) (lf 99517413531813) (lf 99517413531813)) (lf 17114325179) (lf 9150593986187843141784)) (node (node (lf 1433759) (lf 141304358969569) (lf 1433759) (lf 1433759)) (node (lf 102816082649251) (lf 16107217008) (lf 102816082649251) (lf 102816082649251)) (lf 56630687883331) (lf 122610245099679)) (node (node (lf 13745439023113) (lf 3195163) (lf 13745439023113) (lf 13745439023113)) (node (lf 8855234388183685070992) (lf 16107315312) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 7315497035) (lf 130857454854310)) (node (node (lf 14832607389) (lf 3424585) (lf 14832607389) (lf 14832607389)) (node (lf 136901614182553) (lf 136352864600136) (lf 136901614182553) (lf 136901614182553)) (lf 8855446076609772716176) (lf 139104396091565))) (node (node (node (lf 1122439) (lf 25233924152) (lf 1122439) (lf 1122439)) (node (lf 11745435815) (lf 3506553) (lf 11745435815) (lf 11745435815)) (lf 12685090977) (lf 53332555767837)) (node (node (lf 3422724115) (lf 3162371) (lf 3422724115) (lf 3422724115)) (node (lf 7315234853) (lf 12080701492) (lf 7315234853) (lf 7315234853)) (lf 8486466157489704943750) (lf 1585320401457348640)) (node (node (lf 101715631349911) (lf 3375401) (lf 101715631349911) (lf 101715631349911)) (node (lf 11363464596172608782372) (lf 128653061865496) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 15906480325) (lf 16175145129)) (node (node (lf 14966595743) (lf 3424597) (lf 14966595743) (lf 14966595743)) (node (lf 104466222637226) (lf 131955757547606) (lf 104466222637226) (lf 104466222637226)) (lf 1531274456545656852) (lf 61030076833839))) (node (node (node (lf 237573) (lf 1711436585126035516) (lf 237573) (lf 237573)) (node (lf 89462576903014139050622984) (lf 3506559) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 6644342851) (lf 139103053766813)) (node (node (lf 46732801155093) (lf 3178761) (lf 46732801155093) (lf 46732801155093)) (node (lf 4228259887) (lf 15704580202) (lf 4228259887) (lf 4228259887)) (lf 128106595147913) (lf 9445746397716005191840)) (node (node (lf 1270031589472165906) (lf 3424565) (lf 1270031589472165906) (lf 1270031589472165906)) (node (lf 12752191654) (lf 138549740404776) (lf 12752191654) (lf 12752191654)) (lf 14966989007) (lf 13355938164705535279146)) (node (node (lf 10805829785) (lf 3277151) (lf 10805829785) (lf 10805829785)) (node (lf 12685107373) (lf 139653010145376) (lf 12685107373) (lf 12685107373)) (lf 1540282755446259734) (lf 131407411994831)))) (node (node (node (node (lf 286739) (lf 1657386792661942320) (lf 286739) (lf 286739)) (node (lf 11476983971) (lf 3391851) (lf 11476983971) (lf 11476983971)) (lf 1432213954964602910) (lf 123709622493337)) (node (node (lf 253959) (lf 141304358756543) (lf 253959) (lf 253959)) (node (lf 1400875) (lf 14228168788) (lf 1400875) (lf 1400875)) (lf 14295802051) (lf 12913288357382309134366)) (node (node (lf 10256524826167014998022) (lf 3277077) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 62125695688745) (lf 14228267092) (lf 62125695688745) (lf 62125695688745)) (lf 129206375243971) (lf 61029808365639)) (node (node (lf 6241394717) (lf 3547567) (lf 6241394717) (lf 6241394717)) (node (lf 12416524441) (lf 128655343566906) (lf 12416524441) (lf 12416524441)) (lf 114912858317001) (lf 139104396091627))) (node (node (node (lf 172037) (lf 9445818464107210014896) (lf 172037) (lf 172037)) (node (lf 6641602578041397330052) (lf 3359091) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 17114325151) (lf 122610379350171)) (node (node (lf 1187857) (lf 17249067233) (lf 1187857) (lf 1187857)) (node (lf 837765199746654370) (lf 16912523388) (lf 837765199746654370) (lf 837765199746654370)) (lf 98531217821735768159698950) (lf 140202699579551)) (node (node (lf 18143619751945) (lf 3211553) (lf 18143619751945) (lf 18143619751945)) (node (lf 3959840803) (lf 16912621692) (lf 3959840803) (lf 3959840803)) (lf 6241755205) (lf 16175145191)) (node (node (lf 2214846487) (lf 3162443) (lf 2214846487) (lf 2214846487)) (node (lf 34638710399003) (lf 14631469140) (lf 34638710399003) (lf 34638710399003)) (lf 1745043) (lf 1957999))) (node (node (node (lf 1122313) (lf 136904835801273) (lf 1122313) (lf 1122313)) (node (lf 127005338427555) (lf 3375485) (lf 127005338427555) (lf 127005338427555)) (lf 17248526497) (lf 68725718556701)) (node (node (lf 10134659219) (lf 3227907) (lf 10134659219) (lf 10134659219)) (node (lf 12684992683) (lf 13422878792) (lf 12684992683) (lf 12684992683)) (lf 44535120437257) (lf 123710025212113)) (node (node (lf 119309428072601) (lf 3506473) (lf 119309428072601) (lf 119309428072601)) (node (lf 11363464596172608667668) (lf 139648178307096) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 5436465227) (lf 136905372803273)) (node (node (lf 12819095703) (lf 3359063) (lf 12819095703) (lf 12819095703)) (node (lf 104466155389082) (lf 15034171488) (lf 104466155389082) (lf 104466155389082)) (lf 14564368533) (lf 69826438291503))) (node (node (node (lf 630813) (lf 141304224522429) (lf 630813) (lf 630813)) (node (lf 10920724719606218145800) (lf 1089543) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 13624713411) (lf 139103322218701)) (node (node (lf 99516071190675) (lf 3178765) (lf 99516071190675) (lf 99516071190675)) (node (lf 7449468971) (lf 16644104312) (lf 7449468971) (lf 7449468971)) (lf 128106595131529) (lf 7181492323)) (node (node (lf 102814874558611) (lf 3178809) (lf 102814874558611) (lf 102814874558611)) (node (lf 12752044182) (lf 116560312827956) (lf 12752044182) (lf 12752044182)) (lf 16040714443) (lf 130857723322570)) (node (node (lf 123705863938201) (lf 3408225) (lf 123705863938201) (lf 123705863938201)) (node (lf 103916399665309) (lf 138553901154406) (lf 103916399665309) (lf 103916399665309)) (lf 14564384919) (lf 140203773452495)))) (node (node (node (node (lf 1204357) (lf 132507192107185) (lf 1204357) (lf 1204357)) (node (lf 29140078370853) (lf 3309933) (lf 29140078370853) (lf 29140078370853)) (lf 17114325179) (lf 136904298930377)) (node (node (lf 647215) (lf 140754602934462) (lf 647215) (lf 647215)) (node (lf 32438747488291) (lf 1785989) (lf 32438747488291) (lf 32438747488291)) (lf 14295867589) (lf 123710025195679)) (node (node (lf 10671562903) (lf 3277079) (lf 10671562903) (lf 10671562903)) (node (lf 11216124826914660876304) (lf 1786001) (lf 11216124826914660876304) (lf 11216124826914660876304)) (lf 129207314800843) (lf 1612349146651181094)) (node (node (lf 10805813403) (lf 3260741) (lf 10805813403) (lf 10805813403)) (node (lf 12416622745) (lf 139650460008506) (lf 12416622745) (lf 12416622745)) (lf 132506252353743) (lf 15906726093))) (node (node (node (lf 1220741) (lf 9445818463007429755056) (lf 1220741) (lf 1220741)) (node (lf 56628003282983) (lf 3506547) (lf 56628003282983) (lf 56628003282983)) (lf 17248542909) (lf 14967070923)) (node (node (lf 663569) (lf 141304224686305) (lf 663569) (lf 663569)) (node (lf 1417261) (lf 1187847) (lf 1417261) (lf 1417261)) (lf 127007486189767) (lf 9371954918371161129118)) (node (node (lf 10330428900450345598996) (lf 3178789) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 31339638579221) (lf 98966247473176) (lf 31339638579221) (lf 31339638579221)) (lf 14027432139) (lf 136905372803303)) (node (node (lf 4228112411) (lf 3457357) (lf 4228112411) (lf 4228112411)) (node (lf 34638576115739) (lf 131955623329876) (lf 34638576115739) (lf 34638576115739)) (lf 1794243) (lf 62129856929839))) (node (node (node (lf 79791760605864921497911300) (lf 136904768684216) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1384489) (lf 3473789) (lf 1384489) (lf 1384489)) (lf 1153025970829459632) (lf 123709890978005)) (node (node (lf 1237139) (lf 3326211) (lf 1237139) (lf 1237139)) (node (lf 15906250925) (lf 14362402902) (lf 15906250925) (lf 15906250925)) (lf 1477224663142154248) (lf 141302345490641)) (node (node (lf 7969822190145161576596) (lf 3244331) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 103366442524820) (lf 116559507521576) (lf 103366442524820) (lf 103366442524820)) (lf 5302214727) (lf 9150666052579047833768)) (node (node (lf 1318945) (lf 3490135) (lf 1318945) (lf 1318945)) (node (lf 68723570860085) (lf 16644784248) (lf 68723570860085) (lf 68723570860085)) (lf 121510599237829) (lf 132507192090831))) (node (node (node (lf 1417361) (lf 140754468700348) (lf 1417361) (lf 1417361)) (node (lf 128104447402149) (lf 1187973) (lf 128104447402149) (lf 128104447402149)) (lf 1663171) (lf 8265136760400524181660)) (node (node (lf 117108525703317) (lf 3293453) (lf 117108525703317) (lf 117108525703317)) (node (lf 11879702699) (lf 17046757502) (lf 11879702699) (lf 11879702699)) (lf 8560226109437932765320) (lf 7181459491)) (node (node (lf 120407194820755) (lf 3309881) (lf 120407194820755) (lf 120407194820755)) (node (lf 66524279119897) (lf 126455917625396) (lf 66524279119897) (lf 66524279119897)) (lf 8781650092566125297862) (lf 130857655943338)) (node (node (lf 1335331) (lf 3514795) (lf 1335331) (lf 1335331)) (node (lf 12685058221) (lf 138554169589866) (lf 12685058221) (lf 12685058221)) (lf 122609976533143) (lf 8855513644349823500462)))) (node (node (node (node (lf 1335431) (lf 141303419347177) (lf 1335431) (lf 1335431)) (node (lf 99517145063587) (lf 3342703) (lf 99517145063587) (lf 99517145063587)) (lf 17114325167) (lf 9150593986187843240136)) (node (node (lf 1695889) (lf 141304359002353) (lf 1695889) (lf 1695889)) (node (lf 102816082665643) (lf 15436128358) (lf 102816082665643) (lf 102816082665643)) (lf 56629748359235) (lf 140202833862863)) (node (node (lf 14429708439) (lf 3473689) (lf 14429708439) (lf 14429708439)) (node (lf 16174686383) (lf 15436226662) (lf 16174686383) (lf 16174686383)) (lf 1053962173398221003) (lf 131407277777095)) (node (node (lf 10805813397) (lf 3227975) (lf 10805813397) (lf 10805813397)) (node (lf 136901614280857) (lf 123158724870216) (lf 136901614280857) (lf 136901614280857)) (lf 132506252353737) (lf 16980517101))) (node (node (node (lf 73735) (lf 3080313) (lf 73735) (lf 73735)) (node (lf 10847144907794593103878) (lf 3408249) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 12819243169) (lf 999920078253801626)) (node (node (lf 1712273) (lf 17249018097) (lf 1712273) (lf 1712273)) (node (lf 3288703013) (lf 10201653272) (lf 3288703013) (lf 3288703013)) (lf 127008023109831) (lf 53332690051153)) (node (node (lf 88520954929301) (lf 3211559) (lf 88520954929301) (lf 88520954929301)) (node (lf 33538930286613) (lf 117657945423896) (lf 33538930286613) (lf 33538930286613)) (lf 14027432133) (lf 136904835915945)) (node (node (lf 6375858207) (lf 3293521) (lf 6375858207) (lf 6375858207)) (node (lf 11584825526706189451290) (lf 14631485526) (lf 11584825526706189451290) (lf 11584825526706189451290)) (lf 51132995510293) (lf 69826572574799))) (node (node (node (lf 7379454313395251101828) (lf 68726792364093) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 26940786663433) (lf 3383707) (lf 26940786663433) (lf 26940786663433)) (lf 1153024871049330848) (lf 121510733455565)) (node (node (lf 46731190509587) (lf 3482023) (lf 46731190509587) (lf 46731190509587)) (node (lf 8707709976289488486564) (lf 15033491552) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 128106595147973) (lf 141302345474257)) (node (node (lf 1269787) (lf 3211569) (lf 1269787) (lf 1269787)) (node (lf 12819308711) (lf 126455112319016) (lf 12819308711) (lf 12819308711)) (lf 7449862223) (lf 59930565173291)) (node (node (lf 10625473221738958618640) (lf 3277149) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 68723570810909) (lf 128657893703776) (lf 68723570810909) (lf 68723570810909)) (lf 188022797295686) (lf 132507192058031))) (node (node (node (lf 1679493) (lf 69826438225983) (lf 1679493) (lf 1679493)) (node (lf 128105521160357) (lf 11275378728) (lf 128105521160357) (lf 128105521160357)) (lf 46734412128323) (lf 69825498701911)) (node (node (lf 7822122132367603810436) (lf 3244303) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 11745452199) (lf 11275477032) (lf 11745452199) (lf 11745452199)) (lf 1663051) (lf 15637979301)) (node (node (lf 981871590655615122) (lf 3506491) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 1405189058262794264) (lf 138550545711156) (lf 1405189058262794264) (lf 1405189058262794264)) (lf 62128917192783) (lf 62129722712109)) (node (node (lf 6644080675) (lf 3309923) (lf 6644080675) (lf 6644080675)) (node (lf 16980091037) (lf 139654083887216) (lf 16980091037) (lf 16980091037)) (lf 123709622509769) (lf 1974385))))) (node (node (node (node (node (lf 548869) (lf 1657386792662171696) (lf 548869) (lf 548869)) (node (lf 6644129827) (lf 3506535) (lf 6644129827) (lf 6644129827)) (lf 69823216705583) (lf 136903762043033)) (node (node (lf 253969) (lf 1720444884026638398) (lf 253969) (lf 253969)) (node (lf 8560118005452542083208) (lf 13422362629) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 117111478853827) (lf 69825364418591)) (node (node (lf 47830433718291) (lf 3178773) (lf 47830433718291) (lf 47830433718291)) (node (lf 16040583343) (lf 13422362641) (lf 16040583343) (lf 16040583343)) (lf 120410416455883) (lf 15839297700)) (node (node (lf 6241361947) (lf 3277119) (lf 6241361947) (lf 6241361947)) (node (lf 1515689) (lf 14631256122) (lf 1515689) (lf 1515689)) (lf 101553310987325458780586000) (lf 13429734148749316948012))) (node (node (node (lf 873787397950718084) (lf 141303419314353) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 11611218085) (lf 3482023) (lf 11611218085) (lf 11611218085)) (lf 140200551866543) (lf 9150593986187708924056)) (node (node (lf 1695903) (lf 17249067257) (lf 1695903) (lf 1695903)) (node (lf 129204361715875) (lf 16643981317) (lf 129204361715875) (lf 129204361715875)) (lf 56630687948871) (lf 140202699612367)) (node (node (lf 31337759301653) (lf 3244315) (lf 31337759301653) (lf 31337759301653)) (node (lf 3959857203) (lf 16643981329) (lf 3959857203) (lf 3959857203)) (lf 5436448837) (lf 127558852591782)) (node (node (lf 8117414157133615939732) (lf 3457353) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1531963) (lf 138551887888456) (lf 1531963) (lf 1531963)) (lf 1761493) (lf 16980484301))) (node (node (node (lf 1237127) (lf 141303956185305) (lf 1237127) (lf 1237127)) (node (lf 127005338443943) (lf 3539321) (lf 127005338443943) (lf 127005338443943)) (lf 17248526521) (lf 68725987057741)) (node (node (lf 1812127763) (lf 3187075) (lf 1812127763) (lf 1812127763)) (node (lf 7315365933) (lf 12482723847) (lf 7315365933) (lf 7315365933)) (lf 1646665) (lf 12986944728738600452128)) (node (node (lf 119307817394327) (lf 3408169) (lf 119307817394327) (lf 119307817394327)) (node (lf 11363464596172608782356) (lf 131951596797976) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 15906611405) (lf 16712016073)) (node (node (lf 10671579287) (lf 3473749) (lf 10671579287) (lf 10671579287)) (node (lf 104466222637210) (lf 136353804124246) (lf 104466222637210) (lf 104466222637210)) (lf 1531274456545656852) (lf 69826438324303))) (node (node (node (lf 368645) (lf 1711436585126035516) (lf 368645) (lf 368645)) (node (lf 10920724719606218145828) (lf 3539327) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 5033746499) (lf 123709890928845)) (node (node (lf 46732801187861) (lf 3211529) (lf 46732801187861) (lf 46732801187861)) (node (lf 7449485359) (lf 16107044871) (lf 7449485359) (lf 7449485359)) (lf 119311039013061) (lf 9445746397716005126304)) (node (node (lf 1270046982769180699) (lf 3473717) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 12752191638) (lf 139649252048936) (lf 12752191638) (lf 12752191638)) (lf 16040730831) (lf 13355938164155175485482)) (node (node (lf 123705863954585) (lf 3318163) (lf 123705863954585) (lf 123705863954585)) (node (lf 12685107357) (lf 128658296356966) (lf 12685107357) (lf 12685107357)) (lf 1540282755446259734) (lf 131407411994799)))) (node (node (node (node (lf 548883) (lf 1657386792527724592) (lf 548883) (lf 548883)) (node (lf 93469629776035) (lf 3441003) (lf 93469629776035) (lf 93469629776035)) (lf 1564859) (lf 136903762026697)) (node (node (lf 385031) (lf 140203773386943) (lf 385031) (lf 385031)) (node (lf 32438747504683) (lf 14362001413) (lf 32438747504683) (lf 32438747504683)) (lf 117111747322053) (lf 123710025195735)) (node (node (lf 10256777031044682629126) (lf 3162391) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 62125695672361) (lf 14362001425) (lf 62125695672361) (lf 62125695672361)) (lf 129207314784459) (lf 61029808365607)) (node (node (lf 4093878293) (lf 3178821) (lf 4093878293) (lf 4093878293)) (node (lf 16711622825) (lf 131953878499386) (lf 16711622825) (lf 16711622825)) (lf 123709085573325) (lf 132507057873101))) (node (node (node (lf 303109) (lf 8892402629997261095088) (lf 303109) (lf 303109)) (node (lf 1368103) (lf 3391859) (lf 1368103) (lf 1368103)) (lf 12819341497) (lf 14832853195)) (node (node (lf 139273) (lf 141304224751857) (lf 139273) (lf 139273)) (node (lf 1053937981860438178) (lf 17046683653) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 113812943986883) (lf 9371954918371161194702)) (node (node (lf 31338296188949) (lf 3277089) (lf 31338296188949) (lf 31338296188949)) (node (lf 3959840787) (lf 17046683665) (lf 3959840787) (lf 3959840787)) (lf 7315497029) (lf 16712016103)) (node (node (lf 4228128799) (lf 3195211) (lf 4228128799) (lf 4228128799)) (node (lf 33539064487979) (lf 123159530176596) (lf 33539064487979) (lf 33539064487979)) (lf 1794263) (lf 62129856929895))) (node (node (node (lf 40134926082057) (lf 140754200363224) (lf 40134926082057) (lf 40134926082057)) (node (lf 15503515811) (lf 3391869) (lf 15503515811) (lf 15503515811)) (lf 17248493729) (lf 12839366271999003951132)) (node (node (lf 10403094675) (lf 3252619) (lf 10403094675) (lf 10403094675)) (node (lf 15906218155) (lf 14227767303) (lf 15906218155) (lf 15906218155)) (lf 1477224663142154308) (lf 123710025212065)) (node (node (lf 119309428007049) (lf 3522857) (lf 119309428007049) (lf 119309428007049)) (node (lf 103916265447589) (lf 98967321215016) (lf 103916265447589) (lf 103916265447589)) (lf 5436465223) (lf 136905372803241)) (node (node (lf 14966579351) (lf 3408215) (lf 14966579351) (lf 14966579351)) (node (lf 1548349) (lf 15436824678) (lf 1548349) (lf 1548349)) (lf 14832804037) (lf 110620845065368920025317422))) (node (node (node (lf 630829) (lf 139104127525053) (lf 630829) (lf 630829)) (node (lf 10920724719606218129416) (lf 139269) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 1614019) (lf 139103322218653)) (node (node (lf 117108257235091) (lf 3195149) (lf 117108257235091) (lf 117108257235091)) (node (lf 4228243495) (lf 16912449543) (lf 4228243495) (lf 4228243495)) (lf 128107668971721) (lf 6913024067)) (node (node (lf 120407060603027) (lf 3211577) (lf 120407060603027) (lf 120407060603027)) (node (lf 1515577) (lf 117659824472116) (lf 1515577) (lf 1515577)) (lf 14966972615) (lf 130857723322538)) (node (node (lf 15100813469) (lf 3440993) (lf 15100813469) (lf 15100813469)) (node (lf 139100906021045) (lf 139653412798566) (lf 139100906021045) (lf 139100906021045)) (lf 122610110881943) (lf 140203773452463)))) (node (node (node (node (lf 1335429) (lf 141303419363561) (lf 1335429) (lf 1335429)) (node (lf 10773096719422698307588) (lf 3342701) (lf 10773096719422698307588) (lf 10773096719422698307588)) (lf 1564847) (lf 123709622395033)) (node (node (lf 9961593105864873607174) (lf 1153061708313116862) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 58827831861283) (lf 15033171973) (lf 58827831861283) (lf 58827831861283)) (lf 7822338331541218279556) (lf 123710025162959)) (node (node (lf 14429659287) (lf 3375385) (lf 14429659287) (lf 14429659287)) (node (lf 11879702701) (lf 15033171985) (lf 11879702701) (lf 11879702701)) (lf 129207314768067) (lf 1612345298024710182)) (node (node (lf 10537361557) (lf 3342661) (lf 10537361557) (lf 10537361557)) (node (lf 16711622837) (lf 116561655005256) (lf 16711622837) (lf 16711622837)) (lf 123709085556937) (lf 15906726061))) (node (node (node (lf 1351813) (lf 811059) (lf 1351813) (lf 1351813)) (node (lf 56628003266595) (lf 3539315) (lf 56628003266595) (lf 56628003266595)) (lf 12819308721) (lf 14967070875)) (node (node (lf 1187977) (lf 17249050865) (lf 1187977) (lf 1187977)) (node (lf 3020251173) (lf 1105937) (lf 3020251173) (lf 3020251173)) (lf 127008023060679) (lf 9371954918370892693662)) (node (node (lf 10330428896601853558792) (lf 3227941) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 33538661834789) (lf 102264782405656) (lf 33538661834789) (lf 33538661834789)) (lf 13758980293) (lf 132506789404873)) (node (node (lf 6375596059) (lf 3359055) (lf 6375596059) (lf 6375596059)) (node (lf 11584834534455804051498) (lf 136353669906516) (lf 11584834534455804051498) (lf 11584834534455804051498)) (lf 1794195) (lf 69826572574823))) (node (node (node (lf 110512261243017) (lf 1153058409375531192) (lf 110512261243017) (lf 110512261243017)) (node (lf 31338833174565) (lf 3506557) (lf 31338833174565) (lf 31338833174565)) (lf 1153025970829459616) (lf 123709890977997)) (node (node (lf 1220629) (lf 3350935) (lf 1220629) (lf 1220629)) (node (lf 12684992677) (lf 1785863) (lf 12684992677) (lf 12684992677)) (lf 1477224663142137864) (lf 123710025113761)) (node (node (lf 7969822186296669536392) (lf 3260715) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 101167217803412) (lf 117659019165736) (lf 101167217803412) (lf 101167217803412)) (lf 6375989323) (lf 1925227)) (node (node (lf 53328528793629) (lf 3539287) (lf 53328528793629) (lf 53328528793629)) (node (lf 68723570860077) (lf 16913219708) (lf 68723570860077) (lf 68723570860077)) (lf 990910679573102740) (lf 132507192090799))) (node (node (node (lf 1679505) (lf 139104060407996) (lf 1679505) (lf 1679505)) (node (lf 128104984289447) (lf 10200743941) (lf 128104984289447) (lf 128104984289447)) (lf 1613893) (lf 9298167940976408625308)) (node (node (lf 117110136316053) (lf 3326221) (lf 117110136316053) (lf 117110136316053)) (node (lf 11879702695) (lf 10200743953) (lf 11879702695) (lf 11879702695)) (lf 8560262138234951729288) (lf 13060772241828601151522)) (node (node (lf 120409073901723) (lf 3359035) (lf 120409073901723) (lf 120409073901723)) (node (lf 66524279021593) (lf 128654940913716) (lf 66524279021593) (lf 66524279021593)) (lf 1712209) (lf 1941613)) (node (node (lf 2617548835) (lf 3162467) (lf 2617548835) (lf 2617548835)) (node (lf 12685058205) (lf 139653681234026) (lf 12685058205) (lf 12685058205)) (lf 999917878962077846) (lf 9372026984762365821102)))) (node (node (node (node (lf 1597575) (lf 132507057856689) (lf 1597575) (lf 1597575)) (node (lf 11342749859) (lf 3375473) (lf 11342749859) (lf 11342749859)) (lf 17114325151) (lf 8265118743802991411352)) (node (node (lf 1302663) (lf 141304359002337) (lf 1302663) (lf 1302663)) (node (lf 102815948431523) (lf 15704342533) (lf 102815948431523) (lf 102815948431523)) (lf 47834058006599) (lf 140202833862815)) (node (node (lf 7895918115861830975622) (lf 3490073) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 11879686313) (lf 15704342545) (lf 11879686313) (lf 11879686313)) (lf 1679437) (lf 131407277777063)) (node (node (lf 12684894365) (lf 3342663) (lf 12684894365) (lf 12684894365)) (node (lf 12416524441) (lf 126457259802696) (lf 12416524441) (lf 12416524441)) (lf 8265082710607389065360) (lf 16175177933))) (node (node (node (lf 188423) (lf 25233924152) (lf 188423) (lf 188423)) (node (lf 96218610196643) (lf 3424633) (lf 96218610196643) (lf 96218610196643)) (lf 17248542897) (lf 1810525)) (node (node (lf 1204243) (lf 17249018081) (lf 1204243) (lf 1204243)) (node (lf 4094042157) (lf 11274616839) (lf 4094042157) (lf 4094042157)) (lf 7896134315035445444742) (lf 53332690051105)) (node (node (lf 101715094462613) (lf 3227943) (lf 101715094462613) (lf 101715094462613)) (node (lf 31339638464533) (lf 14630977560) (lf 31339638464533) (lf 31339638464533)) (lf 14832771277) (lf 128108608430249)) (node (node (lf 10805829787) (lf 3342673) (lf 10805829787) (lf 10805829787)) (node (lf 11584834533905444192282) (lf 123159664394326) (lf 11584834533905444192282) (lf 11584834533905444192282)) (lf 186923151433796) (lf 69826572574767))) (node (node (node (lf 237585) (lf 208915598770268) (lf 237585) (lf 237585)) (node (lf 31338833174537) (lf 3408255) (lf 31338833174537) (lf 31338833174537)) (lf 1597507) (lf 139103053766869)) (node (node (lf 46732801122323) (lf 3514795) (lf 46732801122323) (lf 46732801122323)) (node (lf 1433647) (lf 15435874311) (lf 1433647) (lf 1433647)) (lf 119311039013063) (lf 123709890896033)) (node (node (lf 32437673631771) (lf 3309873) (lf 32437673631771) (lf 32437673631771)) (node (lf 12416508055) (lf 128654135607336) (lf 12416508055) (lf 12416508055)) (lf 100949364644900102929465414) (lf 61030076801067)) (node (node (lf 10625756950164884652048) (lf 3342685) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 11658617006051033448476) (lf 131956428636256) (lf 11658617006051033448476) (lf 11658617006051033448476)) (lf 1540282755446259734) (lf 140203907735759))) (node (node (node (lf 1417373) (lf 210015244632158) (lf 1417373) (lf 1417373)) (node (lf 128105521225897) (lf 12080021509) (lf 128105521225897) (lf 128105521225897)) (lf 46734412161093) (lf 53332690001951)) (node (node (lf 7822230218758660702340) (lf 3260687) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 12819226795) (lf 12080021521) (lf 12819226795) (lf 12819226795)) (lf 58829040083011) (lf 15906414757)) (node (node (lf 981886983818403986) (lf 3522875) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 1515701) (lf 139650057355316) (lf 1515701) (lf 1515701)) (lf 53331750395977) (lf 68726792478797)) (node (node (lf 2886000675) (lf 3359079) (lf 2886000675) (lf 2886000675)) (node (lf 139100905971885) (lf 138555109113976) (lf 139100905971885) (lf 139100905971885)) (lf 136904298930391) (lf 62129856946257))))) (node (node (node (node (node (lf 155655) (lf 13577312605488510795824) (lf 155655) (lf 155655)) (node (lf 11208532131) (lf 3539303) (lf 11208532131) (lf 11208532131)) (lf 69823216705567) (lf 123709622493385)) (node (node (lf 385041) (lf 141304358887647) (lf 385041) (lf 385041)) (node (lf 8560118009301034123400) (lf 13422862408) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 13490495683) (lf 12913153249393488019486)) (node (node (lf 47830836387863) (lf 3195157) (lf 47830836387863) (lf 47830836387863)) (node (lf 8781505959783715651750) (lf 13422960712) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 129206509478091) (lf 129757942939812)) (node (node (lf 2214830101) (lf 3309887) (lf 2214830101) (lf 2214830101)) (node (lf 1515673) (lf 123157785346106) (lf 1515673) (lf 1515673)) (lf 101553901283135817486237712) (lf 13429788191944845393964))) (node (node (node (lf 1089541) (lf 132506789224625) (lf 1089541) (lf 1089541)) (node (lf 12148088997) (lf 3506545) (lf 12148088997) (lf 12148088997)) (lf 140200551866527) (lf 14967087323)) (node (node (lf 1695919) (lf 141304358904033) (lf 1695919) (lf 1695919)) (node (lf 129205167055019) (lf 16644087928) (lf 129205167055019) (lf 129205167055019)) (lf 98530627489893313900199942) (lf 140202699612319)) (node (node (lf 18143619768329) (lf 3277083) (lf 18143619768329) (lf 18143619768329)) (node (lf 3557187619) (lf 16644186232) (lf 3557187619) (lf 3557187619)) (lf 6241787981) (lf 1071984270166769830)) (node (node (lf 1302559) (lf 3490121) (lf 1302559) (lf 1302559)) (node (lf 34638710399027) (lf 139651399532616) (lf 34638710399027) (lf 34638710399027)) (lf 1794261) (lf 16980484269))) (node (node (node (lf 1368199) (lf 141303956185273) (lf 1368199) (lf 1368199)) (node (lf 15503532199) (lf 3187075) (lf 15503532199) (lf 15503532199)) (lf 12685025441) (lf 68725987057693)) (node (node (lf 3422740499) (lf 3195139) (lf 3422740499) (lf 3422740499)) (node (lf 11879686315) (lf 12483354682) (lf 11879686315) (lf 11879686315)) (lf 44535120453701) (lf 1585320401457250336)) (node (node (lf 119307280507017) (lf 3424553) (lf 119307280507017) (lf 119307280507017)) (node (lf 11363446580124630417428) (lf 136349643374616) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 8707854109071898132676) (lf 16712016041)) (node (node (lf 12819095707) (lf 3490133) (lf 12819095707) (lf 12819095707)) (node (lf 855787295844155546) (lf 138552827412566) (lf 855787295844155546) (lf 855787295844155546)) (lf 14832836821) (lf 69826438324271))) (node (node (node (lf 630789) (lf 141304224653533) (lf 630789) (lf 630789)) (node (lf 10920688686960707141640) (lf 57349) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 6644359235) (lf 139103322218709)) (node (node (lf 83418980732527781374738436) (lf 3227913) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 3154468903) (lf 16107233392) (lf 3154468903) (lf 3154468903)) (lf 128107132035269) (lf 9445746397715736690848)) (node (node (lf 102815008792731) (lf 3506485) (lf 102815008792731) (lf 102815008792731)) (node (lf 12349390998) (lf 102266661453876) (lf 12349390998) (lf 12349390998)) (lf 13893198023) (lf 131407546245323)) (node (node (lf 15100813471) (lf 3342687) (lf 15100813471) (lf 15100813471)) (node (lf 16980091067) (lf 131956831289446) (lf 16980091067) (lf 16980091067)) (lf 14967054551) (lf 140203773485263)))) (node (node (node (node (lf 548899) (lf 141303419363565) (lf 548899) (lf 548899)) (node (lf 1351717) (lf 3457387) (lf 1351717) (lf 1351717)) (lf 12819325103) (lf 119311307448473)) (node (node (lf 385055) (lf 140754603065566) (lf 385055) (lf 385055)) (node (lf 32438613270563) (lf 14362386518) (lf 32438613270563) (lf 32438613270563)) (lf 13758963909) (lf 123710025195727)) (node (node (lf 10268893331) (lf 3211543) (lf 10268893331) (lf 10268893331)) (node (lf 11215841098488869093392) (lf 14362484822) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 120410416439491) (lf 61029808136231)) (node (node (lf 6241361941) (lf 3195205) (lf 6241361941) (lf 6241361941)) (node (lf 16711622809) (lf 136351925076026) (lf 16711622809) (lf 16711622809)) (lf 132505178595533) (lf 132507057873069))) (node (node (node (lf 565253) (lf 9445818464107209818288) (lf 565253) (lf 565253)) (node (lf 25841275035683) (lf 3424627) (lf 25841275035683) (lf 25841275035683)) (lf 12819341489) (lf 14832853147)) (node (node (lf 270353) (lf 141304224751841) (lf 270353) (lf 270353)) (node (lf 1053944579064430763) (lf 17046741118) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 127007083520195) (lf 8265145767599913156766)) (node (node (lf 84626873552489231146975240) (lf 3293473) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 1482805) (lf 17046839422) (lf 1482805) (lf 1482805)) (lf 7315628109) (lf 15638257865)) (node (node (lf 6375612447) (lf 3260747) (lf 6375612447) (lf 6375612447)) (node (lf 33539064487963) (lf 126458065109076) (lf 33539064487963) (lf 33539064487963)) (lf 1761475) (lf 69826572574827))) (node (node (node (lf 79790579942186610048679940) (lf 140754200363192) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 15503581351) (lf 3416479) (lf 15503581351) (lf 15503581351)) (lf 17248428193) (lf 12839492374438441811996)) (node (node (lf 1220755) (lf 3260675) (lf 1220755) (lf 1220755)) (node (lf 11879686309) (lf 14228185172) (lf 11879686309) (lf 11879686309)) (lf 12101424440460528091144) (lf 141302345490649)) (node (node (lf 6789122479188201341064) (lf 3162411) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 101716973625493) (lf 102265856147496) (lf 101716973625493) (lf 101716973625493)) (lf 6376005711) (lf 132506789159081)) (node (node (lf 14966841503) (lf 3424599) (lf 14966841503) (lf 14966841503)) (node (lf 33539064504365) (lf 15705260138) (lf 33539064504365) (lf 33539064504365)) (lf 14832803989) (lf 132507192090855))) (node (node (node (lf 9887797121271134814212) (lf 140754468831452) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 101716168335525) (lf 1187845) (lf 101716168335525) (lf 101716168335525)) (lf 13624729795) (lf 139103053717709)) (node (node (lf 99516339626131) (lf 3244301) (lf 99516339626131) (lf 99516339626131)) (node (lf 7449468967) (lf 16912539772) (lf 7449468967) (lf 7449468967)) (lf 8560262142083443769540) (lf 6913024035)) (node (node (lf 120409073885339) (lf 3227961) (lf 120409073885339) (lf 120409073885339)) (node (lf 31339638497305) (lf 14631206964) (lf 31339638497305) (lf 31339638497305)) (lf 16040714439) (lf 1071986469458493610)) (node (node (lf 15100813465) (lf 3473761) (lf 15100813465) (lf 15100813465)) (node (lf 139100906021037) (lf 131957099724906) (lf 139100906021037) (lf 139100906021037)) (lf 14967038103) (lf 9372026984762366017742)))) (node (node (node (node (lf 1597573) (lf 132507192074417) (lf 1597573) (lf 1597573)) (node (lf 10773132750418740527108) (lf 3285391) (lf 10773132750418740527108) (lf 10773132750418740527108)) (lf 1564831) (lf 136904298930329)) (node (node (lf 1302673) (lf 140203706269886) (lf 1302673) (lf 1302673)) (node (lf 10994520702001000833058) (lf 15033475168) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 1630279) (lf 140202833862871)) (node (node (lf 10671546515) (lf 3408153) (lf 10671546515) (lf 10671546515)) (node (lf 11879702697) (lf 15033573472) (lf 11879702697) (lf 11879702697)) (lf 981897982156300482) (lf 1612349146650951718)) (node (node (lf 12684861595) (lf 3162439) (lf 12684861595) (lf 12684861595)) (node (lf 101716973658265) (lf 117661166649416) (lf 101716973658265) (lf 101716973658265)) (lf 132505178579145) (lf 139104127639757))) (node (node (node (lf 1613957) (lf 24831082546) (lf 1613957) (lf 1613957)) (node (lf 10846892702916925472774) (lf 3252619) (lf 10846892702916925472774) (lf 10846892702916925472774)) (lf 12819308705) (lf 122610245001371)) (node (node (lf 1319057) (lf 17249050849) (lf 1319057) (lf 1319057)) (node (lf 4094009387) (lf 1187975) (lf 4094009387) (lf 4094009387)) (lf 127007486173379) (lf 9371950412022486253726)) (node (node (lf 10330428900450345598984) (lf 3309861) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 33538661834773) (lf 109961363914776) (lf 33538661834773) (lf 33538661834773)) (lf 14832738507) (lf 132506789404841)) (node (node (lf 4228112407) (lf 3178833) (lf 4228112407) (lf 4228112407)) (node (lf 11584834534455804051482) (lf 138552693194836) (lf 11584834534455804051482) (lf 11584834534455804051482)) (lf 981902380739608722) (lf 62129856897103))) (node (node (node (lf 6198790635083801870468) (lf 1153058409375531192) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 22542605918217) (lf 3539325) (lf 22542605918217) (lf 22542605918217)) (lf 1153025970829394080) (lf 139103322218715)) (node (node (lf 29138736029715) (lf 3416479) (lf 29138736029715) (lf 29138736029715)) (node (lf 15906218149) (lf 1785991) (lf 15906218149) (lf 15906218149)) (lf 114912455614661) (lf 123709890961617)) (node (node (lf 7969822190145161576584) (lf 3309867) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 103366241058964) (lf 14631108648) (lf 103366241058964) (lf 103366241058964)) (lf 6375989319) (lf 61030211084387)) (node (node (lf 53328528793625) (lf 3178845) (lf 53328528793625) (lf 53328528793625)) (node (lf 68723570860061) (lf 17047437438) (lf 68723570860061) (lf 68723570860061)) (lf 1761367) (lf 140203907735783))) (node (node (node (lf 1286277) (lf 1153060608667254972) (lf 1286277) (lf 1286277)) (node (lf 128105521160359) (lf 10201636888) (lf 128105521160359) (lf 128105521160359)) (lf 42336097181763) (lf 1826911)) (node (node (lf 117110136348821) (lf 3162383) (lf 117110136348821) (lf 117110136348821)) (node (lf 12819243183) (lf 10201735192) (lf 12819243183) (lf 12819243183)) (lf 8560262142083443769480) (lf 15906709701)) (node (node (lf 120409073868947) (lf 3391803) (lf 120409073868947) (lf 120409073868947)) (node (lf 1405154423310975000) (lf 131953475846196) (lf 1405154423310975000) (lf 1405154423310975000)) (lf 53331750412361) (lf 68727060930667)) (node (node (lf 2885984291) (lf 3195235) (lf 2885984291) (lf 2885984291)) (node (lf 16980091061) (lf 136355548954736) (lf 16980091061) (lf 16980091061)) (lf 123709622509781) (lf 9372026984762097385646)))) (node (node (node (node (lf 1335443) (lf 141303419347121) (lf 1335443) (lf 1335443)) (node (lf 11611185315) (lf 3408241) (lf 11611185315) (lf 11611185315)) (lf 12819325103) (lf 9150593986187843240088)) (node (node (lf 1433735) (lf 17249067261) (lf 1433735) (lf 1433735)) (node (lf 129204227498147) (lf 15704563818) (lf 129204227498147) (lf 129204227498147)) (lf 56630151028807) (lf 122610245099727)) (node (node (lf 1253401) (lf 3522841) (lf 1253401) (lf 1253401)) (node (lf 16174686381) (lf 15704662122) (lf 16174686381) (lf 16174686381)) (lf 5167996997) (lf 128108608413863)) (node (node (lf 12684861589) (lf 3375433) (lf 12684861589) (lf 12684861589)) (node (lf 16711622825) (lf 128656283091016) (lf 16711622825) (lf 16711622825)) (lf 8855378520966094717072) (lf 16175177901))) (node (node (node (lf 319495) (lf 25233924152) (lf 319495) (lf 319495)) (node (lf 11342766243) (lf 3449251) (lf 11342766243) (lf 11342766243)) (lf 17248542881) (lf 53332555767885)) (node (node (lf 1543675923) (lf 17248952545) (lf 1543675923) (lf 1543675923)) (node (lf 7315267629) (lf 11275395112) (lf 7315267629) (lf 7315267629)) (lf 8486430125394151096454) (lf 53332555735073)) (node (node (lf 119307280507029) (lf 3309863) (lf 119307280507029) (lf 119307280507029)) (node (lf 33538661720085) (lf 123155503644696) (lf 33538661720085) (lf 33538661720085)) (lf 15906513101) (lf 16712081641)) (node (node (lf 10805829783) (lf 3375445) (lf 10805829783) (lf 10805829783)) (node (lf 103916399583387) (lf 126458199326806) (lf 103916399583387) (lf 103916399583387)) (lf 186923151433748) (lf 69826438324327))) (node (node (node (lf 368657) (lf 208915598770236) (lf 368657) (lf 368657)) (node (lf 31339370061861) (lf 3441023) (lf 31339370061861) (lf 31339370061861)) (lf 4765294659) (lf 121510733455517)) (node (node (lf 29139004497941) (lf 3547567) (lf 29139004497941) (lf 29139004497941)) (node (lf 3288719403) (lf 15436144742) (lf 3288719403) (lf 3288719403)) (lf 128107668906183) (lf 9445746397716005191888)) (node (node (lf 32437539397651) (lf 3375413) (lf 32437539397651) (lf 32437539397651)) (node (lf 12819161239) (lf 131952670539816) (lf 12819161239) (lf 12819161239)) (lf 14027448523) (lf 13355938164705535475786)) (node (node (lf 10805829789) (lf 3162463) (lf 10805829789) (lf 10805829789)) (node (lf 11658900734477227884572) (lf 136354475212896) (lf 11658900734477227884572) (lf 11658900734477227884572)) (lf 188022797295638) (lf 140203907735727))) (node (node (node (lf 1679517) (lf 210015244632126) (lf 1679517) (lf 1679517)) (node (lf 6789194545579406164104) (lf 12080685108) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 11953832472922519257092) (lf 69825498701903)) (node (node (lf 7822230220957683957892) (lf 3293455) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 16040452267) (lf 12080783412) (lf 16040452267) (lf 16040452267)) (lf 1486230763086635074) (lf 15839592644)) (node (node (lf 1286173) (lf 3277117) (lf 1286173) (lf 1286173)) (node (lf 12416622761) (lf 109963645616186) (lf 12416622761) (lf 12416622761)) (lf 62127843418185) (lf 68726792478765)) (node (node (lf 3422871587) (lf 3408231) (lf 3422871587) (lf 3422871587)) (node (lf 139100905971869) (lf 139654620758136) (lf 139100905971869) (lf 139100905971869)) (lf 123709622509721) (lf 62129856946225))))))
set_option maxRecDepth 524288 in
private def p2474030 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x214269bca4f12c134d633b8d338aba21f2698c583154134be3d180829a5b20fc695c1391a53290c693c9f3123934963da887e8d2f1a5c4494d238f7e1c62690c8d91479248652389209a3f16b45484d0f91b228f441e4c879102156c43f4923879a21ca0b0ca491245000e0d881030252000c63f81d3190e2a540b08403083210542068aad150219ec68c8aa50712343c554888114b223844a1895f133e26fc68d8d1d805e00b40148d0510a22a243068269150a29e426884a119ea2a6268dc389081a2a04219802d0052319c53e8351044e33da687c02d0056346c53e8325068e343c4af4d1b871222c44278a6f07ee31b41a8845b04e60b3c39f83229a3319ec68b416182c22a94464c38906c90586016802b005220fc51d8a4111ae236c4b0894902c2335c53e834b079a115422b83850612341a0b0ca9502c2056c4648a8106ca11141e248c9955220fc51d88d712c200b46338cd714f905860ad81611a1a29f4664832519f62a020b0c06314da00b4015800114ce227c45a883f155a2a8451c8a3b0cf6238446b8a5912c2220443e82f10f76025447c8cd7119229f4491834706960e9c0b04c8780c629b400086b903ba321c4944d17907e345665a88809a27176c2ac887c9a231eec43e4d0f91c229644404d0d87ee0df422a4d0b86421162684c68f0a2618ea683c26314f13416017802b0b81340e2688a790942091c54c4d0187060d9267fc8db129133f641b895f14b628aa66ac37f19a933ee1f383c499f31e9c0414cf784d229e267ac73b19e70e7c4274cf18c821712677c7d7112133b6337886e99d728ec674ca4f1499339e46b8a4d10c133962fe8ce3917a2132670c5f910a5337e1c4841906c9337633b888099b70e544274cd991ae27fa66bc37d06c9335653c8cd3805a00a4653c9b504d10ece65389488757250c134436194da299c41f8a3911c22964440887f0ab633521a0c32108b5019e3d58722800704a40d8810300ce000c63f423998e20d0a001ca79045a000c552838d06cd000e11c8a79045a018c001800114ce100c176823712762324491816107660eac1a08a7d06fe0d8211cca79045a018c001800114ce334c66b823912762324663892314fa0c940b04cd799a6210451c88e114b227f44e588351902018c536800114ce331c1b58a7d064a2a040b0842312462ab4464887f11f233563e5809492d3237c4b44cd39992331c53e4ccf999e2702668c8e114b221fa667c8d7199b28ec41f4ccb87f2020a664c02d0056210451d8a4f12c20d1a663c37f06cd331646e89c699870d1c4e38cc193e6259a65fca4f138132f6659899e997722cc3cd887099731ed44218cb790fe32d651c8cb394b62962658c8430e2232be6328a38995b28f451f8a209957127c3884ca9934a329e5128a408abb157452c4ca5946e24f2634c8b1135f0e244274067845a04a40d8810300c629b401680290002299c0338aa518d209b44a1894511c2235c52c8961194a2a040b089af12460dac2a488c90806108c47c8aad012a0bbc43f4ca598da327c53e4ca3864a0d1a634c22d00c629b40008a6705c231a463d4c8b876a31f6470897498d3152463449af935e0daa634ca6f14d20e241b48417082a02a2033c129005a00a4033826d136b322c4a449af94de29a4210841f0151019e1708c7f025206c40318a6d0002299c63d81b118fa019c2aec8e10a0328e4420406785c206c4033806500c629b40028001136a27f40b189211246249c46288c911a224a44ac890f127626bc0ee831118d21edc280855c98fb0b8463e4ca1913e21ba63fc1b100c600045338c7e993f0c9464ec02d00560d1a64dc38910a1326618481d3079a0f4c55483891162116a64bc741192b124427c4c9389a232344a54c7b812a31ec47c4c918e5a2132647c4d1191b23744d34c8b91b632265208842990f23144908162990b1e444384c838c1a2132640c4a50bb6156c3884c7f821a31ec4874c7d80c6000c0008a67047624ec63dc8c91246058a63cc9cf147e297a63bc3951176213a63ac8fb133728dc4cd4c73950a12842684341805a00ac1a08c7190823116622896098df0fdc22d4c6d87060d9a635c73311722132634c0030002299c086823b094a1bac3e0871092ab285c4aa4c67864a0f4c1a14c6594b627f2625c8a30c2e214229bc5371895318e230851f09fe11fc4d58a471319318638187010a861e7c0414c5f8e061c042a1849498af15bc62b4c5d8fda15bc0544c5b85521dca62cc2410e761c92504ca4b14b6282262bc30501513156211889698a70a8c1e54c51913e2242627c7ad17b1313631a83ca989714e44374c4985360f1a623c4750b7931165278a3a988720f45ef4c41967e038c5b84c3f944a280a607cc0f002130f621183c4987703542df4c39841e1c1261bc411078930d661889ca9867232406e88c7002130c647089be985f16d42d98024985b19840414c2b884a0f2a614c76d0ee60b6429c8082984f23e4612c06f184723244764c218f5a1c4a461c8c30021307e28a8770983b039460dc01100de230c52388ea983322644474c179132224260ac8e1182728e441d479988460f0a3cbc7990f2e020a608c3e10789303e04a88c7149223e2606c8f90129302e42e8c0991b22942603ca2b14b628e2602c46b0ed5300e12387248abb129433c857b0ab9) (ReplayFast.packedGroup 6 0xb401488530e8a2a142c184d51abe268454088d712c2319a69eca4f1289000e552812914fa000453a8103151a181468e8d1b0b4a2a2469e8aa90c82000c1e98d5f150134f62d28a891a7a235c4d0802f005222b44298aa11acf1d146bc4d3d805e00ac6bf4d31845a0d9a68fc73f1a61000e016802b00053476000838f14e9341e33d8d5b198f31e42ed43ab947e273a094ccc7075634e40008a750206184454481291a09340e61a85da99ef296c4e543ab998e000453a839b020622f445888a511762a545548aad154219ec62583aa99a730c443e4c4b8c2218645448a851a0a19042c189c31a921b02094c9c511b604a2267c00114ea0e6c017802919a62ab4625889911422a545548aa110a6184430c8a89150a341432085831382235c4d089eb099e17643604cd3800229d41cd81031b06214c308861715122a546828c311ab5331e546800114ea0e6c3028851020622f445888bb152a2aa46be8aa080c7074c0ab4001820600045528cc700c5252604a840911fa285c4c2491d845a1c5a46ec5750dc90d8611387430e01018e68f8001154a041c0818063155a20fc20c802d0052290446d894906ca0dac1c2822d19ed018e0158029107e28ec52188d711ba258448e813900c6334c53e4063907e290446d89491472238452c806314da00b40148a6719ae0df42018367110221fc6ad822d0d06077449488c511ee0d8404a8a9905ca091c6834cf18dd63356250871099a7327c5408d5f081a0e141b58a79045a334a651c7890e0132662a78d3c86c30d84201836b06ca08b466a434187220d024efca4713bd31ce18b8450928700bc0158cf092030f841a848d5812a235448048d191fa23444f18686825325244d28d028003347c081800106da04a44a18d6b0206347c000836d0252250c6b488e110a229646398a950c262a143048a891a0210645568403005e00a468289c111ae26846c34c739a02106455689a78806356a4a5c3d3076d250e1b6802d0056250c4a58a7d117a22c445288bb1abe2a545548aad15422a0433d832507a635b41a48a8912c2183446b8a8513d625d62c186c69297250c6808403117a22c445288bb152a2aa45568aa10cf6356c52c88e113d21b1c36185830c822a143068a8892870db4429894314fa0dbc6b7494386da214c534802f00523404636840306021d1c45e88a5117610cc54a8aad15420d446ad820714b209444708739133e35e2424c9fd14b6267a000c0290056040c68f800110920e246af8a81194604e44a18a7d0712357c5408325005a00ac014834712be25844b388e111ae23744ba89451342271c68e8d67045a29e41b4826d080632641db49439a3e040c000884919360e244278029023e00b466b8c6d0806106420a822d155a324c53c8269129623744d38c7315321ce44a18a84994700b401589171236235c46d8961129226946818ca314f9250e01780291286252c47088dd14b2269c6c3c8810bb21342424c8491a3722f454a48499b12212445888a51abe2aa45568a811b0e29f466b8c6d080608b46ad8a5911c2250c4af8d1a9b1322c4452838915522ab46af867b1502361c53e83ab8756214a6c3c02d064a0f4c633895f11c225d41db840306c90eae4528aad071200b40148cd718da100c219822d11020d4452c827311c20eac53c4d8586da21426c1c4031a0136064e08a4f13d535fe4e085c09a3f347c5464d7d805e00ac0148d7d150a160c2d28a890c8217144e088d7134227ac26786c1092e19dc2fa4d7d8e8a35ee1c488529af32a142c184d49aef0e0c42943ed87da21d26bac79d010525361fb887291bf237c4a64d738f1220b24a3c7c910f9232651f894680070d2c1d788608003000c081800111922a926b8c4910dfd23264648cc786ea0dcc53c8a7d198e08fc5348027185e2a42697c79d106531fe3d08d2e9813106466b48c9805600a469640018206000420188c8875f30244b1400198fe000c08183af06da000455688a5083234046b54d6f8e8e29e2647cc8f140935b63208d471a09359660489c28003040c0018c7f075e0db408f8d651ad2238452c80011ad729f41b78a7919271d1c42740018362040c6368d011a7208b420a884f0e8e29e46b58a990e722a140d8802f005a00a444080010bb2324c1334d6b94f208b4016802918e6269c46e894b0002099a6b4c36d023e267c6b48a7d06de29e46b3cd67109d35a64cf8c6d1a0234e420a884f1ace31cc3968a9898e729a40178029004e1c24128801f040e0d441aa83f501f618346394d67805e00a467a875118e62a626b2c3af06da22f445888bb152a2aa4550867b1102296447089e90d8e1b0c2c18641150a2a246b1c60d1ac31d144294d5d9a0a2a221d7c029005604e448d88db1292269448a88e114b235746818a7d1a9e245c46b8961005a0e246af8a81075e0d1a6afc40d06c934ee12387229a0700bc016802918da0e0c116884f1a7609a46818a849abb22f44528a95155a356e33d88808003018c536800114ce220443f868305ca31ea6acc7eb111d355e25a87209aab091c6634d5390fa354665989e89a9f00b4015802902720d2c6a6cd37122d352e18080a89a9323644f64d47938e218446e8a54986330c452c4d458e6621326a1c91d11ba290c41f4d418cfe34fe3638d3d8aa221f269dc02d00521d4467b4d39872a)) (q (ReplayFast.packedGroup 6 0x22944284d4591763512785ca51134728fc4d14f09917e2c8a783c0bb01721dd439588329e0b06243614f0386ae2bfa780cc3f0e213bfe454888e9dfb1eb43884efb8fc2223a77cc7ab0ed93bde7748b1a9deb03441e24ef38e221eb458f4ef18bb61c44777cc3f13a13aa605c80b708063aa273bc0bb01721eac4178e770f162c6c3df8b1e9ddb399443e4eeb82a22bda774c7b50e213b9e20183629dcb1cb43914ee38e8a3252770ce491085325605d80b519293b7e5308edd9016288e5128a229db712842c184cc9db322644388851085a224a76bc0990136219c3c88c910fe53b560ac8af69da720ec768cd6d0b793a8e75185da9d9f1e6c05d80b9115a1cfc4194ecd844e3b2e39887029983271c66083449d931ed42508ec7998e21f2637c0b9016e0e5463745b7803e008c2db4ec58e8220ca47dc8fb01293b0e25085e09d831cac37f4ebf8206053a75ec9ed0d9138b61ba8e2d15f53aee44f8da293e327cc4f84eb98eee217275bc4f1160d282650487609d6b33ac4324eb39bee0d8a758c4971d5f040c2f14ead8eea1c02755c8a5017202dc20c8ea987121162753c3d310c13a9608185de9d4733dc4f44ea18fae1f4458d86eb163d3a7e3da887c9d2302ec05c8e909d3b31945254e9b90063a6652c8e9794b6287274ac0f502b13a4e68f88609d2320cc41887750f563a3e42e8e8d9a3e21f2745cc0b10793a263da8e789d0f10345814e858d862184741cce913d53a0605b80b5022a39fe1c781569cfb1eb437587109cf711d42784e799b1621f273bc0bb017222b439988309ceb1cb43fb4c7598ea0252739ce691ce328f441d4e6f896a1ce430084f69cdb18044294e6b81c60d1a734c5830d81399e0718e4c99b333645164e6594be280651f8a009cc702dc05a8e61822a397e1c381569cbb038c6a44e5b822a055a72cc36d1ba1238625085830bb6272c47089e90d81374644f80b9016e374272bc387029d39564e68a4f145938760718e1c986b176c61a85bc9ca7055c57b4e51817202dc1b68dd09bab03546a4cdd5107d28f66a48a3c9c9f0f344304d039a0616fa726c38f15ed392e1ba88409c9333dc51c4e4781aa038c1a98afe9c8b189c5894e4389ee2c1a720c097156e034c08e4e3f91c2272c2ef4e3d8806040c6804e3b8c7a1b9271cc6910dc9370e05c80b5071a370a71bcb231c6b1ebc43e4e338f5621f2718c8b5105d38be1e6887491b323644e185be91d701bc27f89ab11d538b605c80b506da370a603c837180e2102715c24d0e5138a612687249c4f226c4374e2598e20d2a711c7bf0e2138863d78e1f8cf621f270ec38315fd386e1c183509c33160c4014e178b06203270ac4a10e29384e3df87129c2322cc4374e0f962e3836320885c9c171dd443a4e0987ee0d42703c38306a938165598a6f015603640708c1a984f100c1b548c79492231a49ecc270129233604a88fb119a24f411b4e038eca1d8429184fe9c030e641444dff8cba2c4a6fec0df068937ee07185c0982b30544fe4df9883222426fbc22d0e2537d632b8b129be723ac0374df186da21026f7c6770dc937b605c80b706da37ae20684509bd3374c4304c0b981628f26f3c41308ad379630c8af71bc7038c2df4de186e620fa462cb2f0d222c4a461c8c51185377e20183cd08ad377625085da9bb7302c4e14dd99076038c6eacdd51485375e52a8dd5998a16fa6e9cd0f14a1374620c84589b9f038c1a24dcd8eee372e42e88d791ae29326e4c4f3160d371e04a87cd11fe279450c49ab948e26aa676c8b51b8e332c3d08cec9b8f21cc438867118fd34be2cc8d2e9b8b0e146e1c247050d332e1fd8cca9b8314fc29d86fe9b7f1f6c12587229b7b0e141b14db79b6e36ee33587a510dd36de67c8db69b7307b433686e29b6f21bc438866d199535fe25d8d7e9b6b150424a4db39b662e6c2fe8b969b6718043098bbc9b5f1f6c4184dab9b561e943d38dae9b6336ac3d187a11b5f30b40418dad87f621ca6d5c86f10e20fe46164da986de369e02681389b4b06fc0e58456985b198c6164da38832224a6d0c39d03de055a6cfc6150dcd36761fb83529a7b12cc39049619a7a25826cdc7350e45366619084529b2f08fc1b34d95951236446824d938b8236464e088d791ae363e51d883a9b1b22046c5ca5f1b13348441d49a5944a26926c3ccb71075236e4d288db1b0b290441d4d838d2a12c42fa4d7f8fb21c826bec7750dfd35e612683669adf12442ea4d6d997e28ea6b5ca891acf333c6824c8f85aa020a267c38f10a104a61cd884e80072a9400184cf0251312e64787108253000453a8c4b1b0a00bc01481289a3b23844e585da98970db442744cf80062a94267836d020600bc016802b0052312c45e88b111762a545548aa11abe2a0419283d30692258446b89a11acd312e1b6800114ea22f445888a511762a545548aad15423474546867b1896214a68ec36d1a3935a642e8d1f9966292a68ec00114ea346e3028852899f29f4001836d154a000453a810314de29a401384cf108a34043a28747087e016c0ab44cf800229d44298605099e2a32001caa50006000453a838f005e00a442788510253186430b8129150a2a544e088d71342347c26a41298c223572001caa50006346c68e812914fa000453a81031162229445d8aa9155a2a8433d8c4b005e) (ReplayFast.packedGroup 6 0x2346468809491e701bc4f288f29f2b36245104f938eea1c127c8c77710bd3e3e415853f10613e362c18e9b1c3d3e2e0e184589f1333a44e64f879c6a3e1668f8eb89f0707b422b48c7918e0042611c30f00de308c4ad4991946e26427c0c20f1ecd263e524898e9eff0f9c4384f7d892e178a7bdc0cd032a03fa7bcc3e711813dde10583c29eeb1eac7b9c4970e413dc674c88049edf015430c81569edb347c42f4a4d949e293442f4f6b8fc2225a7b4ce3f10753d9e3ba87069ecb1efc43e4f6385520f0a7b0c22712013d7e0de819303e13d763a6884e9eb7297c33d89cf947e273c2ef4e97900627f674b89fc9eb31d447364f57917e166c4184f558cf6177a617c38506c608fc6174e3f9c7e28e2617cacf151630bc5d54f53900a217c7a8cce9143d3d3e24786fe9e9b08b47a5c10306d130a61e583c3032e30a27a4c3e108a13d1e3ba880c9aeb1e7c6ba4f45861e025447b8958932f291c4cb4f43848e0d8a7a0c24d06d53cfe25987249e77128479d883a9e7b20fc79dce490bc53c1652889ed0c8e3c144304f398d0a2202780c8351e0221fa79bc6710cde020a79ac66b0cda020a799c6790d8e3cc62a685da9e5f111421983629e5b160c3d68f2b8eee200a794c35506a2067c07d4f27882e044c1b24c5f98be3c9601b8702945b28b441b4f23898e1b02790c21d0e01312e0268c4a9a97011c6a54f1d8fbe10944484f1b95ae02a2789c73f0e0d3b662eb8f109daf2bac0544ea38d563a4621588928a3318ec239851899b3128441b8cd90e2123de52388f69cab11ac28c4e4397a618345cc4de5906e39542ed4dc98fc2315252cc7d71dfd272e04a810b11fa285c48949c7864a0d0a4e1c42306d5080e4e18e431e222c4c1018657162e271c58d85d7017602d455b809b0c7a372458384a113962cbc748867b1d45272e4e18e430406391460c8ed71db1270e755863d1c8a3c444e382031626195c58b865d1616390c7898b23013229cc04d8075165e1fdc33d8de510ce211478d8a5f14b2272c51f8a5b08ea301424a89c3139e27a42e286190bbe1b0c0908af69e37271c58d8e4316461ed458982030cae3c5658b8e1f1e2137964e38b1b1c862c8c59787b51626080c32b8b171e2219ec31e865d161631bc43e8aff14be296451f8a5b138627a46f28e91160d3c4e5918b1b0132026c58f87f30f5a3064597867b10fa297c52c8a3f14b6270c4e789e90bbe3a443618b070c322bdc75bc1210b7d390e7678202940702ec05a849709423ada1a7c34f0e05080e10189c18b4e2c4a101cb2b1e22271c58d8b131c8a02ec05b807100ea18f45858675117a1b9c30b861315ee2c1c25082031646280c72187170e221bb437789c11c0b3aac5974dd781c6375a4e0c22d1c8602ec05b86e70c2e2bdc3098b0709423c4c42589c1149e273452e85e110fe040c20183689383270452685bd0b7e217423e87831c09390e3d587b5111e2cba501c099156e27fc5018a4f144a27044e885bf0bc20354071810315fe31b41c1884f06aa1d1c110825084072c6c25080bb01721cfc41988310eea1e243d58b1f0dd6080c52789ff0e21080e4e08a4d141628b42de85bf10c61d8441b847d08f2080c15b8e049b931d1427c84f7090e130a4e5c0bb016a297c52c8a3f14b6273c4f485db1cd2125c6e449c7938e1cb478d8b1716263c445398ab70c7a3c54595865d0f222c2c37f870108ea16f44df8a5b13963c743f08b2f0cf6176c24b8e430e493c7672187229e2b3c6c589807100ea216478a4d73817602e43e78d729dc718347714f1b9c8a02ec05b8f1b160e184c45e86e69e373c4472289c716263c6c59786571656194c585872d0bae2adc04d863d098a3c743d588bd1e2702ec05c80b70dce185c57b8f13137e270c52d8a3f14b2294443f8ddf10c13c4e5398ab70b7e16f407184751e262bfa78fca3f13853c7639085b309793c6e4518efa9e33376c2de4f1794a2217278ac5a70ce93a465918b2f0cf639a24e3c72d138d399e2d38b0a9c3b176426949c7938e213445d8b1f138e38747888b130c7a399c5858653114a2c5c5958b230eee2cbc33d8d691c69399e58f89c71c3a01d403885b9117a19d2721c207185d38767888b13017602d431e8657162e213444c88ad165e2c8c3d7867b10fa297c52c8a3f14b6273c4f485db1cd2125c72149c78e5a271c45d89c7114a3a424e3c9c700e601d44278e1d0f522c4c039807114e62adc03a8f150cea184c37f8701092a399c0118469045609bc3924e9180ea01cc4e387a9013201c404d87f50e423a4433a8f158ba61bfa748cf110bae2adc04d8613097a11a437f4e1d909e2cac58980bb017218f478388310fae2cbc7488b170ca6185c5858af710ba294451f89c31c3a16fa748cf11165618f433d8e90938f3b3c7888b130e5a195c58b8b1f0132026c59189c711322cbc3fa867b0f5e1c8443e8497198d271e396884f0706271a789c7031ccf088461749c78c7a39147888b130cae1974585872d109e0db42eb809901362bfc73383a115ee18740718de5138e27cc4b38f130e06136439287210fea0d6c4494f13962629cc55b820f068e0c945818c2f0c5e08241e44e6786da2c4c32e8b0b0c7a0f3443686ff0e0211d410785bd138e27cc4b38e6706953c465898f0f8b5a2c3a48cca3f12313c067808a609e1b))) (q (q (ReplayFast.packedGroup 6 0x28ec52e9029204f21f43d590271c6a1efc5fb8be920631e6c39586ff10521c8424884930ac21672817c583205b0c2c405502b880e101449e502986e220f2813caa7164e40445f8502590fa38d43df8bd107122f34811c733109d40860818364a03f0db41a2501d918e243c085501b8c22133a80cc90911dd405e18481d308b1405639c884c98eb0104202887d0ab231d42545013816602bc3635011a00a19c4337900f8f2e332c4384f1b96263c6a806c9f10bb6265c360401188fe00444ca499788ce15342df85bd01ba131c2928996a01718642675009864a26ca803c38f109d4016437887307f61e5a4cbc47f131a265c46186ef0951400e20289caa003076c7ffc8d312593ff649481da9a831b0c6a0863f12793fee5eb8bcb1ff319ec5dd4ff78d521aac00e4ff58ac615b427b4ff3855230a27f8caa517be2ba45928bf7168e1b0c36081d903ae3fbe2c0857b12793fb65e08bc3177e1eb43b04feb81ee3fa61fa83529fcf07240bd4fe586ea01341364fe3838607c27f0cd750106124c3824fdf85fe0c0c1064fdd84961ca27edc2a90f1a1db27ecc78d0ed53f5e05385690ee629cc1554f258e6a1c82709c56d098536de3758e1299f72fd45fd8bed189f1eb43af4af3806a3c92577c5710fee2bae05186b48d6300d401983548d5b1ac405286ac95cf205440d876a95c7073408e4adf891a13c256dcc4f17b52b5e05a805a95a72a9c593808295972b2c5c24acf82320d92565c85f07a62dba563c32305a60b1c3b64ac3808a011c1b44abf8092011c3944abb8eda1c14534c20914d12ade3068ab58e72214a539c76b059a1dca534c2c90455296e60284930a2e1daa527c8b71b6d0096551802494932a3c5244a479516291a51fcaab147d28de54b8a36946b2a9c51a4a33955e28ca518ca9f146128be5438a2e945b29fc5164a2b94ee28aa512ca9b1449285e53d8a1693f72a0c4fd49f9952627e24fac40d19f5279653989f4931329c44f240438062010a01cca6b007102a6013898880b700c402d40578062015a02cc03100b101460568050809f02b40274053815a014a028c03b00a1013e01d804e80a700ec029401d803a02a200dc01b0151006600c80a8804b2b9c0124a4995a60092523cacf004928fe5778024946f2b6c0124a3595d60092519caf3004928c65718024945f2b2c0124a2d95860092515cabb0049289656f8024942f2afc01249fb958e00924fccad7004927d655b802493cb2ad4012409f813e009204ec09d004901260248024808f011c01240438086009201cc039004926265348024814302840124045808a0092037c98900dd00464c4801092632624498494193122502474c98911d102564f28094937727944dd492f93ca24ba478ca1711e1234e50b88d2919f285c4674993942e264a47eca3711f9232e51b88ca92df28dc4b74935946e24d2488ca371221242651b890891cf28dc47346f594921bd24ecca4913b126b652489ac92a329244a849079492241a47fca4711fd26065238980929f291c4a74939948e24e2486ca47121927ce51f89f49367293c5164977949e25da4c5ca5b136503264c580c892fb262c4be491f9316247a4e9c9f313a514c65128530906f28d441b49f7946620da4faca2f106d26ce5158836920728c441b46f593ee1bd247fc9f50de923f64fc86f491eb27ec37a4531936614c2064c9030191025647f809491e323f404a406f91ea01ba477c8ef00dd234e478806e8023234c00848cf919e0042465c8cb002136c645a8db09fab1eb46784d238dd6348a79fc72f1e7d33ce3a38cf29edf0e8c7b74f27870e3c9a6dcc8b71b7131760248c5c862302c4188431381620c4a0edc0af03b5077605781dc81cf00ac073430f81620c3a10bc02d042d08560168214821b00f4086410b807a042a11bc03f046d08ee01f823a894f010425344ab808212aa254c041095111fe017847e98c700bc6314481805e12022c2c0b30b0901460148050809f00a40274589816616222c3c0b30b0d014e01480529cdb1d147364fd391623dfa7e8c39512013d861c88f6098df22c46374e818c0a3a026b9c72b1ae536d601b8db49b871cec6e144c38092130a25ec0490979130602484c0897f012425f405b8086016a2d1c0bb0b45167605d859c8b4302ec2d0459f8176167a07cc03301f103f601980fc81f700cc07d40ff806603fa191c0b90645015e021805680b3010c02c41f1816e07c262bc04918ad0476022811c892b00dc24a410180660402128c04704a108ae01a822a9ebf02dc7af4f7b80663dea72ac5351ca93f3e3a388529f9b1e4c3804fcb80aa055a7e4c4bb0e513f1e37286df03de18827e2ce9910fd3f0e3c588709f83144c3b54fbf8ae2158c4184fbd905615944194fbb8a4e200a7dcc5130fc61daa617c40d185d3ede28985729aa335443634a0f944a283a7d6cfad107d3ed602a81589f6708941444fb18aba387a7ceccb31c69258e51f89629417293c50548f983261152476cf9f0f8a025447c8a4911da3e743bf877d00dd3ebe3c9876b0a6a1bfa7d6ca4d14753eae0e483c49f53035c099478d8f1a1e3c0414fa78f2e21c27d2c18f10c123de47b80949f470b341564fa189a6135422f84809f3f191c1ed88609f3b217c42e83db07b219140374f9b8d0222027ccc0df07b60d127cbc18f0689) (ReplayFast.packedGroup 6 0x435e8628213005a40d433d8681064a297c53089631446431c86b90d91e1e36aa86fc6631b5943663ba8a6b14e21e6c86a8aa2a1af21c443783cd07f2080c1a28c2d01c6435a81ad0c5064a21f452f8963193a415486c808b206a271c1a383cd01c621cc31e8203201a436e6d590d7951e424453b5035880e21f4047808b010a297c4b19055218e0c9464e8a6313e229744bb820f0422436c86b8873079a0d141db83b501ba06a4361863f1be640d44f950d7864a21f452f8963193a298c4f88a61144618f4101900d0eea36ac3cd8031006e435a86dc32510de080c86f50d9a18a21f452f8963218e0c9464e90db1d5243644e383cd10e6438443850d990fa297c4b18c9d14c627c4107821121be404c8708873079a0d1486c8dab01ba18fc5358df313e61e4446186f1153d438631e90d8a1bf297c4b18c9d10e221bc1e683f90c7a0d1461680e3006e29ac53b8c9b0e0e4034302905aa1b7431443e8a5f14ba25dc4b190c7064a327486f83cd138e0d141db821101ba058c492892721b62acc10188cb10de43443c88b1ea1b736ac1078a5f12c6431c1928c9d006e29c4469863f21b61c1286fc87d14be258c1928c9d10e621c431e820321b1437630c9014a1b7297c4b18325193a43663ba8a6313e229845118dab006200dc535900d0f36435e5478aa31cd2200c54385750e8a180427c50d5900a200c1858feea1a71cfc42750d18de227ca867c67b219b16b45aa50cb8c86432607285bea18f0c941e880e50689431653d8afb1b55430e0e18456a183007400c8046a17f0d140c183b6a17b013413550bb8de226ca291c7610a461d92837c7030dfe081c83750b982c2254414c83bb216f03040b150b58f2a1c12859c04d09a942c639587009c6f1e443cd8e37163d403e812900f215f169c5db50ad90fa26bc39f872d21572fe43da8beaa153169c5dc500f8b4e403a853c2eb18f542962d68ba8a01f2a2c5858daaa00b40143308663201d428e84f83b6a04b40945b750a18e8a1cfc5b48e6916ed40968128bcaa13f25f4532509b81c6424459f507b935e21f4836c72d0e7e414e5ec87b517b9409e23a85c0a04b2f5c83d902716ae40941b890530d0219fc5d58a9115aa2c445ea883f147628e45218cbf1a6e32cc4f8909b181a23dc494906520d6378c2de85bf01ca3094292907ea0d7190c31f8c24a0cb0dc482ac32520c9414e5ab8371107e28e4659887d17aa1eac8298bcf1c6a1efc5e88bcd0e56355c6bf906b20d940965ea832520aa4094340867f17562a4456a8b1117a6426c60688f7131e424459e836f01c6427c84c8de3042627144e489a512d20d141e88df3193618045cc804d08fa15f426a509f81c60dbc19286bd0c8618fc6f983cf04260d2c4af89671316331469385c11b52118c23f509b880a21fc3d587c72135281e09a891f140d42764d2891aa04b21f43d58bd3204a426e8298bcea1330dbc661c0e31986378a82acbd314c2288c52f832520aa1a0433f8bab15aa2c445498b1321361cb439f874521322f345e88b99179e1ed42c1880310161e4415f830b10e223dc6658a110a3a1e1a84dc9191e3e21343028601167a2e640718da90d7a378a84cca5d0e5a424e8408bcca0ab298c4f88bab21262f3c82a87910e7e1d144378bd1173218f4734509394be258c78f83252126181459e836f01c60d1c107903d0b822f3423a90978e5a1c0a84ac63f20ed424e192884d0e5a40f45e650918c0a133a847c73f1689423608a8152a117117c25550898b061ebc40150878bf22132842cb1915ba24f2841c31104d9420637589b2a0ff076c364507d846608c4607507b8b4a409a83cc83b17a541de2be86c0a0eb074c22b5073841e1c1a838c7030dfe41be16b822aa0db1e6c414506b9b821672834c38720cf04541b25065879e084c1a141f584da09ac0fa823aa0bf2fbc2c18b9ea0831cb439f90490b062f9a813d02720822f52806ca5f14c63c7c1d5900d13e541065eb8bbb16de3fec820905f20aa0c945ab8bd3179e0dc481e883f179a28e467b8cb31eeb176c7ba887ca0c7347451c506193e21b0282fcb6f064a2f4c41d8a3b147226cc67b8cb30bb621f43d5870b20a62f345e7872b1c6a2f4282ecbb11c6a2eca829c7910ed621bc438853720a541065eb90411775416e39f872d0e8a2f0c5df8b9720b31ed46a98e68a0833fec8208b6f20aa3fec1928bab179e213c1b6838f167a038c8128a5f1e3e258c2e0834720af11d41078702a0ab1e4443788710dfe1504829c1a30ce541063a2872d0e7e2e645e88ec91799409e813904117a9414639f872d0e8a2fe45f5904f9d922e92820cbd720822dba826c6eb2097128477850498e5a1d145ce50478742215a820cffb064a4102822c16301ce2424492504196262a4c8089041179d410e2508b98a08340f45e6903f8e5a26ba81ec6eb0f7e26cc81dca5d10f940e62b784bca0671cb4390502797aa2dbc8138bd6a0630c2c49e50279ff6409c5e28b5506e215745878a8f10fa1eac8088bc11c6a1efc5e19031177d409e7fd9033204e2d846c58a7b15f621f43d5901116ba1bac71a8b5b20622d7a813cffb2066409c52f8d2120522f4a81bd02917bd40d64a788c30de20a62813c87d0f56409c1b88a931626404441f8bcf14721bac71a8cf7179a2f442ed872b1ee540ce5ab83251366)) (q (ReplayFast.packedGroup 6 0x409473bc67f1ced409647b911d18190cf6812833d222144be2d38b6aa25b3fbc360512b96ee1ed45b9512996ea1ebc5bb512790e621c43d38c2ca24b19ec891c5ad16d9448639a8d56a22344445bd511f91ee30348358d4901c2036488ecdf308f6231a888caff14fe36aa76ec2b907750cf6812833d1dba2f82876c7bf17b542b62df900f8a56170276ecb17152e36aa6a0cbdd0f5e2f6a19ed025201e0cf45b18c0122222d246a08bfd01c60dbc5548b2915da0c9476e834512be259c63e8cb3198a43b410990ad0d0219fc88d8c0d080a0ed4175887ea23741ac6f150ed81c60c941b78d4117fa3b741a289671a4e257c659896519fe43b46ad91198b5a2f1a88bc0c5021943b6201838906de26bc42890ed174a01346d4901704d943b630087390e962f1c5f58bf90cf63a7a76ec0e3079a3b748765115a06612e462f50ed871226bc3a2873f0e5a2e945fc8beb0b061ed443f8a5f14c224645118da921da202a76ec403071226bc22984550e8a1cfc396830903a62e945fc8beb1b52160c3da8edd123543b60e9830908b53506071836f15522ca45768325074a378451d8a39148634dc65989f1218e41541a28347079a084487890ed0806101c20287ab10f643ac6a089470f8a1eec0e98beb17e62fe422b831f06361e24395876d0e46444e10582aaa007101c801511196c644441b89112a2232d8c888911397fa42445e3867b20a341444d75111907e28ec69b811f15522ca45769083138e2aa4594883f147634dc82a8aed023e420c8868405080e28e46598a4313e2431c86d867f181a41ac47b8df311c643ac1c38403148233fc65f8325079a26cc22982010612098c2de847d00a1420e41f8a3b1a6e41548638a4313e228e4659821121e243b4203840510f6436a19ed00f204a0cf4841510f998216fa862c9b3134227fc26982570e29420e5978aaf1b550cf68629083067a0dc487950fd8d761332841c33d064a431487e90f3107e28ec5208a39148634dc67f8cb313e232748639055068e038c87b90f9221a101c20290db0cfe23dc60688e3125225646f9906b03b61b242be858100a2420a86dd0db03b63502886c325107e28ec69b834701c6037482a90c7193a290c4f88a391966290467f897710fe2204340867f220243ac47b8c0d11c624a44ac8df302c241ac0ed81630d920ef42be858103fa01441888262a217239c0285109815a02c413651078cf6440a882c23b04c9440e2d68bc4a2030b941778264a1ff0bac49e50fd864a00b4108821321e620fc51d8a39148632fc69b8cb313e2431c87b90f921da43c443d8407080a350486d81db01c643ac64c89470f8a1b0431f88f321f726cc2e0846311e943ae41f8a3b197e43aa87cca6b156636aa878c83f147232cc440867f0d0221fc51d8d37218e25dc65f8211005a0c948788977197e084c108802d064a18fc83588f3181a26cc3e387cb05d623d423183b5067e170287bca71015636aa878d0e921e216f487ac463136543c646788cb124e23ec0b190f0a1e72a9c5938daaa1e30bac1de50e7907e28ec69b90c712ee0c948748d49067e439a876c83f147634dc8638a39196632fc43e887f0d0219fc20290eb91ee23ec6068df320d611ec46590e981ba352223dc47b0b79439e1db90a70769437e23a8704a1b724a449588f720d639de64c86c090db434414c433d90da0c94862833d21b6080c73b886ea1b70c94862833d1cee21c443783f921d53aa64f58e68867b0dbc19e867b21b63a0657b8e81161d0cf61b790df0eea0db443e8a5f14c2298c4b183ab144627c47548873079a0cf41a480d521ce02d405b8af7029e3a0408185df161d439e4d78c9b21ce176c6d590e90e5a128454d433d86de00b4108821304be0cf440290ed1d9e2c8a876c3ab1e3e326c87390130b7e176c321863f20d627cc2ef85c10082119c6f9806f1256230c4ca810908fe076c26386c69d5321f452f83ab1e3e0dbc31e82031936439c6828ea8a1d329dc8058a86a1bf21c443783f90c7a080c6168013004e005400b8a6b14ee4244524867b201a21f2436d0c510da43b487886770cf621ec8798f0f064a437c43983cd138e257c63e83b702b618ec2d68537151e332a86fc63d21be2a3c848909914ed437e86f8db10f2e43a2879c87110de0fe410190eb985a26bc396873f21d543c68628e7710e221bc1e6863d138e25944af896719fe32cc4f8888108060e2436181d308b20c2413290ef845a0d8a876c20f1cee21c443783f9040630b401b87071e261cb4875caa30f6a2a6a874c5ad17861ebc5e050d98b5a2f0a86bc0e3068a259c6628de29cef40d46d58e770f222c8c3d78b1ea06b1e443cd8a9f0f5e2a8a754c5db00824032436d0c5064a40d4340867b10da435c43f8ea9071226bc42890e701c60d1c4b28a2321ca1dd46d58013002a005c3a2873f21b14396438886f21ca0fe401a8c2ca1b32a8c70c8a2ea1af0c9452f8a6112c6288c64e90c720aa271c1e6887310e2080c86c8daa90db40d433d8681218a0c94107802d0426435c43f84031d520e244d7885121ca21b443983cd21ce038c1a2896512ce288c6938dab0026005400b90d90e8a07646d48a2ea1cf36ac547860514ed21b686f886d08aa114c169881d064630b40518a8f0c0a07c2872c87110de0fe461690e3806e1c12870c22d1b6d) (ReplayFast.packedGroup 6 0x459e2ef8bc4a2cb169c584516189aa2c12664c325199245840158029000232748b1c9671a4e04d28b0ccc914be25e4753864507a6217c7cf8405080e0c948b0803d001200ec574883f1476290c69b8d2720aa452c09b88f307761af44ab887d0eb20a628b0d15312d229148afc83f22bb169c5da515394be25e475386451f3e1014203832507a6271c82a914b0422309447983bb181a255c33f829911da21f2664ccc922a54546202840722a13326192867b1e7a45746648aa49e7b010401e8f3d15d14576753864507a6217c7cf9156a2b7271c82a91598422306a8abc67b12f2101420383252046261c61290550572257c1dd8cf702c6455606285dea2a73a9c3228f9f080a101c2d68bc5151a2b448a8c83f147634dc82a8c25181a19fc4c3470d8e1a09928a5c32520aa0d1446980c1124e058a4c3ca5f13da24ac4c38c0ca27331c4832502394be27b4493892111e224a433f89879932076c363428d864a0cf41e9828d17c62ab45788b2d16ca19047538a511496295478f83ab18fa27c4811837106de2ffc5a59091179216f42df913113e6118c072840b076e0ed410288cb124a058c33e81a90d85102e20581bb125f06b4361440b8b7e0394898832508160ba41dd8163124a248448889290216076c2f089970d91102e2058987125e025484dc1db1e65408e3208ea714a234844b18f1f165a2bc4556832507a620fc4e390c720aa0d145ff820f042203742de89f308ea118c38188c30e8a37cc80bc47d174d0a36192833d07a6405c89c8a95162a2d6489d828d011e408c1b78b3f21222ef434291531101408e19283d32046220452f8a5d12c60eac4bb8345076e038c0d88b3f0bbe42445de5023864a0f4c0da8685076e2ef44bc896321360d12146d13b16b22c5c58a8a95064a0f4c8a882dd22960db41b78b3f204621fc52f8a5d13e633a44bb8ea710be0edc1da86490c961dd43ad828b051a234c5ed8c1f124e1db40b18771017a15ac51b8f270035408e3de87cb17ba408c5ec514b962a2a5419283d31d5a452c43f4ead864a0f4c3de87cb05d62f745ec83b50e6625e44be896314ae271c42f820f1d59454689d8b15152a0c941e9915122a7297c52e89f319d225dc753885f076a1924325875b040a0ae447989570531454643f906d135d453e1928a511496258c4f98c7d076e0ed4102875d053201a4109816301ba0d228a6c32507a6451c643914b94be29744b18ce912ee431c82a8ea7076e19248a189211be5451e19283d311e223dc49391471d4e217c324864b1be6322e82a82b91916257a8a3c32514a2292c4b18c7d22860eda89dcb59064a0f4c5ef8371188628ec51c8ce912ee32cc42f83b510fe1dd43ac828b0f561db45ed5139864a0f4c3208ea7149631f465983b7076a21fc44082eb228a19047538a4b1966220433f868110fe0f4c1928c7d076a0bac1db8a5513e2294478f8943226244e457c8abd227544e678f9131110219fc340887f05d6356c89c836f228e2bd455c913aa29303941a45147a262451c2d68b0d227723c4493913aa28f424456851399e3e44c4440868110fe0bac6ad8963138e431c82a82110b5a44e28a2c67f0d02416c8675143864a431c1a2913d81ba058a82dc6411d4e294478f905b06e22ba45928c0d02c244c489dd0c902c544c606e85bea0b719047538a511e3e250c52a89f1149632cc6908963064a0f4c41f89c7218e41541a28ae9164a084406e9110a02f0cf420384052262405c5ac913b06de416a481cc3f1205416e82d8b3ea2770e245ac85b9064a0f4c89d8b3f01c60d144b38969198a295c753885f0c92192c3ba913d0bae170423a86ff228321443a2861ca27b0f4c192834512ce349c89e8bbca27f1d2c42a513d87122c5454a8e6d135e2e6c39f8da917ba07743c18ffea277416c5ac4d138d06344a89bc5590bb5416e58a8a9515b20f4c8059091135e2e6c5de906d0e7e1cb45ee8bd90942416c324864b198e23dc6f98783061a3d4a663c683198e251a82dc3251d4e294478f83ab140227cc2df85bd0bb61c5c23180dd0d0641f280bc405080e0f4c3208ea714a2294c5258a551e3e258c1d58a23196627c480b905b157a2be441c8e7711ee25ac6f1837aa0b70e2453c8325068a038c82d8b30a02f44dc1b7836d0c823a9c52a89f114a6288c5288f1f0806250c89d89af0e8a1cfc3968b37168a2d042c187b5202d44ee5258a5513e2294c5118a5107563c7c192905ba0b619ec2ef86c10bb6262c01e8996a0b7100c64d89af0c0a186482d8b970e7e21ec5e18583202f202c80b86c8a26f19047538a5513e2292c6598a510756258c78f8405080e0c941e98c9d138e431c82a83450422037407191370cf6177c809803d222144de89b909122732b445869110a26f2bd455c9110a26344c45ac8b61226b190446b8ea6a2631014203913115b22a5458a8bdf06e220f4899c371064a0f4c51d8a3919d234dc4bb8ea710be41944e390c7068a14bc10880dd1be623bc465898b1242253c378816305320eea898c405080e100c42c83a50c823a9c5258a55196627c488e836d06e20dbc5748b25220e1546361887d0d82074c2a8845508b223dc1688929080205fc0ed511d8c823a9c52a89f1149632cc5288d2112c63c7c2028407064a0f4c4e390c720aa32741a2821101ba20fc5748b252223)))) (q (q (q (ReplayFast.packedGroup 6 0x28ec51c8d3712ee32cc4e383b510fe0b0c87f50198b4e40628c1d155178945fe1a480c101cd45de00d8a34a11f42fc19283d31d4e217c3228c8b211e220452f8a5d14c624644b1897713e232744e38345076e0ed410880c12026309447788f322ed423e33d917f211e46062d28b0ca11f19ec85f908f0b4a2b4285fc32507a642fa8bbd14b137224244ab9180a2cb0c941e9916514a2292c4b18c7d1966271c82a8345076e0ed443f888104220304175868102c6249c4aa82990eba27ca8b2c32507a63a9c42f8645191645948bb888114be2974531891912c625dc4f88c9d138e0d141db83b5184a37cc46982110182452c4dc894f121646060478091036206a407382990eee1b1c09b804d0b0d45de33d917722ff169454651779aa6423c41f8ae8a0330c941e98a89161241dc80c836f167242445d4867b1ab6297c52e83ab19d225dc7538f9f10be0edc322917f22eb37cc4909155a2aa058c0d885dea17f3e7c5288a4b12c631f485f5019959a2c24544832507a640648b491571102297c52e891912c633a44bb8ea7076e0e24322914b109e06c40d481370e8a01345ca51699f3e0ebc7cc51578cfe1a0419283d3211e2944525896318fa32cc1a283b7076a21fc06b90a6a11f19fc340832507a63a9c42f8645191630944798c0d1426423c43f8a5f14ba258c4bb914b076d423e3e387bd0f09322e1928c8aa0332c24544832507a6423c33d8d5b14be29744b183ab19d241541a28ea71f3e3ccc322901901cd423e8ba8b38a0ef2c245448bb506e220f46a9c32507a628ec51c8ce91a6e25dc6598ea71f3e0edc44086450d02452a003c28d000e21526a7ca5513e21b0a482c64520ed21562d38b528e1b2af453c8af9080a101c1e9870d107e28ec51c8a4319d234dc4bb8cb31a4e3a9c7cf885f138e19141618d4f184a23cc43e8c0d142645da386cabd14f22be41e9883f147628e45218ce91a6e32cc4f88ea71f3e217c4e386450586261a003c28d067a001c386885506de0db48ab8405080e100c19283d310b20e9464d884f0c2218348b48af514ea2cdc33d890514a2292c52a8963075632cc4f885510c8a191c4c3916b0426241c1a48f3301cd241633d8a7515ea101420383d31d4e3e7c42f8645120a30948478d5322d5423e4798a13184a45dc60649058f06423a42ac00706de0db459c9091175219ec5848a8922ae10142038403064a0f4c42c83a510aa29445258a5512c60eac65989f110fa15443228647130e084c1a48f3301ce241448688f7021615642f14f33817e177a4c3cc251a7e303242ac67b16122a248ab8405080e0f4c7538f9f10be19143ba917f184a24ac4c38c0d03b60eac42a8a6313e23cca42acb09151221f44768854a2ff1e0c5d9917d8e7e26ba8bdc31f106545e63df8be8a2e71c8c3b682f5063e0934155470d867a0a343868006a2db084c1a4516b925630340ed85770d8d1c361b8915c800f33242018007015e02b40588b090712214480d85f915ea2c3433d901313da246446481371e9a09aa003c4030e1a2464464800714ca00f401d803f026e0e240e98459061209aa532c3d3064a258c1a280d71f32271c1089055193a2324202840714ca294c5258a55141e31f465989f109fa21f48b5914b1be60eec4a7916d11ed45ae43e8405080e0c941e986451cee1b0c3608095181a04ac7f7893f12ba45ac85c44fd880a101c19283d30cfe21ec47d8c0d1196309485c84fd0efa1bc43af4a6587a60c944b18f9920aa271c64e8405080e3a9c42f8645229637cc47988f7142619fc8b983bb12fa299443e917791da1eec3c2517392c632747cc86451be6253c108902313e515f61c48e6c800f258c1e98325068a001c52a89f122ae15f432381870d8619ec8528c9b22d317e43088b3a8afb001c52a89f1149632cc63e896320aa0c9464e8405080e15f469fc67f1cee326432290010d8d15f61e98963138e0844192834520aa327446488f1012a23ec606892d127e25744738c252172076c32286c913e63fbc2be86eb062201448b4400787a6258c4e38211064a0d1482a8c9d080a101c7538f9f10be19148a58df3184a234c4a7892b1216076c073800711ee27cc33f9023077625ec4be89f114ca34fa811c75b05311c364bc8a5114be3a9c8af896512be259c67f8cf71a4e408c3868041007a00ec56681370d7a16942f18ad08e1b445c753864507a6217c7cf8d4f0e19445e0158029000204d2386c87d07a6217c3ba8405080e23b438685a710a93ea6286859c90ab2ec41c488548e1b101420388f1181a249c38648558f5615244a387bb175e2ecc399872110521dac42a853309ba16726a7c405080e0c9433f867b0d7a23c46068d4f124e244c61282b90776058c88b8fa8a047408c8abcacd20362ae2811d15f12ca33fc4af8a511d4e19141e9885f1f3e297c4bc8405080e408c8b9898710fa455c386901b14e91c36753864507a6217c7cf8405080e0c9461288ed04260ae415f83bb02c6002c006898b0e1a1bd28abca891672455c8bad091175145ce33d85a72149457e5288ea70c8a0f4c42f8f9f14be25e42028407064a32744e3905522a6452c1088df3159a0eec4a785a505322b443ac8e1e999333248af8a50a2e31244383516f822a05528b6c7c5053145ae3df831122d308ec1354cc9a2ca33248afcd2122bd) (ReplayFast.packedGroup 6 0xf3c45a8b5f22e6439c43f51938f221c128b9c67f0d02101443d8fa911ee3fbc61289590a5a0c3c404511f8cf6447c8524dfd864a0f446fe511f86de038c8b3911f06de038c8b3808d220d43c63c8876c811b038c1b7867f0d020c946f081811476023469b90f1068d459e05980af015a1b2409c891913d944e678f8de2a23f1a0433f84050302441a867c25b0e2d0606071836f064a378483f8a3b148632fc69b8d27193e0d1c108911f007a00ec09a4065800e01945b18af915f629ec55e8b53219e220443e8407080a1eac45a8b5f1c6a1eec5ae88f7125216b40c08b551e3e0eac898912fa006177a75eca41187e1c5a032c00700ca220443e8407080a1eac75e8bb716162a2c5848acd176a0dc445a8bb320ba1eec41e88f71a4224a40c04ebda25e2c9475e9012a25f21f43d58881080a101c8508bfd154e2c9c57488b517ee38d43dd8bf111ee24a40c08f1f075644c480191238b5a459a0c0c32512f227b436181db02fe0f440c08797221b0eec145876ca1432204202840706e241fc09690291476290c69b89f1193e436c36186c115da076c45a892b15ca160461240658cf642940038065214202cc0578b250d923af651e902880cb019489180b3015e3af2850c67b0b5a2f145468ad121070dc4841910c80cb448c8508064a24734848149106a14319ec881812d86e220fc62290c680cb27b433d812d00ca01b42d68bc515a20dc48a8507f86e244e2096c4050cf619fc34085ad178e2a3456888b511ee04b45e1433d9fde41fa096cfef125241fa003c00716de001c19e8b7d025a44ba847c3d510be0ae41da502f8f7a40b27d4c407080a30322a8c83b16f10de64408405080e218442e86c11cee0f54294893c825b2dbc5b88b4d211e2de40968a5d14c633a44f891731f524282096d02f06f22dc42a88a5114aa27c43208f1f224a1b0c09685be8aa32d345b8908f16f245cc7d4888086f3423c8178b7116f2190457e8a7d0aa2448c52e8ce910c221741ea83d706f2464c612896c8aa3190442c83a50806101c20291731496295465989f10aa1423e8178b71169a0dd48478d8b22462dc2888c5330b39423e46b8405080e190457e8ac114fa218442e83d507ae36244f68a5f222140be5b8908f16f2469c8178a4b1966448a817cb71211e2de48d3902f1102298c4f890a18c8242828d4caff0032007400d8a2ca05f2dc45a6908f16f2469c7d4cb710cf62db433f86810c8221743ba886107ae0f5457e8ac114fa0e248c98c25181a3ea443f8a61144639b44d78b690e7e40bc5bb4fa98f561f2c3e387bd16e62dd45bb87331f51469e320917314aa27c489290a1a14226ba8d2c74b135d15461c48afd15822ccc8488b6d0cf615428b9c389080a101c201864115fa2b0453e83a510c221741e683d507ae1dd422a845303a6464c6128c0d0cfe1b0c4f48cb310fa251c3d587c50f762dcc5ba8b770e6645ca8c9c78122fa2dda8a9c5592005423e8478b709f531dac4148d7f1aae3ea2847c83f147232cc51d8cbf148627c43208ce910ba39dc43083d507ae423c891cd5b2245444673b88f7130e24a4294907ea11f190457e8ac114fa101c2028c0d184a299629685bc800f001c5328bd69a3f04843614a65800e2d5c5328007067a0dc41b7911117962f4c59e9193211e390c68f5111800e2f2c532836f06e20db4003833d2222454c8c9d01b1679454e5328371000e2f4a888c405080e100c1d2885917a6390c7538a4b14aa32cc4f88ad516222cf42a8908fa1223fea721c641175529960038b57000e2f2c003833d14ca2a445888d53107a2f4c5888ad5152242fc88885b91c862cf48ab888114ba33a48474e439c86292c6598d5b21222eea721c5b9211d299688883a5080e1014687883914ca25944b489a514ae2b2c7538f9f0a5e2a4456a8b1120360e2459e88510bf2390c5dd804d12c230948c94a65a22229946874ffda02639dc36188f7030e3ff2532c5b915aa2c448af901b14ca2cf2687cbd31ba62c4456a8a9118e2343c8a95111864a0f4c8888a9115aa2c445d586411d4e292c63e8cb3076a21fc4408c8705d61a048a34d1f9d4e347c44051a38c823a9c52891a19a42467e41f8bd2a22344445d5519d975e1ed45d95111864a0f4c3208ea714a2258c64e89c7218e41541a2821101ba19047538a5513e2292c6598a511e3e10142038ad516224442146d11d1755001e1468007215103160d880c502c5466e6e98ea6a33311d426a519785c609aa8c9cc0d20f715dc24e84d29d5b06dc0d6813698f706cc8a54007851a0cf40038b59175a41ec8c98b15152a2b6419283d3231a2f7c8ca8a511496258c63e8cb3068a0edc43f8881190e060c0608ead036a31ea8cac32507a63a9c42f852f1916463c0c2818f076e0d144b18978a0f72eb483d919386e20dbc5ef901b167d41ee2028407175a2c5454a8ad9064a46345ef8389135e214480d85f90c1a2cfc5de8b9b009a46445288a4b12c6268c65990551f3241ec396873f0d062f645ee8c0d094230942bf84d2a3230c941e98ea710be14bc4b0918f0316063c7cc8d4d0271463e32688d313b525861099055057e2584136518d9ba60f4c58a8a95064a3a9c42f90192317063c8c4cc7106894066297864d13ba44e40374007851a0cf4003901910a9461e00d8a16a30b023c14c50ff864a)) (q (ReplayFast.packedGroup 6 0x378c81e863d220a2fc2891cbb5116a2fdc19291cb176a2d8452f8963218e41545928aa514c627c41d591cd174639a42c1906b0d8e24ac0ed81ab224547363848a5f12c6431c82a8b2515d22a9419284c50b5a2f1452f83ab14ba176c80689b320d6119c84dc92b1332426c25451cb94c2288c52f89631e3e038c1a3820f0b8211d438187050e5e1dd43c88ba321122fc282ec5a720ba2f4a8e4c72b0f361c0284dca6313e2297c1d5809121353ffe36186c10356076c2c08ffea0bb169c5ab905d00c9471e8148bfca38b160c734818b0d8d417652f8d2120510196032905d237d470e2bf8779100504360268da9026e035c08651c19f5243ee2ed85df08ce43ec80151bf8b4e2f2a845c4d3211642ca82ec06520ba46aa8decbd50b7242ba82ed05d17aa169c032505d80ca41748a851bb8b4a1ab28dbc1db11e224b28d8c24f0e5146be08288c7136643c623385daa0bb43c403280070b4e46bc8db8371236220f451d8a431a6e27c464f9065202641728d7c007235e46da8dcc24906c546de45a8bd0a36b1c2c63a51af86e2378451d8d371bfa327c52189f120fe21f44408e350f7646bc8d8c5a5236146be8098405080e3fbc7d486c1184a18f428e8a93162646bc5e751b3832a033407c51b19e7a2b4282ec87d0f762204202840720ba23c47cb892d235946ae2d38bd2a2a3169c5ab51439006202c15f830ea2370134269908b09a943c684180649f2f0c947cb50838b4e16947fd4065800e019456c8be1152a2c5454b8b1716b22f7c5d683712106220443e8407080a22d45ee8e35107a1eec3da8bdb147628e47d48d3719ee41948638c250a3a332c88d80e321e218f4882511b864a446c2d68bcaa2372c5456c88fb12222ef42ed85df1366119c08590fb80161bd2841cb5906e22eb419280072106038c096907f205228ec5208d3714460d141e688b517ba43c431e8b15152a2b64882887517b61dd43d7887f1006153c85050f186e23522841c00721062f2a86dc72f1aad420e5ac8371175a2c5456c812d20fe40a48418a3b148218f469b89771446436c43f8c87214e0f3445a8bdd0f5e44145ed50a7864a0d141db83b501ba06d485350db962a2a5456c88b517ba3fc4850cfa92356149c612508396b20dc45d68b15152a2b64192812d20fe40a48748a3b147233dc45a8bdd210621fc64387bd21421a144cd50a192ee32fc8128c0d02c2058c1de82051365420e58a8a9515b21af47f8c683133716b45de46bd880a101c65f8fa92006409447d88f1184a003c4cd89e30d0e17844d985bd0dde11f42544065800e01940468b570d7a2eac7f88bd30c8618fc87d46bd8d7a2eaa82ec881080a101c43e87bb11e224b419291ad1ffa0f441a246bd91021af4321863f15222b545888bd306e240a469091508d7b2f4c81490a1148627c4809408d8d0219fc5488ad516222d5c5ea8bab17a6023483f9029025a420c52184051f5227c4478906b125a22d40ed8bd11fde1b22032c325000e019435e888110fa101c202905d16c62be453c8abd16c22d4c32188b516be1eec606816120d643c41b98de1188a436a878c87d15f222042028407157a1eec478892d03b616b45aa883b10fa1ed44408407147628e452189b319ee446a86dc3cf064a20fc4e3914314760ad44bb83baa0bb2204202840710fa18f486d836f21e22edc5858a8b15122c245668bb51bc241fc45a8a3b1766417469b87bb1bfa3034612851d235f332c882c79110e943c61b78881080a101c43e83250c8618fc87d8bfd154a2ba459288b517ee38d43dd87b517e2303447d816120d632941e78213061a41544b2895f19fe31f487883bb02c6002c88250f18f5643c287dc0e306de2204202840710fa0c946f0907f1476290c65f8d3713e2327c1a390130422060447989470f8a43ea86dc881080a101c43e832521b62edc5448b09159a2ed41b888b517661eec41e88f11476290c4968d3713e241948d68f9787a23e5a8d6c1db1fde1b1a86dc87d0f5622042028407064a190c86d8bfd154a2ba459288b517ee38d43dd8bf1181a23c40b0906b125a16b41e7821303b62f148d6834901ba058c80185df139a25dc1dd90f1851643c28d6c87d0f6a2204203895f12ce33dc4c5911b93e2176c36384670b0631d286dc881080a101c1b8907f205228ec5218d3713e2327c80990db1e7a439a35ec67b219a19ec88d86bd214946ae43d8fa9100614bc61246bd86de1af407191ab015a2c9409c8d29205146ae33d808d2205446e33d90a50cf6440c88d91a78b5a2c3288fc4d31609446e33d867f06e241fc8148a3b1a6e327c835911b21ce420a88dcfa921cf16b4568509985320ef2046c67f0d020604202808ca1070dc48148a3b1a6e327c8414065864a001c03290e71102101c202909916c62be453c8abd16c22d4c1b98de101c622d451d8a4316be34dc4f890c7068a1b041e78feea1332204202840706de3fc45db8a8916122b345da8de120fe22d451d8a43176634dc4f88dfd22593fc61b78881080a101c43e832501c6459c88f8bfd15d222d45fb87bb1f523fc410990989fe32a941b780e322ce047c7f889ed1e3e446a8b9c211068d447e1b780e322ce37840c08a4313e239da873c3250d0219fc88f8b6315f229e455e8b6116a60dcc6f080e31476290465f8d37144617148638345068e) (ReplayFast.packedGroup 6 0x41dc1c491ad149632cc43e8a5513e2476c8d68a5513e21b145258cb310fa29441d58963080a101c69f8069011a3ff43208e4317661eec7d489070b5a039c7998ba89a7f46b452a89f10d8a292c659887d064a0f4c528896323a23c7c8ec91dd21920c941e9896323a210142038d3f236e1b0a8eecbb3167239a40d48b94a3b3191c8ec51db959a2ae457286410f6a39a456e8ab515911b1658486410d894766322864120561eec5d951ad880a101c1e98ea71f3e217c322864115122c245668bb30f0640ac46987bb125a21f453189f1235941de202840707a60c941b7916920ee2944525896318fa32cc633834520aa21f410880e316122b345d98e350f7642e47d45077864a0dbc8b4840507a63a9c42f86450c822a245848acd17661ddc3c1902b11e61eec4ab887d14be29744b1897718f7319c63d9076a3af27cc528470da1061c328eac25f1015474e186878310094746015802d069146363c08802a1e302c4405497b9f5240ac82e830d0f062594511880889fb035c10884fc8e1b04441e98065064a001c1d285a70e1a25ec878918d14be297453183ab19d225dc4f88ea71f3e2b2c322878315222c4459e8df3124247441db80c50c22358c4298b990e5a16945e68bbb0942178a8e8c64516222a44612892b15aa101c20291aca31b169c56a897b10fa1eec44080650222169c003870d21e24632362c0b3015e1b128d1c881080e31d480185e4a31b463452a89f1080a101c5888d6311e22e6449690fea31b0e947538f9f159619143c18a91162240aa878c3a1167925ee00380650b4e22ec5e8470d91760f4c192836f22d22f443868a5f14ba258c1d58ce9068a327475380d70c8a169456a8b111776456c87889f28e1b16e4440887d1c6a1eec56a836f0e1a24644b1911712f545b67538e830d8125ee588897aa2bf0a2c3d587bd0532255c479876d16393fbe0598feea28b33dc4cf50778776084414c5061a02646dc363505b8e5a214a4bdc36f18ce084482a83d3064a0d14202840722d23ea47f7905d21721914830897a8e1b1014203832506de45a41e989ed14a2404c753885f11ee457c322878312ce37cc693911682230194003811111622d8a088c065000e416c4588bb717aa22ec5fc90770e1a298c4f88a61144629744bb8a5f07562aa45948aed228a2d241d0811122762b5c5d285831cd2425440586c70c860c2c18681d3184a45ac0d585df22462f1a89dc3a1035318646b0411196922aa45948aed064a1eac3dd87bd0f5e1ed45f98beb227645b456b8ba50b0639a484a86c70c86074c8db81ab0352177c1db83bd178e0f3c145860511e61dcc0ab89570a2a044414c81f3147d45b639c8d570e422f1c8b2c4970bb544ee3da8beb0f7a1eec3d58b2915da100c20388f7125244ec87f8ba4a28b29845118a5f12c63c7c192836f01c60d1c10785c108ea1c1438187750e8a1cb45d28beb21f7160c3da8802a0ef1c3483b509b809a426a6abc7391aad41de45d8bf915522ca45768325110221f471a8403080e10141c487ab0f761ed460688f117d624b489d8ba520ee16b45e390ff13da0eac87d89f2a2772cac55587390e421c8c25784b3049a093c51f9135a182045c1b25123822a18140ab4ab58c322ad273fc1150c0a39fa88ec6190e72441e1c78852a1ff160c36391c503b542fe2c1880aa13742cc2698479095541de2c1804d06de21f43dd8fa920ee258c4d1905d08fa42ca83bc58313da2884734906b061a2584406505b8b4e416c5ea505d86de37f482a8c24a0b7001c4588064a06f075c49e4e0b89f21bfc27a853f1a1f15842d04c439c162012386c67b2231023619283cf22d90196032870d16c202341b78c43176a2f4c5ef86411d4e29544f88a4b196631f45288f1f07a60c94687888110fe0edc1da8c870d020bac82d4d0f95d22f7c2038405220e3ff42df4c438e1a46aa146c7890dfd02365ef8b6107a60c94046828d176a468c3208ea7149631f465983b7076a21fc6878880811b2f7c5b0808d17a521564638fa88e1b01943868ad9152a2c545ac837110aa2eb4621913b080e101489948558b720dc48c6470d80ca1c341b88855226a2d4a687c2eb22892156386837116ae0dc42dc88548e1b15740328d0f157a29e457c870d1102321c340883d217e0f4c51d8ce91d4e217c32290fe9a1f01946a98d0f051a41da6a9c641233533266758ea6851b0a3488e8cc89a1f01940468d0f107a2a445888d52811b16e466490bf0b7233248b2406580ca297c690808d206e2d62046c065000e41746c58b6117fa448c1b6836f116a426c33d91030119426e5fb8bb521360c945e98be915d22c9c5538aa514be0eac2d68bc50bb640f42508bf1174640343c8863d220a332c247850d0e0a473e5348770a137426c5e951cd94d21c0284dc7090b5a2ed452f8f1f21962d1c5da8b2515d22a945b08a6313e229744bb8a5f0756258c1928bc50bb6177c4d984670206018c84d8161018a472c1e7821307760d241478c32a39741ac7ff4063898a160c56b861b00c61b1a891c0651b162f4c003806520ba362c5fe910716c22ed445a8bf722462fa42d68bc5064a297c4b190c7239641545928ae9154a298c4f88a5d12ee0eac2ed85df207a12947ff8bf10c7a18fc83591051be63ea41e68921018a0eda8e5ca5f12c63c7c0718345079a))) (q (q (ReplayFast.packedGroup 6 0x4186031902d8b4e2dba80bc88110fa1b1c20384050f76062c830440b8e5e35c2031c00700ca018c5b2915717fe405c45d8bfb06de2d2c1b681a915ae2e9c8a28be30b062d2c8ab8bff07a62cb45788aad064a1904753916d14a2294c5258a551e3e0eac5118c7d13e21b240e981af22462f2433c85bf13e6039420591b7214a40b280bd01712d2295c7538be30c82451280bcb6522ae2ffc5f18111177219047538a5107a62d94633820f1e3e0c941a280dd218e2cb45788aad0b7a27cc23a84630e06456c3a29016a35b3a0c36451a79a9e3a9a8abcbe306e2354c8a2c1111771018e0328007180222c4031470d91ce23ba255d1450999018e0328c01000e22d40328c010e1a018c5f18b6517fe40a452189f1147229044d28a23147634dc65f8bb9025a41fc1928007095618f4433913117f62cb45788aad22ae2cb45568bf5131616f423184750e0a29a43b687ab21fa23bc4798991142611fc3c38e18a1fb16042968802a0db0d1c2e28e2f841e437a255cc0116ca04b483f8371165a2bc45568325095643f45fa8e2f01ba41b48abc98b0b7a1bcc37886eb08ea232c5f686ff11de1cbc80b4e2f9c5e0d1287ec371165e2cb45788aad155e0c9488283cd19960d0c1a2851d041e03748ad87051316119c23a848f0b7a43f45d344ab97f62d945968af1155a0c943ba879117ea12ac07180dd20da262c37986f1118e232c49588ef0b021b240d781daa0db41b4379898a89572fd45fd8b2d15e22ab41a385c10b7e18fc35d906b11de200c4068999131626442ad87b30f5a0984378847f181a134c33e84aa80c7019400388b500c643fe2d68bd6a0db18fc477898b03031bc4465406397f62f8c5b28bff177240a451c8a3b197e34dc5208a231486349c4f88181169633dc096907f06e22cbc5968af1155a2abc1928bc90bbe040c7ff91cb0c7a18fc49588ef20da2fd43c89105079a332c222834300c6083c5d3848f0e0941b64c88cf70bbe0c944c586f10de6232c06e81090b8243fc23f4181825a41fc5968aad064a038c27e83cd0b8222d45fd8dd90c7a18fc88288ef17ea264443a898b0eea1bc423f85831b52200c0eb87b10f6606024cdc4990bb51c3603281118b4e2f5a032c00700ca22ec088800700ca22c45f083d316b22c5456c832517ba1c344cd8bad22ae2204643887f20da292c63e83b722d306d4852506d8f5e2f6c3d583d310be1dd43b6906d2399451e0da9146a2af2eb41e98b15152a0c9452f8a5d12c633a44bb8ea710be0edc1da908f0c92192c3ba877705162f2c46988f317b6408e4938957183e1dc42868dcf041e0d2406e816313e6023c7f8c2052045266e84185b907a62c5454a83251102297467489771d4e217c84783b70f0206148c7470d800e019408888b117ba2f845ac83890e1a2eb48ab887b22d22cfc7f88a5114a6288c4cd8ad9152a2c545d6917f1e3e06a48e98bad162a2b6454a8b9b230b16fc2de80e508fa40aa8bfc6490c96474c815499b8d06266c5e54ff187a62c5454a8ad91d4e217c324864b0f062f2c7f8902aa2d3101c1e98b15152a2b64192836f09fa259c4b48d2714ae3a9c42f86490c961e0c47788d320562444496868303ba2ef4736810d1735455e0888bad00ca100c00388b117c20f4c5ac8b15152a2b6419290e709fa2cfc8ab8a51149632cc43e87ab0f6a2f648b390671779459e1d59165206544be19283d309fa1924325902b011a03748975157864a0f4c5ac8bad15b22a5458a90e709fa2cfc2028ea710be192432587830eee40ac3dd887d14be297453083ab12ee288c63d81a915ae2e6c2bc914f10162ef412f81150c0a0d2406a8154a29f12742ed4c7b91e6255c1e9832518f5439e1e9895f12d232cc52b887d1d4e217c3dd86490c961e0c8155077880a101c7d4902b238642e2386c111237d1b167cc918e851f3abc1b2411180ca001c088828f0d8a2d4c3208ea714a2292c52a83ab196627c445d8b5f0e1a19ec4bdd0cd16ad1c3643e8e690f561ed45a88b5b1aae1ce45aa91650e411b168a8828f82220194003870d051e22ec1e9897b0d8a1a0433f867b20ee19047538a4b196621fc86c833d214b0c945258c7d076a0bac04a88f112ae249c8a7507792f61b1433d90a48d8b0f4c192888114be2974531896319d225dc4f891d11d4e3e7c42f83b7076a423c36286450c82390c3ba828b11de2ecc48487771762307c3b8850d1b9e083c8bf4dcf8e021c143a2849492f70f4c1928dcf110225ec32084fd075f0ebc753497b86de25ec192916915122b348ab4dcf86de25ec192916907a6297c52e896319d225dc8e884fd18ce4154753885f076e0ed45d982110c8a1ddc69fc8f32296255c8c244fd86de373a147c8bb1a7e19ec27e9077214a0cf414790d9a1ce2b5219ed1a716210a3e33d90d9064a0f4c7538a5112c647445258c7d1e3e19fc20284071f5223ec0b085bf01ba03940b183bb067a0a3c46589f308c616f219ec3251d4e0f4c20380e50cfe1014478892d14a2258c8e88a5513e20cf286cd0d917a142968528baaa0ef19048528e4289fb0f4c192836f12f613f4566864101c63a9c7fec3af068925ee584864101c6459a27ec32506de45a41e9897b1d4e29445298a4b12c6283c63e91d118ce0d1482a84fc92f70c941b7916910f619fc32286410d762a244bd8bb29a7f) (ReplayFast.packedGroup 6 0x21fc3de90989327038c6f185c108c614ac23f86511326276a8dac525205546be8d78b0b151636ac5d551af8c0e169c6dc8a931626293a8a4cbf912832a8c5918dab17a1239e1de800711ce25048e38a3919ee32cc43e87ab0f6a47b45f54941800e250487950ad864a0f448a44941898a0c941b8883d1476290451c8cff19ee32cc43e8e350f561ed43dd8941215a436c54d8b1b17ca455e64283fb149d31d61e684549283220420284071366176c23384a918ea267405680b1128207d2879d0f317a5442e807902a91cf2fdc5fc83711a2e2a8c591840311ce2d140f78615070e11541fc8ccb1e6a165437448e7a14234dc47350a186e23332473c371098a32fc4738bc31a660dc46fe905516422a8457290a1205616945d980e3201e3522850c7ab0f921f145f3915717dd239e2038b21064a40a451c8cf7196621f42ed89b308ce46d21dec00711ce0ef272dc729049e09343c8876d14d20aac382808105963014882866709290ef656b88b717fa2fe4100d1c7174a28ec5208a39148634dc51189a519ee32cc69382011cb62d240f783bd178e39862ff8e60877b0dc469b905512ee32fc5fc8ba515522ca457683250d0a1a0c5ea90a110fe32e43d787bd11e2303449385a7176e431c4d98c250afe11f426685c10932037437a8163040a0ef2850cbd5169207bc33b8d3715522ca457683250d72100c43d86bd176e0e1c305865302b21b8406a857521420d1272dc37120aa2aa45948aed0d7201346fe8e1d178e42bc72d887f0f7a16945db80e31b5206bc478892d03b942be64c855709a538766fe804d20aa1a143418e5b10fe1ef44788c0d125a41740ee857f1c3a04da72dc87b205615fc401852d216508068e38a431a4e28e46598cf7148233fc51d8ba517f22ff45548b2915da2b5c19286b9110221f471a8407080a1ed43dd88f1181a244c496810d169207bc1c38201178e17fc72d420196522bb48e089b2821b34dc1b88325009a37f40ee8137021a46bc10889b3040209a2473c00711ce47c284cc8fb22164262856cbc122ae2efa473c677116e2ff45fc91c71476290451c8cbf1a6e25dc67f8cf719664464643887f0f561ebc3da87bd17d6193c5a4861500a22f1c25a81150be901465548b2915da131434288fb17aa239c02890af213330344a8816120ca0dc419290c7214e262c61290ad064a0cfc06e826902c6080484c464f89020dc46fe8aa916522bb435c868511aa30344ee905d23e614ac6fd864ea233288c201911916920e1c8fa9067178d47d669b906506e22aa45948aed0d722f5435e90aea143202c1e6830908a11af63418d37197e0c9486390a122621af288ccd3720ca288c65f837115522ca45768dfd223242848f9cbd51bc642ba88cc68322322f528f8d1f114be348445b91c6a3e321f43d588b717fa2fe41b887b5107a2fac51c8cf723db1cbc39084970bb6120686d8bc6800f001c2a888bb0901449639988528903018c5be8b71224a120276fc7bd06163b7a8eed1e9225a37cc8b3c6450f022172896c64721170f5c43044818c86018c5bb855116fa2dc45a6912d0902220453189f1211540de2c18e69120a1b1c3239036a1174774734448180c62df45a68b710c8615445bb912d0b062bf45608a7d08060e24845887d14be29745308a63134633a451189f123d2200c3c0916716da12048338b328903160c02690b31cd2134c22f86470c8212044c888eea2cf101420391c52056309483d804d22d5422e0318b7d080a101c2018b4d16e2190c2a88b77225a160c57e8ac10f6a1eec46a899d22ce2db48f88b33009a47b48458a50a3e30e2483351eda3d210145608afd080e1eec47b8a7d23da268c8f551678f76160c57e8ac114fa459c5298a55144627c48e2890520561e0c8f7c30d1019459e202840715822bf43dd88f70f6a2dcc3d58a7d23d2459c8f551ed8f6a2dcc3d58583009a134c24b9032a3d727b478289051be547a61ea91e78f06217a896cb69225a220452f8a6313e20e246b181a916d62ccc32086c31d6e39b45b64eb787563c7c75b85dea3cb217489ac775188e1bfa896cafd158229f42018407080a0e2489a887d14ba29845318ce9144627c48e9912d0c82358c5b5512d90c20f5c896513595fe29fc3d587b516e61ce43918721049a093c25784b3226a011a8f1ca5f14c6347e78f83ab13e216fc68f85de9d073a0c42e45518c86018c2a88b7ca3bf23dc47d8959194a477c0fa455196e244942a851e18586217a8efc311057e0f5442f45518aa228e46598b7915fa2b0453e8b71107628ec5218d2119d227c4782837923bb1904816d02d16d5476e3a08d70a37f1dfc42f464380c6001c5bd88b10c853b7e76f887ea117268c84550618216177a80bc72d0e01190e0318b7b16fa001c83091bf16f22dc45b58b4d15fa2b0453e88b516ee44942c1883b148627c451c8cb3148233fc51190951cd2220443e8643202e1eec815830d1fca0b0c40651bf80c62de45b88b7b169a2df400391bf06ea22d45bb883b147233dc659912515fa2b04440887d080e10143da87bb11f62dbc2d6891116da177c2ed810b001a31d28dfc06316f22dc45bd8b7d000e20fc51c8cb3116a2ddc8928b69237e21f28eccb6d0b5a2dba892d12516dd472e37782310e2546fe3d587af0f6a2dd45b991578f221cbc891d1cd0ed9)) (q (ReplayFast.packedGroup 6 0x217c8f486f50c9619243bb87bb11a623cc493891312ae418412f8348a0c30374830425f864a084412f829910160eec2a680c50bc9454e192887d1c6a1ed43dd808d01aa03740ac900300b6131437a8a51075627cc2f2846723451bd675391e9225d02367d483d3064a02341a48211225e3a9c5288f1f13e6170c23186f4a25f192c324902aa13b33241b891aa99930f4c192910d193a41546648f3d1102297c52e83ab1a4233a44bb883d1d4e0edc5928bb50c9619248ba4f3d880a41541928c9d07a63cf452f8a5d1a4233a44bb883d1d4e217c5928bb50c961924831c77718f53cf620284071e7a21f471a912f0f6a08ea49dd063107908ee633821120aa2c9484e883d047628ec8a9893aa25f21f43dd8e35080a101c633821120aa0c941e98345193a3ea48a989cd147620f45da90c7225e42e4753897d14ad454e19283d3068a33a44bb8ea71f2e42e2886c3d3064a257c4b48c7d1966295c522888110fa38d4753885f23d220f43d587bb17e21dd43c08aa515d22c948158185221933262d38cc9218b43144404cc9999243168d08a5e999321f471a87bb1991427605680b1164a20f41d9826a9993319c1089055064a0f4c1a28bd3213a20f47cb8cc8a13b10142038bd315aa2c4441e8fa9147625dc85c4a7b97ee0dc453d8bc30b4a2ecc638837107a60c941a284fd01aa2d140f7908d870e423284cc63d233529ee1b88b2115ca0f4c1928923176640a451d8a391a6e33dc659834509fa177c79985db1102454c43e49238b4e2f421dec00700a2248c5b18afb14f622bc1de494183de1b8a491c051000e250449149db8dda26ca4a0c94117f2276c72d4edf981a3ea476f49db95522ca457686b90c2e18242fe861316922edc5e38ba523f6038c342868314be47cc60688f1125a276c4b38cc51a4e378c6d4818b03b9276e071836f218e41740ee857f08fa36a484e90b29283250472d8617117a42641b789daa1332bdc53b8dab1679276e72d85fd117a276c72d86130c12185c45e86770d0647048d787af135e1cb486289ff187e34dc530909910fd43168628dab153633c454350c5973233c45e65099a13246bc19290c50cae36ac4398a7715160f3427e50c5864a327482a8b3d17322eac56a8bcd1bfa038c37584a120560d1c2bf90c4a4070f344e34941917a25028fdc04d01c60dbc1928f1f1232258c4f985c1026a0d1c6fe905508fa118c0829158a0a319b4439492380a2001c8fd8923117a326c2fe9051178d480686883ab0bbe27cc08286f31195396e45e8c9a924722f41928e5b2402297c4b192030406239c30b860915ee2c2c49184fca40722f49018c9b0bfa276a901d205229222f419286b91936185c30491af0f5e40f45308a2321e2297c1d5896312322e7454c8b41175e470c1b79202a40b22f481f520381c637f482e85df1b5224ac08381dca40340fc8ff4e5b917a396c3c8820310dd47fe43e8e350f6a2f928fdd1fb17f147f62fe8c9aa3f70c9445e8aa31646455c5f7903d207e2f9a8a4c8bd215f184c64d405180a22d8c00388b7215d43ce4db8584a15f29ec57d8b63077b36ac5ab420188ea043606a85c080a3014456b83bd000e4524086820117f90436003810d215e43ca8fcc3a910fd43e65118802a15f2b5c87c90aea3ef038c6d450af9e220dc441e8a39196647cc51d8d371482269419291af0f5e21fc20391f723f2276c85786571b5621cc545864f079a13f453b51f99e222a1c6d58b98a1e302cc87850af8d72276c84c8ad50c9e2cf4468804d215d47de2dc91f7151e17dc6dc51f79e2236ac8fac5a5177547ce20291f18f7a21fa67cc7a519f147b659c91c783de0e1c22a50f98cee47041b88325107a28ec69b8c9d1486349c51c8cb31482269451186b9213246bc3d791c70cae43e46d5886f150e1dd44018e1d0aea29dc0f786e4a38f0dc441e8a39196619dc8e091af0f5e21fc84c8683147634dc8328325193a290c6938a41134a288c35c8b9915aa470c8158e1d025a2cf45d581ef0c16199c37151c1816e02ec58986570dc946be72d8bcf153e36aa086c007021a43ca88ccc8d12cd438e09a892b0d7b06ac0ee410d95ae1af40868f111cb540d623e84cc9cb7455c488c791006a438a086c371107a28e4659887d0f76220420284071c6a0c9451d8d37193a290c6938cf7148233fc35c8b9f17822b8458e864f181a23dc47d8b431252244408646bd86e220f451c8cb310fa1ed43d58e3519ee1af41d28b1f1636459472d46bd86e220f451c8cb310fa1af4730c035006e40d438248e791ce47026dcc033006e2a2c33385d491cf02dc05d8e450dd11af61b8883d147232cc71a91571b562f3a327c1ef1cc101461de88e7229201448798bfc89032f142d68bd280a3001c1b8883d1476290451c8cbf1a6e25dc67f8cf719661af488c887f190e1eac3d787b50f7a2fac327805109011af600386bd000e19dc4ed85fb235e36e48e0c0b701761b9a8d7c5ad152536e66dc8a4e93b72a3c5878dab17751af633b84c50d721af48d74993808200f42f046bd86e220f451d8325136634dc8638cbf1326426435e90f915a91af61b8883d147634dc8328325193a28e46598cf71482288c35e89db21ef1ebc43f5099a1ee2c424edc6830d0a0dc441e8a3b1a6e41941928c9d147232cc67b8a4119fe288c4bb8cbf0d7a) (q (ReplayFast.packedGroup 6 0x2bd45848d4d160912061e9885f0eee1e048f48ea7090223fc65e4003805600a40018c9d22c629d247fcea707a6217c3bb91e909021e0420388d311fe24b401e803b15722b440ee85df026e247c4ea4cbd96722b345448b9511de40ac02689910f7615e443e8cbd1f4115661e9832515ca2a845908b4517662f0c5d0836f09fa47ec026896512be262c5288a5f19fe33dc440887d0bb6101c202870b0ab2477a76fc4c70b8134fe35c918e99930c941e98c67042206148e88d3e91ff0f4c753885f23d21ddc2408781080a44bc87387bb18f6427c43e4481880a101c1928f97030a25944af8cff18fa32cc1dd887d0f6a1eec3ff84810532255c4a988ff0129120610881fd04c911de168832284770ef41e98007047633248018aa515d22c942408edf08ee0dbc5a386150bfe182c5d18bc5176a1a1434182938526292c8528cd085270f4c1928ea710be47a432586490eee234c4778c25124e30348f98a5f14ba0eac4f98977076a0edc1498163018a00342f084a111f911de8018edf164a2ba455283d3064a41745288a4b12c631f46598ad318ce0d141db91f3190e2ed410881b508ee303282ed0031dbe2c945748aa507a60c9435c8ea7232a192c3248ad312be13f46198b470d0a17fc5e24edf964a2ba4552887b1dbe0dbc5a386150bfe182c5d18bc5176a1a0c37a8a5114a63c7c51191d322fe4612785c0e520553b7e43d8b2515d22a941e983251dbe29445298a4b12c6288c63e8c67068a41541088f0b176a13f48638b470c2a17fc5d18bc50d0641da785c5f71e161a0c5e24edf880e2c945748aa507a60c9435c8ea710be47a43c08edf0dea192c34188d3178a24b42fd85ff03ba2e8c5a38d4d81c613f46a68da89dbf2c9455286b9176a181c3058ba3168e01348c84481890241746649003164a2ba433b83d317a616b45e286850d063b7c5258cb310fe42948ae4edf97a60dbc5a381ef164a2ba455283d31d4e217c8f4863d0f021b842ba915d0c96309476f505d890233248018b2515d22a945e9905d14962b4c8ae505d9992400c5928ae9154a0f4c19286b91d4e217c8ca87810c962b4c4af834509fa03545a381ef18661a148468bc498670f4c192914d2296428c8f94ad387a60c9463e8cb3076e47cc643914689033324801848120ba29444b18cc920060dbc5a3905d149631f45298a2314a207bc43d8b2515d22a9433b83d3064a2f4c2d68bc50d06418c8ae898b15a6200c3c08783205647548564ad395d22c947d48bd31e3e10142038aa5064a15d437086590caa2b4c159909d0a4a08142e190d10de630ca84ed0c9205508160b0832500d614942e180dd2172058c10283baa0c72c945748aa522fe4572240ccc9200612044b48a5720bb3a9c8f48bd3164a2ba4552915d225e1a0c8814481a0060f4c63382110902292c63e8325068a035482a8405080e2c945748aa517a6169c5da84fd218e03745a381ef211a2f143418fa9131642e437888c6890341545928ae9154a0f4c753885f1f2e1e0481586830901400e1e9832506e220f451d8a41147233a469b8977144632cc753885f23d247441a191f31f2e1dd43c087770422400c1da915f10fd400e7cb832507a6474443d90f118f533261e983250d722fdc5728aa116420dc4814907f147628e46748d3712ee32cc753885f1f2e14bc4798a130f0a097c53dc3b50eb221fa12fca3b19d23a9c1e9885f1a6e0dc47cb8407080a44cc80c423b877a0f4c192800704be29ec11d8aa5164a33244408a5f14ba258c1d58d2119d225dc753885f23d20ed41db87810eee06146f98921213a0dbc5a385ff2305332611d8b2515d22a94664836f168e18542ff860b17462f145da8f3d811a297c52e83ab19d2176c24e86f4811b439c43e8e350f6a1eec04686f501ba294480189ce999308ec1e98325221a319c1a282111992181c2fb860b17462f145a3804d1e161eec2bc849d10fa32f42694f0b880a101c5928ae91f5211de23b88fa99930f4c1928bb51e7a13f45e285ff168d11de5928ae9154a0f4c303860b17462d1c06b905d11961e042bf847710be3c2c859423b86e220f48868a391966220443e8e3523e6101c11d4a7b87a62fdc5728aa116420dc4814907f147628e46748d3719663a9c42f888110fa3e5c297902b11e61f14509878484771ed411d8cc884bf0ef41e98325000e29ec12f90631102297c52e89631a4233a44bb8ea710be47a41da83b70f021ddc84e8371090142760c2832507a64744633883d04222c9469f50638806418c1b6837106de2f148338b46a0c710141e98325221a327482a909d14be29746908ce912ee20f4753885f164a3e5c3c09062a13b4434202840710fa38d43da823b0f6a1eac19283d3068a33245e28be921b62b5c3278b4701c6244a664c7bb0f6a41541928c9d080a0f4c41e8a3b148233a467f8ea710be3e5c3c087ff11de40ac47fcca5007607d212fc007077a29ec1e9832519920dc41b78aa5164a2d1c0f7825f1102297c52e83ab19d225dc753885f23d20ed41db87750f021ddc14581851be62fc4490894f018a1db42f287710ad627cc233820511fe0a6438482dd0fed097e6648371164a2ba4552825f21ce244e8ae8bd284bf10142038cc906e20dbc5a38b2515d22c9c552836d07a60c9484e8bb522a6297c52e8a61075633a44bb8a231d4e) (ReplayFast.packedGroup 6 0x2ff41b89029147628e469b8cf706860d1410880d5093a2edc37a80dd169218542ff81ef070e2b5c5d28bc7029e040c2ef85e10d06126442a449da05228e46598a41134a33fc51d8d3720fe0dc43058b491bfa1272555c4931d8122ce3cd88b307f221bc549c65716262a4a47fc0b3015a458212bc6670cd6195c5898a8b199506d620187fb064a06d45768b2915522ff447f8371205241fc51d8a41147232fc69b8a0b19fe269461f8cb31bfa12745db80e30dea0d1c1d48e5d22162aac1078aa916522bb48588beb128e1f243418557178e1c5c2fd825718662e92555c7750f122aac5f9449d95522ca45768405080e181c2fb8ba5178e013461984a1093a23ec04a8ca512ba0c440fa4c3389a6134464c91b495571f1443e85550ec506d620181b50db2195c58988b308ae0c7c549ca931e6908160048007040a2aac5fe8b27154e36c45e94aab88060c941d2837115560f3437a8c3316562d2445f805b83de0e1c22c82d10802068c0cf86e902b2166c02d4c8b8b321ba2619c8b311ce0c941b883cd0dea30cc3358ccb006200cc53b8c4583de0e1c0ac4c338f363842555c37108060c9455586f511fe22cc473832506e21bd4201879b186621da555c37108060f441e78cbb11fe40a451d8a39148632fc69b8cb31a4e397431e840311fe038c1928347041e22fc5958aab077a42c45f58c4510fa19dc36f86e30b36074c6d48ba4988b2aa45948aed064a1f24815900f20d90ef645f8d7503da0ef2619c65711662a4c59e8f3503de25ee18f8456840b0024003897b04092b4e58485a7162125ee8de88b31b72239c67648ff969222fc8e348f5863e20ba2e1c59b192d0ef622b88210dd108165db8b0b151636c45d541b5916621ca004c007077a000c5af8009157a2be41e98325040a170c5b088f5110247cc43f8c870f561ebc3da8b5d16b625ec5288a4b12c631f41da83b7036a23fa4bdc3d310be1dd43b6872d239923d62dc8a7915f20f4c1928a5f14ba258c67489771d4e217c8f483b5076e192432587750eee0a2c5ab88d311e6408c5ae45c3840a2af457c83d3064a170c47a8a511496258c63e8cb3076a0edc8f9887f190e06d43d788ff981a05844a882b5069242b489e48f5957a29e457c83d3064a3a9c8f486490c9630946c4897914be0edc8f98c87036a303237ac0e31bc231141a245c3840a29e457c83d3064a220452f8a5d075633a44bb8ea723d20edc324864b16ae234c49380c50bbe433215ac1f7056a0a62004cb5f157a29e457c83d3064a002472d86170c1217f43098b3116a62d545a880e30b8621ec34186f514a23c7c4b18de3069244bc3c182bb1ea5170e0718405080e0f4c19290e7069201b447d80950dea294478f83ab240227cc2e085db03f6118c25088f480db1eec24e8ec680132d84036840316be2af453c8af900120db41b98b3120ce2d543418b570b4e2d4c46b86f485d70d2489e83ba852743e452940098012374c55e8a7915f21bd4341897a8013374c53c8af907a61ae4753885f23d21e04004918e80db2d845af806d06e6081446b8abd15f229e4873840707a60c9475391e90dea192432587bb16ae3094479887d121e24dc52f90cd075641844f98349047707ec10a4205a2a22d4a046cee10bbd01b66e98abd14f22be41e98ea710be47a469987810f7640ac004c83d188a3e5a001c3bd064a001c35c823b10720234175806d1cb6185c30485fd0c26002453a836f0005002619283d311fe00241b78ab916722cec59b85c30d0a0a4a004c32507a623fc10285c300122944525896318fa32cc27e83b710fe2ae48b4400987a60c9475380090c92192c4af84fd15722cec3428c3280133a9c32591e90c9223cc4ab83d310be1ddc1928c7d19662b4c1da91f300120a62436c7b51f8a43c2036c2eb011a0f4c19286b910f6396c30b86090bfa184c47f886d06de2ce455c8a750b861bd45288a5314963c7c5118c7d196645fc8e9806d0b7e1e04785486d864a0f4c47f8839000608142e1886d12ce25a46938a570dea00f401d8ab914f7038c09a486d880a101c1e9832509fa431c633834520aa2ae410880dd225e1bd46b290248b871a0c2ab854f1b662cec02684fd2232134a102c32507a623fc59c8acd17522e54026919114a2294c525891912c6268c5118cb31c3901b643d88031932101c20288fb064a0f4c4b191d110f645fc7d48f1f13e60814292806d0b86434437980dd1195081619283d323a245fc8e9909c80db01b410244818b4a169c5dd42eb811a2b945508b210902396c30b8609168a2ecc1b783d3064a29ec5288a4b12c631f46598c67068a41541da83b710fe321c10880dd036a0bac47d80951196255c4364a7b87a63a9c42f86490c96322c4798a130f0a0c942ac896321a20d1406e915a8ab325e452f8a7a89032c845508ae5011a0f4c19286b9080e101472d86170c1217f43098b4517662f0c5d084fd01c61a0c8fd896711ee294469389291d4e36a432581dc811b0f4c1928e5b0c2e18242fe86130ab223fc046888114be29744b183ab19d225dc8e88ea710be47a41da83b70f021ddc0c288d3124e33241b791551675023619283d311fe02341b78ab914ea2ce459d8f3d166d023619283d311fe20e435c8003090229445258963196621f43da8cbd09fa2ae40468b3a997b48145d748ff815e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1a0c0365151826a1af409c514d861215d4406514b8d22224a8a3c8b710e544f61e98faca267090c20a8368a243235c42f51198b5a27e2886c037006a3e4a885c2a70ed9439e64388d0a19326b427f50b98f9e4482851c031006a428a856c881190e429a852c1610189428e1908288a13f1e24382509d8bfa426645e8d38900320044394cc199821712662c7b51ea5259e019803122dd2596250804d01c625944af8967134a33dc6628d2709a637742df8da90aea19dc31e81d3211b1b9442286e09003195c4fc426d900209b283fc8b1109d41de27a8d0f09f141b620988a51125418e3ef90618852224282ec4190cee224a812c6eb1de1408e3ca87930105406607a8352a01f0f341ab50038bc23f167778714909321242694f3d88e215842614f0b8946129460743fd87fa0ffc0414c8f90e221bc38081a3191d3b860718cc10b813b7623484c29d8f0f1416583ca9cbb200c70eccad107936ce17381fd052d359611387009a9b149c8c74cbd906a0d0a65dc4430dd1325e11387950f260d441aa819f010531ee58b801b003228da622c38306c530860208c25117125861c989008d2f22ac34b48b98aae22ce0dd8c0c893312642f0475d848e0e34142449d81ae0ca41a241b5917645f20adc6eb184104b637c86fb0a8d016e0da8009000e056c02d83a510b222fc201812d154e2c9c24e8b470c2a17fc30581ef070e2b5c22c82d1063610040d1819f029e044c0878bd30b86164c3478fc68b87006c00e8044893b2c9455283d3080e0c9435c836f1226038c27e895f12ce25a463e8cc51a4e295c753885f0c92192c3ba8cbb174601346d4813503ba24a44958921184a031476e425f8316077449589d90c9904b620284072052097c0969029147634dc1b88ce91d4e3e5c19283d323a2217c35c849d0c162c2480c449da05228ec6748ea707a6217c69b83711f2e0c948e886b915ea406212fc3d3205228ec1928d3723a20dc435c86f51166181c5848acd04bd016e0048007074a06d442c815b117e239c201849d0b86016c5a345c3836a31ec1b8849d0012001c1d281b510b2056c45f84030b862b5c3ae8b39070e07bc22c815905a222e23aec37118e21d7245cc19f08011d761e98371064a0d1406a85a7188a2cf22e1c009000e0e9442c88bf11ce0f4c192859b12c229444b18c67068a083c06a85c316720e1c0f784590dd20b440d184008b871d042e184910062175438386691ae912760048007036a22fc47383d3080a101c19286b9023e0dbc02b875d0dea038c27e8ae9164a257c4b3896919ee349c52b8ea7093a18f43258ba317a636a40e981dd0dc624a433b868d11ee453c5e2475d9226001c0da86b90eba22ce4598a8911711d760048007117e239c08f805706de374c24ec3d30012001c753885f0c7a1dd464b415b836a0024003815b0eba12742018cbd080a101c814812d9a9a18540964d4d94760c941e98d3723a22ae457a9132893b0f4c20383250d720dbc37a80e309fa257c4b38969198a295c753885f0c921dd424e8cbb996622fc5928ae9098a166c2fd8741178a20a43d585c1131621f4231847f0d06263c7d4475d82b6100c00480070eba32ec65ec8bf197932ee0da8c7b997604b61b883d3080a101c192883d1476290483f812d19d234dc4bb89a51d4e217c8e883450c9216ec4d988ff229631ec3ad83ba99770dc40da8dd312c3001c00488bf11ce166c1e98ea710be18f43ba86e903de015c64b475d82b606d41e9840700120c9400386b9023e0dbc37a80e309fa2c9c4b4805714ae3a9c42f863d0eea325c24ec96117450ef624a870682b706d40048007077a0f4c20186b9117e056c8f68cbb197a182c8148a7515ea12720adc3d30d720dbc0ad8bb516122a248148a3b19d234dc753885f1bfa40620adc6b90c0e17dc4598ba3178a1d740ad4c338f9e1c8a3aec96914ae2c94552804d06de46420adc04d164a2ba4552836f07a60c946fe8c6720aa0d1410780d518663a9c5288a4b134632cc3ae8b27154e35d4334815a98670c941e9834501aa319c1079055164a2ba455286b90c7a353442f8a511496268c659815b0ebb42c45f484a11865056e6598c7d164e2a9c45f84030f1235d45f881ed08ae0694410815b0dca0eec33b887d0eba262a6a6d055164a2a94664c52f231d22ce1e98325205228ec69b91d11165127651d8ce91a6e3a9c42f8f9720310ef60048007117e06d4201849d23da32ec65e883d147633a469b8ea70c7a0ef265ed1c7168d32ee1b6837108aa07bc5a343bd880632ec1de88bf18ce083c2d38701167a07bc22b88270dd132ee01980370ba912760da836f093a00cc01b8aa7151642642ea449d86de12744b48a451976210c5da4cbb893a25a45229029235525864b48a4520522c941b789671a4e445c026852f1b52062c0ee892b12c2309264bc8bf11ce166c3a084f70dd220cc41487010ade079c18d831f003608aa24ec007001222fc473811f00ae0dbc0da83d3064a1ae463391d1041e127445c88b38b4e2e64026836f17a62c4445943bd917e239c6ba8669077922e61b78bb516122e5402688b3907e28ec6749190893b22fc47384030e82170c3808d75077a19645d541b58012001c24e81b490ab182464d449d917245f2102c8b9193506d600487fb064a001c10281b5079a22cc5768b291552) (ReplayFast.packedGroup 6 0x2164628805106aa0df4028417d82fa00dc01a802715361c14381872b00f201ec1e28a77002e0054009891106bb28fc1ae8037006a1c143ba8017002a004c3128a170d623eb20bec35d006e00d40138a9b0e0a1dd4381872b002e00540098625142e1ac45388801112e20f451d8ce902fa3984488885f147d398603c807b14ef0f9c3d4417d8eea0054009883900f201dc03d8a8302fa05e431c80a305561dcc42f87a907ee0142400c0150026005c019803506ae28b41ae8037004e2a6c38287750e061cac0128625142e1ac403c8a71112e2abc001883d13f628ec5208a39078633a45118cb310be28fc4888e61055a200c16e8a7686bb009c54d8035006e1c0c3978a87002e0054009872b0e0a189450b86b1107201e401983cd06ae28b44008a31122228fc1e989fb081a0f0c1e282a70ed20c8c7658a71112e230441e83b306b929c603b80130c6a3f9a1aec017002a004c3128a170d62009c54d8035006e1c0c39580250e5e2a1c01983cd06ae28b438288011462244451f83d313f610341e283c30ed201e415383231d960f6c35c88ab155e20f451c8a431966349c1ae8a6b870e07bc228435d802a005c00989fb081a0f345388a6b1456013484f845106ba0dac116826b04d20c2c19f8da9026a45440d58929130223dc2f8c409190d0d76009835d038a1ca42f8811ca13f074c22681370206357a765c3cd00ee115c22981bd070e07c441e8a41148633fc693909e900300540098017079a1dd401286b100f201ec3aa87a9108629045118ecb1006160c4008a96a13f0f3400b80150026471c22b8a2b03a6013409c8137067e040c1348edf845a0daa765c7ab0f5e45a45574967865226ca013c017002a004c3128a170d623afc516883d148230fc4b38027154628ec5058ce9006e00d43828703213e1dd43cd8741153e28fc54386eb10ba3eb41e987110e261d7c1ec83db0936127c290920892cf009c5518037006a1eac3828703213e206c54f87bf1bf22aba018c8a91bf1009e00b80150026189450b86b1107a28ec6748037006a009c3d69215146224443828a3f0eea259a013c0311d963b7c2ba8017002a004c3128a170d623afc516883d148230fc8e58419144628ec3fd8709107200dc01a87050e061dd43a98805061644f451f8911153e1bac01340319d963b7c2ba8017002a004c3128a170d623afc516883d148230fc8e58419144628ec67487fb0e1220e403b8037006a27ec886880506120c2c3818753004e1bac5188911147e21747d69191079a22ac22b83c51126079c31a817a804f29c453580370062009c00987110e2626cc24b822d065213c41b1836b070e17ac547811d034e3c2a76fc017002a004c3128a170d6200dc01a8ede9d97005c00a80130c4a285c3588ebf145a20f451c8cb31482288c3fd8037006a2abc3da80031d9629dc76fcf931cb93b2e00b80150026189450b8037006a0c2c7c988049d7f00cc01a8d2586fa0d52358c36d06e21ac253bca7114d621fc64c887d03762522312c037002e005400980351d9628948518025107628ec5208ce9144630fc5798749150e18942d28a8f09423f5451889110e0a28fc3ba8385006200d4909827f045a1c5c90a8967a3222172312c015002e004c1c290a3004a3b2c512883b15e61d2451c8cf7196620e4545896714ee189408a8365080610646928aae8c4b20e400b8013002a3b2c512920d145a428c012883b1482288c57987491516259c5438c3f147632fc515862501c60dcc90b4a77950e00cc0188a8f0c42186c25081ef1d7e17824b3c0150026005c7658a252146009441d8a3919ee29045118385006600c476f8a7712ce05545478103229a460c2f04edf802e005400990a3004a0e149068a2d1d9628946f08a3b148232fc5118c3f229a2a1c76f8a8f1bc63f545188911147e48648c8521b83ce1b8276fc015002e004c1c2920d145a3b2c5128de11482288c8518025229a2a1c5798c3f147632fc1b980e3006e00d438287751dbe1eac3da8aaf0832225c2f78364a1470e143a190a2a433005400b8013241a28b47658a251bc2290461f8a23147632fc1b980e3070a45345438af3242f48548868edf870a00c401a921304fe08b472e8edf0e2d48563d587b5155e22ac6fc5213861209d44028dbd0f6a484620c8aaea41f1eb4402514d806e00c401a87490e0e0a2427c877522994836019803524170dfc1aa5209941629c40138df3129e26ac6d984ff0ec93b2e01b80351d95481e2a68588a13f00dc01a909e9bdf074c6f7520181ba03228fdc6411d4d47b647791e7926a08528efc5570e21475617d876c98570a9c61551d1855a0f228acc21322b1453e341914ea39b1cec42950e7a1ce220289fc8bb227d47067fe885ea37b1f1447b51b5993216128d1c8b510e146861ec91e6a33720fc724ce490bc1464600b801500262a5c8c889f89b3322d46cc4051802e00540098a2d00a22aba8cac64910b9429e853918ea323005c00a80130c82169c523442d86aa10b41ab518588c213fa497c67d125d0f76469897f07b9460e2508a86a2ff0f347d6517d87ce0f0a53fc3f706ad1ac63588a7ea2eb262c609516f85f20c8a8b4c89f1bf13e6e2038f9a8deb0dcc37a4801916e20028b1c5250a4e16f28b0c1870b7d457e0c8818d0b7d45563dd867f10f9454e44f887080db)) (q (ReplayFast.packedGroup 6 0x471c58380b7016a01d46b28afb13822c2c24a85c108d203540a88af7009a09a41168724a38f02dc05a92609dab20ec76a8b0b238e026404b809b147638fc65f8ce90cf638b478d8b170c7a195c2de8b2b244b11d46be885c9dab3b545898653162e19ec7b451c78132025c04d91c7244a2c2a8e3d25d16361cac591873115f632545838ab30156026404b8a6f013620ec51d8a41147232fc6748a2319ee177c2f091c71eaa1a147168f1b162e18f432b8ed3165611f4263886110ba0b148af8c25205e3032932c63d1626194c58b867b1ce53b567168f689ca70db41ba8e529c5b02ec05b86770cf61b8458b4c95a4ba2c6c05d80b7016a1cbc64a84f709f22c2c24b847524c627344e98cbf1486170441f80d506da38b476a5263a4ba2c6c05d80b7016a176c2f086770cf6040c58b86e10c7a16f465f8a3b107e49861b681571c5a2bda92ec0bb016a497441d8a39196633dc92f8b070bb6125c27b87411d3e2c8a92fccf71bb9497641d8a3918ca32cc33d8b17012e026404d8f1b016e19dc05d86e10ca62c2c32b8b2b0c7a1a0c3428ab3015629bc41d8ed3147611d465f8ce9140616fc42e8861031a14b41628c25181a1f2c92dc71705da21fa141c2410505496627b8edd09f124fe49f82369e9302e405b8f48a4af103492a8195182149561be8352a4a70c84415525186ce05f41b2524f85521dc2925c35506a2067c92543e987d20fac041524d86aa0d443808703033e150c925c2d9010547c617191f0a4932174430878107ae37ca923c3990736015a922c5450346020a921c59b0c0e1b7a920c2450e4548fe45d923f08aa077c041523f91760c7c229490587a60f6420489811be515de48286c10d8615dc0c4893ca47b227c91dc7ed20c133d64528cf4a06339748e98805238615e481852398b3622fc37452378e461c84257824d009148d60378a150f0948ce0698ae2a4632bdc00d801d003228aa917c5810c7e475279ec4f91e7a13d207ec0cf01f948b63d68b74a45713a46da522986aa033c7944e39913a38e2913c45f0bb548962d38f1a87fb1f84390401380260ff22e1c0130b8533e60098cf8a047004c8114fa780263e9a808c0132021325e0098c96991f004c64751278026449a802c0132009430600990c09fc3004c7f04fdb80263f6a7f9c0131fe5027e009809e9fb3004c7ec409d80260272022c01300892b0e0098ac28143004c05040478026011a024c01300912afe0098abe9e6f004c79b4d75802635d279ac0131e6930a60098c288f1b004c3c64f2980263ca263fc01318fd33b60098cec9b57004c6d54a4f8026293a665c013199536c60098db0985b004c6164c6180263182041c01301051e5e0098796a4473c6c71cc0bb016e38e2910c1a303320f1a90fcc151fa943e687c8a40a43b1eb482652198a6a145a90bc19702f148563d58728a427199c708521185920aaa906c19b08ad22ce2a788b2a413004c023804506fa0d9a8abc01322ad475633d86c0a38f17842ab85dea323041c2ef81af026537be2ef8def0265455e45b9156a3070e142068f42a29b1064886c38506d1428e3a58c50a13f184c80a509782360d927f3c74d10ad215645e8854875f0ebc6334efd8fca442a765c7e111213afe02690b3240e1342730c1c5023936e640886e49a631cdc69d4c518c262132579c10306d52abe08d836a954f08cc4a44aa387b6037c1a54a9f8d06251a54dc30311212a2e5458250952f079c22c4a8f85ea1162545c30323a9209622a8451104a2302543c36306ce105c08e4a838f7e21fa53bc1031a6129c62c98828923732642c4491191c6013a457c89b1125200632085bc8ebb229442746b18e761d72312c3cd06bb190443042578dda1bbc465407b8ae21daa03cc7e70d4a225a03bc1ad035e220201bc897102a224a01ac387006704546af402786d6005e1c3811c802b028c08e4013806e00d40138aa700f2004c551879b1e25004e0138aa700f2004c83f802707122a9a009c027154e0e2400a8027154e01ec03b874702fa1d145438017002601e44888a9f144a0d9c45880130396095c08187ad0dd600cc428835d0c0a2a3c2508efd1dde17821aeca970b06072c0818017002a004c50b8a2d145604741b7804d0b4a2a2c07181351236288c40187751fa610640038a8284af22bc42885fd0c2e04720bec30104a101ee01b8035212d01de03c8027154e01dc00a8013071222c41b1836519262144427872d04a2028c17a8459028a04742fe81f080f300540098017004e2a9c0198a2d00f200dc03d803502fa2abc12b8af30e8e1cb450b800313f60e24206836304a2029c18182fb0e0a1ea43b983cb0c72145a12bc027036a2a9a0bec419002a009c5538af30e5a05f41c488a506c622441818250806700cc01a8e0682fb0e34028c8a51925009e00b801500260d740289211002e00540098625142e1ac40138a9b006a00dc3818843147232cc4888a9f00a2100c39590f70049014601b8035004e2a6c38287750e061cbc5438017002a004c39580250c4a285c03c80510f561c748b7836306d60d7408186b1002e005400988431482290c5118d27100615d42c18a971d7e0e1c45b8a2d1456013409b813503a6038c22b8a471b72095c2fb8ae30dc9014600b801500260d740138a9b006a00dc381817d15061cac31288390066) (ReplayFast.packedGroup 6 0x9b67438b2f04da231447e8b27226f394441f48fd9d0e2cbc1368099012e026c47e48c584da3a1c597905d147233dc51d8cbf1d0e2cbc1368f1115ee02ec05b85df02062314372863d1bc6302457f48c5918a3a1e13688e71e22175c2dc80bb017202dc7438b23226e1b9433b922310fa1eac418873f0e82188293fcd1d133d488e7438b2314be34840da9222a26f16e413688e71e22175c10186211d0e2c8c6fa8b2b244618f405d80b9147633a442e87751d893a1e743913715fd3a1e57b8f111bea2cac7438b27107628e467b92731a2632cc51d8ce9197e09b455980bb016e02ac5378de3234218f43258649184a1b9460686770f7a21f289bcaf71e2237d45958e87164e20ec51c8cf724e6344c51d8ce9197e16e413688e70bae188426286b9017602dc94086770dca18f493f885d10c22c6c3c082c522be1ed489b5281996602e405b888108060df422c527f8c7a21742de872f1c713a1e3fd8f1104da239c05d80b70406184c3728b070cee3b2458d8e8724fb0e5493dc72d109d3a1e04d8099012e46a443c80b9016e370c1c480091d0e116293cc20b079509b677b826d107549de46a89e70d1149c6071834a84db28e467b8cb31482288c51d8ce9107237d4595826d0c92192c7888af70bae16e435c8ab3015629bc45f88ab16462cbc0638d130c42131493887bd24e6303447b8c25136e1e0c8da885f057a2032939c1070d0a177a938ca39196629045118a3b19d237d459586b910fa1a1489b91e58f06217c15e8804a26f28e46598a4114462acc0558a6f00de30944de8c0d236a47c44054f09870a3d0a2adc55b226d344e67b8cb31a2509b6784826d10763bde45e8b2684db3c4457b85d71bea2cac2dc80ab14de28ec5208a39197e33a467f89a5187e33dc2df85bd1bc6218442e80e108ea14b457f82c50eea01bc4ca87050dfe083c1138afb11562cbc77b84c504da128458d872d164e1884063426d809a1784269812504d93bde583847f0e5e118c22f8ef69de7297c52e8f1f19d2479271cc4751af938de07d83569c5b153c2ad88029beb22dc6fa80bb016e1b9433b92711c722c9c7168b2f107628e46598e368abb2c8c58f855d1c693b863de8c0c9d9f0aac3b94c038e62300a71cd271017602dc6fa86e50cee239c2fe86090c26185c5878b0724e638e44398ee124ee2c6c6ee89d1187e128476787911de62c8a93bd2770e5a49e442752778e5a49dc39686fd24f53b861e68af71616026404b809b106a1e4458f86eb16361cb4427836d24f246a4770847524f7370c2db9070a4f30d3493bc70308da317a939c8e70bfa184c93880bb016e37d43728677012e026c93986b6a4eb32cc7195273965e2c1c587809901363b3c3c88b230fea2c7c3d7904d163640cc2d984bc9c5b37d404c8097013638b2938cdf510dd11ce23985170b6a2792937c5ad1e3549b61aa80cb1e5149ae0eb86c2a4d302f44f252679ba22cba932c0eb029d09de1b5827706c9498e23a85bd161549760bb83c89b2336442df4fa59a6e33a41ed8fa50695488e41d8b26981720ec3208c0a84d3026404b809b0c8209a458b4f198eee3c627bac6411d713b567968641143e33a475c4e538cee497a6f3c0b9016e379a723c269111d38b671c8f1a91fb080c91142698d223c6a117c64124c1031e92e8b1b192a2c1c76a810304d21cc43958afb1646394c4218a3b148632fc4e980c7133638b447e9262818f09a476a810324ba2c6c3988afb1ca6210c6908a5f147229044d28cff0e562c8c64a8b07156602dc05a80ab0132025c537809b018e035405f815115ee041c02688fd238e391c6528f75119646a411780df01c623dc0fa8b0b061a49942ea8df308ea15fc8594e47a4ba2c6c1348ed502061cc457d8e53108628e4063926911fb3b5408180b5016e03540a88af704d2497458d873115f6394c4218a3b19d232fc3958b23192a2c1c04c8097013619ec7168f1b162e18f4932865716162cac6f1886115fe0f341be8e46818f09a476a810324ba2c6c3988afb1ca6210c51c8a3b197e1cac5918c95160e499c1348ed50206497458d873115f6394c4218a3b1a6e1cac5918ab30132025c537809b196638d49348f75235245cc46588fd018e262a7bac1031ee908be185822f04d545ce1939172a4d33b54081925d163609a43988afb24d2394e05b80b51ca549a664a8b0724ba2c6c134872b1646471c659873115f63b5455980ab1086290467f9269020e013447d87bd0616220c176826aa4d3040c05b80b51cbe2bda933ce2d24c718f493285bf1615471e67b914e9eeb22042018cd684d3497458d8ed50206471c41f8a39196633dc1348e2d1ee92c4e25e872084d309a45958c95160e497458d8ed50206471c41f8a39196628ec6748cbf156602ec05c80ab14de18f442e88610eea0b14589888110fa06dc3d582f1105a2c8c3dd92650f023034585915f18492c4e1348b2b24ba2c6c76a8103238e20fc51c8a3b19d218f442e8775162633dc33d85d9162e194c585926308ea1bfa134d25d16363b5408191c7107e28e46598099012e026c13487910f362c7c5918e350cf638b478d8657162d09a664a925d16363b5408191c7107e290467f8a3b197e026404b809b0dfe11d413491a91dd649864e08b0a9dd702dc05a85c101aa038c77542698e02083c37f84750206))) (q (q (ReplayFast.packedGroup 6 0x309403b8ee0918b026c04c8097235228ec65f9131147233dc41c82e51656378c2de8af7118a2c8c7008ded165d3c5e10387029c0311d42eb85b914be27b41348b17156601cc53791d5245e19ec2c18e35244e2c7c23f8791131a1c1470088c303e608aa6f6c2e51656026c04c80971bda46a2462ca3b197e09a42de84750bae16e441c879b0dfe1cac3a08b1b0c362312700c2690dfe1c143a4827b0c36280a6f6ca3b197e16fc07285bd1bc62bdc8988d37017202dc44f8d1f16060c944d98ded079a0e1c22d4ded88c60c9423a8ab3015629bc1a1820f0e061c143c88b1f0dd62c6c398872f15f62c1c23e915a9a3f227c1f38de685cb0b945938269162e27046058b0a85cb0b940da8b2290cb3bcc70f42e590ca0b9458348659db22c3c6f6839513822c2c1348b170c8206a43a28af7109e2294597885d0cf6294468f8a5485cb09a458b89c116163b6458786410b060b944f68a211cd247544018677165e1eac95942e584d22c5c2c18ded1c022bec76c8b0f072a27045858641156602ac5378f1f075616fc78180d506a60f344328a5314aa288c4f88e17100639a4364830d05ca156c33e81871279381661288b29bdb38144e08b0b04d22c5c320885d1bda27045858a5107560db404d8099012e46a41348b171d562cbc78b8afb000e0dbc5818e811abe4ade0818f549e2f3aac59781b51646292c6598a511e3e09a458b86411b862c6c3da8e1f1bc63a026f6c09b0132025c8d48b2711ae09a458b89c116161904753886516060f346f64e0f817202d43988dc49c0b381478f8a511c1d38164e08b0b04d22c5c3208e051e2d383e4e08b0b04d2383a702d2b7164e026c04c8097235227045858269162e19041d592b91bc616fc57b80d5161e09a458b80b7016a0e3c0a781031eaa381295dcf7706c54ae604d8099012e46a44e08b0b04d22c5c3208de30bae4adc7408b26a56f27045858269162e4ad63208e8aa3830f4c8e052b3914a223a958c40108a138063a380b9016a3802957c67f128d4ab607a839706a94aae1bf835085071cc405c80b5043a0a0a700c2271c014aa61e9885ea54f0e8c42952a585820af41324067845a019a951c8a520354a86154876ca53f08fc1b1529d803e03fa94dc3cd09394a661f08de6a52f104c4485295898613c2117c269045e2c5a949c89f129945a68b48b2ea523007c1038f28a51f16c42d789e4a51b3aac593528b883236f26cdc7d71b354a261f388749bd702e405b83851bd54a1e04c8097013637d2942c8d710c14a061b78e80a4473a4c43f4df59bea3c6a892c61122493e2633d86410bb63e2442e4f4987020d4277bcf0f1e353a1e4e78a5e9beb16d42d989e4992b1ef440548fd817602e43ba872b105909a604b8099013609a478d48e7956602ac4a4426984d2399a136c01f02f109a613688e70c2e2c9c41d8a3b197e23f41348b2f04da239c30b8b270bfe2c3c6fa8b2b0c2a2c1c41d8a391a2633dc6598a4119fe288c51d8ce9192a16e455980ab0132025c537809b1d0e18f43258ef716460e1c9118df3121a4a04581840d1e9246a447b87bd23e221fc40582ed250a178425084c916363d0c57d837104d54a1608f80b7016a01c4081810b029e02f407f48fd84da239c30b8b2704d22cbc41d8a3919ee32cc2ff8b0f11fa4a0e44081b70bbd4a0653780ab184a2acc81591f311021a146065223a34247a457f8b031e9310347a44ef79bea2cac13688e70c2e2c9c30a8b0704d22cbc41d8a3919ee32cc2ff8b0f0b7202ec05c80b7117e3f1c33b88811bba100c58d845708b23c1c1e6836d1f593a1e1348b2f04da239c30b8b270bfe2c3c6fa8b2b1d0e1a0c3428ef7164622fc41d80bb017202dc51d8a3919d232cc42e88610eea0f3441784570f5644de201887e9def09a4597826d0c2e2c9c64a8df516562acc05c80ab14de20ec51d8a3919d232cc42e8861058a0f348af8df311ee47cc581840d14d53a1e6fa8b2b04da239c30a8b070bfe2c3c1348b2f0c2e2c9c64a8ab3015629bc7438b23107601b451d8a3919d232cc67b885d10c221f444085df058a457c3de81b712793a1e1348b2f04da185c5938df5165622fc41d80b9016e28ec51c8ce9196621846ef888091cf09a459788e7117a3a1c5934c959bea2cac324913710ba294478f8f1104d22cbc1368df516563c0c5838615192a3bdc47351379bea2cac324826d0f0214b459188bf11ce185c7698b26a0bb192c4304f038c9211f42de4e87818e3c42501c0b7016a01c40ac8157019603fa47ec269165e1a147884269915609a2462ca3919ee28ec65f80b7016a280c2df85e101aa040c0a8426984da37d459588e71e22185c30a8b27160e09a44628b231b9a20ec58f8a3919ee23f458d905d1bb9391e37f870504f61d4a47ec099012e026c3f08e46918b231447e872b163523f6462826904da239c30a8b071e2237d459588fd1d0d09a66fa8b2b017602dc31e82690dc93a1e05c80bb105e1dd43c486f9163e3a1c4e68ddd0cee106444a4e87997e33a484085bf10c6035419b83cd1e0523f613688e70c2a2c1c78884a10c2e2c9c05d80b7016a1eac7508ef10e2219dc4ff8a05187e1b9465f89d3148218f42f088410b7e040c1b680d5029d2316788826d11ce185c5938615160e02ec05c88310f561f5c7508b1b09421c4461f8a41226d) (ReplayFast.packedGroup 6 0x3c3c33d91c71c7e220c36391c5024e0b8c0db91b69a3b09a458b8b1f1db238845874c9584d22c5c3ba92b31dc22c8c58f858310761ebc87c43fd84d22c5c03184751cb231bc65092b30dee0ff459187ab0b06210c52089a5099a125c7708b1f0f5a1c8458d4c6f8c7a37fc41f8ed116150ff61348b170eea4acc59185831cb9096e5938269162e2acc05d80b9016e02ac53782e50eea096c1fe8b231152394441788331e0e210c3d58ea10fa21d0c58d8a3b14822c7c57d8ce91a6e30fc3bf877d23961c447cf849b094237cc4618b0f083241a422b929b15ed0ff6172877500c6131404d80750eee2c7c1fe87ab0ed6301424a85a70a2d0ff61348b170b06018c23a82e50eee2c7c41d8a41134a133426a8c3f144628ec69b8d210f061e040558a6f18de39cc42d86470c8247ac47988d3184a202c49b895d121623941fe830f06e242cc130834306960ca40734c6f85ca1ddc58f87830f0209a458b8583107628ec5208ce91a6e288c4d28c3f10163e7c1348b170b06018c23a84cd0aae135455980ab0132025c537809b11e637cc612893711ca0ff447b867d1ded0ff624b830b05c22bec027837318de2c6c39883fc98df2acc537849b0e2620d437782151186035e06b834684b709a458b8b2705ca2acc0558a6f165e20ec51d8a41147234846748a2319663e7c12d8b230b061e043c191551bda37cc34088f7138347c464a425b964e2cbc41d8a391966270412d8b27165e2bec1b882e50eea02ec05c882d0e562c6c95f8f1084b709a458b8099012e026c12d49c184d22c5c597883b147232cc1728775017602e404c809701361d0c416825b8f56054670f8ef680c7054403980750dfe1dd49598ee116462c7c3d48063164e389c12d8b1b02a21bfc9598b2300c62c9c1348b170b061dd4381883b1482288c40187ab0e46081c69d907084b7054437f92b31646018c5938269162e160c7708b1f0eea1eb4094cf951005018e1348b1702a21bfc9598b2300e601d477087a9163e1dd43818129161e026404d85a504b61fcc4e08c6f165e42249478a210442018a637c8991832179c42649c19c022c3a12dc129161e054412d8dc300e601d437f92b31dc21ea43818099013641c410387250e461fd444c85e91099096e039807502a21bfc959825a933f181444dc39b10a504a60a884c504d22c5c03980750bae226c58d86ff0eea4acc7708b23163e1ea42c1899f18de287444c89c1109a04a430e4c6f898a05442eb889b16361c0c4cf8c131b8641c2609c09b0046081c25e8724943b2c8c1348a1d162d267e1348b1702a21bfc9598b230b06226c58d84c5133d287659787af1d3638824e0c703013616ac2d484bd13ca081c392499fa5662c8c59387750bae026c41d8a411446200c3d5872108e212f244dc15104d22c5c37f877525663b845918b1f08e7160c3d68e971fa905462398b270e7e0544960807300ea096e7708c6f0f5105462398b271db22c3c39f8b230e8e2bec3968b1b04b62cbc04c8073013601d40a887051dc21ea43f988991bf1054639f8b230e8e2bec3968b1b094209a458b8ab3015601cc53786f914d208ac103815118ca33dc7ea85db0bc22c7c33c867d02061db43d587110e2e1bb483e81051c9a0d9a0a8c269162e1cb458d84a10e7e2c8c3a38afb0136026404b86f900e608ac00f8a690b0602dc05a8071133e134c0268af7113628144e985e102063c6c2d380ff029e212c0a8489b84d22c5c2508583133e134c50e8fd5163e1db43d590cf1015096e2508269162e160c55980ab14de19ec3da8d1d13d228744cf91c50d8e202c40184d3099a0c2c186852d009a096c612871722d630fc0d68a61110511ce1348ed9161e131441c889b0e621cac5918c130df237d458f8473165e031c4e0861a88e7026c03a87e10eda1dac10484729beb083c57d8269162e160c58784c50132025c039809b1bea46a411583712052008c1038a3b148228e425e8d37144632cc7108b2f0e521eac40187771656347c44f8b03240621c26fac099012e026c6fa4c1391361cc457d872b164601cc03a87050eea3b8458f87a918262bfc713cf9504d22c5c2c1880321121eac5979293113e39144474c1384d22c5c2c183711cba1eac3d7916891373b645878b1b11362c8c7138c1318ca3f5458f87051dc31dd43c88ee09c4f09a458b889b107213143a98b1b1db22c3c113827304f620ec51c8e2725862cbc33d925ea58702e405b807300e23964958c41918f24ac2713ced9161e2c6c44d809b0132025c41c84c50ea6089c8d4883b147634dc13d8273041e4afc5978c791606319c6e88b2a98f3108c1b1489ba5661d0c76c8b0f1636128404c8097013631e495f8b2f258646a44208a3b19d234dc382820f14d24b14595889b1c4e39146d152c598ce2c0c3cc83cd045e2182961d2b32583026404b809b0e0a37d61108df4a57f09a458b867b10864af692f8a3898f32bec587809906da0dc457f8705044209441348b1706c60d9c201841902062cbc33d85e318f2356a95cc11507020d9a07cc01f01f14ace3ba879b1dc14a063d58ea10e253a06794926d003e4942031c9191616175c57d809b0132025c8d4928104d23a04071804d026a040c75583891abe018c5814ee185ca2caa700c21d251d37b61348b1714be45544f68ab3015629bc78286c710fa)) (q (ReplayFast.packedGroup 6 0x9a458b83e7074a01c404d8099012e01d48d4837100c62c1c3fd883d147628e465f8cb300e602dc58f87f51c42436c58740b780c62c1c77091050dfe102c31e926280e71fec597807104a601d404c809b16361fdc0398b1f1dc2448a039c7b50136026404b807523520dc441e8a391966290461f8269162e38d443f8db722aa1a0411988e680e3026c04c809700ea46a41b8825300c62c1c3a0872f107a28e46598071165e1fdc7888063160e09a458b8741164601d471080c7163e13a47708aba80e301c40318b070e822c8c04d8099012e01d48d483710e5e09a458b883d147633a412980ab14de10641c38af7016e2cac17286430f063e7c0398781163e2c0c4778203088a0f0c154825106d63bd4947811c8407018c583809b0132025c03a91a906e21cbc58d883d148230fc51d8d37197e2acc5378de711220f343d5849d2396232c376871108be128c6fd8b0f0b4a2c2a05bc41900c62c1c39787410132026c75d889f1c8a21bc4488ee10fe501ce04d8099012e01d48d4822f1d4d01c60318b070e5e094c03a80b9016e02640398071040609441418dd125610a0e0318b070e8201d4134825310721544581840d04d202e405b84511ef21162101c063160e1d04591809b0132025c03a91a906e21cbc1348b17107a28e467b8cb3147633a400f802304060a0c58584910b4a2c3c08e83fd163e190c710926716550ff67708705040e0d9a141c063160e026c04c809700ea46a41b8872f107a28ec65f8ed90b7209a404d8099012e01d48d4883900c62c1c05d80b50986187c08e8e7b1dd5080e011801f00ea018c5838269162e02e405b80b500e2080c58580ff1406053c3018103161e3d543128b2e8407018c58380bb016a026c24885a50c1e4a5203ac3fd164e157457d8283161e080c03a8221180a31bc100c1031ed101d61008063160e2794243807518de040c1fe8b270aba2bec1418b0f04063da2637c063160e1cbc58d874116460ff4593855d15f60a0c587820318123a24597407580ea1bfa100c3fd164e08042ae8afb06ea2bdc1b680b7016a043c932407587fa2c9c2ae8afb05062c3c1008269162e01cc03a92b31dc22c8c58f87a91cb220ec5978c13947232cc7104c0584020db4039807506a21c041fb92b31dc21ea22aec20106da018c58380b9016a089c3a4828885070ff4593820100c62c1c1ba8af70c06398a101c3fd164e09a458b8099012e026c33d8b2f1e3620ec51d8ce9180a399a100c063160e0a0c1008b27108628ec51c8cb3040633a42ae8b0b180b09a458b80b9016e0df4312c4191ba211443128b2a8abb08045938063160e210c51c8cb304061cbc3a480990922157459582e50eea1c141108251143b0df420c83628abb37fc949420380c62c1c397874116362c8c59787b504d23c52100cb2700c62c1c1348ed9161e080c59780c70aba12442438b0b143a187c4f28393107e08846b682008abb09a458b8ed9161e19ec37f92b31dc21572101cb271db2018c5838269017602e405b80b500e601d410184f90dfe4acc77087a925260fdc6ff889f0c3e0e4c22d420395fe4a4c5958ccf04052bfe0318b07092211d4134807100ea31bc33a4a1d964e2c3c1348b17016e02d4063883f0c3e28e41c980eb19ee4adc0a748fd81aa0d4a101c2e50eea018c58386ff0406124458542018e0608041aa43fd80c62c1c141cee3070606a40a89286840709a458b82e50c8244d20a8c01f04423ca2093c67b094249fc266406380c613141348b1700e601d4093815105061254101877525663b8437b8b230f522c7c2c188b1210e28745874203824e02ec05c82030e7e22ec4194203824e080c59183fd163e190c52d8b2a8c871ddc17243fd80c605441418075098a125404d809907fa1fdc04d864287fb018c03a84c505061254093872d0e020ff447e4a5b916221ba47ec72d13ca169460943fd80c601d426282830b561252141c46d00c50546755812780c611d41348b1701362c9c0a8828316560b943ba83fd024e2c8c2c18777163e20ec52089a5099a169458784a116361f84321c5a714b5049e0938aff00c60ff4245828316560b943ba8269162e2c9c0a88ab3017602e4055809900e629bc454882f10664a6478387ab1d421f4437d874316060abc58d8b1f15f61df43bf883b147629046748c3f225a1c4494091cb1be6126c11688c3041a49a21fec063098a01d42368494850705441fe8b2682a32c9c5978c95165e049c57f8283164605441fb91a282a32cbc1418b23164e09a458b8099012e026c595883b147232cc3218b1f02a20b943d587bf11fa2c6a321cb2f164e0a0c5918d73163620ec51c8099012e026c321925f1ded15de43086c3058a01dc2bb464384d2190c58b4283964e09a458b812715fe160c41d8a391486348465989f104b60a0c59582e50f021e0c6f686438cf63c42141c3f7220a347212dc269162e18f48ea8f10824f2c9c197825b16560ff45978c9505062c8c093883a85072cac13480bb0172026404d88b5105e20cc3a1872b0c861fe458183e71909049e51c8cb316560ff45978c9504d2018c262809900e601d468e81270f561ed43b68c05163612546ff887507ce2c0c15582830c85049e1348b1700c611d452089a50b06135452189f1147232cc5118b2b07fa2cbc55980ab0132025c04d880b1e36) (ReplayFast.packedGroup 6 0x3c7444887dd192949960788352a4c7185495c811520ce3c9c6c180b6a4c30fd41f98082a4bf1434041524d8ee629cc172524b8b6616d45125247871e49161c68056a47f0e34429522d86fe408a908ca87047e011a901c4291c9947ae10e87029ddb1efc7768db6a36f22c47f950398e4640e439251af8926468e1108704a30f297c52e8a0b13e645de1d68760a2d71f7400d516980ae13c28abc2a5003544d63758c06a267082c15780a71fbe449e39487230e5e12f2891c7ed11214456126823f0ea5444e1f283e301054446397822ea1f321d4872c3f107de020a867c7eb112e15b43944dc790fe321c6e350c1853a0f0a031c063247d42160319244a0fb018c923502380c6492a808c0632499401603191568027018c00945c380c6170a67cc06319f13ffe03191ae9fef018c8114fa780c63e9a7f9c0632021325e0318c96991f018c6474ff180c6449a7f3c06320093f8603190e49fb7018c7f04fd980c63f6a7ebc0631fe53eae0318fd88037018c00d401980c6006200ec06300393de60318ff69e6f018c79b4d7580c635d2614c06318511e36031878c98ff018c63f4ced80c633b26d5c0631b55293e0318a4e9997018c6654db180c636c2616c063185931760318c5c98c3018c630405780c6015a02cc06300b1315e0318c568107018c041479780c61e5a7b4c2c507b93cd639a87d909661c9a78ac0630cbe196c0414f118716419a787c063003a45da76bc0630d4a1a9c76b4f0b91222bfc1b54f0780c6089c6b287030a86492a1f4c06307d13bde078839306a53bd641d8a4313e228e46598a3b19d219ec3208e1f1f3e1b0c6ec8e77110201dc17889e49ddf018c39c84f309de186402b4db9901e36e2775c063003a461a585c06306ce1c9458587229dc7073c7d544ab89561782770c0630cca19a40414ed98ee21dac17f82aa9da3018c00d8019003a27ea755c2fd05553a8650289d31d2f19ec6ee4e7b8cf63b22733c39f11763f9a731ceef0bc5146e05382a70a35057e2b3846f0a2d036e01185110559032661288c701b6057c0644e6182320daa72cc21d1fbd3946010811c9c9b1fb444b4ccf838a333a722c72b0e45390e39787229c831efc5ba4b038e9e2c0a6a5c1cf1a9538fe0f786e69c4f36cc4a78df29c471f744474e0f8e9e20ca700c41d083646a26ffc31f08b537d6031882b10520c7c2cc8f35199621da6f6c3a31f6937ae2af91109bcf001c5b34dd1848636f26e1ceb70d8535ce12787228bcb1a1444081b70bc9352e34791a89a7b0e241b14d1f8a2a12f268ed1d710b9333e0688178992b018c00c85c298df2ddc9168b72980b390c5e54b2f8abe14cc2d04903920639f2595c38d0796082c1284b2788522c6a591c6a9163f1f9c4474b1b8fd2224258bc3050fe52c3e031801b003a006451f4b0b8396315a583c05505112c0e02a828695ff0c0c04dc06301352bee03186ab1fee006c00c8af7808e01141b54ab39c86217202dc32f00b5000e1298002801321e40044065865e01924e4c72d13911fc6031819501051fbe3f780a70fe12aae8098ffe920b0f6c482405b84a6016a001c879000529be0208f0a80130cbc004406590f20192501c03f20f9279605791b69393436c88a48e795324212462c79d155522e62b88fd691671bac7114643816622ca312c041117115763f087288aa30e1489943fd85723fc2172c2fb22250a0e104921084d313d42b084f884b7018c00d8019003a2892117cd3d0175080e0688e608177018c00c801d00362afa05ccb61048e2fa205bc0631a95026e00d90c08133190404bced1108501d66008f55178d01c648f89c880c701c4593838900c501ce1f3887280c701cc0388b2700c62c1c7368afb0136026404b8075235206d47558b2f000606a45818e411abd01ce0318b0700e22c9c7718b0b0e8a09a458b839f1cda2c3c0398b2f036a26bc7078b2311622c6c59587b5016b19044324073a51a01c69308063160e01c457d87490136026404b8075235209a458b80b9016a16e40398b2b016e2c8c05d836d06e639641438af7165e091c5018b1b1076180c3da8a39161e031e6598e1e817701c457d80731656025c04c809b017618f40318b070e9202dc5918075235202e405a8e0f070a2c6c6e88289050e210c597820f045a28ec52087b51a6e30fc6db8713163e32f41e691048177018c583874900e62cac05b8b230136026404b807523522acc05c80b514de383c1c28b1b1ba20a241438843165e083c1168a3b1482290c3da8cbf1a6e30fc4f88db70e261c5c58f8cbd132e3b841e6825b10e901ce1348b170c8220ec51d8ce900e502ae10784750e0d01ce04d8099012e01d48d48ea71606393c6f5407180e201cc5958269162e0b943ba80ab1616190437f84751da2026c04c809700ea40a48d440ab80c635c4583407380e2026c04c809700ea46a41b8825300c62c1c05b8b2300e62c0c05d889f015612446ff870310e6083c42183cd147634dc4e340ab8136026404b807523520dc412980bb018e3b8458f8775113e2c2c4218a3b1a6e080c43983cd138e083c38184750136026404b8075235234dc192834501ba431c65f8269162e2acc0558a6f0b7a18fc4d986f122b5080e69080750c7a231478840c78dfe2bfc65040bb80ea20e41348550816f02ec05c92b3116a20ca039cd1f165e)))) (q (q (q (ReplayFast.packedGroup 6 0x28d45238a3f008e011451683d3064a0d9c37a8387145544a68948b7ca7434c5c003938f1ab62e1a9cfc53508d612529ced34d06fa14d41aa93570c754e6e5c78bff00122de29ccca3b147233a4659887f272f2e4c9cacbf517f64ba45be5393a4c20d5a9c8cb91180200245bd538f970600245b6538d947628e46748cb310be22049c1538b97462f7c5f48ed517ed4e265ff8bf117462f145f48a83094239944595387a22e29d29c2cb8b0eee2e329c1cbf50eee2fea9c0c5b30b6a4dfe51f8a47146e4c4c51a41c7814a39540e3537da6f64df40048b8117162dfc5c48b8d1daa2e1a9becb7716e62da45b88b751daa2daa9bdc0071725327e64f8a80a6f31efc44253779caa11ac0504e419c822dca9bac4db26e711a425e537181a204729b7cbf30f7e2faa9a0cb9f26822f929b6c5b30b6a02829b5d2b5170d4d5e0669356a60f4c1c5fe53698b6616d404f5367974a2fcc5f58bc7243e2fe29b2c2a304194d6e21284270035487690e86fb26b639549b0841700354d8e440887f26521ed49955361860a0bf43b6535f916e21ba9aec8bf105d4d6e9ad81c7839e071c31d535b803602dc17e820ca6b310ac214801aa6af06540bc53238e7e1d1c0038b7f17262e0c5c48b8b170e4c8c5c65355800e2e429a9c007171d48762d3921c9c2b2f245f68e15174d252e192894a93fb3f544fe8f2ca6332dcc5b68b751faa2da290ec023080611d437d921d0a0a144c2af85691b9e1254274872f0e8210642d6934f26314d461929134a69305540ab819b01fd4d163758712a63b2ec43758baea6171904985531597662ddc6fd8b44a43b1bec20680a7014a008c00f847508324d2498a8dcf071201fc04081790c7619dc34f868f0ae21dac157820d045a296c3a287470e7e4c749a28351000e2dfc5c18b89243a2e2a9a2d32508064be495880d5263a4c7c4408a5f1e3e17045d88eed175d4c7e98f8bc8a62b1034053841926921bec2018475268a4c5434f868f0ae21dac9a3848f18264d3e6658874a69b49849a5c37d06a14d1e0118495222a4d1a98ad3490df6029c0528023003e11d42d6863b02f201fc03e8195032e064c24a835709d2136c27387490dc215cc19187ab10ea2304999845b1dea0db41c3931517fa32e45fc5315a62a21fc65c8a5f176a2de45a38f1f1bf54d2637d80a700463ee4397824d092a4d1e1068081055d4d16052840d014e106437d8023003e100c23a87410e5636c424a807f010205e431d86770d3e1a3c2b88fab26660abc440820d14be08b41d58d2126623bb49a1cb9f268337745e0533f98022fcc7768beaa67b21d4219886ea6771a9431d5339894222ca99bc393203145e68bc8bf0a66b229c36f533397fe30045dc931317c54cc641d8be89deb2fac56e8bd917d22ebc5b98ef5177d4cbe1a88357070203ea992cba5264a2fe2996cc01178e19ec5f0532b97b219ec5df532997f62f0c33d8bdca64f12845e0532598022f1c5f98be117d64c8e7508fd4a6432f0c812cbfb17ce2fbc98d87bf20494c7e5f18ba717722fb432088e0a63b2fec5f38eed17dd4c6e5f384a117414c1e9838bf6a63310fc609d31917f230045fe8bc717e62f84609883aa6334c2498a9307107628ec51c8cbf19664c5c43f8d5b15b54c5e5f1880117714c1e5f88bb5260e2f7a98acbb317ee2f74989c6411da54c4692787ef0ae54c3e5e2867b17bd4c3611f820c887f1b7c21f86e0a6173b4c78c8bf0a6132ef45d48bc317824c1e3208f18a60b19046e653038e3e0832980c4e525ff14ec24a52fd86da0d9a7d5c0830a1a3eaa97dc1cb038a0f2a97cc07f0102100271fc8bf1c7d41461e98b92949f22dc8288a4e8f8708cc3e18712a5a7006c9694c8b917e322a481c6eb12054bde18b92f5882a1162932c08324c24992979ccaf1081367e2cd8d9ea5bb0cb44c552c18e623de610e8c5e9c73288c4d288031c721332345c8d513ce1a2a6fcc7310e452abe35586a90135222e51d8a4119d2288c7cf91a121a922262da809c910f07241e58ee305960ab22f9c6a91112222c4438afb049e0dac55785f31fb9222644486a90d5637e408c801908523c2a6fccdf911121a8435587ed1ef24b044fc48898b62368c444889725ba3d042d7804706d52226214842b11124b0405d85af01414bc61af87289943328443992ef87f633e2976c11525d70e1c1b452e987a63e42973c05904fd4b961c5842b25c7044c1b452dd82364a62557caaf06d6398494c92dd00892abe2158aaea5c32bfc39252df8236105c1b552c38976105c20a92c2a5bb12e439452db881a0f1296cc247070a1cdc96bcb0b1e114b560cd81f0a5a7006400e8a32a5a30934394857125a23d040e68c9504423f7a968c571039e0c1400d52cf882e02dc1be8415192a0d9a961c01b25854b363f287e319294b2e49a88eea5931f5c4548894a58f145476c52c586fe3d0a961c4b90976006402452c1849a006c3f58fc8a57f007400c801b1491481e268920709a934a602b84f694af0dd402688431a5204d248fc91f14ad4ade1ba804d194d4ace391824f045d4ac61108354a537093c2148362a5331fac3f68c94a52b2b5c0ab528f8452408c382528d97022ebc8c18b52a50f0bd41915281859a0f0a93fc199078946f63e391bca06b458c81a5269870e357a826c7bf20993926724883aa4cf) (ReplayFast.packedGroup 6 0xabe2d382aea57b1f4444a4ac3870a2b0a47cd2bd1075170e0cb88f884eb09d422842af8df6040415786910b6a225ca1393130c7615ac57f85c2a62705e403f8193092a13a427386e0855f040423a85b5055e01e498587e927ea4da2985cf0f003631ec5879313148d0abe2d685b508ea0abc33b86a526164c1c9d2883b003628e467b942b27b62f1aa15d30927b7177c081939384920daa985c4750d4a4e949ed801a855f16d437d8475112e00dc3d593fd260e18ec41d935702f228ec520807f00fa065c0c98cbf19d230fc24a93930e5e1d248b78451284e1fcc157936d041a08b41c3930b17d650769a28bf2a6174c54a149051261650745c0542997b6056c5ec54279fbe4da2906c19f241950960718d92a847404c58a5421977a19045d4541fa73e4e8ca07801aa74b1a949d28a3ea83b0f4c5b5541b9b26063c7694fdd820609da55fc0bb1fba2afaa0cc0cb0089505e3499404a82b19045ec5413a7e618eaa08c17922ae15c431d540f8ed60bfc3b8540d976e2dec6fd8b48a8171ed433d8e78a813028c3fb5407971a3a9c5bb417382e60272a02c63b0dc206f40bc53e1a7c2500e121836306d60e2c9b8540184460d429ffd2a916e14ff62b58e5499770d541ab844519754fee5c98c0116fa4fe61e983baa7ef0db41b453f5a2ae1db29f9c1c502e60dac105809c99832f7c5da864119814fc69ab83568b8700642e1836aa7df2dfc5c18ddd17114fb66ee8ba4a7d70dac1b1838124654fa61b28363008a092464a53e78946176a9f2cc9506c94f8e127836aa7c300642e1809b06d54f7e27484e70dbd4f766678276a7b71f7c4548890a7b30c6c41753d5a7aa1ed43d78be4a7af2f9c5d08bc319e22fba9eacbe70f7e2fba9e9c39506a54f463478572a3a3107c8e853cf85421dc29e6c7af0eee3e329e5ce9d1fa93ede35287e71f6d04062068100a78b4d8415093c38eda1dc428987f6a5fb30b41f78ff0838f3b4c5234101838e150437d85b327864bf408093610df6071c2a084750b4e18b46da876b0ee21cbc3a487410fee4db414f80830cb24f12915d38f179118a6314876b0ae21fda2e9c5d324554f26021827ea78f001c76853c58c7a4d349d352fd8df6071c2a085b325fa4f0e2d38dcea7832e3c7538b78a5fb16cc2d3810126c2071c31e84750b6a18b43b587e708564d6457f8c951e1e4bf404b8a468203071c3138100a77f22c46d553bd96ca2df427e8b4aa777196404153b990764e6a9d2c09f274904062d98100a76f3a9c9dacb771d722dd29c5d39b2716397c0048ed316d533065c78b7907a62ed45c78b61168e2de4071836f064a33029d9ced3176d48760d0921c8203169c08053b19d722e2a7a8cbf117fa2f7c5d18be917ee4ba47a88f2ca6334c645bb53a997e62e945e38beb1faa2fe2080c6fb038e150431e84751b6a48ac6e784eb09b6139c39787490e82106408086571b56332c21c8351274f4e6c9cac0071cbf3b4c5c041018a824e540d08675269a03fc08080cb03de397a9cac7ef082a105c3169394a7432e045dc800916d54e5621685731da246a400492d2a43b068c1ab4e75913e36aa718c38106a910fe18f8e30838f169c90e8403275210fc2da81c70e8a121c9ca41c7887e073c0e3936127524874201939f0ed615c400e8e75274110fe9d481c726c21bec21f921d080616cc2da93a711120284519850d273e373c39787411e1e096c01293af8f6a361a9d6c3e906ad4ea6211843ea74f18ec1e08770a74300649ca443f8b4e10fa0d8c1b1127939d639f8e74887f071c9b0921d08ea10fc0e788b9003a4e8c247874527424d3c58753a1839e006400e867708064e849d2c0191e1e00745238691262631ea21fc1c726c2487423a85b3274613a4273848f0e8a22242da934f148e28fc0508a351da6190421f8c7aa7474e7c24a80811db14e565198677272939967328a82838f10340e353a1946a363451953959102362c51a533d946629245188a2f209a28920e3d33d038d4ba65c78bf117fa2fdc9748b78a71b2fd45d38bfb17da487c5e4538b972630045b28b7d27060dc489e41c78b4e071a625cbf117462fa45b08bc5168e1bac3df84a118954df65418b89064a0f4c2ac92a8a0a321843208bb11f222eca7cecbf518022ee45d38bfb17da3b545f14d4b97264e546004c6f976a2fc49c58bfc982730045fa8bb917fe2fec9828be2838f105420c81c70df64874609873f0e5a1d1c3a28251273e31bc7ce90511a964c8a828c38918da0d447408355086604fc2674f9d882a1a3434f8b0f259e4df2637c72d0e8e09441c487450df618ec9ab83550b5a4c8c45e8c9b0c2e4dc41b34c13882a10640e386fb243a100c23a93a30cee4e949d393a92742304c3a49389107631bc51c8bf318023e745fc4c6f90764e3451c9399196631bc44090509827100c6098d4b8d1e352c96980091da14e86398939b27561a3c003883b27422e429d5c7f501754e8651d8a39273232fc65987ab27421a3c05d53a988324e8c90e81c7274a19dc3a0872b0b6616d49258a49146628c48268a2ea74f19dc20192cf06fa0d4434785710ac60d541e6842f086603544179307271a364c5db538da71a20ea9d2c677082a100c346869f25a6007400c8ed1161e3c3c9678a2d07a620ec9c6874300c94e8e0e386fb243a16cc2da939d13f6)) (q (ReplayFast.packedGroup 6 0x150431e86fb08ea19d46258bfd176a16f478f8a51243a4f02625c63d1cbe20ec9d98a3b197e33a4753921d27b52b9e080869109d722ac44942af90763b4c51d8ce7176d0266157809910ea13ac625872b0e622b9c1fb935326f6001c72a8c8d169e2e1c5b387af06e234cc33d8cb18b5a2e0a625c2af013221bc43a8c4b196222dc5ef8bff08ea36c45f48ba317ee160c093910299630abc275809910ea04042d38c4b273e125403f8db119624f543a9883b147232cc43e867727ba18ea658c5ad27192b9e9af809889d713ac04c887518963ee2275c2af013221d46258ae70e8613aa49fc0950dde24fa573c86f10ea312c3a98ae70b4e4e7a657ca030e29312e2478cca813316b404c49e3a0ce3a0204cc5a7013126161b884a1196105e63df86eb116636dc43e804105da155c0dd88f113c62614343840919aa2d4402d8b68827b0d8c09e836a82971efc6578cd481330abc0a5872b0e82312c04c8475273e125403f8cbb266650fc33b863b0b6a05e2a1fd397266220ec5f893df974641345e25397947628e465f8cb310fa4cf43df8beb175e20045ec533d97e62f6c4008bb09977052c3a084950a764e7c157872b0e86312c04c86fb020232ec97c88bf1f8e19dc347938b267a2e3c5b0938900b62de299ec8bf267a0c6c9ae84530f564e561b68d32a67b006c00c933ca7172e4c5ff8bf517da2d945be832506e244d265dccbb26ae18ec347837d27ca0c6c9ae8aff1fbe50641b44cbb9c62188465d534790764c4e65490b2a4371ebc158c7771009052e2d682af1896026437d81010562052c39885a724354b9e5a2877716854b465c58db71711486ea1c93d509821fbc23a939f092a01fc29d921b199e18ec33b887d14be348496893d110764c1a968d2e7002d486e2a8910d268e4db404d4e55971a00245bb4c8d971600245ba414b82021bec157809918960ac42d3814a81a303440224a27991a289a0a5c75308ea052c72a837d19ae4e741aa86b50ada4b44a0c4e55a7424e449c580070c822e1a0a5c4950a7601fc9cf87531caa02049f1814b19ae4eac19192f90d1e29ac1b28621089a1b8272acccf0c761a3c9ba93ab049e509c394414ba7c64eac34786df0dca0d940a5862085630abc62580990df611d4248872f0e92123c3f7934d27424e449cd93b9147628e47698ce9196619049cb93d510fa19dc158844f800e2e1a158c4e709b613a408082b127be18ec37085732626064c226844b089e0064068808306d20bec16d42b189ce13a472a80a70ad24f7c37081ed03de1134225844f01060b6c158801f041604741b44c4b81320abc080921b0e821cac3a185a7189538565ff8bf517da20ec3758a41187e3852625c0a51caa16b423a84950a764fcca1f93331e4e335c6258007272a51065c88b870c822e02a1fc8bf0379486e04c82af0b4e486a9f9c1cd27e550f69878bfea877387c5c35439a71a2ffa9f9c1c50c754e8e1e69050a437028c37d921b0e924e8a90dc0a30df6486c9d1d3471111486e37d84e909ce123c90d934d27424e449cd800716ce2e2c5a78b87171a0dc43bb92b48133169c04c4ebd97fe2fb45d38bc91076128475e409981321d04080939f27461dac3b8820b0fa6455c9f9943906d506f6349863b037a1b9213ec82504fa115a799c31505b5026679980991f7304042d38fb9273e4e8ca0f87711e824fcca1cc1cd0c7501ee289807aa8372e1c33d8b829e670abc04c84eb8b4e342204cc099055e1bec23a84910e92123c9a693a127224e6c2758007170e19049d344eb8e92123c37d934d09224e8439784e709d613a40808475243650f433b868d0d1e48ac41d8ed3147628e46c9941b0c9234dc67b802b01aa3ccc4c985db0bbe040ca1c836d024a05541b4923104922a2aa1cd43b17262df41e99438a87b139c274921b091e1bec08093df0b5a1b840f6844f01060b6c14f85b50142005aa1dc6771a661eac319876aa8732cb45c98bed16fa2d94251915aa86b0b4420054119f2e463a684d39f092a4e8c3b58771281e01fc00f9411014a1fda04cc10101321cbca1a926106fa14d41b1871d0ed5026615781011a1250e423a84910e92123c93093a1000e4e6c9c88b4f170e2d9c1b880989a13040468494398ea650e4a1ad2f928694b9e1c280190486154418b810f25cd50e693083f30a6a50de3b88ed9041636f2684c5ad09d2139c90d81010b6a485c6848017a7d2005ca09521b8d26486aa1ac5a709294c9e5f28b9f20be4c9c2665433877650be1da81b302c50abe73a82aea8270dac04d9393008d44ce44b93fd0c750afe40582bf100533065d6943116e10abe08082af0d4e4e948998f6b0b4e16b444988971156330298ac3bb076e0ba414c4cc18f561bec080847528261d24247934d1e4e4c546608bfca62b20ec51c8cf71482288c51d8d3719d232fc9a68f27281a4f6ca1a942d286608b401f931506d643c4081942f0bc150d641d8a3919ee290461f8a23147634dc6748cbf27b650b498a899321e250cc400942f0e2e2ebaa19cbad286337ec59f542f90022e041e9912d15122e045d78b3916a63a9c95484a306ea1274297915aa82704049cf94130ee150b65c194211d4d50ae2508716a7b72dac4008b70a2671a9c05180a50df6169c2d685b5112e02743f9872f0e3a1254106808122654e963538101006d) (ReplayFast.packedGroup 6 0x4f44985444d8e7e1bec452844c89d31ddc5048f9089574c743758be7264e2faa226c89311221a947ef87f2877f16d457b423d813e028404e93aa827f16d40808af7047a1cc439580990b4e04fc274939f0b5a186c25f84950102188498086fb0b6a040492784ab266a029c3478323077e29aa11ec5b502022bdc04c86fb027e13a42d39301273e16b430d84bf047a1b3c157c8bf1f8d08f62d3939f013216b426081010ea608f434784eb262104fe2da810115ee04fc62685a70e5e125429d8081273e1cc439586fb0b6a02640808475249e12ac15784bf266a1a3c37086df077e113495d4c139bf62d2a157c5ad0b4e4c1c41d8a3b148232fc4d2933d11fe230460982af079a0f0c151832308a60db471b8cbb0f5e3f8e5d98c6f1da532ee41d8a39196621f49948685197538de9848bc6997720ec51c8cf71482288c51d8ce9132619ec5f08a9517362eb45ac8eb90eee192c81842af907628e46598a3b19d20abc6258c6f1f2238845f04c6f95ce2eca1dfcc6f0c7615cc1df930298df1c742b8820d077e18ea255cfe309563ddc867935289574cbc1e5820d0c6a1c7444b413f8df616d408084ab027e2bdc04c85a7273e12fc24a853b0b5a31bc45f8fc70d1e38da637c5a7273e026425f84950a7616b42608753047a1a3c36f88ab2621314e5058760827f31342da85a708ea4dfc2d685a7027e3134255939f013211d49278c6f0e86314c9998ef5287e50f441d8a3b147232fc659933d0f7e261470f8ba918963b4a629cc4d0b4e314a637cc6f107628ec5208cbf134a4cf465d930921822ebc5d9921f1729430641d8a3b197e3b4c4008ae70cbe487c5cd4c4da5120262255c5a70132123c87c86fb0132040426d84e7091e1d0425585b508ea4dfc23a8c4d266643049279307267620ec33b9396a67718ec98881752615430631c82cb878a0f2c16583e50105313662686330c6a493c1e2932f0795313662a933b0c7605bc04183e3218112ae2da810115ee123c04c810109561a3c3498c4c8957139c04c81010dc21b7c22581ed09554d7e14e8082a6774ff46dac6391a130aa41e5413f8b4e04fa255d0c1010504fe04c8101027e15046da83e9078a05dc684413f820212ac27485ad0df64cec30d861d10960d5409f8d00a67712ac37d85b52676212c30b8f28a677040425584e90df64cea0a5cbfd18022fac5e38bf3174a20ec375814a8d9f1a3c3678e36a67716b43108e31070204fc1b2423d803608f49a951338c822ec27f1c1750d4e44ca626c01b0546313271bc01b26a63f7c17a882e8a6b2f6c70f8bc0897f05d4349863a8957026408085350b6a1bec71b873f0e5a1d146e7807f0a7612fc7f183ed08ea16b49af84aaa65f0efc151913326764cba255cd01070631140818355045a0354255537597ce2ebc5f293278cbe3c62255d32717d62fe45e38ba509562f82993d309264e2ebc5d68bb3172a12ae2c184a109554c9e2e089bf138a319467b89a50bc24c6ca1486411e324c9a9afc5b5249e1dc45238a2f144a009451f8a3714920efc320863b0cee23827f1c5b5024e48742d684c1024e1fbc9e885b526be1a4c7f15365a6d20ab29afc1270b5a13043f793d10b6a18ec36f8175108e4fa2991ce9d1f2138de37d80990b6a4c8c3978e36a66b16b437d937526694d4e9b2801aa66b2afca1393aaa65f1a9c00d53238df602642da93230e8238de24a807f1c6d4c2e00d82a304920832629c741092a14ec9978c529c6f0f844b08e3698a74e9404c85b5020211d49c080370d4a18d4629930aa65f1a4499a5323813204042da8d091ec21d4a90ed24f014237363b5940f0fed342637d848f07d20f140b7932e8a6b14d41f486fb07860f149d681770fe20a8414e937695d74fcc08e4a5b814e2baa0dec24f06c502662d381bd01321d146da8a5a837b169c04c87450e5a1cfc37d8dcd0202373c6da8d090379452e4b283d309f906f629d807f0e8a4e7c6da81bd0e8a1cb439f86fb072a0d542d685b5229603ea84cc6172131452e1ca835508ea34047938103027e4e7484c86771f3a4c9499093091d0e47fa0dec73f0e5a1fbc3a285ad0b6a4c8c26093d1037a5014a0b8fe2837b211442581bd27d13f8e9f49413071e48ca6e6c0990e5a37327dcc3891e193d1642388909b9b169c6e64e5f97b22dcc820916c9b9b026408086fb0e7e1d14452889311221a9c3529427283e1fca6d2c65f175d312ea108bc695cf2fe43208bdc8cbf50545f544bf86ae0d441cd80fa824f228c8a540998df60264093865d1b6a1d243a084bf0cae197431e8475274e15049a644bf9cea049e09380990e5e12fa2e9cdcd1461049e04c81270e8212fe2d38db484fb125c459412795ce02642a0847504fa2fa45ff8bf7097e36d45d1865317be160c2d68bdf1746049c5e244bf8df61d249a6939a84fb2b9c04c85d30c7a040423a8c4b1b6a1d4c32f8f150ca6094c15988c11cbe0c7413e83cd250a2e445768b2918022fac5fc8be1174a1ed473985830cfe1a0441d8a411472288c659880b23e63d1213ec27d08a60e740f88fe3014a369425f85f49cbf230441d8a3b14820c7467489a51976393c673c38508a5312e2a0863d0df611d42488749269a3b4c9d0498597362ef45ec8bdb16b22dc4375898495cf026457385a7189532ee5f58bc717f22f8476d8ba49897))) (q (q (ReplayFast.packedGroup 6 0x7ac3a4810127aa14d4201887f14be348441d92eb8b5a4e228e8c677189a297c5308a011a42288c41d8be917462fdc5fe8bf11faa3cb45e2868d17bd46fe33b930892a3087431bc5b50ac716cc51a453583d6158c29a821d26ca0f2c0bb85b31585158e0f5813f097f089438241eb820210343a9813f03d61c1453484bf0e0a29a420691bf04560f2c1e1862b0c6e444c2a385630b2a006c2d68a5a89db0a2c1e141eb881a04fc0f581750e0a29a41e541eb8a6a04048df822b03e629a49ea83a507860f2c1e681970106169c0f58b2517d22d845fb8bfd17e23e443bb86eb14a2292c7a984e9140232cc186830b052e136c626887f12a218920f5c3cd0456081c53487530fde13b400d83070892111c0f593d523a22d8c5bd83710b5a4cb469951d1907628ec674886120a231bc78acf9117b507ae86081ea89db04fc2c5850509da3c5409651bf94d23eae16a8ef5881a0f0a29ac13f0e09112e36f844b0dc113b69ea858b0a0a151c98890c1092e12c477a883b148228e461f8cb3116614d20f5c6e509da1b8a080c13f0e8604040f5813b21f24b4c8df813b21f23eac969462d94d218b4115510b872649920f5c10121f204ec3a1813f03d63c3c88591bf8e0a08842f2510b827643e47878fab8e0a05d45348fab045610846844fab85aa0f22787c0191e1d07ae08087410e8604fc8858705045208842d681eb0bcb16cc44441eba1f2094409d87fb04b6007464a8019257e262450b8a2f0072128441d8a3b148228e465f89a5196633dc54f85a71bba17948df8a470cf61eac3e5903518f61dac7d588d5218218e41f589bd1236134c026923103d603c40d2510b820243e409d8743027e20ec8858704a37f309c65b510b94d21db43d58cb7080612fc534801b04560b541e150f98faa442a860c655277542562ff8e3e8277144c3e9876a820304ec3a08ba717fe2fb408086770b5a23e45e44577881a4baa09dc1010cee1d042d68577027643024c2c40f21f104ee2d3832f0cee0e9409d868f0d2619d45df933104b628e416e8d13196633dc4408add16322efc2ef81b7129115de2d681010e8219dc2d385768ceb20ec51c8cb319ee21f43df93428aef430441d8a3b147232fc6748cb319ee15dc43e888126822fac5ce8baf16e62efc17887c50bbe3c0c0db86750c96239c412c3d9237d19d62df886101ca0f644734577996633dc43e87bf268104ee41d8a3b1472290c6908ce9196627c443e942302761efc54c8beb173a2ebc5ec8f050cbe383484a8f6910c104ee440887d05e2508c5708a9d17e62e7c5d88bdb0c8215dc70641018b4e1d043a181010b5a19d41f0840d06fa495c60883c312020d4c41281770452088407d813b055a0bec1b44675829619d45f68bb917fe2f8c5b28e15174e2f245be8641081a0dc411684a12336376408192eb169519d677a91d1107628e467b867517822f6c33d93408ceb20ec51c8cb3148230fc51d8cbf0f7e22cc6db89850cea21f42ab8c4b161a2a345aa8ba9172e2db434091310936280a8e8cba317e22f14a1e904c9fc718bc28c46759c3e261228cd1d10789040633a87410e8616b415785990b2614640b78101010505e60bc8a829b9f23d40414c498e0a16cc1108a348df7362c54146758caa196404187430b5a0406206831f117e444c22b8a6b03ce3b1c1e19371053a0b24080836a8c5b0b541e344db97d222cc5f841c7974e2f8c85f8bfa827f169c04c872f266504066248250813304042d9809882031bec2d3813f0a82136c080813f038e30b4313c62f1d8d0a6e5d685831729071e0e393350b4e189c09f8541020211d43168dcf053619d26e7c6592642020a316c63d1fc6139e4558da2838f1bec2d3813f0a82071c26dc5b31b9d071e09f85410202071c041829b82de068c1e241c7a66a189c09f810126ee136c27393210fde071c3168572838f040409f9377090e01f42d386fb0a8218f423a85b50536071c0ba93030139071e787801b038d4dde2d39333827e1504999533b8dba115a99ac5a7027e15043a093338b661252997d3450e2e12845cf53278fde13042b992d30036096c63d92bf27aa28bc5188ea18dd63a82990d3cf0c623b1a985d113078d36066c085bc9cc733c42508e629fc32dfc5c388e117113cce4588fe098930bec79943ef87de3122984cd8b18993f8e98393b31fc620ec51d8cbf19d23ae499e46278c4e04fa981c29d079504fe2d9813ea60322f42e1884b0dc54aee452845722de2242899d13317b5485e1e182f308a50a6e889829b010543e618d84569c0b47c415e8e0484eb0e1413a8dbca19f485c9f850c197e24f7c5f45031994a08da799c2f505b50a6e14d8f329fbf158c2b8882e9d433a8466a4fd391423c7271bcb5b0f7e2d7265dc23f06c609ec1064c4da7aa21f257bc7df11524f62504c87b0e2d13ae022804727ed12fe0ba83ca895738d43d78f70889b15b42b88728827f169c09f85b5013204043a2939f089a493c57b444d827e02647e9813f0b4e1bec6e7853b0b5a1cb43a284c1273e1cfc04c810108ea0efc22687ef0b5a169c25f8f9d264a38dc9ea93750d9e12ac2758175078a18ec1e583cd0cee0a2c27493208d9f2e7c5f78e7b17b513ae27583cd0b4e16b49928f9d27aa12ac99d86770c6a4c841e5828b09d113ae1e28f770c6a4c449a944bf897e) (ReplayFast.packedGroup 6 0x1a45968aad15e22fb45ff8b9318022fd45b28ba70b5a38545e48233107628ec5208a39148633a44bb8cff187e33dc6938cf10f82052c291886110be14bc3bf8759077206140d88ec28a472f2425083cd07aa0f5c1be8351041e08a42918e4903723772291caf1155a2cb46068095184a257428e831124ca3f945a5414b99d22f24119822d17262bc45568b2d08062894430885f0a5e1dfc7618103036e0da4606836d070230945a5818f0316369a034c74100d216b40a5406982f20b343a08069154a2ba45928be917e22e8c5c787bf0dd616b49c48bc519e227fc61f8ce91416298454f83a9171e2c945748aa510c2217c297877f2056192c8ae43a987aa0f5c1d48523205501a641d87410e86290461f806916b62d745a887bf19e24332034c741183628e46598a3b12ee33a43fd806917ca0df42d68bbf0cea1f143e389dd10c2217c297877f0eb2246c44083b90d0a0614473491b8f8a2a6456e8b19123640aa4eec3cd06a208849254675977e21fc43e8403080a101c9958683117e19d4430885f0a5e1dfc473891b8c96169c5d74675879a0f541eb835108aa239c11481ed0a3a020a034cc1b147232cc5208c3f134a28ec4bb8ce913ce2c745708a9d173e16b45e084a1153e19d433d8685196a218442f852f18921f2c43d88d5137a277450a891b0f0a1334034908f0c9a20d41968479195d31265cf837d189132d65cf8a9d15c22c745208cff079a0f541eb837d06a2083c1148c490f960254606895d184a0c4428e8fe524ca2d0a624ca3919ee32cc5208c3f10fe4cbc76184031e99279e67487bf0dd622cc6db8a830f8621f40208557080e16b4512886110be14bc3bf89e719e2128c5428b0521020cb450149e7880e2c3454688d52056279c3238686944b0e9c84040998dee02620bcc2cd0e861d049c58a2516522fac5fe8bf316c62dec9aa83710d7205e441e4a25944a2d845bc8b8f00b64baa512ca2515fa2d9c5ba8b73000e1ae441d8179948228e461f8cb302f1289641d8a3b148228e46908ce91a6e25dc61f8cb31836001c75392a90d7214bc5128c4915f205e45ae4c4987a60c9402d906506e22a0c43f8881190e32747cb8b1d15c2429a60dca41187e2dfc5c48b8b0f7e33c46584a2596b62f9402d937c859b040416688238f26208c7fb49518f6a2012166c1010df20b341be89008ae720f465a84dfa7aa21fa166c9510fde04043ba82cd0e9216b420683c10f52147429c85450a7e169c5128aa515d22c945f48bf717fe2ff45f88b6116f22ed45e284df0cee47fc2558eed207a297c52e830d04620ca45008ce909b63ae4251864b1835137e2da840d0c7605d42d98aeb002e28d41168f770ae63bb426f844b261d289608082cd12a210341e087a90a8a14e429f85ad0fde1dd41d28a250b6a103431d81750b66005c2b9936d09be2bac1168f77079a112c41d8a3b19d2217c996933e95d70dac1b1838715d50f061f19280859b254408087530b5a103416694390f5214e42a2853f23a20f042d98cbb077d28968df8c48878316d43f7863b02ea16cc1e0940309824f849e89326859b0b3416c8a24989330046248b7c944b16b41e1943908064f546c3938892a304043ce8d75104705bc1f8d11325b50fb65d2834d972a19045cd41eb8202108c09f870503d6088411483ed07e20fa41a689511046151c31c8a2492a304044a88a25a6ca0f2a4a8c17526da3c749f243f1a6ca0f0a0f5c13f0e0a1d0c08081eb115208ac5348423040e0f2c0ba895100361a941f849518fbe0c6c18348158d4a388a1f6c10111520fb231bcba509422f1a2b1c7dd105d0fc63ee889487db04fc38283ed045208841f08fe287db1d0c0808a6903d608ac3cc81a30106104c29e83cb15ee18ac0ba916b112907ae3a18a6902020b543cc4101827e04041f6870503d6158c31b85b3102a30b488283f1010614342da921c902b0b549e29321220918de3a1881514d21db22b1d2fd10dd0fb62b183ed0c6e1d242d694388c6f040409f870503d629a49448fab1859158e09f87050c6e254431b8101027e1c140f58a69251230b416a821f24ba158a31bc13f0e0a18dc10e827304f616cc2da804506cd18de080813f0e0a0fb431b821f185a4a2231bc70503d629a49ea822b05aa21d492e86570b66028404e809f142e28dc51683711a6619ec2d692be87db36c408041eb87da08a46164101820207ac67d8637144a35a267dd24f055233ec28685130eda087c04187f702de4d846844db38b6a28d2512c1eb020204fc5128705044216cc2da924b243a009441d850d0c721ed451c83e9196644dc1e24a25907607ac080813f147232cc38285b30b6a48742898639144a0aa4684876d26c21fda512c5b30b6a4874289809f008a289401287f70f6a1db443f8a69080609da67dd24f05520834289876d06061fda0f5c10103d630041d28bff18922df409f8705044e2d9441d8bf517da2fec3d686eb27062ab45968a3b148233a45058a23187e3ae47c88cfb0ec2474c38981910a42389a6b4c5b3146716d45194c4997ea2fb45fd87ad0dd64e0c5568b2d1b1e33a45058eb91f22468467d876103221484479895712ba36cc0ad8c3f14022904510883d100a0dc416f830e8a6b35a443f41eb83d604fc38281010a6a16d46244535a7aa14d411085b3077d14d62018d8683d7)) (q (ReplayFast.packedGroup 6 0xeac5008ce912ee335438b86ef045a0a64201836902063b0a092c239144a1d245d18be9013201a45fe82cd171e2fdc3da83bf16f216b45e284a104a62c945748aa510fe47cc54f84071f5223c404a897112ba28ac1e9832510be3314528830f12c60eac15d8c6706921784092837a94571dd43c187810e0a309410e822502fe497c76c4a25859a08e45c7806900122de41be823900d20b345c7800916f20efc04c88cd0b661c1411482211db228d4286808301de3fa21dfc23917d201a45fb8bfd059a2fc41df874917462894113837f06a20f349918fd5220528965d18bf117d22fdc3da8b8f164a2ba49748f5114a2292c35c8a011966136c7ea8c4d10fe47cc24f840711a10efe034823917fa0b345c78b610ea62fdc5f8877717d21bac3da85ad077e277652e8ce9230e3e421dfcbc5098a2fdc5f8877717d21bac3da8b2515d22a94626887f23e6388454f86850b4e23545da89bd075227fc50f91cb09b6200c53791b5065a192468e43a999d2282c1d48f9085332e3c5fe8bf7164a2a949748b79278247a43aa92a91296246c2978775030a0a2c3b6877111e6144c4ab87f705ba0a6211cc23900d202641df837f142e277441d4a17844e325c38249dd948230fc51d8ce9044e4aac1e68749013216b49d484659f26217a1dfc3bf04720b34034875308ca20ea49fc10f008918965868ad111a1119623280990c4a27743d587050eda088449f4625947232cc43f840306fa23344bc836288cb28e46598a41187e28ec9ea84df080a101c2328aa916522fac5b18bf30b5a472c37588b3178e29bc19689b288cb28e46598c4d080e10149ea8a411446131423290f1142e1ddc5f285ad0c49285e51d8ce923d2290451190f1147232cc42f885d100638b41eb85270d7646d44db89b911ee299c6124625947633a48f48407080a28e465987810eee2b8454e8bc1153e23dc81585a72492192c5d84465a7aa290461f8a3b16422a845af8be717de472c45985ad178629bc1969080877f0b3403484650e920efa232c2cd172208e40348b4f10762e245c687b5013228ec5208a3919d2282c61f8cb310fe21f4232862513bb1be43c9934c8c4b16cc38282210b6a27ea232cb890f6a2c049688b8b04661bac3bb88b31d721d7c312825508ca148486448cd8df21e4c811435981e20d6213bc6ed0e2109567168557144228044594239859a01a411c82770e924e4446685a70b5a4e840048ac114fa2bf49c88e5527724e3c51d8a3904aa33a420284071a2647a447b912f249123363a48e5501322e245a78b670f6a0dc4699883d147232cc43f81bb119925e654589dd04924f0a466ce5517121ed45a78b6706e220f451c8cb310fe29045118a3b19d22c045628a810b5a4e3c54f85a7274223343ba885f10ba2014324830b120923363828a690eda1dc428987f705ba252213bc83b059a01a411c8753077e095420185b30b6a09dc02291151b79095651c8cb310fe0954192912a8eb334dc6748758877f094c5bf883b171a2e243da8b01158a290451c8c3f196621fc43e81bb0b5a2e0c2508cd50d061c5c37782ed1199095651c8cb310fe44ac8558a3b19d234841e992a90eea1f1211cc2cd00d208e43a482550b5a20ec3a493d5013228ec5208cb719d230fc201931927524aa43ba85b30e0a08741df4275832609d23acd2a918ce0e9e3ba8c3884ab2dfc5c48b8d1716487c6584239a7aa39549c88c8d047200245b99391277228ec9cc908119d20e9c7c84239991a39543bb93d515022c045c48b4f16ce1bac1b8883d1cba34cc51d8a41273233a461f81bb1f223ae43e18527120901a6166809900d21e2412a82390e0a08a41108ed90a2a28ca11ccc0117261d0c3c4809916fa0c941e9870517fe2d945be8371041e08e212ac0690f120b3404c82550e0a08a41108ed90a2a36cc04c825500d21e243828229059a088476c85150e861d642da8a168eb3088411487891db2143428a875906da0dd42da926514551d661148789044220f43ac8cb70f561db449fd36905051d663c48ed90a2a04ec20185b50773027404f837d27c9095616680690f121d043a187fb01321d645fe8255174505e646a89bd02f109565bc8b8f064a0f4c5b08be90eaa016c3e28963140216b45e284a1127e0ee45bc8b8f064a0f4c5928aa510fe1c5c52e825519d225dc1a493c1211e217c0c7852f246924fe4b18c3918cd1f164bc8a5f076a21fc1458ef88eb30b3403487890e821d0c04c8758836306e40d847598b5a1d6400386b9107628ec51c8ce91a6e25dc65987c516322b7454c8beb16b62dcc1e98ea72552016c1b890550a5e32dc4408c871f2e429a3e2c83b147232cc51d897719d21f1455e8af916c62d445a68b5507a63a9c1928a9f127e1eac3b6828b12360eec43d8fa9030a429479d493f8942290461f8cb719aa1c5c2028407127d1f1641d83b90f89279e0818e4893bb082c545491b87a60c941da47c5948228e465b8c3f196633dc201840700b62bf453e8b6916da128466a8a9f1d861c5c3768103045a280c1b48105070e2cca3accac516022dfc5c48b4f16ce2e0c1dc8371107a28e46598a9f19ee290461f84a11d8621fc699871703722a9a33ac37106ea2cca291c233232d0ee63d58aba836306bc09b417989a2134c292858882971a14442406982f20b343a087430ff6) (q (ReplayFast.packedGroup 6 0x1f9c04c81eb0b5a20ec51d8ce9145a13c621585b30b6a3c9c261809d0c3e015c2788b2f0b421e4c29e8705040e2baa516cc95003a30245164f93a85a2db2444c06903d61d4c41d8a3919ee4c3c3f487e70b5a22245e38beb161e2e94761842b1fb9222604c80690fce1fa40f587530b4e16cc41d8a3b19d23e4c9908705043a2222990c7751fee1d9c42e81690c7a18ea7c9c01b003228b46d582271f254c4611290b4a61f3f8c03452dd9d722f921f6cc6f07da312c6d28fd5258d497e42e87750e0a089c9684a2d803600646d58a2c9f6f223c44b841d083610f421c9309016e006c00c86f92791168e053851324be1dcc3b582ab0f26008c2d18fb70b5a1302627c6eb189d4b469db93b1280d497e2898a729f273e4c42e4017962e1fcc05185b30b5a16d400b51d18836497a8dfc31d08a143e65db8de316f53f8e20c889683d707ac96e4d9f8fbe106c44a481b88563c3a0f5c0691fc6474433b86a50d4e1a8441d8a3919ee206c0f592d090371d043c490f91b3e46fa0f5c81b03d547468e88fe380d24c3c3a086a10d4e1a9433b883b147233dc01887df257e006412d801b003a3f8a124c36b013609249b4530f80d200dc034930f013216b43a0883b148230fc988842b0852205444792bf0032096c00d801d0f5628c46788a2ea63346a41e98ed0a6231f443c49308a61f22a40345309a6c24c0e3b682830e0943e687c881b1e394b760349303006e4b7476b5303883201a297ec7df11214bae2158429102a3c3a96ec7df00613bae58c8eeb16094b4621192671e154b1e8998bf2a4bf10ac587525d83da1b92925c39d08b1487646b92a8a42310947eb809ea3a301a42118036a37f006400e92bf1fc6096a8dac41d0d4e22528cbc7d10061461e31e8dd8a2d72aac2ef42bb879e0aec4e3515d93e62832474c8e9132944de59785a10aca1daa897cb6706e62cd281dd00920754406330886ea19b1e5c43a50c98b5a42aa861c575101542ae2d985b52421066e0cd819d06a5429e1c2840d06d142960818550a1174b74461505d839e430a63dc01d18f53fa6889840f08ad3f8e6ee8a2e959f4a7c5678ac29f572e0c1928b6c9ea32e1c1928b709e9b2e5c33d8b9a9df302cc05786c89dd702cc0568b0d1d7b12842694e7990ba4aa4a204e47864a262a713c023258d0d0645f83409c2b2e1c7538b708433086414f82da9c230e740f7845a945b27ec7538a2c9b6b14349274dab948e190451b4d9fa1f2006a67dcdb5249d32ee3e484a50e2132de889840d183532d600c8eea9963004c43a4caf9ce2508a64bc9b70b0d31261eb902a9873192c8454c1b878a0f0c0b78a329577440443f82e305da0992553c3c314670a840414a2b8a5a2172512c3db20b9276e325915f10c113ee3df8e7889b722fc25fc1ef1b3d0efe1f3887684eb166c2fd86de83ab103427641c7a59e0d920aec081251d04065c487bf171501a613a8069013236ac45b815d0f22040438282cd13b64dea0aec069097e09d40348db117f62fb45fa87ad1b5622dc5f18bff15e22ab45968b7d077e2e4c9bd832504a61d245d38583107628ec5208a4312ee288c61f89f12386071c15f8e7d02b6127c170830f12b2256c47b8c2507a205740ea83b703761b1a166c4db09f509d60348099077e09d43c88705059a276c5c7900510d2001a166c09900d209d43c88705077e0b344edc21d044a3b6461689398a1a4d3a166c09900d209d43c88705059a0efc802886914d21dc4286934f0c7a30b432e82b3107639549d08a3b1472290c0038cbf19ee27c45408b67170e16b45c185bf1bb219ec7aa80e5155521a61fb84fb845230b488244db85aa1e4411080130a1a3b6213ac3bf059a01a49ea827517d22fdc5c78bf10dd636ac45b8bdf09f6094c3a48ba30b0621a452f8a5d14c228045058a2309b636dc8e1880b057e126c24f82e1061e256449c89ab046e13fc14a876490d336ac45b8c4d0b5a50f227dc27500d212fc16683bf273509d60348275097f0df41fb83510df208a4616887484eb0b3403489db1b1636ac45b874927aa137c62684030cee12fc3ba8cf910ce21a413a84fb107628ec5208a0b144628943af86eb173a2f9c70c8bd884eb09d431d4a2597de2f6c82f8802897f36ac04c84bf10ea3cbc1398704897f12fc61649db859a0efc0348d8b1b5622dc6468e55000e2e1c7108cb0877f01a40808cf902de27d2166cdb100d104963cd86571c2101a604c8069024a2ffc6008bfb13b60b34113837f2556285c1e68bf511ae3e42166c12513b61d2460082cd172601a45fd8bff17da2bc45568b2d01322df41df83250b5a20ec51d8a3919d225dc8f492a91d4e1dd43c08e47144a1eac3dc87b70eda0a2c9fd891b0366061449e4a2599ee2e9c5f68bc91d7a29dc76149db824a0b340348bff17da28944ed837d013223342d98705044228ca4edcb6518022e4c5fd8bff15e22ab45968b7d064a0dc41e991890b4e20f49d08a3b01ca03746748d3710be1e044ed915a944b2d946008b9317f62fb45fa93830f5a28946748a2b1f2128963d689ff144a4d12515c6eb14161d841d69080944b287c51d82b104b220f24b8cd8914190efe46b8d4a8533192c3248df2824b02641df8a25024a08e61bf8a16824b08e4512874917462fa40348bf70f6a0b341c285ad178a12840928a5f14ba) (ReplayFast.packedGroup 6 0x2a16600932d207527568f18e1e939f0b5404140fb8b6a16cc54390211e510336066819501f5227630292a68a7b30ec1a940998a8a14f4419401781324efc00b415d800e2e22065ca5f0206273a064c3831e6622c44a6854520460b5c61640998b4e2754064809916e622740648bed1712005c3a38008813322740648beb17da2f9c00b930317ca4f547809049213a2efc03690490e8e2d6c84c8b41009a2ebc84e8bbf072a02643bb815d02a243049288a8513fa040c9b880cb0c760d4c1e692611f223d4c28e853314a20c34185908d12320eac0e992730262038447350b5a05621fa780cbeb0eee2ebc5ec8e0d149632cc71089798b5a2efa064c017226e03224b2c36502264f92064c5ad0b4e005c3a380c9113a4e4444e80c9002e1d143a390e1002e47e43a28747117a133c880838901324e849158f01261e2d3c5bf8b350942038c4b2836f21de240c1a383cd1716083c4bc90b51fee07b4990c45508b61054191530f87a600249de8ba716ca25945a54f01864a2e4c5bf87b509423c02880cb8d17862ecc5af8ba122022d128fcc017117a133c1c487470e8a02645be8b7722562d345b48b6d166612840268f01120632344bc87750f2a3fdc86081ed211a15d44018a27944e134a4bcc70512f229a43b8876d0a261fdc20a83629e0320d478084031c4d43869bd80071f3a48ac5c39441204b19ec7f04fb79496218a7cece5517f53ace5fc87b518013a3e05294089cc743e45a44db3872a3c32624d3d50f5a2fd2064c5a701912a161c19251023a27f6051841704a23112424cbb110922e52064c0c913ab44dc00b4849975a27f45d440c98b5a0322312c8490e21032698180170e8a22740648bf9178e2e946008bf32752128450289d30bc2040c98740c9a606005c3a38745013222741c186cf01922fec5e48ba717ea12847ea8a0513a642642f0815102064942064d3d51cc603245428ac9160a2dfc5cb8b9f0dd61ddc4ee887f153e100c1d48c4513fe4382064c6cf1cc64f541c180c90d7227545c18bc10dd6277443e887f23e60954203862493ab0e0c25089d517161bac4818db308063c024eac4a113aa040c62486eb1faa27fc61f8ce9141629847c891f90ec1312654e8ae1163a2ec403685e1139a27441d58cbf19d2269452f903523d2217c624887e93ab0e0c928909902a103269ea87750f061ddc3c0870517162a745708b1d16ba2ec45e08221094201b492881030bc227444ea83ab187e297c8e58cd510fe20d437680c91f51398e9ea838317862fbc5d0931b19e21bac6d989ff08063aca367cf9d27aa40943678777261e040c74786eb27aa398c7db530f98da340411684031cca056a731c77727aa398c75c829314a2160c1d58ec31779398e3bb86eb27aa312c1f68f8d1cc627fc61f8a9515b22c5434183a914c22a0a367c6cf178140965e1932920494c0e00b889d22953a3e7a6834d1d1d46d6382822904423b6428993690fee4c0a74bc3ab175a3a5c5d4514b8e8e02641c188cd0b6a16cc3828979044201146364db39a02040c6d942938526217289bc8a51b453e167c28e20a2030c948a550ef92ca13f2267c617099d40861038046a0074b3c9f44ea59ab6100c75283649f6f2e0c66a8c3f14c250ea46cc8d914bd3ace78089b29c4f40846d9d0ef2005307e7208b7c946b2e7c3df8ba6945b2ec43df8bb8913b1cfc00b4769859e0b5422b45a38f4a44021d6d25f236908362508902802f07ac00b820d17ee2e3c5f893410b461d245d185ad17fa1ddc5f487ad0dd62f1467884a113fe33a4505876117fa3e441d689028b4707ac00b820d268201a45fb85a716c22fc45fe877717d21eb437584e7176a2fa45ef864110ba4d0c5288a0108320df475944f1844a0b6a106c099002e07ac034820d0f223f0438282cd09e21d4c5348c1f0eda1dc43f4850d0b5a3c3c261842b112622742d385b5226e28d4516820702260daa278c7910e0a4c4410e8e271b65083604c81eb002e01a42d385ad041a1d4c98787e70fd23c3c7ee84f0841b005c2d985b5146a16b45e28bfd01322fa40348749043a2e8c38284a10b461eac3f387e90ed23c3c1069321045a294450087168b4702642d9874903d601a444785a31f6d4d0e5c78be9164a2ba45528b7927820c945288a531e3e28044f98a230b7a44c42df91cb0dda474c87e8c1c8b4722ac2d153419d7601a240dc41b10354cfe3208d1ca66b1e9c10f8704802f01a473a8016a6672f9c5f7888916ed482e113920aa65f10a444b5327823632527f3c89f1fcd4c8e1c0811ca4bf029405187f2a2d32e245c68b7f1706487c5c54fdd91563a4200bc06909ce005a575cff70ece19645754fc18fce3f02575c1690c7522263758e46802f222498781eb15d6005a73ec37d06c52cbe376847e95d707ac575875311124c3c3d580990aca15bc2d685a7145a20ec51d8a41147230fc67b8b2f17f22aa45948beb17222f845b18bf3178e39f49a286eb0f86472c11689b31c8e0cb45bd8a6f070219f47528366965f282c67487ab01324db45978c6f288236949638f910dd642043bb9176965f21743ba870504424b42575c749111202640f585ad0b4e20ec51d8a4119d230fc9d483ed24bd28b630f916891134c3c51688890e92169c03487e70fd22c3c04c81eb0b5a13c2516c5a711121d2498780690fd2))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x1c1c1428475009613426d0c5b303de0e1430a80550dc23ed46d085910226506464a8e5927e9311e31e8659218221847fb822514a21c1c78f8c46a5d30cbc9cd838521910bae3758bf126122ffc3c488bf171e3ffc5fe83d3064a2ed45748b25154a2f1419782eb12be258c6598a510f8a2a7c9e08a250806016c7d4864916c230941c283210566114c6978459033a020a175c6eb17e24c245ff8789117e2e3c7ff8bfd07a60c945e28bb5065e0bac0558b47097e440260ec63d218216fc89882b318390bae4df8f1f18fa2944175497da4ae293c4b59257171e0c945e28bb517d22ff41e9898b106e27cc525895f12fa4d8c97484e717fe217c3ba82eaa6ff0c741128b06a5d30cbc974536392d62ed45c78325178a20dc4be898b12be292c4f9925717d2005c9b1878926120bac5ff40ab81c637ec055834885d7297c5c783d3064a2ba45928aa5065e217c9e08a25153e1f14324902b1f52101c16182b902c20baa9b1c96b176a2e3c1928bc513e6297c4c58a4b17d22ba45928aa517e24d8c5ff83d310be28945418a9f0efe1df48155363a4ae22fc4b592eaa6131e2445387d1112a20a43b593090b364e7a975d2eb1125495e4b58bb5171e2fa45e28017065e4d8c3758bf126fe4dc442c8e750f224d0492b80070dfe123c1128c2d269d4dc65fb86eb17e21bbc3768bdf15d22a945fe83d30c8221849be8a5114aa3fdc78f89f102fe2004898898d918624a44c693710a4a160c23f537f9b621bac5f8878917be2ba45528bfd26fb19041e986ef0dda0c944308dd714a2295478f89f11002432c898847511861c1c494898d041e4dc4292901d08fd4d8e4b592f7976a2e3c5ef8be926ee2ff497b8e7517fe50f4980c7b520754bde5ef937717fa36c45fb5257a1c22ff2476c7c711d927763bb89dca49347a4924520190f24d8a0ccc19925ed03ee2d680faa0271ae40324887839e221a6ddc329240131263fd8c4887d70fac92b4a4f916e293c6dd8cca86f3404c1bc50d5a1e243524cbc041132d29261be8a48a5ef07b4980405b90f2016a663c4a5198d400e1be9002a42f103c90b48878146221a57dc6a915f5000e1978002846b1bbc11a4aeb8d262baa960c4171b790ee605083b8a4c7008c96047c38dd61f0a919c38124c537d645f8df4a3830c948e052118fd248427eec69d1fb931263848c48887f1e8c21f5219864a4fe28c2c38525ed45ce1b891729fff22dc7ff4d9f9152367a6cec37d1b39036e05380da8a3f147c8c245ef8bde48ca235c46b2431421616c9084a6ef0c9432091d71d4d2c1e1ce8b06a6e3378c36086c90cfa076a9b0cdf321d6230c33e93e6a68743f423f53418f221c0211ac7b9046a1c4a3dbc7b718194cfe33d8f6482771e2409d530f81824c52870c7910dfe427684e8700859b1e44166870092d725ac45890e0a60716cc62f528f844e49428e7c2290e01438600b89ae8b3b20cc7de859c9ad30d14723895e9493089c955844905110a5614a8e0292d716b400b896b1492334e45e8cda9493005c4b58395204a1d746698a4917d62f84600932d1d6621f452f83ab00ea040c4d790e11a01292600b896b072a40946b485b50b6629226b4c01712d6334c74b8395204a35a4824913b22d602d42da85b3146d45ae3d593d51f5e16cc9328495251d35a600b896b072a1d748128d689d2f0e543ae8e971771438692884332157089c9554e97975e2ecc3da8ba9175a19ec43e8a5f1d2e3ccc5ca50258442404275ed1e90c8219ec4a1912d22d5334e00b8c7712d527562a086fe92d7005c0da8389135e229445e896b17d62f1c5fc935518024cb47648ba5227642aa4b5c017135e229445e81b5107227545d48c4b17062f0c5868ad1177a2db4a168bc914a2292c52a80031e3e258c65989f11f3647cc73b88f712d6334c08f913b06f62e5c863858313ca1b22669cba91bc62cea4eac017135e229445e81b513aa44ec6698b7316e22df45bb8e7b16d1334e00b89af117a22940da89d52276438408f8cd31d7a473c5c39441204a2e328e7d1cf1b4a2f645f3932b173a160c8b651cf99a6005c2da8edd0f6a415c2d98c5f043a36aa82bc3251d4e3bcc52893631c3e2a7c78f89f3152a2b6458a8fa922621bb437788c69dbb0f4c1928aa115ca31bc5d08ea720ae294275ecb93064a238a669cbaf175a2ee45d98e7b1729275600b89af114a22f40da8cd316d62dc45be8b332256190433d89d499a7005c4d788a5117a06d475e8b8917022e1ca208b93171a2cd433d8de30f6a334a75ec017135e229445e83892156001a6f6cda51682375e6eb8ea691c72fb447193029a533c043c4910102761bfc309859b1dba473c69448e3800e094c5f18aad15e22ee45be8bfb0c823a9c5288f1f134627cc98b8de30b7e44c437686ef08ea2d2c06a88c30dfe238c7fb804f03d237b45d385831d7937b630c8deca6072f8c9c18bf50dd64cfa8e7c8bb1cce0c842728832a20344048e751f98946348a8e7c7890dfe1c049cf91cea0af3c7c80e90570b79478e3c486ff0e024e7c11482211db144063c486ff0e024e7c112821d1db140762508963075627cc1a48ddd0bc21bb437780dd03724072514c8df145143be1108c5ea13b4e7c84cd40f05061dc2824c38301f5411e1cd81a89e6706a407d4c51917a3142794c8bd135d3c0645e8617208d) (ReplayFast.packedGroup 6 0x1a9c45283950832311454d93e48e9725ac33b8b6716da2dc43678b770e962df43da887d14be29745318ce913e24efc1d58f1f16d62dec75e86411b851d2e4b586a50d4e2294700889115fe34f2367cf150d4a1a9c45091a88a7b1d14267d14b0d9e4c92175d1b926d1032e65f8ce91c9e14f203dc2eb0cee03fc5da8bc517d22e3c03d86930d1e1a447878bff00d2133c3758bf10c522fdc3da800910fa032c2a84629917e0c6c3c487d51055133e3488069064a2f145f489f3141a2944527869117fe1a4c3478f0f0cee2ff4267930117ed133e1e99009139a37745d18a5d13fe2ba45928aa5117e0c6c2cd8f5710661eac3ea8775110a2fc443187610c92192c1488cbb205501ee07f8b8f17d22f145da82eb099e1bac5f8874b14b601a43a687911b6201ec6e6862912711d363758bf117be2ba45528bfd26e21e249be474b97be2e3c5528677065e39d45fe8641278245b44cb8a50899f4bdc07fc2eb0cee0cbc41b869101fe133c5c18b8917261bac5c5874b171a1ed443e8a5f075637748a48b7e8e971cfc69444cf8d221a3c3498677277e133c5df825b17da2fac1e9874b036a2f9c004874d10be3e443ba8be51b9a4e7c3a386fe8e9b29441d590a50bbd1d2e3a58bec899f133c0da88bd19e600223a5c8bd065e184c3a589f70011133e19793bf1a9e1bbc37686eb117a20d45e48af1155a2cb460092d317ea0f4c3a690af174e37744e68cbf1a6e3c0c60e84cf0f263fdc2cf81ed0dd2185c8c293bc899f22f48578835065e503c9cf86ff0e8e133c9de474d8e961d32542d3ed178d1d365fa873f220103fe17588370d221a3c34986770e9a2a1445e8baf17120c944c5895f065e0f4c67e80ff1682038c27e834516b60db46494cfd97120f4c5f683251316292c8048a5d16322a6456e8be7255240ec4308a252342220429787bb20551d3617588370d1e1a4c3a68ed1170645245bf84a107121054713474da77e1d324fbc75110991d3619282eb106e19dc67e8bc713ee274c6ee914917491d2e07f874b0e9933f619786930d1e1a4433b8d4f036a33f43a28da10e8e48aa67ec8bd0cee3c0467e839f10ae1b4430980591b424afc18b8459016e0a1a6d0c3251bca128498d9301174d33f61e98325065e002467e93bc8e9b184c2cd8e6700ae496207fc8bd1e0207bc1d086171ffe1d3456b815902ae043c64a80ff063610549064d4f917a06d467993a091c722f4851483785d620dc9df88e3177e2ebc5ec8b890cee0cbc32f8beb1a9e05746f6916d1d4e36845288b9d1e3e0eac40084c70bb5353e5f58baf0cbe19dc19788a51bda397c80348e3906a19dc6d593bf11c62b145c18a8117022e1c5c99441201a21f43da81b51719238e6d58f4b0cee238c5e48bc3178e1ed4746942c91c736ac7a5832f000e353c41a86771f16047c6d087471fc2238c76e8ea59d4a2f727f0cc01209e2fe276ec32f11c6190482b87b51db93e2e1978007073e43226a7c677175a2ee45d987b510fa29746748d4e9e970cbc78ac73f000e22ec1cf83211f7e1ad40e78f8a9e1b0a0c3b64ea59d922e6a6d5c6eb0cee1a9435388a5036a3a9478693bf1b553c365c58b271da13a965e08b27257d36ae4528ea50dd636ac20d88910fd22fcc5f792c717b623846eb8b9f20162d0a6d5c019003a31ec00d8b0f1b5600944708dd7145e402c9184ea5a63a2c9c4be49979e3e0eac4cb85da906f20dc5d78b8917b24ddc542d3bf17d520de1758677036a20dc5428b8317924c045e14a85906e06d433b8f0d150a3a941d093bf171a51040d48fe09d4b2e4c59a93bf170e51047524a859e1a20dc0da8677277e2a149bb8bdd26022f8a542ceb315093c3641b81b50cee2e045d98bad17721ed443e8a5d19d24efc6a7cf0d1a9e1ad2786cbb707a64aa4828877500f5353e0e781cd065e4e841c68364906f229435386a5036a19dc89f8837171a3b4420d889105f21fa478683a108b2074c9df8b8b170e2e44a2087771a9e2172786c8a5083622443f48b35277e2e2c5c894410eee25a66ed8de2906f06d435286a7227e229433b8837074225a495f841b11220be422c81d3277e2ef45e38c4b234d25a69df8325114a25a45ee8be118f60f4c20d898b1122292c3f48f1492d30e84452937723a23c3444886190f563bc42508ba4906f1a9c3528677277e0c944528837177a2f1c62592bf16760f4c20d80e31d4e469c4488a5103a60be44b1901f08b120de19288a5106e47444488aff136627342ef83891e9520de19283d3136620dc4e689690bbe040c9bb8b3f18f613f42a88b58a27f22945c0897d083622443f493bf064a2eb45db83d323ae414280ec745135d3a966f189bf196633dc1c48ea49fff0e8430c913e9edf378c5a548a1883622824bec019003a25f2450c8a125f9368630c80550ea23fd435a81cd03863dba517c019003a006c5174c47964e2d0a4bec01b148d1f1629f85a089a3006c9ac939285d725ac00b8be924ae25f41758bf7171e1bac7ff8bfd07a62fc437786ed064a2f145da8ae9164a2a9419784e717fe4e6c3da800325d2047c268877525522944525896319662a7c8f9887f080e3ea447d88c712de03741bd834489a30f4c623811f164a2a941c287b5064a2ba46d08ba300da134452887c510be28948d087812055134625089a31402407438b820f045a)) (q (ReplayFast.packedGroup 6 0x35869708abe9a9f1ebc5d84d419a822f8a00ac739246e09347a083630fea0e3c00a4d3d871a3d0a694c72515fe1c824b5c4bd12d6317a67ec56b0ace1c8267dc5b50b6640849814cbb8e4615bc392496ba0421c92093c14901fe1a444b58423024d324e2138425138528d651a8b9c983b1eac91140ff8b5a05248a480fe96570bcc1e147ef8dd61d82313cf831ae903fe0da80fe899f3db444044c186d612ae10183ca85470a8c1e54315804641c2151c5b505460a4e2d9809e82870b3c63040ff829220e40a180ff12d61a3c34984cf0525087e3bb84aa828705240a1868f0d26087a166c3151fd1087e45e8e5b081a0e241664143881a052410f840d16561fbc2da838902860d8c6af85b3013a082c97d421f8c4e43020a1c5b3098216d40a4814302de18e43678c1d27a216340418495053a087c1e182d90e0930769f49413071e080a367c5b326da30720a1c5b5029218ec76383cb26ca0a8c104820b00361b3c98183630abe04740a1908c983b0114a0942d78e060b5c37f43a387463f3a60dc42311252a2e07183488a330c6c20a8518945b28b45d74a37953a2b8458e893c8a770e7c45d8f5c86330c64121828689ef13dc27a853b0b4123a673288b2829316b40a448d9822a365a442c045008e0d9a0a4c83900c60524452841311262214649451988b2114c0ce81f0829305249df8c4b1072018c0da851890933ff44304519977a2f249df8bc7177e2b4458683a517862cac5e086eb0eee3ae45298a4b141e32cc7f68e3524020ba4340867f1291103e45d91a4875b286c3e64149836a0eb41ca883900c60f841a98fd104523d8420788a51b66104c95d81491515103e1d683951072018c1f083531fa208a411093bf081e146406688d92276212246cd3bf1072018c1d68fd1044208a41ca83e106a6103c28c80cd11b2035451b86410b7e26fc78f8cb314a221749c1867b189923665f58c01265a2fe476488e8881f03541f08c1d1836100c208840f26da2c3c9698c7b12fa190433d88d911010eb60da83ac98572134470c3a10c390eb641c8063185623844528413075a224c649c8910d4a2bfc1c48c7891c330ac9df883900c6324c4708bad17622ee433d8eed045a103469e4c9397b22f9c5f68be517d636947c248e1a77e30ac4708a3797ba4efc5f08bdb1072018c206838906c608b42da85b3146e3ddc1e68f911d3a50a262dce871ec9238662d8b7d17f62fd460093831daa190442e88e114a244e45a54c5ba7aa19ec43e8a5f14ba3c7c1d58ce91a0a264c7aa8ddd0bb6128c62d864120a24ed42df83372019316e682867b16f62fcc81e8327114223a45a44c2b90722cac0314c1d983a1e4c286936d1b9930763c98db4965710341c485b30b6a357c1b180451eee33ec1f28ff68e97108c94f45e58e962cac2f289c296571d3400d935b10292c6e3ce8f4e953701fc03e87a890932ebc5d98849176d2a3e03e822918c12a2e8a0884e87331d1c1cc8f0694b71c1409f870093ef0c9c00849c3813632544e149979d8e0ab249cc38d1f9d23a689d8ba49143378c6fd81051141238689d8ba684ef128c13b48b980a623a423f481b8eea1ddc5ed874d1f82206c63d48a18c7e0042442c6a7106f109c44945a39fe2168c872481b884e20523a6c74d02ee30aa40ac1751a1217923a8c6190ea24a9a3a6c7e9054e484428a87728e97144c3f38c5b26d91b466318c4e8d9f0d94595836a8a7b220443e84030f563f5a267c395117a396c96782cd86c61b4454793e4852725ac348867716e62db45be81b5225621f452f83ab1bba45245b440b58c263582031c063016a2ffc5e2807b16f250f40348bdf052636c41fb82cd189a297c1d58f5502060df41a89025251d0a4e5da8be917fa19041be90250196273452e8f551bba21f4440933f02062e8c3da840317e20da45fb878901922a2a05ac06300f62de405a8bc48277190465f8ce9244a2002064c7491e0d02d65da8bdf1cea2ff43208be9083230241be83630206032c4e685df0bc219dc25080171b463f8c5d19025060609441138a4900aa49b203ac8a900ea205476b881b25f901d645492ea80c701ec4b58677277e03241ca806317b22ebc5df865f17d601d45f680b5197e33a44008e0d08ea1dd437f873f236a4b745f340b5939a29747aa8e3d110101d69df8beb0d4a1a9c452875d04b6228420d8be711221eac3f48be50eee4104149406380f603241ca80b5277e25ac33b86eb106e04ec5e38be118022fcc0318eb31fc221f43a28a5f204a0eac45c80750d6a040c0e78d0080c70e54031413b80f6032441b81b5099d018e3c4813b0e7e1bfc35a91e3091e073c9308062819302d49df896b0cee2dcc5b38b6d16d62dc43678b7b0dd62ddc3208b7511c22da43a28ef301922df48958e1e81931a9435388a51c022c6c8d440b592d619dc29e8bd9175e2efc5c48b7301922fac3a68bed036a2f9c05a914b17ca31349ea89dc8a7b1d2c0648837036a25ac33b84cf17c23004759887d14be0eac5008075020637dc63644cf92d62bbc0648a5b072a19dc29e84cf17922ef45e18c4b0f6a21f452e8ce91c1a218475c8775079a2f047868350899f14f4064839512d619dc44289391d4a133c05ac939072a41248b580b49273411c82448859e66221229ec0c90a7a3a5a442d31f17f520de4b5874d8d4a) (ReplayFast.packedGroup 6 0x2f922eec57b02421d3412485a7175a2edc6cf854a8ba7318411280828a972ec45d78b0915122ecc41d87770f5a28ec5208ce91416288c61f8eb920a2313c402880304ee191432382bd0a9623aa2bdc1211d7515765c6883b0146029c51c9333265e10a457f85b50aa30d8c991836a85fb19f446a8c0d132a4d0c76986bb057e41aa124d20302431a9c352812100363c3400c80490492169c093872d1a51092635386a50242006c786801918f6169c4be8ed71cea2c3c4e18ed1200610648d484eb1aa507ae00c801b0ba5048612481210b4e049c0f58ecb0fd2093c391884725350bae01e89ca85271cec75e41eb8b4e049c3f486a70d4a1a8418082fd1b5615743b987391a3d0486124874d0d42169c20d8fe70242018c0f58bc7107628ec6748f9306fa0baa0f5c24903d61d3435085a70242018c16e86770af60a4c1f7883a852719dc12485a70d423f9c090874d00c607ac2bd87e900620b745fc8b2917d62aa45768b91107628ec51c8a851a6e33dc26285df0206401c604855105262dec5b1832506e241944d9883b147632fc8658a3919ee176c25184a50bbe290c4f886ef11424d8431f8aaa8af71fa40188fe70e9a2f6454a8ad9162a2f845c38bdd107628ec51c8ce91a6e33dc2ed85df0946040c8038c090aa20a4c7a28e1516e22d643c0885b0c960dc48ad43ef8c8228ec51c8a431a4232fc67b89f11e0a16fc2ed85df13261b04361854d20d907ae124874d0d42169c09080631fce0b7433b8a8916122b345d68ba9175e2edc5c081eb176620ec51d8a391a4233a44bb8cf71e0a477449085db094a23dc2ef8103018a06dc604894b16d507ae2d382490e9a3f9c5db8121175a1a84031841b0fd219dc454831b03d620ac41887750aea4122090c5a704923f9c20d86a10fd21d3416e86771e960fbc5748b2517be2f145da8bf717fa190412791b1092e397c5288a551e3e0eac4f885bf0bba1b0436180bf035604842bd89ca9cbf4fac9e043ef9e96169c1248fe70d421fa433b83ef177a2f0c6258e731cbe2e5a1f7c2490fd219dc846883a852702f4149429b8356272a124c5a70492049c452923a8493106c35086770b4e0a6c1248be900c60fbc03a8db197e22ff45da8bc517be2fdc7ba8ce91e65092614d86a1083619dc1248bbd209e36c43ef88a9063607ac5e38f8f105620c43ba819d0aea0db476f883ea09f169c350824917822f0c41d8a3b19d239d482b419d88a61164889926105b20674200504990763b7e51d8a4319d227c442f86c7079a41d2616c83b1476290451c8c3f19ee1fb62ef810319d241247ba8edf17d5092633b883b147233dc2ef810308361a9c352824887df227c20d83e707de21ca1f6d367107628ec5208ce9187e0fb475c429b8b4e1a847a5923d05362f14151cbc11786235c82b429ba47a3d2c35386a50cee0a6c6168bf117ee2f7c5fe87770c8221745288a55075627c473482a322ca34a2151c72f17450a6e91e82a30b4e3d2c20d82dd0cee2ed45d88bb317022edc14d87ed209d0a6e3bb8bad159a2c245448b95053620ec51d8a41148633a451189f123d23e449548e1710061b1c1e68b6b06121ec40e98451206e0e4c59c42a388360a8a846ca3919ee176c24b91b0a0db06ac09089e4a0af312c75c8bc6985b19dc41d8a3919ee30b2827ce4304964da2799c9cd13fe3cca76fcedf02b541260818edf28513cce2ef815b02063b7a72fc24f1c8530b62ef81031e6518d65d08f231cbd18ae14d8bb287df30b431583ee854718d4151504197522ecc5ca8fd5175d408609b8af4a03f0b3c416500b9aea476a803c42927253ffe1c5805506313ff63f48fe29fe31d248f54fed97d62dcc89e8b889fd31cbc16b4fcb873a3f2a7f0cbf916ee0f4c5c64f6d9eda2e220ebc1d71fdd3f4629585250d813f3e02b84f29f831c048c7820f031e0d227d9c8f723b93e2e44f8ff29f0b0a2ca194a85907628e467b8a849f070e041b249418c1625027b7c31d1f650e5e1cb8f069edb2dcc1e98bea9ebb1154a1a84588def235c968413f8dee04fa7a5c8a924753d169ff8b8688df11bc3904f3388524f8a78ac20306d53c3635286a70039320e3a28c829dbb22944d74ebd8fca4902752cc5f20e208ac04084949d2f091c1c692d69d271f943b94015802a3a4c353906c9d2700540938e970b6a3a4a74bc4231e82093494c8c791e8a1c8a749ce97002a049c74986a513861fb46b94ab587362ad274ec42522453a5e39681269c9b10947264e93802a049c0238e931b56393400e4e938fd612dc3904c939ab2324a746c0a3132d2386470884e9b7f36fc00d4e879d2621f2733c2c7055939962b685710e41397e2ed8bc2932f265c1e54e3d85f20bd43914e2785f60bfc3914d4f9a9e2eca700cf6f177137de150878f0ed937b65d087af173d36d626b86e0802b103400a4db38b6616d40234dab9a5202dc62b87229b4b0c143fa4015802a049c67dc733102b22ec4d74047808e012439240158b5a005211ec4b31ddd005609385b5002a36942d98815047925ae5d48bad176638845d848158b6616d4093872d197640847bb8cfb0e06123c8894015824e16cc2da8815047a1cb400a896a9b2f378c5b648158b6a049c40a8d970b66049c6b0c0490e5a35826d2c5b50fc616cc7eb80a09b431c9439083030fe9365e7eb87e50035))) (q (q (ReplayFast.packedGroup 6 0x270e39d8e9689530734357400d91aa26742ef85db13960034254498d8b822ee24becd3b1806105c62b46a5895e121c27944ad810633e47a744838906007425686a491fb105c22a43978e920e5a35ac48f09f11abe35780170d6915162a28672903707a47da47f3802e01a237bc6910b7d09161228317050d1b4625986a58b1613ca350c83b17f91a466028bd4816f029c0518317050e02dc22845e5843608fc14240d786e60ca406b45dd8e5e1bfa2bdc5650ae21b9a2a8c3951fd5152e1fb88b110e1147e3968cbb224d13be00b8b8485b30b4c16c845689db458c72e852d0a5e025a213c7311ac90a5e4ab8296802f005c34884e687db1df43bf88ee8547007400c801b14610a662c2880284930c2c47b414d9c5a3cc440141218f02465205dc1e32495005e00b8121226d01e639c804680eb1e7c41640278e561c8200bc5ad0242169c0138075002e018c20c8f6a802f009c00b841900f1005e2d3857b00ea009c1248121017610640a388970f56005c5e392bf107628ec6748adb1f25005e14c8017029a0a8c2ee8c7b107628ec6748adb1c2a3d147a88b7110b61bd47938b3e85472f845c88b0f17f220ec51d8a41197e34dc61f83ed15b60a8a1f6c6ef23961c4c5b1822d25810a8e5bd90cb064a288c0d38aed15522ca4151863f1e4e2d24a06837301c61bd47358475185a0f3c1078f6721a90a8e5bd8c3f04ee288c5768aa91da644c487e80110b06128471c429995122c245d68ba9176e2e044be8baf176620ec51d8a4119d234dc4bb8c3f225a477413b8b171242069c5668a89064a0f4c7938b3906e6127463388c304c3058c0fb83ba83d747a414c9248829b2f642ee8bea828f22a495e40bb9ed61f8421580ba80eb009c12485e4804f169c12481210af6009c5ef8bb517fa190403a8063171e3f8c3f58f0f13862de46eb8f27168d01d6013857b0b4e104c0a38be900ea2ff45f88bc5176a2f7c5fb93070a3e3dd40498a53141e1b420a3c1210826092444b88930fd6109a013c5a70af6092409081eb0832368c44b88a90fe615bc2b282a3004e005c0a3883b0b4e04846d188a90d4a152c20c88970f5628ec5208a39197e33a461f814d04c22f6c963905125a216fc1e682fd86fa23f2130c81b15ce4ccc1be80ca829b169c0908da31152152c20c88970f562fcca0e82fd045a1f0c6de8b62828f2fac5f2937517ce11d41f684ef09e6187c0a6814706c9009e0f581211b4622a420c889724be15ec2da80270b4e152c130883b0242092444b87f3045a1eac2d38a3b148233a42768c3f283a4db49d18f7684c3235c35040278832009c63c41eb8b4e15ec124812114b22a1413084191b463f8c3f5842703d62b9c5ee8b8d0dee2ddc1be8aab0aa11bde6a98dd706e22d144758b5e83d709240908da31fc61fac2138261150a263432081eb0dee270e20c85a715b51bde3208a590ded263612481211b46109c20c85a717b631ec56d8777170e3d445b883d3227a1bd41b88b3f11d62d62213c427138507ae00e81ea84c32a140908a590b4e15ec1248bc717c210646d18fe30f561fac58781a7084e2e441308adb16f509865fc8bf315da2aa4594826106e60dc45a488eb16c50986192883f180e28ec52086f10de632fc69b8977144626944c690cb0c7e347c06e85c1068a0d1c1e7806f11e6265449b847f042a160c405830b04c241ec8754427883205d42138997049a3cba68fc8c3119637cc4928291079e31760b183ba985b46241a383cf23d9263641f8a3b197e432c52189f121d226342de4a858242169c2bd8249175a2edc5d884191fc61fac4be8a85162f2dac56dc37d15571fb407d4a858b4e29645d98777150a2e0489e837306e22ce44758b52950b1c241d28a8520524a32542cacd16122a242098c2f2592225c5a98bb30f561fac3bb897d034e222a368ced50eee1b42213c175084e0f122a5cbad0a962eda49ec2c90559154600c809b0aa123ae601824711424b9462e48a1848e37e23f6c1131f051d36020803d0bc22b42353c77b061a201233cc041007a3924568455d88fa24f2124c5a70aba0924093455d8aba440c0908ffd0242169c2ae857b0b5a19e2352cb81170e2e445c59305171919e66cf82a28abb0b7409085a70bae15ec124855d17d2018c3a684251b3e147e5fe8bf1176a2f7c5928ae90bae2fdc6d893071eea1ddc33c867d14a6235450789b10a3e313a2aec1211b3e04847fe855c8bbb04ec6c7455d8b4e04842bd82490bba005c2eb86a50fda0b74053932f0f562c5c17e855d107628ec5208cbf19d2288c40d8bdb267a2e2c89683ef21fa47a4353481b941633a43758f750eee42047c89177170d0bf65f98bf916522aa45768be1243e20ec5208c2d144630fc33c827705f91fb65ec8beb027628ec99846a5975a2edc6cf8ffd0a9517762ee81211b3d17762d3857b04921d3421285dd05ba20ec51d8cbf19d21a8427686a5258e2fcc5f7885d10c20fbc3c0878322be1a9e33e8679146d1a9641d8a3b19d21a8465f8d05074a1a945908bf915ce420443085bf10ba457c19b877d1ed11a9641d8a3919ee290461f86eb19021eb490f82770d4d13b65058ce917c22f7440d8bdb15b61a943f783cd09d91a9e41d8a3919ee264c51d8cbf1a0a290461f8a2321e20bf43f646a597c22f7440d885e8d432f645f38beb1eea) (ReplayFast.packedGroup 6 0x44c22a845905a245b430a8ad7029e067c9348400a2db07bc91c9294a2d707bc8b54ea383de45a4751809b22d7164c8b586e49bff0fe46ff516b8d1e2d5a751c1ef082e3a8c33587a110dd45a618d92f4a2cb1a746d1515f83de185437441ff8dde26cc0ff871483af1b0c0eb86c0a29722dc43b5141a57216da2a2c8730a8a21c289fcb6d16de19ec00b8b7c9eb73d6c7104e6f8c021d1473784b521b6159427b50ef804643ba4ebc10f13ae027289cc12717a944663f98bd28c571fec3158e5ca20f03bc04e51038f4e473a26bc4d725fd1a7634d869ca20303341a950e5912642be448925f215b15c435746a595b60d422d0c6a5095e16842b29032a14b1d14256469d8d3a026a3eac38b25c50c5665d872520724dcc18a47d38fa61f5404d4c91a77e2f5a470c72d11c232423fac01f1c5248dc2b787f4838307040df836aa1471db42b587709f931f8c7e4508d8eda1dcc29c8516a0fb16c42d7809ca0eb0e146af506d8c22441a355c6ab013541ae5b48ddd16d93ece3408fb29a3f347c5f550578706409411389fd24a235dc2f5811ca0ab181442585f902a21cb42f59250a09f4a1c22c41f1833607c2824c2a90791401e3e5840510fd400e45f925c9fe345a45c74fe78b5616a404e8fd189223fc27e1c7010dfe08a424980829f5f2d2c3d78b429f4f4b343b58efd0a0e026a694c72f1cca34a2767c0a70fc63b3a7c9c85d18013e3e20883c29f071f8c3f2809a9ecf03c46ce427984f2116a339c0830ce60c747084f578e4632ec3fa4f4f8b6a3d2e2d9809c9e6722c466d4f258f5e2fda787c0a10a863b3258bd2cf2589027e2d4809d813a027a050c3911fd6498458b409f8142027c04d46238baa16943114f0d8a661daa76fd1130822115a76bc1ef0c2a3f2a619c2470e6e30ca42bc3a10c0a215a3edc7db0fb2026a75ac6e50dc6166c310414b9f52052c6064ea3916e332c22a4e9789663c92730cbc91afb005c5dd4d0b97fa3a1c5ff4cdd802e2f42664c01717a532d6455923a992b0b1c1914c8f8702419a641c2e50ee5315e4508047048e300c62b81cb06cd31ee43e82f111012c8e1ce8d0a963f1d246b84ac381361a6c58f46db872a22f442b434f8e8a358c2488c8320fa13e436d834f0ba92afe3c8886f0dfe291e2a08c8e947f10ac04d49fb90e619b47d349d788da1bfa37cd03908e21c921acccf90df20d624c4cbed0773005c5e642a3914a096e5938b231d463a5a04dc0191d690126324801d8efa217200cc09b110a009465a801d003600644fd80490806016c1dc91a88093007400c801b110a3c3c41d8a39196600e412d804910fe1eac55f40ff9fa216f2054c04d02f100e600e8019003600e404d89fa807322147878025196a006400e801b007228fc90491a906e2210451c8cb31d2e4b4c8098c7b200a0a8c02d8e9715064b4a01cce9725a62214787801d0036006441d80a9148e026c80180388137325404d89d6807322147878a3b19d246a45128025196a0dc451c8cb312ee34dc00e801b0032262401c89fb2632016c85680fe945f100c66e49f9928e1f242ab8716830720d419383291196280c47d87cb0e2502a600e8019003616e44428f0f004a32d474b92d3107628ec4bb8d3719d226240548c950136400c8d4837113f220d44eb89fb2632404c02d894b20aa3a9c89e9189030633224fcd00913f6275e206836a8c9b275c2978df30c9a0b0c93840ff910a361c7874025910a3c3c41d8a391966009463d8e9725a6007400d80191586100c73040699cee27943614025804a49bc95f40259d6a007400d8019004a293c51f404386421d3c7ab4025910a3c3c41d8a39196601a401280ff13f22a7c12d40258e922214787883b1482288c00d801d00320a8c02183090642486c01249f980d203fc78d825b0e922214787883b1482288c51d8ce9098a21e435c801d003600644c480a90b4e291c021830906420c7401287f70f6a04844058faf100a16140418783137205fc61240ff8036007400c8049180501a600d801d003201246018f1b0b4e21e44428069145e096c2508f0f003a006c00c883b1482288c61f88b30546010c1848321004a1fdc3da8faf100a12546be4043803a006c00c804301360e1414340798032006c00e80ff145e01e400e801b003227e46b0c5a7024d03fe93792bf0036006400e80ff004a358412d8e971cf64b4a6b0c01b003200746b04ed387123b4620c8368910b006c00e80190712221275ace9725a503fe64a809b11760e241b48419135e14ec3998eb501fe3c6a75acc9501360e241b484191abe31b442a93c69d2f005c78d4adf8b2a2b7a73ac8b51f85398600e801b0032356c88c92be9cbf2ee43208c009b431dec8f74d57896a39bc6ab85651b41396602b84f8808f300c25c82470e6232ec4508e61008e3d0472c93269c7b0dd48858b4a9c2b3ad441d4dbd802e2f448cb8bce9b632c4400b8b2c84df40cc25c90db0e5a2724103826f1d4933f61e68e8696270934391415f82be1daa237c46f19fa2c4a6d7c5b31b66093481c42418b6616d40238241207136ae00b8bca9aa738f46d74c778e6631da038c0710271347e6008eb310f930b6121928a962f50040414b0f824e2f5a573c11526912b6e11480829557081c81c44e389c62b5a542c6f10f0928c619387850de626ca39dc73b109d)) (q (ReplayFast.packedGroup 6 0x1dd41258aa115ca147e5908bf917f62ecc5fb8be7171a374c42f885d07aa19246f9883d147232cc8038bc31a2640ac79c88f682db05b404e424b803607841258be9175e374c00d879117d6208c5c481e117d23fdc0bf812123d2140454c8b1915ba005c5f68cb323e6147c3dd88e72056220434289788a3f2a6458c8add002e2fb443e887f205616b43418bbe84971e4400b81e10d72208c7fb817f0eea092c5da8b81176e2ee45448b0909c720f43da8a3b1cba33a442e91e91a99092e0f080170f22208c7fb817f0eea092c5408b01171e2e445c9883d0f6a28ec5208a391a6633a45118c3f1966217c09088050e2e21fc15e91f11841092e3ba87890f22005c0f087950d721e4c12584e317fe20f451d8ce92552147c5be44e38eea1e243c880170d72078412587950f261ed4271887f14be29746908ce9107a4aa45bc851f86fa442c07d44e383c2005c00d87750f121e4441186b904961ed47fb817f0fe61e4c203840509c62ba4592851f14a2292c5008cb310fa16cc4fc88d10bae01ec5bc837d24c218e68128633a20e0d4a28fcb25154a2ba40bf812123d240ac2d68cc71789138e20287b5107a28ec5208d331cba33a461f80b3024247a438b8d671841092e6008aed16522ff4759883d1cba28ec5208a391a6632fc5118c3f196638b438b887f23e6101c46888f722c61284879401b80361d9c2898f4f004616b412691268037169c7a7801f0f12005c0f087952182208c7fb87930b5a092c00d877305060b9428f80a50d1e18ec3f88193219e1ca43918df92222125c2b084e327361b8491586211c92040c72b451f8046449a00dcf4f0fc62bac00d424b854a3a4a0f0c5b51e9607844118ff702d2169c093872d0c72147c3f1924d197507863ca90c11fee169c2d681270e5a18cc31d85130ece11bc77290330496184c103801b0e0607846da46338d261a3c319851f910a455c749424b8046092c28f51cd83de185437051b981361f8c1174d838bf6360a4a6c3f7129a21c40d08cf8a36b0d8c17a916499bb337499443ef94720fbc6598c7aa3630b1480051a9974218d45fb8be70d72175c41d8a3919ee2f4400b93291bb9469607a8e308c6b18d46b08bd0a32b33745fd4635924635e466e91a526522f7431a8cbf13d626fc78f919517f62f0c08f8ae5176646a44588bf8a35333dc7aa8cb31e0a19046ad8c7b1a261b0c0db89e4a34b22f48ca4635924618d28cbc08f01221f3231ad19511622fe445e8bdd176620048ca88b1117a31bc5d98d7919ba4ca45ee8bf922761cb409d89cd13d618d28cac38f24f535e61c781151af241f28bbc3f508a145b625a8e2920f943b65ec90ed17c545ae2fc923ea26f169c7bc51038c2631aa84dc61d19253de64e1812699871cb48814c93871a4732632c2470e4d2b9e25c8720938b169c00a45e99926224a2d8cb991daa2f3a1d3c3a720fa0e3c2d888d915ad16c630285a50b620e3c57343a78b5a3f141d38bca8bcf0e7c2f443a78bce16b41d38bd68abb0c2c2ae90b2874f16b42d28bab0b5a16940da8b6f1f8a2cf41d3863d0d2222c443992ef10dd0e9e2d68b9917a216942d7907d0bae0e9c7bc8b56874f160c6f18cbf13d61b240ec86c10cfe1a044e289a5144626fc6328b1115aa2a441b7804d09a642cc22f847508fa44dc4ce909b0f6a060c40183a7198544de03788d518b31ef415f45e9a0fa31642f491cc9ef31d1c7bc4fc5917a47f2711c6a91c453c4e3f387e90135179e4528c9b0bce44da6ffc009170d30760ad8bce95c712847e28ddc948f0d941b18ae3003e094236cc6d91bfd22b60038b848daf029405187f88b3b2d745a8933916a9045e5c9832516f9011608b8044813322b439f879b0132213c220887089cb291c43740998f361cfc4568833109a21bc43886d70132068c2ce808309ca0b547894b1b914a4a5a57fca3f11251b3e0f788bf08b51466051851889f71d0458d44eb88320d8c275869d112a4b243ee8aff04a2079c1038459269a3a0440c86650dc913ae60485ef1b3d0b4e831916485370b4c549410f96ae30745a6837316620db400b8007169e103414d810f06c90a6e60e8b59002e2d945a68007169e10341b683731662419c5aa867b05364b6c1e1817509d62d7427d916b053a1b3a27dc01716ca13ec5ad516b837a0d8c12682ac853730745ac801716ca2d340038b4f081a0db41b98b3120ce0f341f38b630b4e0a6a55ec82d089220a214dcb550cf62be455e8b530c8221845288a4b14aa3c7c1d58cb31a2627c489885df18f60a6c36144eb9ec616cc2754a3d907628f44ba4ea3913e3aec7938c5fa15a224260ecb4d06da0dcc60e88b716c622fc4558b6500122d3c7518b3103de0b1c1e683e322260f94793926906c6043c8b5817b21820d8c41c916d0b1a1a3c2d386e11e9e16cc30a8207222a317a8b6c5b327d145ae1e5820b05f609444cb8fa70eea4482163c45116560b1c1e14b2b96560c8a60ecb3103de2d3460e8ea308b21154168928706c63a8e20c840d16ca00245a74c1d966207bc7518c1d1bff37fc5494c1d966207bc7518c1d08b60c7c8b54c1d96c62cc40f7916922ee026c2c98ea30c7a0f34842916d080610642178b65183a4d728b6cb3103de45b28bbcb311d4607bc20b845522db1164168916ba1822d5a751c1ef22d23a8c8b5809b082e) (ReplayFast.packedGroup 6 0x147c5e68bd1004a1e443da83890e8a39b405a8ffb0d223bcc43e451f833244ec21580ef0f261e249d0838907e2357c7368202833300945d587890ca21e4401287750d62066428f45b78c6a2d1228fcb3d09db185c72d41998eea1e243c88ff7004a194435880ef0f26038c5e88b57179a2e643a8836f0bae3b2427686770b6e147c206819907e11d461d38bba8d631a4442e8a53144616ae5e88bcd0b562f2a328c02508562f5a2dac02517ad16ce89d8ddb1c0116ae87d8b988adf29544f886c31795149e45e88ac89c71d14306849122761694271451f9d4a11b483844e1914a2c9c44788930fce1074442442b885613463a28edc885703bc1d38fb9085613843ca87930f221e2430e838f114a2c9c20c8323033910ae2d28fb90c2216ac2d4809d0a3e3b74422884b0856223c4488a87023a13442b484232499147e3f487e726b23b74422884b148e224a215c0a30856224444b8847148d13b65b791c11709138e02b8f3c89c3228c2528b2708562b0a252c8a3112622443f4869c813f16ac04f40ef8f2a3fdc3c98383119a408c930910b06a603bc82b444f8f6a2f3216fc72d072a40946d94025804a1e4c2da85b3013a08849a642939d122faa05cce5f17c5006e00d801717c61e442d38e5e80c730047598d86804b169c3c8801b1046009405c806317fa2e3c5ef8b79176a2d1c3208dd680c7005c3c887891046018c9c887750f22208c00d80b9052651045c08b6712d22cd2149c0170036018c00341e18c82378a0efcb9317722d2c5b28b7d06de038c8e040798b5a1872031c7910036018c3ca88230e5a07843ba80b903be0a4c03c82472581077e5c38b7117c23d4459f8bad25520f4c0718a512382258c1b6836f1516416c5ac820f18ae300c35884e10c3902e60128063002e1e2400d882301720a640ef844e8533447400b939a83bf02e401280170f12208c9cd80b900c61e443c4801b10461cb40ef41e18a261f8c6418cba83bf18d400b85ad26f64e44915867b000e4e84a208b7f02763aa205cc02500c6005c3c8801b10461e540ef80b918022f845fe875124c60a4c0f0829900f107862898ece8173005c05c913717fd02e600d80b9226e2f7a05cc0b9226e2ed205cc7750f22208c00d87891cf229544f88a4b18fa294c511873104a6047c3848ff702fe44dc5fb8ae9171e07845d180b91d7a4b048dc41e18c82160c73486c90d0219fc4f287bd080a202416f891a83bf44dc5bc40258f22006c3ba802516f62dc46058b6a804b005c00d87910f1220e4460806310463fdc0f08c0117c22e445db9391064a1cc46018d3b1d7a15bc0128299169225f40ef838518ea1bd214ccc03092e091c1c58c57178e341c20187d483c31e4400d87751046235c73c4063802e1e443c4801b10463fdc3c9877500c6169c0f08bf91fc231bc70a41e182fe1dd414c84a509c62df45bd8b7103c22d9a271c83b1486349c51c8cb31482288c51d8ce91cf230045768be117222edc75991f31f36200c5a4832506e6445c37a83cf1fdd12965a08b7306e63fb214cc77505322ebc5f5865f1eda385214cc775053212945c98be31cbe2df41e98e14894b0a6441c88c10eea4ebc20184a506da0e74003936b274112963ba81e9033a115418483cd19890a6641c88c10eea300475993911076290451c8a231966201443f8309073a100c0ce41e1958229f457e812990763a2451d8a390cfe33a465991f31f65018e2d3801b104616b4031403f97262dfc5c38e7b1705006e2d381e100361fcc3c8878910461e543c98775007e04a45fc8bf7171a0a6490e8b7685330db414c8f0716bd0a661ba910b168904a62d681e100361fcc4118ff70f2604a4252424ba3e60c2c7b84129807e16b40f0801700361fcc3c888231fee05fc3ca879302522e245d78beb17da2efc9988a9916322b7451d8a3919d232cc689876682531dd412586790251092e1b680171726300441d8a3b19d24aa45be8e3d1e0e2d92094c36d0d7205fc3ba87b511ae04a45948b91176e2f1c41d8cc71d1228ec5208a3904961a1465f8a23196633dc4ec8803100a21fc8f991630612100c0f688d50ca245dc4de85bf21f22dec2c280dd13963b0a094c7b502fe1dd442f812915022c045c0883b0242290451c8e89144632cc40188051c0a21fa094c77510ba1ed48f482990a4e04a214cc7b502fe1dd46ca82991f2a43c214ccc251076092e5208a39144632cc40191f310fa190c43f403f8b5a078400b801b0f221e2435c88231fee05fc3ba824b007e147c2718299178e2a345e48b0d178a2efc5c1883d0f6a28ec5208a391a6633a45118cb31c5a04848f490b489c72ed45c08bb717722a2458484e3175d0a663ba87890f223fdc0bf80171046078400d85ad049600fc28f87f30d721e4c14c84a580f62de493085b306fa18e214cc83f1476290451c8cbf19d2288c67b8d0509da2e4c6008db117da04848f481eb184a277c4dc84a51c5a1a240dc85e11d860a62252c5db1bba129414cc70f053113b641f8a3b197e341451c8cb319d200fc68984ed17122fac58c8767a3e604848f488e720563ce2276c83f1472344c51d8cbf1a0a290461f8a23007e1ed465c8e8921e213b4401880503760bb447b88fb136e37cc6528585061a12840ff82368a3f2a8428f424b8b5a078400b801b0f221e244118ff702fe)))) (q (q (q (ReplayFast.packedGroup 6 0x396c03c8b5d1cdf44dc5e74e5b948e0e5442986b90f5e383c5f986010c1a2f046a792c71c2a032c4f54e158cf6475436187fd1d6e29447064079948e21e47d7839510a61ebc7078bf3163a2a7457087bb0f7a37b40268e15134a268c5108e5713de40dc33d8bcf1782338403c4e57861a1e0c70b40798d7201e270ac7af20be37b452393d50f563dcc2694e0fa77e35f65e887af179d32f62d38bb2948f1cb49ea8a471a02005c65e4d0198922fb265ecbcd14ef1eb45e74a47a7aa46524e8ca4706ca029c25448a38e5a2fb2449ceb317d512e63d593d5097240ca447c0c710c20f349e993b68f731cb437f47b78c020e9c1c485f90c0a054483e45fd8bfa17e42d68c048ecf1f3c3b6465187b2478465e42d188320e1c0f789d908aa0b44191916f20c117a6073800b261d158624887450c1a13e427a856115d516ae52b8a77256d12ae32887f6894b1ee43db420d9146083464d44259122223c212869c841b106410643b9a0822ec2106c5fd0c2e228c252820d0bd222443b3889324be1a7434d82ff04e712ac785420d9afa12943098017018e38541398e0f17322dbc1928bcd041a2f3a139c3b91afa1c2470a84a50c12185c4518017188a336c1c18d01045a040c9368273040e094418188950cee177c2d589d087730ee4707c8a31c1d385600b8bd10712385271ecb3d01c62eaa70ac73f1146213a3b3c8a31fa61d9a707d1230ecd35f62fe8d7c8bd3228c2f48e9d0d39381620683628e2b191c6f442ef8c7a1b820aac71505de1c42076c0ed02a937e61c288d991b241f2355c6a90d55374e45f83211ba530863bf8f65150630844594ddb9dc2490a6e9c59b1c1d36d61c284589b673b844a045638b26158a6d7c69d111d20660f388bf1032166476f46999e8241f234ac6950d32026a632c73718c9365e715907c9b0f1f6474b4d7b8206466a39ac73522d91a8e20b87d48ac722a42b1469f8d461a7c04d4d6f90563ef43fc4071809a01c26b3c0171a9b049c63b80151ef2347e00380c694e322fc3ed8a710fb6026c18d882a9a23185491c4cfb8d0a4a0a675c5ad17a9338e20a8417013533169678c8e998722fc930845508a607b4641c31f010524f634e8894920322a43eb929681a30f841f5837d081a357c1b18021078e0bec105893d1201008601081c5003d008606881c50041251e71f8af70d391f264a387c923bd2c2e585836298eb01dc0ee4b238e621fca562c83b19d62892561c7c9195528ae1c386ce8c671cdc1909253105a22fc6f545a183de22fc59144ef8e7235ea063c4ef170a031c561872d0481031e561872d18ea031c5c08a2b16022b1489d8b3522922e1c66285a116ce378c6418b831cde180492388528b4344ec3968cc307063c1c852902500ae01fc1ff85a10c6533160638b8122762cd48a48b8715861cb45158b01158a2e447798cc516ce0e0c7368b830cf6356c09d8e1f18f627342ad9273129133160638b8122762cd48a48b8718ea28ac5618b01158a378c6418c7d1705320e33d89bf196633dc6898f551ab606dc63d894898fb39b49228e6e98d704ec4f548e1827627ac8ea45d1917623821c7c60918d5031e5158ac30e5a06d45c68611170e0e3c1cf8cf5156e33845c98b7f1706160c8ea88a113d21eac063438f836a2e34561872d0c222e1c1c78b350ba228ac5a7805718da2dfc026858307123b746708b9317060c548ea824d13da41c44d1919898db1cb4306849109ea13e42598aea8c231824671438f958618441c7905a8ba331b42e8838318da0d4c249926098db0e0c5618c6d0c22406c07a8c7d0ba931b66368ac298fb173c3588f2f06a531b61c185a5013e1ac41b18c6d0397072c08e4c7599f62b0a618c60d202928ae5158b810b4e2e1260ec207045528ae2dc8c1d0d7228aca204c1d95861cb47948b86981722f484f4b2b8d063442575c7c51ae12b0e6b08b84950f426452d4a2ba77e2e124ecc1ef070e11624e5c65d269d25e6110809e92d3192c0708d4891af09340224097907e28ec67486491456025a425c68100ee1b0a423c68124d52116398882392fa3c223f8c32901ba0d1a3b3c69d112513be2778b928ea33fdc7e146f7898e16f2358c24d013d01c603885be8cd32f842c18bf887531ebc1d446038b721bda2fac83900b509062d68dae82f716b4120416b82e23a3207dc5a701f502760b5809c82e305c404e411982320272074c0e9013903b6076809c81d703ac04e417782ee0272067c0cf0139034e069809c817b02f404e4021804205ea00fc01f02f5047600f811c896312c430185f48ca33fdc85145ab987e30722b7c791004a2f52271c0a701461abc7fe442b91562c9c8b240ef81e619a46b74051804a1e443c4877501de00fc27185ab00a206a645e8cf280a30e7c028856f085606a459e456f9ff61a4408f865110ba292c659856f17662ee474f8bae8ca3398c6188d1e8adf3fec528856f1e3e3adc6cb45ab807e03bc49c8601074d147e2d58bd689c700fc27185f91271138e01f84e30c1224e2271c03f1fce1d1c01287891dba10ae5e5819997a22f5c5e68b991cf62eea0c9cb6f00122e1201fc7890f263fdc21581990ca203bc3ca885509c6064c2d2800702ba00fc72a41998f2200940cc8bd483270e2420683f12226064c5958450833300940778b6f0ca210ac01287890332) (ReplayFast.packedGroup 6 0x29741d58ce913fa03449288e51020650642ef888f178d158630986da848301e4137823d0481137603c826f047a049c120c745072a4044114867d0ac2177203cc24104de08f489d80570352137430c8bd518161a4403c8ffb0b6621f226ec26f17aa09bc80e88bd0d2208f40d4857d09b916ce52e8ce9179e3ae45e844dd9ff6313452f8a5d1e3e33a45e793b51d7216dc6f18bb2847b00fc11e8241824e005434580c6847b16cc01fc745072a409411e803f0e021bfc1148240847b1d141ca90110452334c82d867d0bba08f426e87c50fc640ca33ec745072a4094120c48f090e498412080828b671d1433e911d135e0e248b688bd1a3e357c2d982030f260fc2345c0070972427a33ec745007e16ca30cc7451aad16d62ca86b48b671c0437f8a69091e121c210455194c627c452f83ab1e3e16f4682922f244e44c44fb900c84df1d146344241a20e4f4a0efd3410f22426437f846b091e121c0538283084106a60da82410e8a06a40ef88b1157d077e1208745036a06a42a88701041e1bfc243848f04de0d3c5b28c01017216cc5be8a6903be2d2c1b783af018e005421041df869e077c5eb45b384821d142a8870104423d3c5eb4551836a16d40d445178aa21d42120c26f21fe044458785d1161e2ee45d38be317f6324460080b90e5a04ec4f58e6904823fea137c8bd022209bc4d744b9917a001a210c76d0ee215ac28b415f82be1c8220fc3c30533108420f809a845f029c05186b683bf186441c8127002a2ad464982988353324411781df14a2280478f8bf517f60e0c87f8bc909722ee42d98fd517da06a439684c516fa0c548378f0108ea304a2d9c38322922e9a25cc85507072fd45fd8c010eee077c5298a23030e12e41c18ba6897308bc5be8bf5069e02e46008bfb0eee16ca1a7d13b097108be0c38bf503be29445008a5314460d3c5d38c9117f630043bb838319a608bc451438397f638645f1434fa08e0e0c306834f09710e0e8238b4b0e8a077c52a89f114a22ee41c181271aee18043098bc917c6324405c8ffb1b850e0e5eb838313924efc44d874503be294478f80b5262e11d43dc82d70ac31ea429f823c89b325e438144b99ac60e7c02b856083bf077c8a2428f820e041460741df97ae077c5f18bf517f63dd44e4426f8e5a2c3a0efc1df14ed08be6788fc51791077e42c85b917ae049c00a8d4b0e5a334a0c3c187148e3ca20c3c26f00f239843ff84b9148e1eac0c382471e121c9c2598ce2830f22643ff81df030e1a2a0efc4b900f2291c3d58775270640cc2ee88a509b221320c3ca4700f208bc25c87ff1132061c76e8bf4830f21643d587b30f6213bc5708af1165a02e47c98bb914a2295478c8f1f075627c423a85bf15ce0054147867d11e224b411e85750d92061c0ed811f03be35dc26e9032847b0e24777823d095e338c0de836306ca235c04d428f87121b042ba8eef047a125c671828e95c3005c5704ae78f562b865eb8b1b114a033c0638c3121ba2dbc6028bab1bae2cf24d0c9a11c85226625c8079148e1eac4e48ae111322f52570c07914ef2f5c4e4c017277e30024d0c4911e2e027a44ccc19182e226421481cf109e026c1ad856d8ada1c9a3ffc26f097208bc03c8a470f561ffc4e48a7717ea2bc46a08bb916ca2f243d987b1174e160c64890331cbe300409d84971d7226844f58a5109a639a43648f1f009a19f48b089e494ef2294615875c939312e446fc7ab11411ffe25c87ff19ea01e444dd13717ad1ffe1c48a4709721eac8369033092e08bc03c907f0eba30045fa8af1155a2cb45d38d4116962d943d987b10b06013426989a5134627bc5108da1210640da345cdab1a8109be523826f0742346a137c7ab148e12e43ff9033092e339486d822f00f209bc8438ce1114a0e541cf8ba71a822d2c5b28583009a134c5eb89a119d227146a5426f8f56291c25c87ff0e46339486d85d7045e01e4137875d17ea2bc45968ba71a82300405c87b30f62160c75c8a5513e239a436481af0d1509be1ca826e8fff1c8c458907f1e66421c13744b9845e01e46808017179a08bc03c8d01002e29da117c0792329033e1ca875c80f301e4067822f1caa44dc5e8422f8ffe237a067d3d50f56291c6b98383204a35dc66d87ff00f218d466984b9019e4f4c2198cd702320114117861c89734f543d5903300f218d425c84af0c391ffe4918079948e01e43ff906d1a9d1ffe3d785b913922b845e080790ffe226c19788df1919226e43c8a47113644a2570c0791af24f524e4c7af1cdd1ffe2dc80790f5e383c5f98879148e186430b8ded1a824b1c2c188e080f3291c3d7807917b6334c3ff48df802a35f23ffc7ff0f5e01e45ed8bcf002a22f46798c8c8fff1ebc52380790c222f6a03cc7af1c1e1ae403c87ff13d633a446f85a7179d26a66af820325b5237e5f992c7179e005496847ff8f5e383c5f988791f5e1ae49ea87ff1a9e4b1c70a8bc10bce4f5452387ab0f5e383c5f988791f5e1ffc6a780790d724b1c70a8bc115ce31f44e48ee5040e3a923ffc87900f23ebc72d80570ffd13be30684ee8fff21e489487af16ba0dbc7078bf30d722c7454e8ae10f761ef49ea87ab206631b424b8ee51bda417c116804d09a626844d48ce911be3e7c8d0826b206e1ffc340885d0c8a28da72dc9c327a901e643c8faf0f5e)) (q (ReplayFast.packedGroup 6 0x1fec8d083d31f2221844bb825700162ee400182b58db6061490c82b503ee479c4a946db805a33a495483d310c214bc10283250c1308ec4d9400b84ae00b467492a907a6218429791a11f2208144bb8d37064a28940f588f31242253c49b82b50bd20d141b88215001607dca1745e999d228949548977064a03744d981630366182212bcce907a6106c43092a90a5e46847c8820512ee34dc192832f138e0d241b6837106e600ac0c7810f11a623cc47789271216255c2f480dd1366182420183fd15e23d0c12b8bec87fb101420383fd18b9182648d894b0db60ff215ac3d3064a0edc90c82e90569106e02788ab22ca182400b8bcf009e22ac593431791560cbc1b6837106e6043c273869d08360c5c22c81ef188d182600b860907a633a47c88bd08c13013c00b82051a6e33a41e983250ff64aa443087750a5e18243bf87c5113232741a28f9707da01bc50a888f11362b541928bab01ba06060c089b291371dfc2978a30911f013c67492a90eea18243e2888f1133229c197836d06e2043c19087430ac620ac3ef809b083a2a5a447cce9255216e43bf83d310c214bc35c82051a6e0c9464e9410909b114c97c819c8f8b0e0c664475995d22a946074609802e2f3c02788a70fa214ee448841b1b5d096e3a1925281771d0c19083850511013e00b83831a6e33a419292a90eea2f4c027825b0eee2f4405d8c67041e42c484940bb802e0cbc1b88373021e2cf43a183210832494c7de80bb0fbe3c6a12dc01719d20f4c4308bcb1f3e2a44027838317a6216434885b9255214bc3ba820512ee34dc19289b304b6319c1a287590ca208ec23a849111e623bc91a8b9912ae242441e8583262617a212dc017179e2164348832f06e20dcc0878b3d163e23ac12d8da317322f345dd867711f1013e42c801719d20f4c43086910b720e0c5e992a90a5e1dd4102832f15222f2c7cf853b06e20dcc08788a917a21e0c61288ef107623944c88a41163e013c4d28b990b063e8229dcce9002e2f2c7cf8a9110b20f4c43086910b724aa42978775040a25dc69b832518ce0d1416188f311de37cc4ab8909124222a45e88f91179e17a424e87590926122c7c2842084770b0c965823a87071d4442c87c5109a005c0d4888f024e182444c853b0705226600b812703521d1c02885c90dfd223e4268751002e270c0d4484d8ea22f5c3e283d30ffe33a420c88a5041a21644308f910d222f3c2fc84e10fcf224466f87e709511ffe0da8bd08f8b1d4449c8fb903510ed6145820b1dce0ed23d9c3b5077606cc85b47518f6621543a847b3836a33a41e98861255214bc3ba87510b72081469b83250f662a545ee91a100ca1d1c7e047b38f661d4443c834f00ca1d1c8b585a703311ece3a883d31a6e33a495487750e5a1c0410789c706da416c2e487b88ea334dc67483d3064a0cbc1d28727024e1d443d991fb036a2f747c892a917b61dd43dc8a5b041e42641a4939f227631023d9c72710f233a41e992a90eea049c69b832f074a1cb4380820f138e0db493d88bb13864e823d8d205024d1d4645e8727207e049a393cd3719d20f4c1928bab0e4e22f42768b3d09fa33cc5ab472790b21a4475346db811e058a345c1af162108161028ad28c4b12843df8624874732a4775420599d23a9c69b8641162a2c446d8868b164a1b6c0718af50c2e08141d180088db716e409383d3064a0d141b686db15ea185c82d46db86de44dc57c468b8d162be419283d319d24aa43ba8839162234dc65f86db01ba0d241078b23204e1c1a36dc325136633a49548087010a01744bb86db124a254c0b183fd24311b6e19289b315f22ac4536872711961bbc36d47278dda1b6e4228b188d1733a46d892a91072021c042805d12ee34dc1e9832506e2016c1a2891b129603740b189b3124e25541fe45b3802e2b522bec8b71fe505f695c817d20cd158602c8f6e8abb3bf404d455783522d941b88bfe84f71cac3f94279866e16fa0edc175186d06be39b87f281f70df407d418987ee4d2a095c68b025615845ff8d8f197e1a2c600812b0eea4c5c23a86ff0afa2f5a09fccbf219504ae5ff8be3174e2fec41d8a41134a160c460868b180209e423a84d5148627c451d8cbf0f061e045968aad027e216c73986c9035e0624469892d03b604ac2e29144827f1a2c6008bff107628ec674877517ae296c09f80b910c104fe600868b27062f8c5fd8bff174e20ec51d8ce917ae230413c813f148226942c1847509aa34dc3c187810eea2cb4556848b092615745a5855704f623945be8f9f18491576107804d16ca3594112821d16fa020c1b98c6702da0fc45c945579696013c129827b196e4dea13dc3930ea20fd480c427998021e0c3c087750b662f8c5ff8ba71076290c4f88a41134a33fc51d8ce90b0630045968aad1ce61b240e981af10c20f340c488ef11a6264449681db04f62ee45968aad15e21bfc382820f04f22d940268fe509a6155c2ae427b955a16e47d086ff0e0a01345b2827984f609e2345c5b31802372c5ff467d8afa35c230cc83b0c2732b440645b78dfe0b5c3d445b397ae169c05c457d8e5e1fca2b0c775081635c43f98bd689bb091c140426f837a25920c6c189031a04e2120c023084103463be8c2080f306a43a2826f047a44ec03c83951cda409426e82410ac21a447fd8c4d14be) (ReplayFast.packedGroup 6 0x9ec144849704c211c41ba80d30aee2bd213dc71f0e36125c3978b050e5a09ec144cb2505122bf41b88260851302b4059822109a62694520884106da0dd495888cd15ea03d452d914084f741f423884bd0ace29cc7674261815a02cc41f8ca909a5092643f887d0376092456a8b11181909263418bba83ef47c4187414d900a053412441af803242820d4c1e70dba1f4c9ae418187261b3a0b1c0191b1d039e012867c81831c0403dc21d013d006e08881a913862c3a00ccd370836006407385570036431c8a2401b87a6106c00c800b17f603041078ce917ae006c03d88630c9242a203dc77d00f62fd200dc41b003234dc1c18bff01ce2d940058bd707a60c942ab834501824194578820519d2006c43190a9005a23cc50980dd13662a148ac401b818200b469b841b070600645ff80e716ca419410288d3124e23cc4ab800b17f62f5c13d832f000e1ae41e983250aae0d141088af112ee463c06e89b322b206043768bf5262a2fb400d8163034e29c2073c0e704a60d220c2c6072471039e20d800b00322fec1c18bff12ee34dc67483d3064a218489681851f2e2f8c1db8373080616845a540bb8b2638fa00cc00b00960064060802d040a25dc67483d325522184161852f0176039c48d92350eb64022073c0c1005a33a495483d310c214bc1028019009602ec1c1832500b6182205dc38300162fdc4bb8d3707a62164192832f074a05fc32381851f2e2f7c1db836d117e07bc2018f5c80970064060820f00160e0c4bb8d3719d20f4c192832f255221843ba82c30a5e02ec1308647030a3e5c07383b724320db4087840303ee0c8412b8bcb035e0a24583804b173620ec10a8a410e0e24dc4d284751376481a130c0e7069102ee67492a907a6218429780c1005a081419280030176289430440bb801632f45e84019818200b40058383040a25dc69b8ce907a60c9400c8bf7168a000c954886106e61bd47cc849d058614bc46988ef231e249c49a8de1042a28e40fb8cb307763e6c0b1401980320ed405d8ce907a621840328253255214bc06082c3005a08144bb8d37064a2cf45e583731f3212746f088d304c223ba05dc01907060ed40328ce907a6218495487750182083c65f81af0e0e11d42ac83ed22e2016405d43ed80ca094c67492a907a6218429780c1058600b410289771a6e0c945d68b3909ba3e7c1b9849d1bc20fb44698261947224d44938cb3042a3e6c13045598c8250c226ecb3919d24aa41e988610a5e0304161802d0016081469b832506e63e6491a43b599d20e0c00c92a907a6218429780c1005a106c102832517be3e7c1da860887fb0e1426e43b5865e094c003401987060f4c19283b500322d1c69b84fd12250a06375862480f71e2452d401987060ed4140807b10b20cbc1d28b61117e0e1400c43b5850201ec69b8ce907a621641d2886101ce0ed47cb8348876b22fc197836d0032043a1a4c325040a03040168ce907a62184954852f0c11039e0608ce925520b0c1e988610a5e00b400582051a6e0dc47cb80e724690a0635c80c1005a002c1028d3719d20f4c19282812552218429782c3069217d41b88f97107a48d4690855886930e0c1a48b31035e2cf21a4c3d3064a1bd41a4428187060ed203dc6b9070601ec14083b584f62f4a140c38304f60a021a4c0c119d24aa416183d310c214bc01682051a6e0c941b986c480f7164c45f86b90182083c1c18ce907a601ec95488610eea18f47de8829063e15c480183b50e0e020c2478fc70b5a0a060608ce925520b0c1e988610a5e00b41028d37064a2cf41b986f50d8901ee2c988bf0182083c1c18d3707a62164192832f074a2d1c1a48bb501c613f41a28b6106da0c84144828110660164123884d06be2f4c6c1807a86930e0c060820f06920ed62c988bf076a3ef4383831f09263b848018082876b1e7c6ba8ee1200506060158649030223ba0a9c14f02a6185456b43498d1e2f4a15ac1ef03661b3a00cc32119c6116442681e71ba6006402c83188367164c7de88311f7e42146dc40c19a6e0c941e983490056002c102897719d24aa4430852f031e03044699235124e26cc3ad87b281cf33a4954838312ee0c944d9805b0eb6246a060cd37064a0f4c1a48ce910c2063c95489c708360e0c4bb82b9211e0eec0d980c101ce2a2c0b1892512de0ad41da8bfe856b34dc19283d3069233a4430818f12ee4aa415c83bb0182423c0d980e702c60584545877f056a271c1b6841b040a0cbc1b8810f07fa432459e43fd8806168432085b9080621645f18bdb15b230cc7d4865f1e22331ca1040e79a6e0c941e9834912ee33a495482b90776030484781b310c2063c4e380e706e6411212bc8bf13b1039e69b832507a60d244bb8ce925520ae41dd80c1211e21840c789c708360e0c5ff8bb504ae039c483896d076b016c1bd425787060c944bb8d3707a6271c1b6836f04ae2d8215acce90836002c5e883a5065e3e74954877514b608747a74257813e08741da930c8017002c2dc8ce907a6106c43092a90a5e46841028d37065e0ff412b802d056a094c1b880071f2e34fa15ac3fd04ae33a41e9886123423e444bb82b487fb0e0c8d5800b99d208141c1800b154a106c3fd8bb503d6253c4908a2517fe0f4c95489771a6e0c9400186db069203742f489b307fa0eda005cce90836))) (q (q (ReplayFast.packedGroup 6 0xbee042808700be022402e8061007e239c05880ad03b62c946d8883d148233fc13582ab0e1e08b451c8cf7080621ec9768b0d070e3abc1b442ab807e076c5928db104ce20f452089a51a6619dc15585d71f622c5417d8af5067f22fc25f8eea85f70214043805f01120174030803f11ce076c5928db104ce0494594883d148230fc15582771a6602c40568cff04d608c45218d2707661fec55880af14da08f409b80bf0bb2230c459893314221e1410b833f1f590aae6d881db164a20f451c8cb310fe100c05880ad148233fc135822d161a4bb457a80b1015a076c592883d148233fc135822d1486349c0578af3026d099e6d88085010e017c044805d00c200fc47381db164a2c843da8e1d21e104960ed8b25136a049457e83f7015a076c5929109041e02bc1a88357070203541a44125916a36c41298125162a404c58085a3162104960928b1084c70df42758da30d3a07bc8b441db807e35845884131824e2c42067ce1b188a081c12880a705f6107a01fc0cf041e00fc05880ad016604c458281db164a1cb41318b21030e102c133822d0e4a125c51390f084c7076c592809918ee2ca457e84b3071e076c59284b3019e083c2ac8c7715fa04c4155826289670db41f6c8bb24f5098e2ac8c7715fa0264594872d160a094c05880ad015e098c11683151a8a17a42fc860513da2c2457a891923ed0aae5968099165225143a883ec83b7033c10783b306e20aaa098c131019e1cbc392820703b512be3b4822a881728a48784131819e083c12984b30262102c25e8b251076290467f84ae897b156403c440b88161dd40988b210966033c10780b1016612bc4648a21101912be05880ad2212099c1b6822d09b904c625a8b0d095e1cbc067825302622c94881809918ee2c54594839b161212f4391906f040e1bf426b901f045512f632087ab0fae2194596439b8e5e30c44d0880f081504c6067813105572bf411081db9e9e2c42098c4b5161a125c067820f016202b41b89029148228e467f8cb319ee098c2f0822d020639146cd87ab165a309c43f40cf80be0224030808700ba021401f8a3702622c940678afd06e20aac594839b16421cac858870302622c940678afd06e2322423a877500be0224030808700ba021401f8a3702622c940678afd06e20aac594839b164202c40568cff134a09ac11684bd160a3cd441e8a3b040a2c04674885f079a2c440ed93531e9d12f605680b309a90e6e05880b30eee12f2155c0cf15fa04c45928371016202b405982ab23922c843978b05107a29045118cff134a09ac11684d311fe125c23a87050eea485440342ab8556472459042ab86e2159a098c13105562ca2098c0cf15fa02b4057813109da17d458a839b0bfa1ccc45d8857210e2bd458480e30c8204e448f885c8bfb00fc05880b31642061c4048a1f040a0fb61f68b0087372bf42fa8b15007e2c341cd87330e7217f4582439b961a2bf42fa8b15007e04c41cd8b090e06124458288150bfb017c0448061010e01740428a3716424f346d845f5807e04c427680b101660e3c59081871012288478f872d0e063c04308847515ea37ec58444ed807e0db41b78af51af22c342fa84ed162917d61cd8b0920da4a8c55b9125148e2cb45828f8d16410e6e3208e831df10e3e39980ad015e3c041c78af51612038c09c8917040a2c0400a8b1082631dd480b40cf819e2c9470380cf164a00fc098839b18ee2c821cdc7fb030e43c2098c39b15ea03540678b25015a02bc5108919027204c41b6810306a2335c219927a8737033c592839b0e5a404211ec3751a8602b405783750271033e11e8b29019e035402f808900c2021c02e8085007e28dc05680af0bea40441b6883f0ace290c5908d2718c204e40788af48beb02c4059872b16421ddc30c4349907e34ac57a423d8452033c06a80ad015e20ec5218d2702722bd41fb8f4884530db470440cf819e29fc59440cf9c622bd41ba803f107e28ec674805f01120184043805d010a28dc1ab83cd1f5a3e443ba90b1164100fe1a48b2904a608a411e803f164a20ec5208a2316223d3c58980b101661eac3e7880b164100fe05880b3072a033c63b8cd310a62c842f489ed13de268c511880d0eea00fc3dc847511fd17a658a8b2d28463be433d85fd1619159e05880b3076620f41078a410e02288c7a3455990f236c22abc22d161513766718362897b184c41e423d847a08a4380802516210fb64e28b10876b1e243b3423d84a629a457e8229047a0ed41468b20876b2bf41298a69047a083c1a48b29045202c405983b5164a1ee483787750e4632ec3d587e5110a202450f8ce90706217c58083cd1f1d08f610786fd0ece0ed459282531622005c3b885a7047a4e7a1a4c22926822afc10788b1164a0d2457e83b586e20ece41e83b322110d264348b1085574efc5884289962a20ec52189f11df209ee3208ad2845309ec3958b210e5a2c9405880ad04522bf41b888411482288c67f826b045a485487842298e5a1cbc582872b05121cb4592837504522bd2144cb21164a02c405680b3108229045118cff134a442426a820f08ea3d1c382422984f60db44668f27061e1c74126824f0512026c1aa835304520f8493082ab0a0e1dba187c729259a0d9a144c71d049a093c075809b0a221daa13dc72f160a1cb459284970e3e) (ReplayFast.packedGroup 6 0x27a4525808b14ce0104576864110023e240f091d510c21b0c29291b081670494568867b0082176c1d58a5f13d222ec4588ae515da19047c48e1f0ffa4752057c0b715ba00ec2778ac8807702bc01d8ab9016e2b7439683a107da3c045728ad90b0602dc56e872d159a0494568907f0eba2bb4578864111c100ee2628125016e2b7408f803b06da416c93d88bd0c3900ee262811f159a049456880b715ba1cb401d8ac1072a334c01ec61d20b500ee01d803d01c604d40598914840b13ec9304131844e4aac3a1822707ea318205bc0b721b104962d68ad4816f02dc56a40e7a2e2089479b40bb8676218205bc0b715d200f40208e48816f1c246b040b399ee264a057c5a715a902b62ed8bba80a744fc5b8404385520a840b881670a16020a014c03f00521c34029403f9622169c01f804302622c9201fc03f15f2010c592838d0e7622f40218b25007e2be40578b0d1b622c5405684031a7902be01f8af90086179c59240ad815e02cc1338d511ab502261f38e74810f28ec51c8ce91966217c6ef887e810b1994645405f8642017a030c7a11995017e1ce8b0280970274041404380962c340218b1504ce039a021c0bb15fa010c01f8af9015a02bc0308af500be21045218d270272038c7f38b0880bf012c586803f15f2010c02f406180962c34021803f15f2017402fcb0500be2c64601849704c1017e02184a104c101760f783850c2a1d2476b80551f6a4dfc08985b50106067c0d080b7013616447fa91cc809700fc57c838501762bf402180ad015e012c594805d107e2c045218d5f0066349c08190208097012c1118b1480bb010c1028ccc80970214043805f01120174030803f15f20e1462b88e7149e2ca4025803f15f202ec57e8043015a02bc1b28f1102062bd409b8d2714863782025c0bb15fa010c01f8af90806103420c8ce316022cb40258cb914ba2c845418743064222fc7de8789163903ae00c8ccc817700fc57c837f024a02ec58a8227255646940c483cd16122ca432080ea824b010c57a80af015a00fc0928af884cf19ec6d84125a416035469640c986fe0322058c2270311010e0218b21107636c45208a23134a0494878404380862c540588b290447039c33b8ebb165a19ec19e40b181622bf41b98af500862c541b68559165a099c33d8223161a2c24019864116020f4c0754267808632ba073c0af0166039a111c67b230103ae05780b3235a2182058c559007e2be41b68043016203ac5948b1504f6010c1338b1481d70c846ce83f7116a366422d841725a902c65968043162a00fc57c832106da03ac594818907ee3d9c45a8d99044631fc671910b0b1e02c2075c03f15f20e5c075883b0806290464792c5134a3baa133ce711df103ae05780b3107628e45218cb313e2356c3648b0d0c82169458440b1907200fc57c868b1065010e1b680b1016603ac57a837315fa010c1338b211f2a202a133c043007e2be445f82d3165a20ec11ec8bf064228e4659887f0806330c0edc7431a5d010e01f8af9047a2c843d58043160a076c59680ad0112021c042806100ba02cc02f883b1482269447f84d308ea125c63288e70f7e285c58e423d807e2be43d581db165a236c09241db91561064616893c81d700fc57c81ef01d62c8441d8a411446269487887ab024a2cb44558419230a24f2092c7ab007e2be405680b30f6a2c6412387291a76125c39e911e81d70db441c803f15f20c8445f85a119c61a2c15a40bb807e2be446c88390176049430a80eb0e7a1fcc58840eb80aa1794075846d08e213d2092c03f15f20494783412fa55a086c04f4125807e2be439883a3107502ee01f920b15f100fe05d8b0d03b62c946d880af016600fc58a867b01cf39c4363403f810a021c02f808900ba018401f88e70166076c59280ad1b6202ec5868125146e0a04582883b03b62c94073837515ea36c4042808700be022402e8061007e239c5208a39144632cc0978f65164208a633b84da824b076c59280e706ea2bd401f80bb200a2ca441d8a41134a3bac30a81ef144604bc59092390c7a22fc51d8ce906da04942018e4f08a904be6d88085010e017c044805d00c200fc47380b101661ed440541259b620214043805f01120174030803f11ce04944368b20824b02ec0ed8b2501ce0dd457a8db1007e22fc41d8a41147226946598eeb110219dc25f40bb83b62c94073837515ea0dc457e836d1b620214043805f01120174030803f11ce094c95c8c8f198a05f4201820704522ca441d8a391966220443f86770f6a0a2459085ff0175039e17d8af503b62c941d9820f024a08f406a8d251b620214043805f01120174030803f11ce076c592883d14820aac17d8af5162208f44d28eeb0f7e2c7457e80e301ce2c22092cdb1010a021c02f808900ba018401f88e705561efc58e87ab016202b40ed8b2504ce0494594883d148233fc135822d025e0df457e81af0f122c042068fd718521dac96f836b02320a9c288809a825f0bec57a80b1015a076c5928267024a2ca441e8a4119fe09ac1168a431a4e0ecc10780af1c0a2c040d78afd06c60d9c081812f01aa10b217dc0b1015a076c5928267024a2ca441e8a4119fe09ac116838705f62c3495c803315fa06bc58042fb9b62076c5928267007e20f451c8cb305f6220433b8a41134a175c33d833f1629)) (q (ReplayFast.packedGroup 6 0xb5c5d58051072a0e0c7368b9911762f442c180c711621a445ea8a9116ae2b5c26886130766102c5288a5314aa26b478f8a2313e21b2423d8e5703a60cfc0ec8e7f167911ee51185830f0211ec23e85312112140a268d02f1d3247ca21cc2d7013222f45e58051072a0e0c7368b9911621a4445d8bd1114a006c3db905b20b22f321c1c099116222f416b869117aa229400d88bb1ff60d3c03c87452156089c1e692611d0e3f340c3434f8132229445e8ffb11620b5c3488bab179622ec5e88bd517320664734872d18d501460638099116222f416b869117562f2c5ea88a500362dbc753872714a2292c4e68a5d1e3e01445dd8ffb1bc63d5463d8d1319f644c4175405185ae2eac04c88bd179622ec5e888b117aa0d3c49c85e70c022f3402885b0869f0264452852680a30d3c04c88b117aa031c45e82d70d222dbc7538a5112c6229400d832507a62eac45d80510e020024107889d15162cf21a7c099114a006c45d874703250b5e04c88bd179622ec452834f05ae1cb42d2819885af026445888bb114a22f41a78b9917962f445ea801b05ae17e45dd8383279a145c5e74383813222f45e588bb114a0d3c16b85f903323fec5b784390706460c06343838132229400d88b117aa0e0c52e847391be21f221cc099117a2f2c45d88a5069e0b5c2fc8199062a172483742d7813222f45e588b1117622941a78b9917a22f5400d893910a60e5421c844503260a8c5e793cd23e90a8e7b1809e841b0b5c37f84f9041a37043d4420d8dfe13e427a87931a1d02d621686fc813302d427080990546083420c87e681331cfc5e684d1173202d41068bcb179e06d464d809908e5138639f8bcd09a22e6405a820d179613845e781b51d76326c239cbd117aa3b543bb8bab08e617e45dd44d189a202d63ff884d10720e2442a80b50c2d21363fd873f1796326c4d787b70e8a066239fc8391099185e30b884d1799185e5cc8bd319e6185c42b8cdb1a7241541ca81510e1227f49288e5101a5185e00d83a1212221444278bbb0c2e1cfc7fd8ec917a1215e5b78b9917a633cc5ab801b167a38f41b7804d10ae2eec25081b507122f443da88651c0a357c1168103140e1c5a432c1930035215e5e987b71935213681f8bd28133083404c84191d76326c60b90e50d5617b41818ed28d5f029c05186ae87ff06841ff8352902b40c41f6480795561c023fec239092602823f2cccb22951f1610381ca8f6701bc4ca479f823249423c3c4911e791e164d5833e8ee70da450987868ce30b842fa40e78e9219c467c80e68ecf0094543475d913e10646d18ea30bdf17bc7a0475b88463c5461e475981ea4ac404f42db90ea0b6c79b47518baa3cdc99a809e8df3027c2d28143849a1be203ac07d028601d21bfc37f1e0d1b3e56d934c885310a451f4553a346027a15bd0990e0909566bf87db1ae6026a002c00503231bac3da825510fa297c52e8a0114161c442a98c4e800b362c71a89710d9e4ebc0dd83ed194a0e8c4d8840b0f6a313c3f7800514a2294c5008d21144636dc41e880503fa096411b400590be21740c882b70a420d2400284fe8d9f1bac3da875114c243dc8f882e90d9e0ac23a8c7b5144630fc40282e11b6d1d363da8a411472288c659873ba3e22012387c1870e1d1ce63d588a127a91cce053838519c631ca38dc19109ad1c3e7928bf08e1b0cf444046fd8efe1df419f46db999250f2367cc53143d1b16110896080d327b403446b7979a37745cc468b885a0cfa0a6c3b3067d00fe8898452807700ec01f814c8cfb00fc3ac423b807e08ea33cc03f2469193601f90008aa300ec2a8428f807600fc14740d1807e0342321c03b007e439a252c03b007e1292094c03b007e04a2312c03b007e25220ebc03b03ad052e01f803b0295184e01d803f1f65184601f803b22b1060e01f803b0305003601d803f0019182601f864c815300ec01f80a88bfb00ec01f927683d700fc0f542eb807e0baa008c03b002117d601f8c228bd300ec84543dd807e0f722f2c03f007623420bcc03f007605e21d4c03f00760ea22ecc03f0076371a2d9c03b007e222a2d1c03b007e46f22c8c03f1ed1163e01f89048acf00ec3214559807e4772292c03f14dd144601d803f206d142e01f803b22b513be01d90d489db00ec01f90ea89d700ec01f8fa889bb00fc01d902a89af00fc8c744d5807600fc4c344d38076279225fc03b1fdd0de601d8378897b00ec46744b38076231a238c03b119510b601d88c2881700ec01f8c0c87db00ec01f88fa876700fc01d88f6874700ec01f88d4871f00ec01f88f0812b00ec01f8094871b00fc4694369807e23ca037c03f00dd0d5e01f88ee869300fc612433f807e37ca19ec03b20190bee01f8a0285e700fc01d88ec856b1eac67e42ab8942340a144c5710d6d0a0630a8fce83970d9c0e5836284f71dcc2b4908c816f22a471180b684cf0bcc64a4069807631ec782806884c738d45e742619a662f5a111cd49176d04960f78d10816f367c04d40b3870a315a057c7db2565022e547910a807700ec57481250cf10106455826305a100ee092803b19ee1d3201dc0b715ba00ec564873918a216cc56c80b715ba00ec564873915e20104560839519b62adc0598acc80832b6405b8add00762b2439c80af18d200fc56689bf024a2b448658af10cf6) (q (ReplayFast.packedGroup 6 0x1a6690840f00d103de3ba8ff71f5a03dc807437993da294452f8f050d82217443083790a52164232ecc5f1b45189e6ba88f48c2f221c93c836a896b388c78e809b0d5620da1e3ca91175619241a4410d821a482a19ac8dd100508ee5d5864b0c9233a454889b30476217a014c05117a62eac0718cbf0b8211d41b98d370b7e192c32481e100322e145058ce9065e2a448d08de106922904521892b187e349c19a8e6b0696187441a83cd10b611e422f846117320f1c0149150878f103408f82530c2e2f3439790710e0638a47a08a69096a080c1e3461790b21a443888c4f0f6a2f3c2158bd6866b01445e98bab1bc2290461f80e3197e16fc5488ce906e6170423a88590d22083c30b847908be43d42318b99066a3e447d68bcf0eea10ac3838bd70e5e3ba45e6461781c632fc2df864b0c9233a41b98d3723420d5c4c88935069224ac19f8617068a12740fc842c8c2f37845218d2701c632fc2df864b0c9207842e08335136607ec23f8617042918761b980e31cd6035c1a58327085a0f6419f46139756038c0288bd306e634dc65f85bf0b8211e432581e11e062a44309883503f60d141ec834906ae378449589351486085469386179b521af452b46139756192c65f81e11a6e33a40288bd306e62a444d981f9066a0ca4216860910bd18165d5864b15221bf2300c783254a217a2fcc3752179179e0f7838107c2103422a88bf058d174651d800b16dd17263f486aa8b63229c18d88131279162e6e985a10c4115f618f8ede8ac702544ae45278b36181c57b869d1bb61b9c18f81e70ac6026a27ac7410922181c2cd8fe71cb110fe0768fff0135103e52189f1147232cc42543a186fa16642c98ce319850e6621f8a9287130c84708435f88a2207c22a435b917e1d0c190862724a50ad65ad8f6516b90076322801c853f2dd40718b4283cb0e5445e927b09a106d639684d0830f0684374414983ca044c0ab402580a216e43d8829f004904263d9847e804b00942dc8d4d00a100962dc802509a101e653189f11cd22e5c2a88b68804b042427a85b91386009403c872d062a0d6c1af8d5f1a3d009639685b9138601e42dc8025003613d408486410292270c1c48363049a214c30e8007018e49a4137893f028a12dc16382b50e41042601286410212297c52e8f1f19d221841e68c3b27a5042627a85270292006c4408403188a09347a78050802b005409340fb94d20f1a012c02501f616e414f8079108a149a07dc40f004b042407d83a1173616e414f81b500362ef40a4818717ba3b240288bd9002b00540128767273e1ee2084c0fb074204240c3c8bb21a504260da8bbd053e006c2dc814917b62e6c54a8bdd030e1ddc71a805114be297453080151e3e0eac6748a23018e3d1478189db0bbe266c0f591e913ba0e641ab86f316b211c4084803a836b03ec30283a10b72416c26840fb80a206d407d8b708a6331dc26841b5836a36ac2dc801b0a4e014400a80c70012179c84d45278b72134228fc3d709b9145e0bd93bf00a1140e00a805089eb16b4028417182e20f12274cc7b08150e9e1d384d089c332641d98c9688f7161403789bc82f701442d381270e5a3ca4093872d08f605ec5bd90ef1e9d05ee23d8ceb024e174414f8015018e1cb4600817b00111346093805088f70a7c23d8485871206d44228ab700f111ee1c48d63227111de1038250889f11dc22a42df97fa2fc45fb8be90dd61eb427442cf8f3a27520a4c3a7053e3fec167805305be0522167c3a7053e3fec0a489c3053e006c1d38ffb002a031c00483a7059e21e46b38ffa8873288452882b123863ae47c882bd0e350e9e2d38050873f065c01042db81ba039434542cf80360a7e00b80508223113c5e84003a36e169c5e9800307ce0b3c2be8ced107628e465981111e6e0a8414f905310fe100c1e1429f99da46dc7f982cf00060f9c2d3883b02223cdc5e882a110ce29045118b99179a160c3da880b06120b6c14f82250ea50446676857d000620ec5208a230b4e3e2c94487750a3d000e67685a717a233b48db857d02220b3c2d3800285770aec0fb400397962e645e68bd316de2cf45c285830f6a37841b980031a66290451c8cb90d0219fc5118cb3080a0ecc15f880b12b207da1c5cb3d170a0dcc6fe42cf9f162f5c8db838a82233e2c2be8ced0b4a0e7c1678110873f2f0c8d48bdc859f1694167839f236e3a2488c829e873f3e2c2be91b71ff60e2e3f9829e859f15f48db8bd917d22e749958e730c7a01ea164c1b70c4901ee8db8ced053e44143a98ccb092601ec8c9428781e60a1a14fc79126821bfc249848b1996272c210910505923cda120c66f1e6e197414f8240850f0e7440d428582263f2a076c05507160e7c0418269090a0a1411f893f01d90a1614282cf050d0e7e246858b09f10d3e7fc85a5175508a608a8bbb0206238c5e9883b147233dc11485de85af014483c424b8f7a092a067c7bb081502668f9881480a3026445288b1117622f400d8bd517a22f2c16b8bab0d220144067839f1ec22dbc1a784c522763d6459e8bbb1ff6378c2a8887d070732fc4f58e14869f01440678f61074e0d3a067c099114a22ec16b8079069e01441c4840d0f6e416c1d383e1019d014604c8051070610e41ca8e6d0e8e227402c8a488873026445e8bcb114a006c21c86810cfe) (ReplayFast.packedGroup 6 0x217c43081390eea1afc86f90b2820f01445e9808b107e28ec674837d020e0d449a683cd091a1192083c11f020d06fe1be8ce308a207c40df81c681eb0df407a901906a2041e1be809f040e16940e540f586fa2d5c07a80570b4a49841f98ee1079a147459e822901aa041c04f802307c22e141be825f173212342ca8adf09f2112c0e5871f1c25097e28e81070d7216e4045805117a62a44725804d1476290c6748d270272074c0428bd123d237a40c584d6820f1ae42dc808b00a22f4c2fb860717762e64725804d1486349c09c8135020e097c6f4422986fa16941aa87c5013d03d61f98ee124c207bc07a860b1d2a17542468ad6811701445e9836d0332022c5d5822916ae0dd418bc759167908a60cc836d00a22f4c41d8a3b19d208a442f83cd044e0d42114c22917a206640458bab0eee1ff45e74229833209240458bab00a22f4c1148b3d06ea08e60988b56845307bc305808524c24cda086c8a705a5022e0cc836d00a22f4c045837516ae089c1a88131079a2f4441d8a3b197e33a47c8810d179e11d411c408b84920db459e822901162364142cad70c9d022e59e8199062e2e14197836d00a22f4c548808b04a60a141bb81310c92192c4b6883b17a20d2451d8ce923d1022e2dc8bbb04522e6412481ef03320c5c5c28a9100820b5c5eb8a3b147232fc6748cb319ee344c78189db19f610fc5e888bf0742022c1d983a3067e286c1ea886110be18f430286e50cee37743e6887c811701448038c7b179a19dc39582af059e022a114c19904920c5c5c2836d15220174919804117760b5c5eb8a3b147232fc6748cb319ee344c67d822917a210fe8f9837f876607aa114c1ef024a08a431e8c3b02a508f63d5823c862f09240cc8f6100a22f4c5ab83750bce2cf2143c3cd062d09260288bd304922d5c1ba8b3d179606641b68287079a0c5c3ac8baa862f19049424287833201445e9824916ae0dd459e836d10b20d4c99b80d51756180c6b682d6850b089c1a883cd250909260cc805117a609245d588590d22482c06a8d90849309245cc819900a22f2c5e9828517a220ec5208a2306fe1cc43fe8bcd1e5a2f3a142c13103310926064819986da01445e98b6f06e20dcc5ab8b3d0492156c5b781990e9203b63078287050a0c5c02a80ed0b52169427b882309850c5e307874f087d0a160f18284833301445e98317179601445e98b99107628ec51c801919662e140198bbb03322f443098bd71ff6356c9578f3b18f60b22309c40d1152357c7939266833300cc38487fb03321d2c04f455b849201445e98373167a0dc45ab836d0b4a2eec2ad8019170a10347a185a1179a2f443098b99094220ec90f8a4114722f3c61f8cb308562f5c59587b51d1221fc66a87170d0a1bbc17688148c2701445e9837116ae0dcc02e8b3c8c1b19dc34e8bd710fa220420185a117a21ed47848bcc849301445e98373167a0db412480330b972e1400c855b94760b5a124cbab0492156a18bcbcd2306172a124c05117a6363c1b6805117a60dc45ab8373167a2eec3068bd1152232fc674801913b6468409080bb170a0d242068f43179a20ec5208a39144630fc65986131f220c5c5eb87b504920174821925a8c2f0bb438b461383de0f3442d845514d622ac184895117ad02ee05d85be8c1b01445e985a1081a172e0b18b848ab72eac42c869100a22f4c6c4805117a62944430833b1b2112f63f68b3c896b2f5c45384b489530cbc1158321117e261476f8fbd0135119e0288d8517a50b0e25e892c842f108c3ee90ad0952072430b41f980a22f4c7d68a9105860da449b8679042e07e43798c0684772eac107805117a608ec71e8b3d078e28ec65f80290b822f4423a86131f5a2e643ba87410e0d0f1e028919e847701445e9811f107e2eac325864900a22f4c5488a3b147232fc67b8fad0b960b0c2e083c706720374487823b180e1844233855b0bb5172e3258649147233dc51d8d370b7216ec1a2832706523eb416183c7067e243c216845f244e156e8cd81b9021513660288bd3147633a45128cbf14722a442de80970b7e0d5c19b898b21ea1bbc2384429947233dc5208a230ab638b47988e5c84e71fec00b8b8508261a5c4558c1b1fba224434d869d05fe09cc61682d087930f2400b8bcb07bf293c5ea43c997c6293c600439b871a19e44bf8e8b07bd083641f8a391a26025c0a641c1873a03a40a7413d882a115a07ccfe709223fa4397870309b230747218f3f14d2169c04f8d710eea1a2c07c879b118a0e6c6cd8dbf101e204440981c1027a13e41c38056827b0db4303800719c63b7c35e8b9081f31a2c1b680f90e5e3f9c2488fe90e06136460e8f3f14d216942d3809f1ae21dd409e8057041a18343038ce306d6047405183c90f221d743fa43c98d7a2f52106c4911fd21cbc3a885d51dc2083209ec3870d1503e67f384911fd21cbc38184d9183a390c79f8d710b961b2407c80f3027a3fdc2148da481f31cbc6b88fe709223fa438184d9183a390c2e586c90d16173c39284971e7e29a42d285a7013e015c07c91b309f2067c1e48aeb228e2a6c3f0805106da4e6c671922b1af60daa364c4911aea20440798e588d7b2f4c41f8fad14760f3467483c315951a2e39786b1161519be2018417082a21fc3d5911089b3124426c4591948627c42078e770c49)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3645208a23026e02845278bd501ea03642e88b85033228ec67480610246217c1e681b1154e081629f8f0c836315d40508b6f149e2f5407a80d91482288c03085d1170a0664091880d061228ec674885f079a3f5c03f83f114d6027459e85a9005106660288bd317ae022c2ba8bcd0f6a39743ba8777179e1dac3b6855f0a660a8428d91130106026c0b392da826f2f3c6be8f2a82471fec3ba876b0abe14cc23585dd0b3d03d65278bd501422dbc45580d91476106c2128b8481b3022c1e3406180a22f4c0508b6f01b20db40cc837106e62f545ab8b3d116e105467181ef00c22f4409180f50aea163466587e508b61dd41848618824722dc333866d152619ac1fc867281eb01445e981ef0dca362c3064061916e0c842c9935d00c20e2206cc0a116de01445e9813717aa048c07a8bd10b260a6406c40f5826e03d2091c13702462f4407ac3c717aa02842e880f4824701445e9813717aa048c050935d0eea0c5a09bc41917ae048c201805117a622dc0d8820517a24d7441883990f1631fc5e790030cee04dc4208b5714721cdc6599379179908160d8841917ae100c0288bd3053601445e98501116e081214dc8b70806332c218866b0dca19dc68b41b188322f5c2018ce3116e01445e985930b1a2f4466582d2824701445e980a116de10f417b842f024606c4209841d170a026c2c98bd10536002c5ea41b197ae048c1a08bd105ee100c0d8434185ee02845b7805117a60c842c9882710422d5c04d8df508222f540d78b84862f20f451d8ce9081a2b2a14dc873053621c2169c83d1472081665990f713f62f3a091c3df02462f440508b6f00a22f4c1028413170a002e0058ccc840b048c5e882f708062f5c0d8c20503610a065c285d1107d08160288bd3197222845e641b180a22f4c41e8a39196621fc5638d7c82470bdc201832116ae048c33b869d17ae04de0288bd301422dbc68a902882470c845ab843b086a10f40288bd301422dbc37386e50db22f548148a3b003203d62068b8481b303ac5c240a181422f4445f80d905a62f5a06cc0a117a222fc1ef808b00a22f4c1d0883d147628e46748cb301b20c840d8935d106203d439b823d06822f3420181ed15061e345e740d980a22f4c1ef808b107a290c6938a3919ee32cc5208c3f134a33fc51d8ce9197e02845e883a10d722d5c083804117562cf402b8317179a03645dd92731a26276c1aa8b990e8204dc0918d9308ea13cc146827d179d048e06a812324aa392493084970b6a123c1404137826e0ecc49481dd02720354102925486ab013425080a9815204de3e5852310fd03661ef810706fa01040a88317179a2eac59e8b5700a22f4c045883d1486349c51c8cb30d722a441aa879f17323a04928845d009a083c0818ca712d216ac09b823101b201dc16181dc862f0f7c0208b3d16ae01445e9808b107a28e4659837d01422f443959011041e0c5c5cc8557256d0c5e1be866f09f6330a11ec3210722114a0d8c391047903d61e6926110be16643ba935c814302845c2840d004102860288bd307be0ddc5eb808b062e2f3441e8a431a4e28e4659843910fe22043d580a10d0a2eec1aa8b9901ea4b146478b57167a01340d840f5a586365a050c7fb06ee2f5c1ef805117a60c5c5e68439011620f451c8cb310fe35f43d591f308ca0e9451d8ce90d722a4421f86431756175c07a92c5162e3c3c6aa80a1025e105c283811d01023aac3b744658116321c52f8d21078d10e61be805117a6022c5488403080e4b140de8cd7020e20f45d58a3b147233a4659843f0a922cac04d811b17750c5e1ef837717ae01445e9808b0d722a4441e8cb90f6a28ec51c8d211a6633a465981bb06fa11945c28405062e10fc5d580f501921ff45cc8439179d0c5e045805117a620f451c8cb3148230fc341831688cb0f7c1f08f6124aa179c08380cd25b50eb6455853b196a3f743f5809a86ef0f7c2158bcf0eee22ac0288bd301160df420c91b522fe114a1aad2330b4a08a218bc08b00a22f4c65c87b50806101c43e83630bca0bf611689f884bf041c114d07d06fa05420fcc05117a6022c41f8d2110b22a445e5869106f1008666b83eb00423042020c05117a6022c0838bab107e28ec65f81f904be07e41148ad700a22f4c0458107175620fc51c8cf7196628ec674837d10b22a4431e869103de01042f3864f17ae2e145dd8d1319f610fc5e888bf07420abc517845483f301445e9808b020e2eac41f8a3b197e08a45cc8f0316ae2b5c51c8cf71966290467f8ce9065e2a441e683e1050e217c5c28861179618f432580410c9e2f5c5dd8d1319f610fc5e881f907420abc55d8677041a0e8c43e8ddd0efe0eb2114c05117a6022c41f8a3b19d208a4727805117a6022c0838bab107e28ec65f822904bf0bf42df422980a22f4c0458107175620fc51c8cf7196628ec6748859152218f434880410bce48cc0928bd7170a2eec5e88d1319f610fa083c37d062e0df47f586cf00a22f4c04580f517962d5c0838b99009a08a41078ca7045a287412f8bd7107e290467f8fe505c228e4659811f06fa2a4428e83551bd218f4249811f0c4603542d5435586120cbc1e682bd037e0f741a485491f36102a12fc83f1486349c0c68714845301340288bd3011620fc5218d271482269451d8ce906fa0d441aa83cd01aa) (ReplayFast.packedGroup 6 0x2dbc0308bd1147633a4430804b01160b6487484d906832f343f18335870e09ba18bc0810c163b8418b86e0847704dc1308bd5024600a40f780a100c22f443bb8bcf05021e043c186b9152218f411d85b90c16135c37085a902fe0a8c18bc533249e027a151ca33084108ee09b826117aa048c01481ef0142012c0308bd101161ddc5e787ab05020b641d287831756192c1698a3b148228e45118cb319ee21fc43e81bb062e0a8c88984510612430c11d431784c22f540918137070e00a2151c06117a22eac32580a10096022c3bb8bcf0f560a0416c8a3b147232cc67b887f10fa06ec025806117a21e0c0508777179e0a041d2887904761594299826f1b9900a60288bd301422dbc0308bd101160a043c087830d722a4459e82a3079a444c18b80290b72124c26b8705041e31c45514317811601446f48bd285ef022c0288bd3175638f46a442a380a22f4c0508b6f009601845e8808b0eee2f3c14082d9167a0a8c014cde1005228ea16cc05117a6100c14c8cb90fc62f32169c26101b22f52140c08b17a201441408bd284c304dc45b886f116e04dc54983f910e1076e12387d4826f01445e9883b0eea048c5ea813703da33e209bc77502462f5445b806117a2012c3d58a411472288c6598335116e01845e8866d15261e5c16c8bcf080643da091c06117a2012c3d580a116de022c0288bd31d1620f451d8a41147233a45118cb32342217c1ed813680c3012c030881103b62f54091863d04c20a6e8018d7484c3012c33b826117ae1f7c34e4261809601840ed8bd501161eac0288d3317a5076e4088813117e1e8463f8ccb0cda07b422b86e5030b0c140e785710135048e04580610eea01447458bd280c3048c31e80611732166c45f80a116de076c0c28ee1063e3b120edc05117a602845b780611732374c5ab83710b36012c3d584db0c2a251c33b8260830b2eac0288bd31bb22cf2091c05117a602845b780611732374c5ab8371107a076c5e680611732166c45f915f02462f546e98b57009602845b78a3b00322e14169829b0a4e061492181e705110a6e59e80a116de38f414d42d380a22f4c0508b6f00c22e646e98b5706e2166c45f804b0f5617ec25a8d350dbd0a6e0288bd31756290c6938a3919ee290461f8a3b1a6e02845b7837100961eac5488bbb04ee35246f786490c960414308861c83b701445e980a116de01845cc8dd316ae0dc42cd88bf00961eac3eb87db17ae079c69a86e4824701445e980a116de01845cc8dd316ae0dc42cd88bf024621dc8af83cd07ce2cf46768b8517560c9463884fc824718f43338a9317560fe418f80a116de01445e98dd914562cf2030c06107bd03ee19081da80c301845e788bf00961eac0288bd301422dbc35c8a91011603ec5e687d70e5629c45eb81a703ce34cc41e86771476290c67480191a4e20945c2841110321b94419863d06420c7c745886116ae3b843be83cd07b62eac1a48455125607748fb8387167903ee045805117a620f4375808b00961eac0288bd301422dbc35c8a3b148228e400c8c3f19662e1467893450e222eec24f84b51a6621fc0dd80db85da1792030c8bf0ff6012c3d5805117a602845b78a910eaa40143e887d317aa2f5c0f3808b107a34cc51d867719d200645c2841110321b9431e8861079a0f6c1ec839b08ae3d8c28e8817063e12a4380404b81422dbc030804b17a2293c5ea80db01f62f3c3c480d9147600640918b8481f7293c5ea80fb01b106662cd8741105103ee0cc80fb179a01840258bd101b60d6c5ab8a4f17aa22fc0508b6f1476290451c8019187e32cc5c281b117ae225449e8af70daa26120d8c7c30dd61f245418f650376189207dc06100962f4406d835b16ae293c5ea88bf01422dbc0288bd30e5629c4414882b0b320c7c04181af170a059c07d90b0833301445e98a4f17aa01840258bd1117e036c6ba81ed08ae16c45eb881d10420c6c3ba875506b62d5c04580a116de20f40d78e8b14722e1431e8cb30dca19dc7b28bcd07863b8c7d1809b1eee15b2091cf6307864b6c021876a81b7293c5ea804b17a202845b780db0b32444c2e540db879a036c3ba8a4f17aa022c0288fad17a503d60f78b3c81b70f340258bd1149e2f5404588bf00a22f4c414882f088e0c6c41e8de9147218f467b86e50cee1a545dd87410e561ada025c3df00c202845b7812301b62f5c06c8a3b0ba233a45c28fd701ea468402540f5944a06c206dc42b0245012e09180f500c2028406c8a3b148228e42e88ce9144632cc67b8b851fae06643ba876b0eda0a6c11d8861079a0f14021c2a70542010c04d850701b6012a11dca910f020cfc4ef8981121a0d2469b808b01422dbc35c863d10b6135c2dc82d3012631ec33b8687005208ec59e83430fe24734193842d021612645cc42d38be2102a14dc2a70542069c04d850701b6012c1f8419999d2217c42e81370f6a2f340cc86490363027c5d54199879a1fec0508b6f0d722a4438d85b923060f0c1338a6b00522cf209bc05117a6022c548887d10fe3eec39d8198824701445e9808b0ff602845b78a91179e1ddc09180d91afa28ec5208a3919d2282c5118cb323423e4475c90f71c6a0f6c09b82e91f7606661a485671cb904de3b087630de214842aa878509fd048e0308bd71156224207ac7fb0aea293c5ea80f517ae)) (q (ReplayFast.packedGroup 6 0x22a474880b6832f051c0cb81c3849a41f20cbcbcd028e08b40cb8bd106fa00a40e182d7148230fc6db934517ae1eac4548eff0a321aaa0e1c05117a604546478c0908061bec5eb419782b630fc233414786fa28745eb8e7d19c6100c1b382d7147232cc43f87ab028e2f3c5418bcd09764bc20a3d2b901ee2f440888bd50472094c12f411187ee39d207bc37d143a2f5c73e8ce308064b7c3fd82d7147232cc87b887f179e044425d830e81472cf487b8403184e046c73e8b6f05ae28ec5208d37144603dc61f80a281ef01445e98b3d00522f2c87b84031cfa2dbc1b98e350d0245545488253070a38145c2838b23e60ecc4ac82bb100a202c3bd84be814700a45e5805117a638d4340915521ee2d5c1ba8843148233fc809862505ba47c417687c3013617e45e68f3f173102363cc8c55054e1aaa03dc04f0b9e171c2e68750809f227c650403780662f32005c0370832002a01cc08b00522f2c0288bd31a322eea01bc037081a002a01bc07b1709007e6768bd0801700e40278bcd00a22f4c00f808d170a002c5b782210b4a2eec0a38bd50146022c07b8bd1006e1c020a3c7910385028e0148bcb00a22f4c5ea808b01ee20fc3828a4108ea12444d28edb1731002e0288bd31f16051c5ea8bd10116002a046c01f009e008c7eb82a91ec634243f48f13032e4bec7fb82a309261c1410e847706d5007e027802300522f2c0288bd317ae01ec5c28fd71ec634243d58197003e3fdc15180a31d1e02040ed8fdb16de087423b8b5706e23ec496f8bba80f72f5c0468bd50ade01ec0e1c241044232c4249919280f72f5c0468bd5009e15bc1208029000e3f4403d408d80a22f4c0458ccd011601445e9804f179a00a45e58a9119d200645b78221107a28e46598f9b255e401c1d9855917a21e243828493269900e601c8f631a1207240cb801e807300e43d58677009e2f340f98029170a02345e881c31e2617245dd81c51f162f520e2c05117a600a45e58a91011620fc51d8a41147233a400c8c3f19ee15645b78277085a177c08284bc838715c474786b2811b00a43e891ba8073008c13d82091fae00e42b4876b011a3e2c3ba8b8500a22f4c5ea808b1f5a44f41e6934b16dd023601491ba8073008c13d820b054a013c5e68039039a0daa027c033009e100c0288bd300522f5c046883f147232cc67b84812106176c44184970f5638aa046c05117a600a41b6824d06ce12048418200809f3d04126810306c60db40288bd300521204841808c806700a40e1804f170a07143488033167a0e1c3588c78806700a40e181c50d22013c5c284230066047c2f7809e838b01445e9804f170a24045e881c516de00a401985f303862f54045883f148627c451d8ce9197e1abc33b8bcb1d7239a45e78b990fc209cc59e8de301f22eaa139cf272221013e0288bd30052070c5ea808b107e28ec0278b6f038b01440e18bd5011600cc2f98bbb0cee2f4c20c8cd7020602320e1c05117a600a401985f317962a440e28419113e19744488ecb19de069c0e181c9039a1eac5e78bd11a1a27d47a08b6f170a20fc51d8a411a6e288c13982470e3a2d5c832907109ca1dd467c817f09dd09ce0288bd300522f2c44f84190cba070c6868b6f107e290451181c913ea2e141928a3b217634dc44887ab039a069c5488273229a0e1c5ab8b3d0716419427787750ef221c41e6849d0a15071601985f300520db40e28b57048e09ce20c889f1da209260e6865c838b00a40288bd306ea2cf420c8ea2806700a401982491d762f52019cebb00a22f4c666802917aa00cc12381c5170a2f2c674804f16de10640838f6b25922eac5e78f7517a100ce0e28b8500a22f4c75d8a1d17aa00cc5b741c59c9a108c60d8c550fd6026c1398c7906d607142228c3c84e7315472687eb0136108c7b5824d132e07141398cd716dd09ce0288bd318aa1f5c5e8824716ae00a472687eb0136108c7b5824d132e07141b2836d1086069c5e787ab17962a4475d8bd50eee16ca130ce4f20fa09341548fc9083d08ee1138ecd0e621c042a1922c826f28e46598a41187e04da117c2832161076e1f481858926154a09bc7b51656128466a87170dde2052091c3b3122205e207ac2a71851028641586d31059018620f839f0795012e02890c4805301445e9804b0f5600a433b80f517ae061403088b717aa022c699406180c201445e980f517ae012c01485710cee1eac0508b6f024608bc14487f710fa297c690883d00a22f4c1b8837316ae076c59e4123824601445e980f517ae00a433b804b0f561a5417c939508b1048e0288bd301ea2f5c02580290cee1eac0508b6f03de2cf41b98d3281eb00a40308bd1009601445e980a116de1ae443c88ab111a1a7417c87e9179e03d44208a3b19d2048c22b86cd10e62f5400c827282470f347c883c881eb012c014869d05f2223445580a116de01445e9836d06e603d422c40298052139c5eb40338032022c66640298142012c030826117aa2f440918777179e0a0404582d9026e00a43c0823b05a6444c1a0808b00c22f440288bd300961eac65c8d331bd201840288bd301422dbc045883d148230fc0dd81ef00961eac548838700660b1c2c78bbb00ba0bb4821871685a708ec09b826117aa048c01481ef014201845e88777179e0a043c1831717560b4c0288bd30142) (ReplayFast.packedGroup 6 0x2f5c0188bcf009e011c0038b85006a01cc83e8bd11afa0934051404f80a22f4c0108003179a20fc51c8cb317ae00a4201887f0f5635f467184bb081a31944564041913e48f46ac8afe806319dc0018bcd005200c40278ffa806319dc0018bcd00422dbc014804f17ae00c45c2804100c9013e44f8efa8083091c7e48ce31e1100c60148bcb1ff20f9c206808c8007000c206803117aa013c0288bd300522f2c0208003074a1c240448bd11076290451c8c3f196603dc5e787ad268a04245eb8e3509be4abc34080b682130f9c44f889118361aac17f88732442151207bc03117aa013c00183e7011b3d8c83e408980622f540208003005201ce45a83e70a8a49fc039404f809e1034001404f805200c45ea8003009e02347fd8bbb011201445e9802917962f5c5e7933f18b6297c0818d211be20d92046c8b507ce104c4578891215a41744098f7e809f2eec0188bd500061c240148bcb00a22f4c41d8a391966013c5e7933f17ae227c20990af1835013e5e8803117aa000c1f3804f17ae227c642404f90f2013a020c0410119039e38987170dda129a046c03117aa000c6768bd1011a2f5c3da8bcf009e0b5c01a8a41147230fc659815b045a028a046c3e7113e104c039887125023cda027cbd7005201445e98ffb1d11000e0188bd50006227c027808d179e1e446428ccb0a6e150415b408d80a22f4c0108b6f170a01ee192801e800700c45ea802116de2e14192805117a600a4003800317321d240ef8bcf003f1bac8ba4003804201445e98029170a001c1298bd7000600c45ea8bcb098a023441d8bcf148228e48708a2319661d0c8038f9b255e2f4404a87b50b0625748a14003970a00c45ea8709004201ec00f8b9900062f3c046c05117a600a45e5883b147232cc5208c3f1476282c3758bd7000e2b0c3df8db711662a0c8038f9b04a613ac40a81fd093626b4701401f970a00c45ea805117a60084014808d0b4a013c5eb8ffb1d12007a046cf3701ce0fe43d39153000d00c60108b6f0b9602345d585a5006102de1768624815b002c3c4828d0916124c151809d05950186380882d064208aa01cc76b1bd620b2018c05117a600a40308bd1011a2eac01880d9147232cc0568b9917ae2f2c95783a501162eec01c8ffb1f623cec17882c8815b2f5c014874109220a342d28bcf1ff63d92018c06117a202dc45480291b7a00c460d8755042d023607b805117a600a45e5802116de022c41f8a3b197e1904674808d152221841ec80ac81ef01445e9808b00522f2c41f8a3b19d232fc3208a6510b901860288bd3005200845b7808b107a28ec65f8ce900c22eac42c8691011a2a4409091a1015b32fc4d985bf0dde1bb416d408d84f22182030c05117a6022c41e8a3919ee018404687ab0f6a2f5c1c28c2d18f2315483a8aaf0cee040c2ef8bba811b0184129808d00a22f4c0108b6f011600a441e8a41187e288c51d8ce9179602b408391a11f3e03da083c581231903de0058a9106ae17d417082350e261bb423885a9017902b60148bcb100a42fc3ba8b1f173102360288bd300422dbc0458029107a290461f8a23147633a45e58a91179e056c3d681db056246847cf867080c301445e9802116de022c014883d1482288c51d8a0b19d20e945e58a9116ae0234118823300c22f3c3d681db0eee1a9c3f78f9f06d20a5a030c08d045a1034384800b00c202b41b585a9023102b6206808b00522f2c0288bd317763ec45eb80ad06d609246d1408d80a22f4c045883d148230fc0ad8041179d0186206870900521eac3da8bd718aa224404680ad15f61aa41538060815b138c1288c791e5e0e1c3ad408d881a224462a8d5f06d61114128808d0d5d0106005809e804304445ea802100662f5c0208bd1015a041c12392c501ee100c01c40ad822200840198bd700822f440148bcb00a22f4c5ea808b107a28e46599155147633a469080ad179e0cbc5488bab0d22103c1bc843f1ff609845c24041804200cc5eb811117aa02b45e7832f005230cc083804103f208a47fd402180a22f4c0888bd5065e00a45e6814700422f5c7fd81f91d12041c0988bd08043051c5dd811117aa036451d8ce9179a02b45e78029179636f420c8c090042040c5c2912d23d204243fe810682132f5406c8a3919ee28ec6748cbf00522f2c0288bd315222eac40081211c923b0c22f8108828f04445ea80d9148627c451d8ce9015a2f3c0148bcb1522051c0cb8bd71b7a10646048c8f0042046c59e8b851e2644b48f48fe30cee1aac16e824303ae041c3484197979a06840cb8bd08343051c1be811117aa068420a8131020e010423b8e80834304445ea80291796051c1be805117a6323c09881071d0211dc5d580a705ea0a1c0df419782222f54045805117a600a45e58a91025232e45c28403004104460568bcf02222f440c4819701ee081c83e4197832e2f5c0148bcb17763fec16b8a39196633dc2ef8103134e335a0cbc02907ee02b45e78f8b2526227c2a281a11b3902b60568bd7032e2f546ce889f1299065e0568bd7143a08b40198bcd08320df40cb802901b2290461f934502b61eac5e881311dfe01044e840ad832e00a45e58ff917760b5c51c8cb319ee388499f887d17a22f343d5872b0e42125c05641db8c8a1df474541c58efe0f547d640b7915202dc83186aa816f))) (q (q (ReplayFast.packedGroup 6 0x547f841d7802a0aba0e7c0152781072600a939a836b0054a1c41a1802a445202dc01500b5065e00a861a832700545b0417b802a2f7a0bbc015154905ae00a861e82bf00545f8414d802a2fda0a3c0151181049e00a8bfc823300545d14111802a2f12084c0150c4103de00a8bb481b300545bc40c7802a2d1a056c0150ea5024600a8be8809f31ec175403d88da1c12012c0150d41006e3078786802b000c2d3804f0a6200f40278015036a267a00ac03d0c6a03640bd8025018e02b4452801b012213145d68ba9000600549e68bb0815b02b402740d9809e0e5479983f706b2152a01ec003024e16b4063804f072a0244262803c818f079402740ada4fa1342051c44f08b1013e05188a5074e013c06389c30971028e81f83a68123012c0488b95004a145a048c01700961214268408b8032297470f40738b5a000a030c031002f005c001405182ee000a027c5030097169c00140378a7a3132016c02b005a0d2a019c0c7171d00c600d8bfe80530d9c94892508043259c292400f9b6e08dc0fe800f1c05004e1c080131dee1a92005c32908e1000e0148bcb00a22f4c0108b6f00062f340188bd5011600cc41f8a3b148233a400c8a23170a002c5e7803717ae2964209889717a21eac3bb8e19009e2aca01bc03117aa002c5e7802116de01440148bd30116000c5e6883f147600645c28a39196621e401b8bd100961f1c63d887f1ff6100c39582550b5e046c7a0816a809700a45e5805100622f545e9808b00062f3441f8a3b19d200845b7800b1f3e2a445e7801d104a01bc4de836912ba0d5c6528879006e2f441a48019170a290c4f88a3919ee32cc5208cff0622012c0d380910d0201dc44086c7036e460c2c38b5703ea132439585e304aa2eea025c04b0cfe102a005c02116de00c45ea805100522f4c0458003179a00cc41f8a3b00322e1451c8cb319d22f2c54887551b922f5c7cf803700e6002c42f83d906d2286403080a30b1e1762051c003179a00cc0108b6f00622f54028802917a6022c41f8a3b00322e146e48bcb17ae028c3208a3919660d3c63d40618d02465c43e400b805200c40518691001600845b78bd500a22f4c0458003179a00cc41f8a3b00322e146e4803717a21f3c6fb87750ed61cac07c8deb00c1028e0018bcd006600845b7803117aa01445e9808b107e28ec00c8b851b9200dc5e887cf19d22174430877500870f343b5876d0552010c96d407380062f34019802116de00c45ea805100522f4c045883f147600645c28dc9006e2f443e78ce917961474322885d0eea1cac0af403780622f54028802917a6022c41f8a3b19d22f2c8b38003179a00a401b8ffb17962f5c340803117aa00845b7805117a6022c41f8a3b19d2468451c8cb322aa3e7c00c8b85148233fc5118a910692102c3de91f110fe0bb48c1803516ae2cf481785f90d762e6407c82f6806f00c45ea805100522f4c0458003179a20fc5e58bd7148627c451c8cb3006e01dc20789750d22013e07c8b98806f0144014803117aa2f4c045883f147232cc5eb8c7b00422dbc51d8ce923422f2c7cf8a4313e22a4401b84bf06921914360403780622f54028802917a6022c41f8a3919662f2c5eb915509d100ce0018bcd006e00cc5eb40419f461bfa01bc037039e00a40018bcd00422dbc43c86ad00822e140238064808300a443c86ad006200dc0d3867700a22f540018bcd17a600845b78bcb152201045e882d7147628e46748cb31f3e468443e8c7b22aa1eac20590db06922e643228e72808300a443c86ad006200dc0d3867717aa00845b78bcb152201045e780d9009728ec51c8ce919660bcc43e404180062f343958037039e072401087891a1202b43e790b90ed64e7c319862d0e0d00de01480370d6615c40208003179a12ec2a480a700622f5c33b805117aa022c5e98bcb15224444013844d1cca2e645e883c7045a1cc451e8e73147629040258d3316ae062c0d6864519d233fc1788601029901060148003009e2f3201bc003006d00c60018bcd008201cc5dd8031039e011c02080310392000c5e680731776028c0108029000e27d45c2403180062f3402080731776028c5eb803100a22f4c010802917961acc25d85711cca009c694873117a22e640c9883b1ce60f9c51c863d1966441413140a3a47a1aaa039c04100062f3401485d7009f00cc356404180062f340288bd300422dbc0208bd7009e2eec039837116ae362c0018bcd00522f2c6ad808d88063c22044cd5b18f633ec689862480e701445e98003179a20fc51c8cb3009e2eec0208bd7006201cc5e88e35179e02241f3840d13ea0f0c7b18043011a38cc3b5408d80a22f4c0398bd100062f34018804117ae20fc51c8cb31c6a1e445e74089996633dc0018bcd004200a45e5819310fa356c12387ab08061ca4758910c80e701445e98003179a20fc51c8cb3009e2eec0208bd7006224ec24b887d0f56009a027c02100062f34020802900e6001c5c2840d22fa29a48e4802900062f34010805117a601040188bd700e6001c5c2840d07ce013c41f8a3919662f4471a808d179d01ce00180b3179900c60018bcd005219dc0208ffb0062013e0108b6f00a22f4c1b6837106e62d5c46c8b3c806300c40018bcd005219dc0209082806301445e9802100062f3433b883f147232cc01480411ff6) (ReplayFast.packedGroup 6 0x444c0bf82c9041505fe2cc88bf03de0b2437240ab865e0f3467180a1005222fc3ba83a5064a391c4df895f02fe02ac06381ef070e27648b4831f0136100408985c303a102ae05584fd0e86064a0bfc5b9079a22fc66585990cd61b9436f81ef03fa031c27e8192814300a445f877506ee005c014812701421d04395809105a200c40bf811902be1bac33b904b02210d6e16b82d30135028601488bf02be1dd41e58091081e338c21087ab0f7e0284018831b06b510863ba8029117e103c671815f024e0f2c04886eb05ae026c18d82571066166c1d086cb023203641058033003227fc66a82d10221103e2c9857110510f2e16b8a70853b091c886420b80521dd4206820b25b60f0c0b783cb01060a7410443cb881a082c1e192db078a22fc040859905fe0ab404d8f7705a60dac36f85eb0405082e00b840d2226082c1e5840f00e6080a207c599117e0d941b584410886107c20786e481f722fc07d441f86360c0c417441da226166420688bf1c0a0dac2218c8b0bda1b9220dc72b14e1103e2cc8d2f105e3f7c39587f88417444c2cc83e3081a22fc17f82ad081e082c0e5836b088604740e686e485ff0c6c17f882e881f0f8c156869504161b942218e0487ff0b241668c83117e3ef4419829926750fbe45f82d703ce01cc0f243c98b260b4c37243c582ea0f120c4c6f103110e6e4c2809a8717166c7624071818e03dc038811882ff0d5401488bf02be05dc3ba87ab002a1cac538882b1052069c18f85990b46020c0bf86fc8703378c06c41898de600aa070c8b706ed02d627d8a8f24c9013e1c0902502f900a603087750736013c06c8029044242c41aa8189024d00a6014815f009603dc1cd804f01b202d41e4814d01c205ec3ba838b07fe11d44f485dd1cd204621e4c02902be012c07b839b009e03643ba872b0dfe11d405a80e1071716f41ff89be816b05ec3ba863d0c82049c1fb8874809f012c07b815f10f21dd41f78033016a0d540a6812700e6013a05ac15f0052012c1f7803300e61fec07b817b02ee04440fc80b507fe26fc4f4838b0b7a0f2419e86c1125e21f463d84e1098e1d5c6f2438b8eea18f4320838b024d0ffe659898b0eae21f21f7c065108a0e6a1f4c487095a07060f481c087bf091c7ab43c982f605dc08881f90e190c163a18d6f10560c1417f83c2852b0e8c0f989b105290f1e0fc903c877f05bc041439b82be00a404886eb13e6297c1cd8f64873f3a84048439189161bfa070d07d03f1034e17b8390816b14a4297852d1b024752027c32f03f204440bd8031251238d431e80b4805300a402580d300660e7c09380f7002e00c40bd8641064a03641c3832d023e032c07089cd13d63e6c73b8073022207e402785de873f00cc19280d9073306241b0c221041108c616c887481a7012c07b802902f6057c3ba803503f2005c01880d3024e0d543208035022210341c380e1267e0244140872b1b0e0d9415289d681c3297c52e8f1f19d2032c2df8861066e0362069c017006200d408883e710e221d445a863d05b205340098e3501b202d603c84c50aa100a60af8399024e0d541cf837d024e1dd41df80291fd6027c8d786ce80530cbc09380c702f605dc07b815120fa04440fc816b0052005c395803102760de44f58dc28053054483e811101ee1dd41b080570326031c0bb8091005202d40698119090e1d0479e40c38b2e1ad205ac83515c60aac250823101c2030c05a8c34877f0efc0bd439f8732049c0bd839f077f19041d3439f8732036400b8031024e031c0af839f1bc60e9e02580f6873f05ec0bb89bf197e3c7c65989eb14a2211c179887d073701cc0fc40b588f202d21ccc775073200cc19280d906fa0fdc43a83ff05b21b3a1ccc3e710ea0b7c4fa4395881a0f0c702921708a63ddc733439185b2020a1c5c8b5077d0dde438886f05b2332a1b3c36f018d0d661ac8bc286b7229c49e435997821ddc5e3435582be1ddc0a6434f8dd61f0465540ef89ea03bc80543438fba3bfa1a0c32f06e6090c00c8b48866b0c946b44317849a2c2a189c83b147632fc8b14311900a14a44054301a5720c0464741f783ee0c4a151c67b07dd05ce20682a2800b1ddc002400382e6000a0b6c16d00050c3e287800285f3196c00142f78cc6000a17ac631000505a60b4800282df05bc001417582ea000a16fc62f00050b6e284800285b3198400142d78d26000a169c68f00050b463468002859b196400142cb8cae000a164c65500050b1e32980028577144c00142b78a0a000a157c51500050a9e2868002805b00b4304406380c6049a152c023100d0a8e1c382c6852f18ac07b429387aa147a111c223024d0a3e3a185d285130dd46d3402b80560b6a0bec38102f90006000828e850f22ac168402f907600ca008c02f00210a0e20a8dd08503338c19a427b8e7a208a0e3c37d038d03be30780ee84e71d249bf42638e6225f2130c74f1ffd097e04082cc849336540bb4243a25e00ca120cd6b02ed043e087819284731f6c6984237907639cc51e8a3b1472290c323864519d232cc4f891a118f601dc26a4235a49e0822114c63b0005087634f8002842f0874104cf4f0005081e60a8cf084032fe41498126802b00548bc41fd802a162a0fcc0150db507d600a82de8257005409541f3802a19f20f2c0151d69077e00a8d0a83b7)) (q (ReplayFast.packedGroup 6 0x2f641b988411972487c6998a41037630fca14834f01b509161c28731048a0f7a0e9c1d322090c061808477257109be671826e88cf10348be408d9bf220ec51c8cb3011a22046ad836288cb0e1c22fce0508a30934104442f8f6a10bc43e444f99f61892226c373168511161c283e7081a27d47af816f08a246fc041830905b2310a221cb3906e62daa220c6810c490bde2c181fc85eb0bd41f3824921990bd617b82d90f2e020c15082f4887b19d4087443b85da17e2161c04d051204d40ee8105058510e65d79135176110de8ae8760886b00a4907815e846b0a9c11a40ff8c7e03fa218c317041110be340867f10fe45d417683250c4910ae3c8876d0ed629a49cf919283331eac0cc8a34884b2e240048b7288471cbc8b642fb85f61c4a210d16308f510662ca848f083102de0dd80b6881f15342a7893a87f70fec08843118622103a20ec87f19f602da20cc2a70a8d050e0a18208881f11ec40543fba4e6031a005c32700150f2e1e581750fa5072e19684b2813f169404f812f047e072a042c1ef0c1602121b5c705041e38921b1ccdd21ee2f021a9c40d049a0d8c1b583870239061e041910b06a604240c341a985920a94930831f0f1e06a422d43f3854e1dc21e2c1a31dfa0a641e2809a879705bc1e58fd900a10f2e157876a877b0a9c6e642f5a1460a849e7829905ea4c2a1c0c63f21fa17121b8c31d07c60a84278436583de0d0c14c835f07c646fa1afc235054e444c124808286870aec11a430381261a1a0b8cefd25421dac15d82af054e0a6404d911302e1033e3de80ce83471f8c0d142d5854620ea165c76b1bee0a9c04142558af21eec74d8b2a849305bc8248208847b35d40f483e506bd082e1e684491c7621820fec6810cfe21ec40582bf23e2158c0fb41d387f612b20d1c2bb0ed50616917867b1076160c8e28a3d148228e41248a2319ee471c2ef81ab0c9a31642694169865e0dc4087410d821a0dcc5a58b41168a502c59f413d99d20d0442e8b7a825b057c0a6812703f23e1a086c11106e62cea00dc74901f2015400d40e19a022fea055c1bd068500a6023802906aa049c3ba80e081430b5c0f240718e560952023c3a7014200a445f85b9008e01c405586e50b32164c671845708aa0c7c18d83870106026c0f2811b02d20742055c0470eea00a445f807110ee02840f681e703de031c1058033083602ac20c841519c610ec21b8d6f0b264d743a1856b070203641a8812d0d9d02ae0f685b9117e02ac06c83a1047a1b3c1b284fb03ad02ae0af80910dd607bc06381ed117e21dc09385b900320f4c48b80ab0dbe04340c28192821b0c0c0fe40ab83de031c0f681d3117e166c2cc8119010647dc18f8ce7032501c601482cb008e00a445f877500e20b543958a7119c6079c12b845680e3049c0238029117e1dd40d18119015604340388257106635bc36e813c80e301c412bc31f054901c63a1819315ae193c06385b90c7a22fc12b80e306de0e04019840d08ae074c0384381824e0f4c1e5425781b20df41a8822120f902ae0af80910dd618f408883bd01560fcc3d5881719aa27fc65f8257081a00cc00c82c9059a1b3c06c4257917e095c22980c706fa0e021f9c8bf11ea0a9616482a4877b22fc2cc85930dba338c22b831f054b0b3404140ab81220444250815f0dd618f445f883310520c8418d87ab19aa27fc5028cbf13a616f42f0847502061c1c23b80ab19c60daa0d1c029117e1dd42cd8741033220cc18d81a3002e1fe20d1c77501570b342104047814200a445f87750156011c15281a30b361d042fd8833088e1b9a0d1c1a306060f3456b864f018e0ef41f183f300660f2c06c43bd8346103a181cdf9070a1d0c6e980fb00b23dbc04142a58eea0a92023c0ab0b72028401488bf0eea108c181873504aa105c0f3811b008e1b9466b8f410b5e166425783bc8607108c0558029117e1dd4086841d060637e41c283210633374c02c83191add107620a842f1add0c0e21180ab005222fc3ba8303105220ac2c9831b08820d0e84b809a86071dd401485b901560d9408683cd0dae0d0c18d830304ae107406383cb00650d0e05580a100521dd404d906904160d0a211c0ab079a16e405080290eea1cac3a1874115ae193c063820b00660d0c67183650797064c0af80910dd606121b2c8bf01b20df41d089e31cfa107c23b4343917e164c80186e50862110c223836526ba333c2b58228830b038c1b7833482ff4a7c83e40ab8b72028401487750156164c0bf87750052028405580a5030a0d0c018811103460b5404880150796108645f8fbd063e103e164808287971d0408c8cd513fe0b2488992610066402406c42d58052164c45f87750fb21cac414418582be1bac20d8090815716e4050802902be1dd405586eb01220614152c1a30e5642c416789ce830b1cac45f8a7103ce3c9c0f240ab81561dd407b82a5030a4982152c0f7081e00cc3ba80290222005c01880d9054a199c77083cb05aa42c2152c0d901ee103c0198775005202840888017006222fc92184210fca0f2c3958ec121620a949b982d5180608aa210d21325f1103e0508029117e444c1f186651b66082a1e5c015012200a409380ef003204644ff8cd4815716e405080290eea02ac06c83a124c20b240bfc8bf0dca075c2238ec48157028401480ab0066) (q (ReplayFast.packedGroup 6 0x12a602584a900e620fc25684af16d60f7c259c2a316d912be41f8a3919ee32cc19280eb07320dac22485db10fa1c2c60344ad97020bf41518b8289532dc41c980eb170d129e5328678893f2f645ed81b116b1127605b83e6892b20f45208a39187e32cc0d8448d873211247b283e687231e248ed8038851f1d0c24640c1881a0e143a1823d018102763a18789051a3c841c88493051e02741f8448d8f12030205bca831eca02dc6db448b8eea133a22bc7ab10fd04b61e6840d006a4b6c1e18f5f04ce115a009c013025904f6009813c8683004c1a0435980260d62100c013040107d600981f4890b004c31b412b802604aa111c0130445120600985b688f7004c44940b9802602e2031c01300c511de009866888db004c7c941df8026077a235c0131cbd0676009819c88cf004c731444d80264b1a224c013265911160098c6e8873004c9aa443380264dba012c013004910be0098c4a8857004ca2044018026197a1fcc01328190fde009939087df004c97c43e980262aa21f3c01317e5051e0098146824f004c09343df80262dea1e8c01316910f3e0098bb68797004c5fc439980262faa1c9c01317c10e060098c0086ef004c5d2436b80262f1a195c01308010c760098b6285fb004c5c8400f80262fac3e483ed194a0e8c4d88bf326de003a17ac4a3001509fe45f87d3105220ac2c9827e85c3460c5c142df8346157216cc8bf070e07bc30591690792052404d427f8636026a001c00303a109ee85f80e6848b21fc0dd809305da1c5c25086868473024c8f88310846320fc5208a23147632fc51c8d13084240bc078422584f605a202ccb3f006a2e1a017c02f00b2091c35182388433190419983311a8e16fa0fec64f1bf22b5a0f4c3db0c96039488741d38d0a36340db8f3a82cf0f6c8c58de882ab05bc3c683ca805b0dcc41d8a3b1a6e32fc5628f031bb250948ba8479064e0ca4005842d06ae0f640168fac80430554010415b907628ec65f8f03147233dc76184a1148230fc69b8ce9158a0dcca12810508f210b4000833f0ca20552010d17506520c9c41d8a3b00420bac724411d8c7a0f2208bce471f6d03c641f8a3919ee32cc67d820c81b718f4092402387ca008a069c8bf06420e1403d823880c305d41f78ec7054900f667d917308f20b0a017c3210e6e3712009c03d0732005c0098061005e0722058c0730221026633d893b107e125c51c92750e41018601e801300c2004c0fe815f00e604440a680990122098c14e8a4f02063d6c0bd4099802607f40af86eb002602c406c81fd0e1e01cc52781f9005e40ec019408d889a2dd203dc1e7082e116201ec8b506ee1e8c63f80d31b59008e14c84568027005c1cc8012803f0e4c0f480f102b1004e0098a4f003e00bc9bd401f80262df4527884517da012c41d8a3b148228e465f8a23187e007c0178b93004609cc06981d311122fd2011c01316fa21145f6804b005e045c5a5803d06e644d45fa401f97722fb41298be317f62ab45d381fd0b062fd4070880b02b60b842c190bf23860afc86585f48027008c00f83f700261e94118401f949e007c03d81670e72362c06d407b85ea07f472a401f9b16008c527802f003e001c04c8e351d3e32342128791070e068c137401f949e01ec017811d004609cc42280d303a61ce443e867b00e64cac5e08fab003d01ee08e804b0046293c03d8007005e2e045bf8b4f1076160c5208a43144627c48178225171638d487b9155088101ee527811d0046094c0fe8739005e21f443f808d10762904511807a83fb1e441bb81d301a621ac18e82190411074e3c8837705ea441466583f908660a9ca1b411d9b16074c527811d17b621140178bd91ea2007a0e9ca4f005e07f208eca4f00461e4417a81d3170e094c422811d23e62f648298b9b10763a2443f8a410806101c61f8137177a179417e92ec80d739dc36086c309c201ac269422585ea047c5bf818500e62e0a0fecdff16e1074e527800705ea2e1a08ec2730e92015479086ff07d2121c49f40238732008c08e8167805e395208ec0230096293c5a28b771bc228e4659803d0e72036e43e807319b9008e1cc8a4f03a6008c21e8007107e28e4659802f191a38d404cc073283500be4fa816f19f20b7c944402383a6293c02582530e72036c4228023023a00bc5ba8b7316ce20ec3758e89148228e48ba86810cfe30fc659832b01324d12017c02f064a059c0fe83731bc21bd42b98a3b14720f3c1e88407080a34dc6598e6b193e455427681fb22e907f65a1801f168107661b98a7a82cf0c942218438805f2e2c5c4802f0dd6290451c8c3f196610bc9a2411d97b62cfc5b88bd91ea20dcc89a40db83a61ce41298a4f00b2091441d80db148228e45118cb3088a137c8ff807b83fa160c82f8b6916fe01ec5ce40238e920e141f3840d13ea119c7af8733237e0ab42568023047e059c567811d2219074e527804b0f220bd401e843d000e4e8441f8b67170e2cd40718a3b1482290c65f8a231a4e074c0ec9187220907661e68ccb091e0daa0e9cb4f16ce038c540875510b210ac5bf87ab23ee160c70c838103b20afc3b9403d85ea0e1401e87492682089406981d2807b1e441bb805904fe441406982d92622089401e849484ff332c1fc844907e60a9c172909904fd02ae67180aa81b72f6c59f8b711736) (ReplayFast.packedGroup 6 0x290c5628ce91966349c024882502010416044802102aa008c0258073020a04fc979827e827f2b5c1d2813f107a28ec5208a39197e30fc6598cf71a0a16740d88b9f178212847618d1303fe040c0a7815b1685053e20688bf03de0e1c2bb9169029e1154128819f253904160258021074a02240aa8023027e01cc26281cb020a0f441b5831d08660f9c07186eb0446210451d8a41197e34dc4d98c3f07f245cc19482770a560042082c0890042055401181cb00ae012c03987410b3613141d2813f117e333465f8d37141620fc5208a3914860a7c61f8cb319ee349c0f4917303622f045a180970b7e37ec31e84751bde13cc0828497002224ec13b8677053606620f4c83f147232cc09f82b51c6e2d545ae86850d0621fc2e086eb0c4a318c1748764839722fc26d81ef024a0b4c16b82a504be026a09fcb53092a2ec2080d1f7069224ac63a402381f61d0c0119113059a35d41ff40db85a222fc0f790950bfe1b8c2cc8593054a444c14c897a804300841c0803101532df40758b928043012c0448021024e05dc06c809101ee00cc1928019139a27fc52e80a9023201cc08884a1229e07a406d815f008e00543758d23086e262c1738291137e052c781834880f722fc3a1832100f5036e3c480d901ee02a445f81270032297406d887f0f56096c3b6876b14d24e7c38240db917e016c0c9874306420e1403dc07b027d02a609383d3064a024419b815f008e1bac4f9833514a2038c43180db018d0086025808900e6040401083df07320f3c1bb836b05fa12144208a3b148228e465f8d37134a30fc6598cf7206a431c13f8ddd229e1a1417e83e9200e0bcc205831d20ca0d22010c6b90ff620fc51d8a41147232fc6748977134a30fc6598cf7004229f45b58b7316ce2db45b489db200e025c2508cc719f63b0c1c7840b074603c40ff8927137a0f5406285891f5a133415c847903960eea010c83f147233dc5208c3f147634dc65f86b90ff6073c00c84a9193e1e249f78b8916fe2e0c162914f1d861a142508743020607fc054838702b607bc0a9802101aa20d41a38e2f0b810406039804b011204041ef839905fa0cdc9a883e6820322fc3a0859b199a32fc674810114fa2dac5b98b6716da20fc4ed8a39196633dc67d9007041a0acc0e282a516ea04fc0f382d70dc9040600c88bf107e28e46598337020209d443f80fb0642374c1c2840303390cde45f87410b361e2409f870103ce0b5c20b8769054a1b9213aca3b148228e400c8c3f19662e245a781b11715095e45f82d104ea095c1668d74860b1d0c16242f38f1222fc3a1832124a604fc3d581e710fe100c6da42c58f1242741464257917e0b4413a8257071509fe1cc837706d610cc67883e6815320fc51d8a411472006467f89a519662e245bf8b83169e2cd454f84a103a601340544023864203ec45f9113060a35d40f683c90045073e51d8a41003230fc5c48b7f170604046788b8a827f1e2413f40898112049c0bd804b01ee190401880d9027e1fec0e78007006610e40398047022207e47068f8914a2292c52a8f1f075632cc4f888011bc633ec63d8f2300d5073e093817b01ee19048c1832101b2049c3958033075e083c1fe408981120e4c5b8813f107e28ec00c8b87039e01cc22041cf872620fc51d801923062e1a044c1cf070204fc41f8a39196633dc422800700e60dac2248088839f04fc0e78439083a20fc51d8ce900e60bcc5dc846b16fa2fd46a4886110ba1df419b82c5031226ca179c83f05e612cc5b5435397620a8c5e042f3907e28e467b8cb3147633a4395840d05e621841e692db078605d471387db06a6026c01384b700a10bce3209133085e2a247d8867b1ab61eac1798027036e3df2220c40d0e56082412683171e820c541c3820309f60fc221cc7cf0f1205c20e7c41d039e001c9bd883f00e612b220ec13f052b1cac07c86f8839f211409fc04b039e001c09f803101ee05ec093864101220a5413cc155006504fe025813f039e001c13c8b87107a290451c8c3f1966055424f4279839e001c41f8a41147230fc659827908720e649578155093909e602581cf000e09e441f87fb256a0a8c20e91d914760a8c65f87fb08822efc01a81e11681110651d8ce91f3e190443082c5147232cc52189f11cee32fc4a185bd147232cc5208c3f0a5a02dc33c429f947232cc5208c3f01c60a7c0d88b30883b20fc51d8ce90c82218495a82c5147232cc65f8943148230fc0038b4f02ba2d9c0d88f9f094d09e65d78b8116a620f45208a39187e32cc0d881551761073e0258279006203dc0bd81270c8202440e783a502aa0a560af8047002a1bac706853514a6292c5078cb30ec24abc7b282e90881073e0bd81270c82024406c87430066073c19283d300320ebc5288a53109229741078a0f01ba3e6c9578ca302be00543758a8321a2101414a42798096107409fcbed17720e045f18aad08d62df441f8a3b197e33a409f846d10c20b1413c84af21022fd2257c7fb0eaa129a254c3cf00322e0220ec04b09520e946178073107e28ec5208a39197e33a461f8cb319ee34142578bd916e20e4c5de8a25012e344c0aa90ed17b62094840841d06ae47e400544af809612a46178073107e290c4f88a391966290461f83a502aa123432082a31cee2efc05b8bc082ab10340aa8d090411))))) (q (q (q (ReplayFast.packedGroup 6 0x49c3fd801b00be03dc11686411dda057c0aa803307a601ac3e581de802301cc0088b7316da2dc489f801d11f22da200ecb7d16e2000c1b68741003a3f9c24890711bce3c5c702401d96da0f7c16a8b6a802301cc001837300222cec59f8b4b168219ec00e88f9166d007633d800306e629d41e8802f011a4cfc52f8a5d075633a47cf8825003a0d5c81e82f50bb500be262867b00060dcc53a83d10ff61e248ed84430432190419e8c7b02aa01ac1214011800605a403980af002200e40178169012630bc030805508920dac1cc8377209a0f9a030cbbd17b22e6c5ed90ed040d01566c78641197e33a405d403980060db40b4801100e602bc0cb80550f121d0c190840d00721f4c08981e30faa055c138870080ab0044001807302d202bc1824011800601cc0b480af01b60044017c38117da2f8c5dc80b917ea086437589f3131629444df80ba8023000c03980db02d2017c11684c5015e00bc224836b07260e641e7848d08660f9c52f8a630dd640f478f8a0113e21c641938333065203fc25180110b8100be001816904c2017c11f827300e6036c1568055098a02bc3a1802f081a01461e18997222605d42418050805f000c1b980730ff600bc54c8bd9177e2ebc9958b890802086419e8c7b00d500be00183730ff6018452e813f152a2ef45c38bdb175a331c1e986eb1506391c5258a25104a00bc26e413f827e401c0a1867b267e44cc035414397822ea43759376827f2e0c99f8b8a80c3018400c8b8728362e2c10c903c81b705a43a180db01d304d414640db8f1205a402f823f0e860c84583805504e60b941f9909901060abc49f81c081a328ec00c80c1895a2e1a057c0c11fce0a3c04983810153058c5c940938112073c41d408988920dac1cc88f906ed01d65c1941b11f22dfa038c3411b1d01ae00c8a5d13d6469c03b806a8007005c001406189522daa024c0d3117e07bc1c391690092029414040498e561f6c04d8723004e164c12684b7105224fc6ba80e902a5011e109834a80471eac6994021907a3a2c6f48a4114720f5c61f8cb3200e0342001c0890042011c010802301b2022403080030092049c01983d3064a03e407b80750c7a435c03880c680eb03e403982d700e222fc0f381e480c30084395808900c201d41668d7514e101d601087db0e5602246b9809b0e56164c6bf82d30e4622842378721049a08a425b816d00ea08ac630402380420224023802280c31cac05740498e56050a023c04b0126011c2088060808f22fc39587db008e07b40244093917e01cc39581ef0396011c04982c90afa0a92049c17505ae075c114881908dd011e45f872b0fb6011c024cd75105220ac2cc8c82808f22fc16683e507920e6a011c02301520e02017c6490efa218a011c021011200bc0018b6700462dd45b683df14fa012c5b5883f038a025c51d8a39197e33a46598cf71a26276c67d820d09ba1f1c43f402f8112008435c80230006011c1f4836b05fa0f9c02583cf010e0ddc01783d10092038c1928e4b147628e45218dd91a6e42ec67b8d271f2e45cc93982c2805f011c01182fd00960f3c043837707ce00bc18e883f147632fc69b900920ca036c31e809281b716fc2de847d0311024e1c381ef117e0f241374087917e1cac2cd8d871aa6026c0f382d70dca0b341528d7522f501c62cd88bf09b6049416b82cd054a1f6c3134049805e0c72023cccd008e000c01186b9197e33a45058019095234145128b8b17060124412883f00de0e340788a391486265449680930f8e32cc6938c7510fe21f420182e90cee034c5a78071166a37ec8fb813e80e3034c45f872b09b607bc1c389d9062a115418f8c1d041620848584047999a000c00c883f148233fc07c8b7f058e22fc39580d3169e0c5456b822d049a0b648388b3508ea17e495b93470612083c2ba90b118c220c43ba81ed0f56021a001c72b1afe0b440388ce30b5e079c08d8f410005008e39583b50f1218a411740218096036c048803101b20084044815502be011c00a80230dd601cc088816502322b5c2508cd51de227fc50286771416274c3f785e10516040c77a814f07c6444c08482a50b32112a0b2c0f702aa057c02384c50b361d040e580c700ae04044ff813504fa13ca09ac48f090e444c1f88ef502de4d7c02841018dd632fc50590811bf6378c3af8327065214ac230801081b70084025808902022df45f686b902aa2fd401186eb16ca036c5e488411476290451c8a43197e420461f8cf71a4e0c9c19487c3190204d45d38ddd0bfa06e4761413597920e045dc86b9098a072c5a58e0101c637ec3249191002217f491340db82aa2fd45568bb90d721fec12b80db174e2d2c41f80e3009a28ec5208a43134a30fc69387c3069e47dc09a81ab02f20fb424d800b2101056e5b983a502aa2dd401181b116990406080802116e60e94044815516ea008c24a8b4c820b07fc0ad410180420e9402580890d720554011810515320e645f28b5b175e04045df8097107e28ec5208a391486291465f8ce9141633fc6598cf71a26349c512882519f60d2419f806f041a24ac49085a3132a07740b2887f05d2066456b8b9d23ee2aec5a08211029e040c24c8dbb0859066626281cb168237ec09fcc6308fe1bc43b2410187322ebc0aa8be515321ae412b80db173a2d0441e8a3b1472) (ReplayFast.packedGroup 6 0x4612980030256003c008807301d620fc51d8a411472290c6748a23187e32cc69391a124024e1c01b905317b22ef469980650d061a14262862505da08e4389883502cd00de0078003107e290c6939387147232cc9008a3b19d246840758f9f006e2efc9958b8900873ec41518c4d0f56016c8ce4037907e28e46599155148230fc51187b51d12041c7d8868105ee0d24312899905da039a008c00f00062d146f080eb14722e34659807319ba00dc104400f802e003c001801107be05a4095847b07ee34cc01a8448804f01bc8f882ed133a09ea008c0170021006e5c681af16bd00460078003000e04ac008816916e62ddc5b38035004d0046001812b001e001c08f801116e22a548298bd917ba01645ac8d33107a32e45de86851476290451c86830c4a33a45118cff187e32cc81782330a46468413b87170992060c0b382388023000c0958011006a006c0298b731d122dda00dc035107e28ec674800f023e3e7c00d80552342010c5d782a3177d015651c8cb30006111466e80688037000c01a883f147633a47cf8a391966047c007803f2342010c5df932b1f62006c6264043907e28e46599155148627c45208c3f14461ed47448fb1020e1a045468b5509aa01bc8178233133a160c073403f800620fc51c8cb319ba3134699801b8f56016a008c0030256003c72a815d0f6a32e47d8840320d248aa007c017000604ac008800f16e22dcc5bb801b004f014c744401b80062ddc53e803502522d9a007c011000604ac1298027074a00d40078a9520a62ef45ec8bdd10763a2451d8a4114720194342868319d2288c65984c5003646849008c2f0c4a2b1411c400f8022009c01a83a5001e000c0958253007e20ec51c806519661eac9ea920100b60bc461786410b2100fe00d8055185d009e001812b1bf200fc00d8026807f20ec51d801900ea2e22013c0d110750046001812b040237e4224400f800604ac0138739001e00d441f8a3919661234626932b19ba00145ed8fb11781003e129800300220e641f382fd079620f43758cb91476290451c8405080e282c61f8cb3001d009e001812b04a6009c0088035107e010c03287ab20a6016c01f8c2e80cb28e46599201148230fc511887d265606ec66e8f4d05ee2ef409b805f8942185a02dc40d18520a84024879305f2124c15382050a8d01261df83f08087000c0088035107e28e46599201148627c45208c3f147633a465f83a5098a1d240768c2f144a341402182a30c8200fc5e185910f56468409082ed069226645df8e7701cd010e001883f147632fc6828ce9144a28e46598a411446414c5de8bdd234208e4078403fa56a19043ba80431bd1009e001812b08f634cc00ec073089100461298003002220f451d8a41147200645118cb3171a2e1c5c48b7f19720bdc74440118e9203b46fc80d1107d000e00e80110006034c0878027007319d41b380d8804f0044024801d802e009c001801125b2043c06c836f018e0db4395803900660a0493483170fb2007201cc02700224b6406c80650061009e00b800300224b640b4843d06da001c5b382811c0a49a43ec824d003b24fc25b80268023005c001836d002200e406c801d018e0dbc0c98321117e01ec07d8743063222fc6ba819d03da338c0d9845a803b01cc01c811100060db4008801d007e2b5c02f80910232128401880d9024e016c0af8029002a1bac4598cd900d727fc1988a4c80b71284001836d003a22fc0f79169021e03643c4806b139a29742ed85e10cee040c0aa815300663dec02d887f0f561dac15d809b19c60742035c127003209e202fc8bf03de45a430580850292056404d80f30b2615ec6ba8dce807f004401c809101b2049c092863d007e00cc1e9833702be00a43758116807f072c0084039802201cc001836d00722df45b98b6d007e10f419088bf00f603ec3a1808d183e00bc02f8a8308061164229819d03da0cac6e9856080bf000c1b6843d064222fc07d802f00f6023452f8a5d140233c45b48dd30eea35d40ce813d03da0474671403f823e00e45be83df00e62db45b98a7d00221ae400187fb003a043c01f8b6b1076331c51d8a41147232fc6748977134a30fc6598cf713b6056c67d8b67200e102c0b0805f0cee136c5b484a11e063b0c0bc834905d6031412e83d5065a28241db405f80722df45b9801100e621f483583371c8100fe45f80ef16d223e433b82c7128100e6008807300060dcc0b4801d16822d2c001837302d2007459d88bf06420db403d80fb011a1efc017834113fe29746788a83166e100c0ce8dd2805f103401f401d917e0c842d0838903de338c3a181b2802301cc0018011024e0364018809102f6044400e80c706de064c01780f701c619042df8dd7137e00cc6598155267e057a017c743064202440188127005e33a45058019006602740af8029002a217c3f783cd03a900be088817b0062297499f8e1f02be1eac1c8401d80e600440fc811102f6024401880d90006007408c802f000e09e40af80151d4100be048817b005e057c00a839e805f128408f817b024e0a3c07b8641055605546838cc7067603940198407080a134c742401d80e600440fc817b012200c406c812700060db400e80070066103411e91db01ee1904017815f002a0f1c1988e86805f1d04074401d898a047c0fc817b0062)) (q (ReplayFast.packedGroup 6 0x5140a086d120ed01be0398003107e28ec00c800f00b604aa02fd41b046e2dfa02dd18311420b845c387ab1f6100de8d08f9f0037455420591670691003e00b800f0036000c1e583df006e0f441b9883d147232cc23d83811a6621fc0dd807306d62cac02d400f8036003c001801707ed003e00b801b006e0f44007836b00de000c1e5839907be0dcc41e8a39196611ec1c080631a662cac0dd805b87020e9451c8cb3148230fc1e5805b0731003e037800300360f7c01b83d106e620f451c8cb3001e023423d808d00be0e02037c01700360f7c01b83d106e6000c1e58399107a0bf41298a3919662904511800f0d7211ec1c08d3310fe401c0dd805f06d62cac04983b306ee25644db8fe700de0f3c189858480bf21fc2018074806f005c02f83a50006006c1e583df006e05a441e8a391966290461f839908f60e04699887f037600d41b58b2b00b702dc02d405f8006006c01b800f050e0fda01bc017003637e41b58381006e000c1e58399001e01741bb883b243e074c51c8063238e016e02d83e6806f006c00e801b05fa37e41b5800307960e64007825300ba024c1bb401b80be262402f800f006e2dcc0b48373168237e45df801b000601745ce883b1476290451c8ce90032288c6598b89081a2a64021809d17ca47fc26f82b123863e4434291f10b1d017e02f801b002e000c5be800516ea02ec0398b6d225620ec7448a390d0a1a0c659805b10fd02ee02f801700362df45b3807300962db453e8b6b1076331c7448a3b14721a146748cb3087d024e41d8a3903a632cc803813680df0afc0fb880a80bf00dc1b98169001e000c00b805f00de2d2c6fc804300ba06d2037c03700be05a400d800f10761ed451c809319a1017e00b80a9006e006c00787b500e601bc74486850d0620ec0b48a3b148228e400c8341187e32cc02e887f16fe017c312406f82c62e0a01bc06f16e6006c00b8b7d1972000c8958d33037620f40028b75006e4764341805b947232cc20183a500b618943a68775017501be0378989006e005c0398bbf074a006c001840d013a20f45208a39144632cc6998b2b10fe1a1431282e305ba2014158877517ca02ee1a18dcd01360a9c0ba83f0813b1eac05793d480df005c0628aad00e62f2404e8b65003620f451d8ce9234228e467b8a41187e288c65f8037081a012c5dc8a2502420cfc0378357132a02ec8e58277001611c401590e9131a462423f885b1bba3b0c0dc803a818b027400d883d00e600dc0078cb90f6a290461f8a3b1a6e33a41d286b9009603141208a3919661ed443e81bb148230fc51d8ce901ae28940b38ba9106a0ca454f827705f5035e51c8cb30f6a21f40dd8a3b19d246845208c3f1446034c042834917521e0454f874d0c49034e3da887d0376260c03d840905da50ac11c40c5a3422d4c53c8b55144a048413b80c4813b005c007801b006e01cc04e8aad1792094c41e8a3b19d246845208c3f1a6e32fc206804b1772048405d827713b603161b48357126e002c60386ef005608541a340bb802e1eac62480af9fae082204ec83d1972024e51c8cb30f6a21f40dd8253147633a48d08a41187e288c65f83a50d72012c6178d05010a256c4c189e100f607dc2048683048a276c188408d88261a5a042d1a1024228941a4407b8376260c4f08303081101d61c2817e806f006c001803714fa005c5b98b7d16ce20f48958cb9147628e4699840719d232cc0398b6d0d06016621f902c806f01cc00d800f002e1ae401b883d1476290451c8ce91a6e00645118c3f1966468464f8b8317262cac3da8cb91a661a1431291f105da1c4c38b88350942059c188403781d62e2200dc00317ce2ddc01b8169107a2d7c00d8a4114720e9461f8cb319ee01645a28073002e2fec0d88bef00062f0c5f3801717f62a7c206927300b608247b18fd705520f94255405b874a0b7407a862508ad01660018be716ee00dc0b4883d147232cc5208c3f00360e945af800f03de005c5fd81b117de05cc1f283e31fee0d7a01bc00316ee2f9c007803706e62d1441d8a3b148228e400c8c3f19662e3400b803517f62f0c54f80b700862fba01bc25300062a845bb8be7001e1ae441f8a3b148228e45218cbf19d2006461f8cb31a4e2e3401b8b45009630bc0718a25002e2fec0398bc3153e025c6fd805900b61284082405b88fe22e44ca8139126231d202cc4a32336040c83a4037800600dc8ca4043873a0d9401fcff707ca092201bc11f00062ddc41f8a3b00322e3451c8cb3148230fc4d2825317ce003c35c803500ba2f0c5d08a9f2636074c8cd812302061f2c48e90a6804f1a142038880803b005c1c0401186d20d5c49b8010801f005c007800307960e64095801d1d11004610a80d708e1003e00b80030256003c5b88b7316ee3a24039913e801f000c095800f002210f4003803700e620fc51d8a411472290c6748a2319fe30fc6598d27234248049c3802720a62f645ac8b3f177a34cc34182770d0a060c3128167007d009e007843d000620fc51c8cb3004e10945df932b0085009e21e87b51f62009a01fd1f105da17e411c4027887a20f43da8cb91476290451c8a431a6633a45118c3f1966349c340867f23423e7c0839387004e189201bc00f087a000c0958bdd1caa20f40398bc3007e0a8c5d940118006003c00880730219) (ReplayFast.packedGroup 6 0xc018814d01b200242628078805b103400381270c82000c0a680d90f5630a4133802d018e0e0c6f1402d870e49a4793802f0f263e9a011c003000e00740e4804b01ee051c0bd80d9024e00d4063812d0c8221845288f1f03c10076003817b001e00c406c80b30222049c8c188a100661eac0454011806a0722007c0070062000c0a680910f6a05ec06c812700e604440fc8e7b1c3e0e9c004c6410aa1001e00b800f00220f7c003884502d1001e001801107960e0402d831d107a28e4659801d06d62cac5218d2719ee290467f8a23147634dc65f83df00120fdc00783e9000e1ae4206804b079e33ec23283d107f2119c071917300460ddc6d4847903160b0a011c4750e5e008c3de91f110fe2014176877520e60992011c62521ee21fc1f387ab015d007600780030022016c18e883d1486349c1ef83f7000e006c20683d108460ddc026804b079e076408186988023003c008801d16fa05a48c180a8803b0044039801d16da008c21e80591075008e5b6800f04c6300c14e849713cd00760088073000e003c1128169230601c40f78054802301cc00180070d72003c02d807500222df45fd8b4b155a2f245b28843035e28ec51c8a43172633a467b8d2700962ee404280e3158a24ac8c881dd0266040c206808e802301d402d800f00e6000c00386b9002229f45bb8b6d16662d344218a3b148232fc6748a2319fe00745b480f90e5e2dac4ed823123a6019c300401d9086290c6938a4119fe28ec6748053009a00dc0c688610316063c1444011801e001c35c807300b601d4037804b000620f451d8ce9013246845218d27270e28e46598a41144634dc65f8009001e001c35c801d00460424008802d007a0f6c4ed81671f4a218459c8339011900f65218d27270e28e467b8cb3148233fc5118a3b197e00dc59c809701e233ec19f87bd18f647c44e0887f007619dc158857505da1dd45a1826b05be132c0f382ef0b7900de51c8cb31656013401e8037069201da016c05f172900465988b5116a600b46fd8097158a20d42318e6b03f60042011cce923424e1c65f872f026a028c262807b00460272051cce907b63e947c0885e813b2cac118809d0f7a08e204ec40d0c4a102c87b887f06922ec43d5851d02e20f040244023834e1a1401192b280f72cac5a98ac501e210844e0401d800620f45218d27270e28e46598a3b19d2002459d8ba9010a038c562892b003a31d403d813310fe06e40674099800620f45218d27270e28e46598a3b1a6e003c00386b9168a2d7c5d980e3012e25a42068047069224ac63a81330206023e7a08208808f0f64023406f80064e3c037883f1486349c9c38a39196628ec6748003001239549c78b4f166a2dfc8d08b2b009a00dc01e807706920f6c06f8861011b062c1444077947232cc5208cff019e102c43f91f1087500de41f8a431a4e1a1401b407580e601d45be8b6d107a016651d8a3919d232cc0018b77165629f4007846516ce009c02c407580b6003c03a8b65035e11945c940758006016c004811f001e01cc00386b908ca39549c78b4f150220f451d8a41147232fc6748a2319fe32cc67b91a100de2dfc02593a1010a2b1467d890f019e03c443f91f113820bb413584cb099217048cd80bf021501be0018e5500122d3c41e8a3b19d2468454084c501f24e8402fcac50461016e422800e80ab1cc40019183048e22841318c030faa40e465d84691f06026c24083ef0e65014e3c1830d10be0b047f2403d8f0215fc745852b268d00de7568d8c803b24ac41e8a431a4e28e46598c751a66363409981b7019d006e05984230509001e00b800300360e4c1ef801d07a2378451c8cf71966003c1e5812b22aa00dc1b584491ab631ec2398007089d00de001801b07960e4c1ef801d07a2378451c8cb3025645545218d2714822694511800f06e61c242eb80b3063a108c1bb8477009a270488d899d07461a047568880803b005c00d839300060f2c00e83771076290c4f88a39196629045118477023e04ac8aa89c1006e0dac22491c51ab625d40d684d2806f000c6fc803507ed007600d83df001e0894007801b0726108c397836b0132007200dc017107601cc00d8b6d16e2000c09582a32059006e00d800f02d2460c038803702c62e1a01bc83b001e006c0b4918306e6000c1128073025628ec02a801900bd006e03980030256003c41f8a3b148228e45218d2119d2288c65989f1006e29f45b88b7700a62db47828c7b05462dac07c8b6912ea01dc00d878310be0af470b403780e6000c41f8a431a4e01bc9c38a3b003228e467b8cb31a6e33a465f800f0256016c01b8b3f16b22ef403a8b9b00962eb46608a2501c600f203ac00f000604ac039883f1476006402d806f00ae01d201bc06f001e000c0958073107e28ec00c805b00ae290c693938713e228e46598a41134a288c6748075011a46848aa809d0096023c01b8c7b1382160c7a6408f811e1a0442385110699027659b8b3b0cf608da046cb4517422d7c66e8bc3009a220463d907b1d5a189203ac0f90e5e03440b581351c1501be41f8a3b0032003c1c3806f08be2e1a037c003001e04ac0a38073107e01bc03a811f1476006402a808d00bf2a0402f408d870e117c0074055823e000c491805480eb0e1c07c872f01a210346af8281037a0c5c49f80a3090e))) (q (q (ReplayFast.packedGroup 6 0xdac2248ddd06ed0046000804700222fec5c98bed107a28ec67491e9147233dc520812b0d722ab40258bb9187204840f5834913be01cc5e48051098a12846ee8ec3036a06e402184a50d12498420790ab015a38e2028c011008e012c5dc812b17f62e4c41e8a3b19d230e455691e902420d5c0398bc9132229045118cbf0d720144021938301c2200c214842080a3000493086cf269a495411080d5220e263422e847e808f00040088bed0096011c039803b074200fc5e48ba70d9e013641f82c91472394c0eb404780022ee405c8de9079a375492a4043859201fc026401180020df4025801107ea3bdc010c15104110046000801100e60084021804b0d9e14741648047107a28ec5208a39197e33a45118c3f1aba0124026c019054e01347fb8dcc809b0294169826d0451012665993d527ae0ee462684df23d230e426e8d1306b238b2023c2c9009600742ca93d5008e1dd429c8d35000208a48e680cd22fe4952023c001091e468c1044043800201cc41f8a39196628ec65f8021028e00441be80230d9e012c6ae80051fee0064153876b23464ac47478aef0a824d5c1144005989a4cac66e800502522f6a020c00100fe01f40f683f5030d0086000883d147232cc0398021117e0e84025803f1aea1b3c01d82c903ae19dc16982d710fa338c04d87ab0636107c17f8306807f000445f837d00fe07b41668cc30792338a010c00106fa04c403980110096004c56b819700421e2401e8151007e01f41fa8ed924aa0abc883403f80020064367403d8002007c01f4021907a28ec65f803d1a0a008201fc0010d9e35d4153876b1e4e1f4a010c061054619041a98021177d004e3a0803902d6015c06180010072015c3a0837d24c21b3c31c848709f209a400986fe807b2ea45d68a2d1f6100ee000837d0e824094104403980020df43a080b4806f0f5419f8679052600d62d1887e805f000491981fc805b00041be80230d9e020473e906919ae046c93681f1044e413a015c2db0451008e000837d00fa0fd40cd90ab264100660408ff7054e3b62009c821037d0046039883d147232cc0258b81147633a465f89db012e12b45208c3f14462a045c4800f171a32e4008834901a5003e0008b81147633a465f89db095a2e1c51c8cf71966290461f8b890262003c5a782b303620a945c5833727de19dc1d081d680231ed48f2400f800e000451d8ce915020f7442f8a391966290461f8b890ff604c433c81b1169d002e33b81d680130a242dd8ebe800f0cbc000400397b61ddc5ee4001801200041d680010016001c0018039108a064a001c0070006000442284650391000600b80070122002c001814d01b2049c0188011018e00e40c980730222004c08c84a1000200cc007835502be3f5403589028003331c3da8325003233644e68a5d0dda1bbc76191f30001004e0038011018e0364004800b0072064c039804b01ee000c0a68031098a004c0198023005d004e0488111198e1ed40bb8127064a00646eb89cd14ba192467d887f087e13ac528898f1e3e27cc5978dfa8023000c00380910012053409381ef002604640088111005607240b983cd222600b41aa815f2796217a015c0070122004c08c801102221284001814d023e00c43da800b01b205dc093825300960dec07b896d12e602146638ec914a2292c3428a011966496c04a40118006001c6fc8010802700240f780070006185402e8193039205cc1e691130012165400380910006053401887b50016049c164801d0dc20d540af86771ea609647764009802e0022005c017000e00c401e811900e60444001804b01ee0534036803703260024005802b0e1e004c1d2815f024e0d5435c80d902ee119406380e3009a00d4342803f14be29745308f1f12c60eac6748a231e06011c01d8a25067d00fe87b862523e20bb44028a2904d500f601b80730016000c01580130e5e10342328057007a093c71384c0807b04d4206872f0fea010402840378016460c00940359c6a3e1c10f8a5f0c96192418689190692438c09c40138006001c009402b801600ac0169113007e0f12015c0070016000c009c8450391002e00380d900060534018804b01ee01cc0098033022202443da812700160464250806d1d921a14015835502be3f5447489ff0c4a282c17487ee805700b4015400f801e0124016c7930469002e00380d900060534018804b01ee01cc009811101221ed400484c5005a057c017800b03262cac43e887f016e1a143128a010616288421a402f800e057c001812706aa131407b8111029a02443da86b901b205dc02e80c70202331c4e68a1f14ba0fec43f862523e20ba440481f50fde0f6c1ec8a0d1e3e1082016c00701b2000c0a68031009603dc03980130066002400e802ba22601241508ef4803b0b2400e400b8006001c0a6809103260364018804b01ee01cc009803302221ed40048177024e297c52e8f1f12c6280467491cb04ee4684512812100560d5c4c8800b08fe0d146fd83cd018e07bc0b940238086003c152801d2226020c0f6816f01fa069200ec7930831004e088809102ee049c192801907a6297401391f3165610fc528896313e60d1437686ef01ba07ca007c79506e100260078003028e001c0bd8031024e012c07b8641003a0724011811103f2004c004802d1c3d002608881270c82) (ReplayFast.packedGroup 6 0x294c50787610762347201ec28b0ec100de0aa8009117e00341ca4001801a00f402f803f117e0004039804700a200da031c00302ed0016093800380e6000c0048005001a26a2000c1a90001018673e8000800f001c1bc405f8742000202ec5e70001016e367800080ab4954000404fa20e0002026d1770001012687780008073066c000402f919a0002016d34d00010096930800080470544000402187d60002009d025000100467b08000801f335c000400d86fa0002004c3e10001001600180010d8a0822001c01700020014025800306da0082002c04b0012003c001836d003201fc00282fd002609bc793802306da09bc2a4870907960f3c1c0811f072600940088a3914860dac2248cb319ee27c40c28c7b004e0032009c00f000a0e0400c804b002600bc0128a41147230fc6598043003e09fa009c3990702080403184030059001600c807f0012000c1b6800504de3c9c009802383de006e00d82c905a60adc114401ba6ae333c0a9401380060db4002826f0a920064025800f0256004400d800f02561474025883b147628e40608cbf19d232cc6ae91e9002625ac61c843f09ba009c1b18d8c80271e4c02940058032012c004800f000a00bc0098aad17262d945e48bb917f620ec51d8a41147233a461f81eb00862ab45f68d0117ea472c13b86eb0bd1004e00c8005009600bc009800f107628e4659801f8b2a010c1648c4d0cee473200cc0010d9e01f488540058002012c004800f00060db4095814700461b3c040851d0032006c41d8a3b147232fc6598d5d003e03040028ff70779007e004800f014e1524191800f028e04ac025800306da20ec51d8a39197e33a46598d5d2402100c22983cd224221843c1842b080e137421f912d1759006e5d98bdd05aa2f0a00cc00120ce4ae408a8cc502fa0c04027840303420d4424784b1079a1c1433b848a8013000411d800104a6003c039800907320bf41c083cb06d6024c064837680130004039801f21564984113800900060db400983972451004e28e800f107628ec5208a39197e33a45118c3f008635740da804903b50026000823b0002004c00781470256094c001836d006a42ac01192610012006c41d815100ca00649ea4009800242ac930920b044e004c001836d0506002405293572452002417c82b7043a08a201ac0c90001004e000800f072e04ac1298df9215604bc1e6883b011228ec0328ce920a60d748ce400f8002003c001836d002622fc1d0803500961cac02680870082020c6ba82cf1052075c3ec805f0fb5004e007803925b2012c00980668073003c001836d006b02ac3ec84bb1b2d004600081c32571003e001836d001e00441e88375006a0c7201bc7d30f1a20ba008c00306da00f4007803900e60222007c001006e01cc007800306da0e8401f803d002200ec41d8a391966012c0288d750d9e4d7416487ab03ae19dc43e4051800200f401f88bf06360c7c1ad82a501060794023844701360adc8808228807b00041d088bf03de45a41ad86e505920a94930831f0301007e000800306da027a008cb6506ea2d2a007c00100060db4007883b1476012c05c80cb1771003e000800306da012c010800100e600dc02580131076065c56b87fb023e007c01e86cf0a3a003c0308a3b197e357451c8cb319d244b47cd80510cf619fca10801080a328e4659806910fa190451640378262000201ac0550037027c000401190ba00dc430400980024c9c0e34003802e0004001805d07960e04008837d108628e46598009080643dc1f38053119a015a004c0510001000e00b80030eea20f451d8ce90011000e0008011084e20f451d8ce900a6000c004c85f079a00041be806c8007000402d805d0096000c41e8a431a4e28e46598a41134a28ec67486b900224e0c0359385006a2a845d08bef17662d7c004877f187221841c686fd06920f34496801b24aa31d497380d5051100d641e8a39196628ec67487770f0647cc54e8bb1187201cc1ac80270419002603586b915422e845f78bb316be1dfc61c833f069224ac4dc8c7500360024973401b80020df400d826f06b2152401384eb0069000e00b805d00b6012c41f8a39196629045118a3b19d204ac0a380030eea2174215834d088a01bc22680231fed01be3d78e3521ee0a5c70c8e2d080e2a5421f40038002016c02e8011009620fc0a3812b147232cc5208a23147633a401180530d9e14740018e8b10be44cc215834d088a1ebc71a90f71c3238b454a8292800700041be8053000641441e6806d86c20d42035c7810efa2fba02ec05b00ba019c008404580020df402288fc80cf000439590ef0411017e0e681c6808b000439586ff24c237042448abd0fb201143ed405d852a004202dc01100b31cbc02bc00106fa10c202ac0010412086c91440538002068c671805188a239f2026ca8f0001011e45f81e70141011602281c68023005c000801107020bf41cc804708f60f2c025883d1a6632e45208a390806101467f8c3f19660df4016807306d6344c0a58277135a01341f38043003a4984367934d06ee07b477b9177041e024c1e883091fc9013641e8a3b14161bac89a83b11c050076000801d06c24d32016c147005a1122023c0010022012c0238399074200ec01f807306ee1b3c026836a808f00041cc8131004a28e467b80730026)) (q (ReplayFast.packedGroup 4 0x34029802f00ad001e00b8001000e004c0018091000e04640058031002200cc058800100060014004806306aa057c0c886eb09423f5447483a913fd002e00080070016004e056800d00260822005c0010012000c10b8011000e0464018809100e600b408880431cf605ea003c04b001a001c0118208800f000c00080050012001c01a80910016057c37580310f6a017400c803313ba007a005c01d000f0024001800500c605ec04880310f6a012c07b864100e607e40ef8007079a3c7c61d805480130004001814c800301cc00488bf00021cac0258087001a017c02480411aea106c0f380448013005c0018063000a012c07b817b0c82000439587fb006201cc08881f90276001c77989cd13d63c7c63d8cfb0bb6475407f86f709c1000600b80030096002c0188091002a00040af802900061bac004803d006e05ea00ac003001600c43d580150f120084165400b8006012c048800102be1bac0188015005200cc023817b000601cc0888091007e00ec02f805b02320b24005904a8003000c02887ab009601cc01880910002018c0028003022203dc0bd81f90c82387c0038ef307561d046ee811880a3012c3c4876b054e00341048019004500f6001800501ee1904706853514a6100c507803d0785011e00180050dd603dc3208e0d0a6a) (q (ReplayFast.packedGroup 3 0x440018013001200cc02580f7108a064c018870f001a01cc08880150de21bcc00e81191f1a0954125817b0032001401190f7001e006a002c0030012018c00280f70062297c52e83ab19d20fec1bf400f800e000c164800d0806101c00781bd03e6080c1ad802b0179006e003800d108a016c01282cd00720154027819500361054671835b061e08a200dc00100fa0034030928700990066003800d108a0064793826f03de01fc00d401d80b2001a00ac0010016000c004800500c6004c00880310e1e04444ee8b2b004e43dc21f8a5114a627cc50783b10ec1004e005800302bd004600580050002000c1aa400b800e) (ReplayFast.packedGroup 0 0xb800700020824126800d1c090006000800b000e))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z539 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z572 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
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
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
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
  have Z743 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z922 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z959 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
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
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1015 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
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
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1396 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1398 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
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
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1559 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1694 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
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
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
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
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1878 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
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
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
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
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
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
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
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
  intro h32 h44 h45 h52 h58 h59 h61 h64 h91 h96 h105 h114 h122 h123 h125
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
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
  have u41 := (R u105 Z2064 105)
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u121 (R u105 Z2942 105) 121)
  have u89 := (R u121 (R u105 Z2944 105) 121)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2474030 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z2875,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u1 Z808 1),Z3787,(R u1 Z808 1),(R u1 Z808 1)⟩,⟨Z1532,Z4167,Z1532,Z1532⟩,Z2257⟩,⟨⟨(R u70 Z279 70),(R (R (R Z3234 u59 59) u61 61) u64 64),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z999,Z3911,Z999,Z999⟩,(R Z1718 u50 50),Z2392⟩,⟨⟨Z473,Z3390,Z473,Z473⟩,⟨(R u71 Z1153 71),Z3987,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R (R Z1877 u5 5) u45 45),(R (R u114 (R Z2589 u113 113) 114) u122 122)⟩,⟨⟨(R u6 Z635 6),Z3606,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨(R u91 Z1404 91),Z4079,(R u91 Z1404 91),(R u91 Z1404 91)⟩,Z2025,Z2767⟩⟩,⟨⟨⟨(R u65 Z32 65),Z2901,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u114 Z880 114),Z3828,(R u114 Z880 114),(R u114 Z880 114)⟩,(R u91 Z1572 91),Z2273⟩,⟨⟨(R u71 Z310 71),Z3295,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1039,Z3931,Z1039,Z1039⟩,Z1754,Z2420⟩,⟨⟨Z528,Z3441,Z528,Z528⟩,⟨(R u96 Z1207 96),Z4007,(R u96 Z1207 96),(R u96 Z1207 96)⟩,(R u6 Z1914 6),(R (R Z2641 u113 113) u123 123)⟩,⟨⟨(R u70 Z677 70),Z3653,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨(R u96 Z1420 96),Z4109,(R u96 Z1420 96),(R u96 Z1420 96)⟩,Z2061,Z2793⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z928,Z3862,Z928,Z928⟩,(R u96 Z1624 96),Z2341⟩,⟨⟨(R u1 Z373 1),Z3311,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u6 Z1074 6),Z3947,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1796,(R (R Z2456 u44 44) u64 64)⟩,⟨⟨Z558,Z3506,Z558,Z558⟩,⟨Z1290,Z4026,Z1290,Z1290⟩,(R u70 Z1949 70),(R u114 Z2685 114)⟩,⟨⟨(R u71 Z720 71),Z3708,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1468,Z4127,Z1468,Z1468⟩,(R (R (R Z2141 u41 41) u44 44) u58 58),Z2818⟩⟩,⟨⟨⟨(R u6 Z257 6),(R (R (R Z3181 u58 58) u61 61) u64 64),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z963,Z3884,Z963,Z963⟩,(R u1 Z1647 1),Z2363⟩,⟨⟨Z434,Z3341,Z434,Z434⟩,⟨(R u7 Z1116 7),Z3969,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1834,Z2483⟩,⟨⟨(R Z601 u5 5),Z3564,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R u91 (R Z1369 u89 89) 91),Z4045,(R u91 (R Z1369 u89 89) 91),(R u91 (R Z1369 u89 89) 91)⟩,(R u71 Z1991 71),(R Z2722 u61 61)⟩,⟨⟨Z769,Z3752,Z769,Z769⟩,⟨(R u96 Z1508 96),Z4145,(R u96 Z1508 96),(R u96 Z1508 96)⟩,(R (R (R Z2194 u41 41) u44 44) u59 59),Z2843⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z2883 u64 64),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u65 Z824 65),Z3801,(R u65 Z824 65),(R u65 Z824 65)⟩,(R (R Z1555 u27 27) u32 32),Z2261⟩,⟨⟨(R u7 Z287 7),Z3246,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1003,Z3917,Z1003,Z1003⟩,(R u114 Z1725 114),(R Z2406 u45 45)⟩,⟨⟨Z487,Z3415,Z487,Z487⟩,⟨Z1163,Z3993,Z1163,Z1163⟩,Z1883,Z2594⟩,⟨⟨(R u6 Z647 6),Z3613,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨(R u96 (R u91 Z1408 91) 96),Z4084,(R u96 (R u91 Z1408 91) 96),(R u96 (R u91 Z1408 91) 96)⟩,Z2035,(R u114 Z2780 114)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z2906,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R u114 Z889 114),Z3832,(R u114 Z889 114),(R u114 Z889 114)⟩,(R u91 Z1578 91),Z2304⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R u96 Z3299 96),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1048,Z3935,Z1048,Z1048⟩,Z1769,Z2425⟩,⟨⟨Z533,Z3469,Z533,Z533⟩,⟨(R u57 Z1226 57),Z4011,(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R u6 Z1921 6),(R (R Z2646 u113 113) u123 123)⟩,⟨⟨(R u7 Z688 7),Z3660,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨Z1430,Z4113,Z1430,Z1430⟩,(R u121 (R u105 Z2098 105) 121),Z2803⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3097,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u91 Z935 91),Z3868,(R u91 Z935 91),(R u91 Z935 91)⟩,(R u96 Z1628 96),Z2346⟩,⟨⟨(R Z391 u41 41),Z3320,(R Z391 u41 41),(R Z391 u41 41)⟩,⟨(R u70 Z1089 70),Z3955,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1806,(R (R Z2461 u44 44) u64 64)⟩,⟨⟨Z566,Z3512,Z566,Z566⟩,⟨(R Z1294 u58 58),Z4030,(R Z1294 u58 58),(R Z1294 u58 58)⟩,Z1958,(R u114 Z2689 114)⟩,⟨⟨(R u71 Z727 71),Z3715,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨(R (R Z1479 u89 89) u125 125),Z4131,(R (R Z1479 u89 89) u125 125),(R (R Z1479 u89 89) u125 125)⟩,(R u105 Z2145 105),Z2823⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3199,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R Z975 u52 52),Z3896,(R Z975 u52 52),(R Z975 u52 52)⟩,(R u65 Z1670 65),Z2368⟩,⟨⟨Z448,Z3359,Z448,Z448⟩,⟨(R u7 Z1124 7),Z3973,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1839,Z2487⟩,⟨⟨Z610,Z3570,Z610,Z610⟩,⟨(R (R u91 Z1373 91) u123 123),Z4051,(R (R u91 Z1373 91) u123 123),(R (R u91 Z1373 91) u123 123)⟩,(R u71 Z1999 71),Z2730⟩,⟨⟨(R u96 Z777 96),Z3758,(R u96 Z777 96),(R u96 Z777 96)⟩,⟨Z1512,Z4155,Z1512,Z1512⟩,(R u105 Z2198 105),Z2847⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2888,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z847,Z3810,Z847,Z847⟩,(R u96 Z1563 96),Z2265⟩,⟨⟨(R u7 Z296 7),(R (R Z3259 u123 123) u125 125),(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1013,(R Z3921 u45 45),Z1013,Z1013⟩,(R u114 Z1733 114),Z2411⟩,⟨⟨Z504,Z3425,Z504,Z504⟩,⟨(R Z1187 u32 32),(R Z3997 u45 45),(R Z1187 u32 32),(R Z1187 u32 32)⟩,Z1890,(R (R Z2615 u52 52) u59 59)⟩,⟨⟨(R u6 Z653 6),Z3635,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨(R u96 Z1412 96),Z4088,(R u96 Z1412 96),(R u96 Z1412 96)⟩,Z2042,(R u114 Z2784 114)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z2910,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z902,Z3839,Z902,Z902⟩,(R u96 Z1616 96),Z2311⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R u96 Z3303 96),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R Z1056 u69 69),Z3939,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1777,Z2431⟩,⟨⟨(R Z549 u44 44),Z3475,(R Z549 u44 44),(R Z549 u44 44)⟩,⟨Z1270,Z4015,Z1270,Z1270⟩,Z1926,(R u114 Z2677 114)⟩,⟨⟨(R u7 Z697 7),Z3670,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1439,Z4118,Z1439,Z1439⟩,(R u121 (R u105 Z2106 105) 121),Z2809⟩⟩,⟨⟨⟨Z163,(R (R Z3101 u122 122) u123 123),Z163,Z163⟩,⟨Z947,Z3876,Z947,Z947⟩,(R u96 Z1634 96),(R Z2353 u45 45)⟩,⟨⟨(R u65 Z405 65),Z3324,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u70 Z1097 70),Z3959,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R (R Z1823 u44 44) u52 52),Z2468⟩,⟨⟨Z575,Z3519,Z575,Z575⟩,⟨(R (R Z1317 u89 89) u122 122),Z4036,(R (R Z1317 u89 89) u122 122),(R (R Z1317 u89 89) u122 122)⟩,(R u7 Z1968 7),Z2693⟩,⟨⟨Z735,Z3721,Z735,Z735⟩,⟨Z1487,(R Z4136 u45 45),Z1487,Z1487⟩,(R u105 Z2152 105),Z2834⟩⟩,⟨⟨⟨(R u70 Z271 70),(R (R Z3206 u122 122) u125 125),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z980,Z3901,Z980,Z980⟩,(R u105 (R u65 Z1681 65) 105),Z2374⟩,⟨⟨Z459,Z3376,Z459,Z459⟩,⟨(R u7 Z1130 7),Z3977,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1847,(R u57 Z2505 57)⟩,⟨⟨Z618,Z3585,Z618,Z618⟩,⟨Z1390,Z4055,Z1390,Z1390⟩,(R u71 Z2004 71),(R (R Z2751 u113 113) u125 125)⟩,⟨⟨Z787,Z3762,Z787,Z787⟩,⟨Z1517,Z4159,Z1517,Z1517⟩,(R u105 Z2211 105),Z2854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2895,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z872,Z3824,Z872,Z872⟩,(R u96 (R u91 Z1567 91) 96),Z2269⟩,⟨⟨(R u71 Z302 71),Z3291,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R Z1027 u5 5),Z3927,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1748,Z2415⟩,⟨⟨(R u91 Z516 91),Z3434,(R u91 Z516 91),(R u91 Z516 91)⟩,⟨Z1196,Z4003,Z1196,Z1196⟩,(R Z1901 u69 69),(R Z2620 u59 59)⟩,⟨⟨(R u70 Z668 70),Z3644,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨Z1416,(R Z4104 u45 45),Z1416,Z1416⟩,Z2051,Z2788⟩⟩,⟨⟨⟨Z88,Z3052,Z88,Z88⟩,⟨(R Z922 u27 27),Z3858,(R Z922 u27 27),(R Z922 u27 27)⟩,(R u96 Z1620 96),(R u105 Z2320 105)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3307,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u6 Z1067 6),Z3943,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1786,Z2435⟩,⟨⟨(R Z553 u44 44),Z3498,(R Z553 u44 44),(R Z553 u44 44)⟩,⟨Z1277,Z4021,Z1277,Z1277⟩,(R u70 Z1941 70),Z2681⟩,⟨⟨(R u7 Z704 7),Z3690,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨(R Z1452 u61 61),Z4122,(R Z1452 u61 61),(R Z1452 u61 61)⟩,Z2117,Z2813⟩⟩,⟨⟨⟨Z189,Z3158,Z189,Z189⟩,⟨Z956,Z3880,Z956,Z956⟩,(R u96 Z1638 96),Z2359⟩,⟨⟨Z425,Z3333,Z425,Z425⟩,⟨(R u70 Z1103 70),Z3963,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1827,Z2474⟩,⟨⟨Z579,Z3545,Z579,Z579⟩,⟨(R Z1321 u122 122),Z4040,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u7 Z1977 7),Z2704⟩,⟨⟨Z752,Z3743,Z752,Z752⟩,⟨Z1499,Z4141,Z1499,Z1499⟩,Z2188,Z2838⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3211,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z990,Z3905,Z990,Z990⟩,Z1695,Z2387⟩,⟨⟨Z468,Z3384,Z468,Z468⟩,⟨(R u71 Z1146 71),Z3981,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1851,(R u114 Z2580 114)⟩,⟨⟨(R Z627 u69 69),Z3593,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨(R (R Z1398 u27 27) u32 32),Z4060,(R (R Z1398 u27 27) u32 32),(R (R Z1398 u27 27) u32 32)⟩,Z2017,Z2756⟩,⟨⟨(R u1 Z800 1),Z3769,(R u1 Z800 1),(R u1 Z800 1)⟩,⟨(R u96 Z1522 96),Z4163,(R u96 Z1522 96),(R u96 Z1522 96)⟩,Z2252,Z2858⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z2880 u52 52) u64 64),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u1 Z809 1),Z3789,(R u1 Z809 1),(R u1 Z809 1)⟩,Z1534,Z2258⟩,⟨⟨(R u70 (R Z280 u69 69) 70),(R (R Z3236 u59 59) u64 64),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1000,Z3912,Z1000,Z1000⟩,Z1720,Z2399⟩,⟨⟨Z474,Z3410,Z474,Z474⟩,⟨(R u71 Z1155 71),Z3988,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R (R Z1878 u5 5) u45 45),(R (R u114 (R Z2591 u113 113) 114) u122 122)⟩,⟨⟨(R u6 Z638 6),Z3608,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨(R u91 Z1405 91),Z4080,(R u91 Z1405 91),(R u91 Z1405 91)⟩,Z2028,Z2768⟩⟩,⟨⟨⟨(R u65 Z33 65),Z2902,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z882,Z3829,Z882,Z882⟩,(R u91 Z1573 91),Z2274⟩,⟨⟨(R u71 Z311 71),Z3296,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1041,Z3932,Z1041,Z1041⟩,Z1760,Z2421⟩,⟨⟨Z529,Z3443,Z529,Z529⟩,⟨Z1212,Z4008,Z1212,Z1212⟩,(R u6 Z1915 6),(R (R Z2642 u113 113) u123 123)⟩,⟨⟨(R u70 Z679 70),Z3654,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1421,Z4110,Z1421,Z1421⟩,Z2063,Z2794⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u91 Z929 91),Z3863,(R u91 Z929 91),(R u91 Z929 91)⟩,(R u96 Z1625 96),Z2342⟩,⟨⟨(R u1 Z376 1),Z3317,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u6 Z1076 6),Z3948,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1798,(R (R Z2458 u44 44) u64 64)⟩,⟨⟨Z559,Z3508,Z559,Z559⟩,⟨(R Z1291 u58 58),Z4027,(R Z1291 u58 58),(R Z1291 u58 58)⟩,(R u70 Z1950 70),(R u114 Z2686 114)⟩,⟨⟨(R u71 Z721 71),Z3710,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨(R (R Z1476 u89 89) u125 125),Z4128,(R (R Z1476 u89 89) u125 125),(R (R Z1476 u89 89) u125 125)⟩,(R (R Z2142 u41 41) u58 58),Z2819⟩⟩,⟨⟨⟨(R u6 Z258 6),(R (R Z3183 u58 58) u61 61),(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z972,Z3885,Z972,Z972⟩,(R u1 Z1650 1),Z2365⟩,⟨⟨Z437,Z3351,Z437,Z437⟩,⟨(R u7 Z1118 7),Z3970,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1835,Z2484⟩,⟨⟨(R (R Z602 u5 5) u45 45),Z3566,(R (R Z602 u5 5) u45 45),(R (R Z602 u5 5) u45 45)⟩,⟨(R (R u91 (R Z1370 u89 89) 91) u123 123),Z4046,(R (R u91 (R Z1370 u89 89) 91) u123 123),(R (R u91 (R Z1370 u89 89) 91) u123 123)⟩,(R u71 Z1993 71),(R Z2724 u61 61)⟩,⟨⟨(R u96 Z771 96),Z3754,(R u96 Z771 96),(R u96 Z771 96)⟩,⟨(R u96 Z1509 96),Z4146,(R u96 Z1509 96),(R u96 Z1509 96)⟩,(R (R Z2195 u44 44) u59 59),Z2844⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z2884 u52 52) u64 64),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z830 65),Z3803,(R u65 Z830 65),(R u65 Z830 65)⟩,(R (R Z1559 u27 27) u32 32),Z2262⟩,⟨⟨(R u7 Z292 7),Z3247,(R u7 Z292 7),(R u7 Z292 7)⟩,⟨Z1004,Z3918,Z1004,Z1004⟩,(R u114 Z1727 114),(R Z2408 u45 45)⟩,⟨⟨(R Z495 u27 27),Z3417,(R Z495 u27 27),(R Z495 u27 27)⟩,⟨Z1170,Z3994,Z1170,Z1170⟩,Z1884,Z2606⟩,⟨⟨(R u6 Z648 6),Z3620,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨(R u91 Z1409 91),Z4085,(R u91 Z1409 91),(R u91 Z1409 91)⟩,Z2038,Z2781⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z2907,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z892,Z3833,Z892,Z892⟩,(R u91 Z1579 91),Z2306⟩,⟨⟨Z315,(R u96 Z3300 96),Z315,Z315⟩,⟨(R Z1051 u69 69),Z3936,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1772,Z2427⟩,⟨⟨Z538,Z3470,Z538,Z538⟩,⟨(R u57 Z1234 57),Z4012,(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R u6 Z1923 6),(R u114 Z2674 114)⟩,⟨⟨(R u7 Z691 7),Z3661,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨Z1431,(R Z4114 u45 45),Z1431,Z1431⟩,(R u121 (R u105 Z2100 105) 121),Z2806⟩⟩,⟨⟨⟨Z141,Z3098,Z141,Z141⟩,⟨Z937,Z3873,Z937,Z937⟩,(R u96 Z1629 96),Z2348⟩,⟨⟨(R u65 Z396 65),Z3321,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u70 Z1091 70),Z3956,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1812,Z2463⟩,⟨⟨Z572,Z3514,Z572,Z572⟩,⟨(R Z1295 u58 58),Z4031,(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R u7 Z1962 7),Z2690⟩,⟨⟨(R u71 Z729 71),Z3716,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨(R (R Z1480 u89 89) u125 125),(R Z4132 u45 45),(R (R Z1480 u89 89) u125 125),(R (R Z1480 u89 89) u125 125)⟩,(R u105 Z2147 105),Z2824⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3200,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R Z976 u52 52),Z3897,(R Z976 u52 52),(R Z976 u52 52)⟩,(R u65 Z1673 65),Z2369⟩,⟨⟨Z450,Z3372,Z450,Z450⟩,⟨(R u7 Z1126 7),Z3974,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1841,(R u57 Z2499 57)⟩,⟨⟨Z612,Z3581,Z612,Z612⟩,⟨(R (R u91 (R Z1374 u89 89) 91) u123 123),Z4052,(R (R u91 (R Z1374 u89 89) 91) u123 123),(R (R u91 (R Z1374 u89 89) 91) u123 123)⟩,(R u71 Z2000 71),(R (R Z2747 u113 113) u125 125)⟩,⟨⟨Z778,Z3759,Z778,Z778⟩,⟨Z1513,Z4156,Z1513,Z1513⟩,(R u105 Z2200 105),Z2849⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2889,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z856,Z3816,Z856,Z856⟩,(R u96 Z1564 96),Z2266⟩,⟨⟨(R u7 Z297 7),(R (R Z3260 u123 123) u125 125),(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1015,(R Z3922 u45 45),Z1015,Z1015⟩,(R u114 Z1736 114),Z2412⟩,⟨⟨(R u91 Z506 91),Z3427,(R u91 Z506 91),(R u91 Z506 91)⟩,⟨(R Z1189 u32 32),(R Z3998 u45 45),(R Z1189 u32 32),(R Z1189 u32 32)⟩,Z1892,(R (R Z2616 u52 52) u59 59)⟩,⟨⟨(R u70 Z661 70),Z3637,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨(R u96 Z1413 96),Z4089,(R u96 Z1413 96),(R u96 Z1413 96)⟩,Z2045,(R u114 Z2785 114)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z2911,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z905,Z3840,Z905,Z905⟩,(R u96 Z1617 96),(R u105 Z2313 105)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3304,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1057,Z3940,Z1057,Z1057⟩,Z1778,Z2432⟩,⟨⟨(R Z550 u44 44),Z3488,(R Z550 u44 44),(R Z550 u44 44)⟩,⟨Z1272,Z4016,Z1272,Z1272⟩,(R u70 Z1935 70),Z2678⟩,⟨⟨(R u7 Z700 7),Z3675,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨Z1440,Z4119,Z1440,Z1440⟩,(R u121 (R u105 Z2107 105) 121),Z2810⟩⟩,⟨⟨⟨Z164,(R (R Z3102 u122 122) u123 123),Z164,Z164⟩,⟨Z951,Z3877,Z951,Z951⟩,(R u96 Z1635 96),Z2356⟩,⟨⟨(R u105 (R u65 Z409 65) 105),Z3327,(R u105 (R u65 Z409 65) 105),(R u105 (R u65 Z409 65) 105)⟩,⟨(R u70 Z1099 70),Z3960,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R (R Z1824 u44 44) u52 52),Z2469⟩,⟨⟨Z576,Z3521,Z576,Z576⟩,⟨(R (R Z1318 u89 89) u122 122),Z4037,(R (R Z1318 u89 89) u122 122),(R (R Z1318 u89 89) u122 122)⟩,(R u7 Z1971 7),Z2698⟩,⟨⟨Z739,Z3722,Z739,Z739⟩,⟨Z1488,(R Z4137 u45 45),Z1488,Z1488⟩,Z2154,Z2835⟩⟩,⟨⟨⟨(R u70 Z272 70),(R (R Z3207 u122 122) u125 125),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z981,Z3902,Z981,Z981⟩,(R u105 (R u65 Z1684 65) 105),Z2377⟩,⟨⟨Z460,Z3378,Z460,Z460⟩,⟨(R u71 Z1139 71),Z3978,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1848,(R u57 Z2506 57)⟩,⟨⟨Z619,Z3586,Z619,Z619⟩,⟨Z1391,Z4057,Z1391,Z1391⟩,Z2005,(R (R Z2752 u113 113) u125 125)⟩,⟨⟨Z792,Z3763,Z792,Z792⟩,⟨(R u96 Z1518 96),Z4160,(R u96 Z1518 96),(R u96 Z1518 96)⟩,Z2214,Z2855⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2896,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z873,Z3825,Z873,Z873⟩,(R u96 Z1569 96),Z2270⟩,⟨⟨(R u71 Z303 71),Z3292,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1032,Z3928,Z1032,Z1032⟩,Z1749,Z2416⟩,⟨⟨(R u91 Z519 91),Z3436,(R u91 Z519 91),(R u91 Z519 91)⟩,⟨(R u96 Z1198 96),Z4004,(R u96 Z1198 96),(R u96 Z1198 96)⟩,(R Z1902 u69 69),Z2626⟩,⟨⟨(R u70 Z670 70),Z3645,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1417,Z4105,Z1417,Z1417⟩,Z2054,(R u114 Z2790 114)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z924 u27 27),Z3859,(R Z924 u27 27),(R Z924 u27 27)⟩,(R u96 Z1621 96),(R Z2326 u125 125)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R u96 Z3308 96),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u6 Z1069 6),Z3944,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1789,Z2437⟩,⟨⟨Z554,Z3500,Z554,Z554⟩,⟨Z1281,Z4022,Z1281,Z1281⟩,(R u70 Z1944 70),Z2682⟩,⟨⟨(R u7 Z706 7),Z3694,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨(R Z1453 u61 61),(R Z4123 u45 45),(R Z1453 u61 61),(R Z1453 u61 61)⟩,Z2135,Z2814⟩⟩,⟨⟨⟨Z190,Z3178,Z190,Z190⟩,⟨Z957,Z3881,Z957,Z957⟩,(R u96 Z1639 96),Z2360⟩,⟨⟨Z428,Z3335,Z428,Z428⟩,⟨Z1105,Z3964,Z1105,Z1105⟩,Z1828,Z2475⟩,⟨⟨Z580,Z3546,Z580,Z580⟩,⟨(R u91 Z1353 91),Z4042,(R u91 Z1353 91),(R u91 Z1353 91)⟩,(R u7 Z1978 7),Z2707⟩,⟨⟨(R Z760 u32 32),Z3746,(R Z760 u32 32),(R Z760 u32 32)⟩,⟨Z1500,Z4142,Z1500,Z1500⟩,(R (R (R Z2191 u41 41) u44 44) u59 59),Z2839⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3231,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z992,Z3906,Z992,Z992⟩,Z1698,Z2388⟩,⟨⟨Z469,Z3385,Z469,Z469⟩,⟨(R u71 Z1148 71),Z3982,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1852,(R u114 Z2583 114)⟩,⟨⟨(R Z628 u69 69),Z3595,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨(R (R Z1400 u27 27) u32 32),Z4061,(R (R Z1400 u27 27) u32 32),(R (R Z1400 u27 27) u32 32)⟩,Z2019,Z2757⟩,⟨⟨(R u1 Z802 1),Z3773,(R u1 Z802 1),(R u1 Z802 1)⟩,⟨(R u96 Z1523 96),Z4164,(R u96 Z1523 96),(R u96 Z1523 96)⟩,Z2254,Z2859⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z2881 u52 52) u64 64),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u1 Z811 1),Z3791,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1549,Z2259⟩,⟨⟨(R u7 Z285 7),(R (R Z3237 u59 59) u61 61),(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1001,Z3915,Z1001,Z1001⟩,Z1721,Z2401⟩,⟨⟨Z478,Z3412,Z478,Z478⟩,⟨(R u71 Z1156 71),Z3991,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1880,(R (R u114 (R Z2592 u113 113) 114) u122 122)⟩,⟨⟨(R u6 Z642 6),Z3610,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨(R u96 (R u91 Z1406 91) 96),(R Z4081 u45 45),(R u96 (R u91 Z1406 91) 96),(R u96 (R u91 Z1406 91) 96)⟩,Z2033,(R Z2776 u50 50)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z2903,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u114 Z884 114),Z3830,(R u114 Z884 114),(R u114 Z884 114)⟩,Z1575,Z2275⟩,⟨⟨(R u71 Z312 71),(R u96 Z3297 96),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1043,Z3933,Z1043,Z1043⟩,Z1763,Z2422⟩,⟨⟨Z530,Z3445,Z530,Z530⟩,⟨(R u57 Z1223 57),Z4009,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R u6 Z1918 6),(R (R Z2644 u113 113) u123 123)⟩,⟨⟨Z682,Z3656,Z682,Z682⟩,⟨Z1428,Z4111,Z1428,Z1428⟩,(R u121 (R u105 Z2093 105) 121),(R u114 Z2796 114)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3095,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z931,Z3864,Z931,Z931⟩,(R u96 Z1626 96),Z2343⟩,⟨⟨(R u1 Z379 1),Z3318,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u6 Z1077 6),Z3951,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1799,(R Z2459 u64 64)⟩,⟨⟨Z560,Z3509,Z560,Z560⟩,⟨(R Z1292 u58 58),Z4028,(R Z1292 u58 58),(R Z1292 u58 58)⟩,(R u70 Z1951 70),(R u114 Z2687 114)⟩,⟨⟨(R u71 Z723 71),Z3712,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨(R (R Z1477 u89 89) u125 125),Z4129,(R (R Z1477 u89 89) u125 125),(R (R Z1477 u89 89) u125 125)⟩,(R (R Z2143 u44 44) u58 58),Z2820⟩⟩,⟨⟨⟨(R u6 Z259 6),(R (R Z3184 u58 58) u64 64),(R u6 Z259 6),(R u6 Z259 6)⟩,⟨(R Z973 u52 52),Z3886,(R Z973 u52 52),(R Z973 u52 52)⟩,(R u1 Z1653 1),Z2366⟩,⟨⟨Z440,Z3352,Z440,Z440⟩,⟨(R u7 Z1120 7),Z3971,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1836,Z2485⟩,⟨⟨(R (R Z604 u5 5) u45 45),Z3568,(R (R Z604 u5 5) u45 45),(R (R Z604 u5 5) u45 45)⟩,⟨(R (R u91 (R Z1371 u89 89) 91) u123 123),Z4047,(R (R u91 (R Z1371 u89 89) 91) u123 123),(R (R u91 (R Z1371 u89 89) 91) u123 123)⟩,(R u71 Z1994 71),(R Z2726 u61 61)⟩,⟨⟨Z772,Z3756,Z772,Z772⟩,⟨(R u96 Z1510 96),Z4153,(R u96 Z1510 96),(R u96 Z1510 96)⟩,(R (R Z2196 u41 41) u59 59),Z2845⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z2885 u52 52) u64 64),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R Z840 u89 89) u113 113),Z3805,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,(R u96 (R u91 Z1561 91) 96),Z2263⟩,⟨⟨(R u7 Z293 7),Z3257,(R u7 Z293 7),(R u7 Z293 7)⟩,⟨Z1006,Z3919,Z1006,Z1006⟩,Z1730,Z2409⟩,⟨⟨(R Z500 u27 27),Z3422,(R Z500 u27 27),(R Z500 u27 27)⟩,⟨Z1176,Z3995,Z1176,Z1176⟩,Z1886,Z2607⟩,⟨⟨(R u6 Z650 6),Z3632,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨(R u91 Z1410 91),Z4086,(R u91 Z1410 91),(R u91 Z1410 91)⟩,Z2039,Z2782⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z2908,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z898,Z3835,Z898,Z898⟩,(R u96 Z1614 96),(R u105 Z2307 105)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3301,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R Z1053 u69 69),Z3937,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1773,Z2429⟩,⟨⟨Z539,Z3472,Z539,Z539⟩,⟨(R u57 Z1235 57),Z4013,(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R u6 Z1924 6),(R u114 Z2675 114)⟩,⟨⟨(R u7 Z694 7),Z3663,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨Z1433,Z4115,Z1433,Z1433⟩,(R u121 (R u105 Z2102 105) 121),Z2807⟩⟩,⟨⟨⟨Z161,(R (R Z3099 u122 122) u123 123),Z161,Z161⟩,⟨(R u91 Z939 91),Z3874,(R u91 Z939 91),(R u91 Z939 91)⟩,(R u96 Z1632 96),(R Z2351 u45 45)⟩,⟨⟨(R u65 Z399 65),Z3322,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u70 Z1093 70),Z3957,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R (R Z1820 u44 44) u52 52),Z2465⟩,⟨⟨Z573,Z3515,Z573,Z573⟩,⟨Z1306,Z4032,Z1306,Z1306⟩,(R u7 Z1965 7),Z2691⟩,⟨⟨(R u71 Z730 71),Z3718,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨Z1481,(R Z4134 u45 45),Z1481,Z1481⟩,(R u105 Z2148 105),Z2829⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3204,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R Z977 u52 52),Z3899,(R Z977 u52 52),(R Z977 u52 52)⟩,(R u105 (R u65 Z1675 65) 105),Z2371⟩,⟨⟨Z451,Z3373,Z451,Z451⟩,⟨(R u7 Z1127 7),Z3975,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1842,(R u57 Z2502 57)⟩,⟨⟨Z613,Z3582,Z613,Z613⟩,⟨Z1375,Z4053,Z1375,Z1375⟩,(R u71 Z2002 71),(R (R Z2748 u113 113) u125 125)⟩,⟨⟨(R u96 Z781 96),Z3760,(R u96 Z781 96),(R u96 Z781 96)⟩,⟨Z1514,Z4157,Z1514,Z1514⟩,Z2203,Z2850⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2890,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z868 u50 50),Z3817,(R Z868 u50 50),(R Z868 u50 50)⟩,(R u96 (R u91 Z1565 91) 96),Z2267⟩,⟨⟨(R u7 (R Z298 u5 5) 7),(R Z3261 u125 125),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1022,Z3923,Z1022,Z1022⟩,Z1741,Z2413⟩,⟨⟨(R u91 Z510 91),Z3432,(R u91 Z510 91),(R u91 Z510 91)⟩,⟨(R u96 Z1191 96),Z3999,(R u96 Z1191 96),(R u96 Z1191 96)⟩,Z1895,(R (R Z2618 u52 52) u59 59)⟩,⟨⟨(R u70 Z664 70),Z3641,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨(R u96 Z1414 96),Z4102,(R u96 Z1414 96),(R u96 Z1414 96)⟩,Z2048,(R u114 Z2786 114)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R u57 Z2927 57),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z911,Z3841,Z911,Z911⟩,(R u96 Z1618 96),(R u105 Z2315 105)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R u96 Z3305 96),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u6 Z1063 6),Z3941,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1780,Z2433⟩,⟨⟨(R Z551 u44 44),Z3491,(R Z551 u44 44),(R Z551 u44 44)⟩,⟨Z1274,Z4018,Z1274,Z1274⟩,(R u70 Z1938 70),Z2679⟩,⟨⟨(R u7 Z701 7),Z3680,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨(R Z1450 u61 61),Z4120,(R Z1450 u61 61),(R Z1450 u61 61)⟩,(R u121 (R u105 Z2109 105) 121),Z2811⟩⟩,⟨⟨⟨Z187,(R Z3103 u123 123),Z187,Z187⟩,⟨Z953,Z3878,Z953,Z953⟩,(R u96 Z1636 96),Z2357⟩,⟨⟨Z421,Z3328,Z421,Z421⟩,⟨(R u70 Z1100 70),(R Z3961 u45 45),(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R (R Z1825 u44 44) u52 52),Z2470⟩,⟨⟨Z577,Z3522,Z577,Z577⟩,⟨(R (R Z1319 u89 89) u122 122),Z4038,(R (R Z1319 u89 89) u122 122),(R (R Z1319 u89 89) u122 122)⟩,(R u7 Z1973 7),Z2700⟩,⟨⟨Z743,Z3724,Z743,Z743⟩,⟨Z1490,(R Z4138 u45 45),Z1490,Z1490⟩,(R Z2169 u122 122),Z2836⟩⟩,⟨⟨⟨(R u70 Z273 70),(R (R Z3209 u122 122) u125 125),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z984,Z3903,Z984,Z984⟩,Z1693,Z2381⟩,⟨⟨Z463,Z3380,Z463,Z463⟩,⟨(R u71 Z1142 71),Z3979,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1849,(R Z2511 u50 50)⟩,⟨⟨Z622,Z3589,Z622,Z622⟩,⟨Z1395,Z4058,Z1395,Z1395⟩,Z2011,Z2753⟩,⟨⟨(R u1 Z795 1),Z3765,(R u1 Z795 1),(R u1 Z795 1)⟩,⟨(R u96 Z1519 96),Z4161,(R u96 Z1519 96),(R u96 Z1519 96)⟩,(R Z2221 u123 123),Z2856⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z2898,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u114 Z875 114),Z3826,(R u114 Z875 114),(R u114 Z875 114)⟩,(R u96 Z1570 96),Z2271⟩,⟨⟨(R u71 Z308 71),Z3293,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1035,Z3929,Z1035,Z1035⟩,Z1751,Z2418⟩,⟨⟨Z522,Z3437,Z522,Z522⟩,⟨(R u96 Z1200 96),Z4005,(R u96 Z1200 96),(R u96 Z1200 96)⟩,Z1905,Z2627⟩,⟨⟨(R u70 Z673 70),Z3651,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨(R u96 Z1418 96),Z4107,(R u96 Z1418 96),(R u96 Z1418 96)⟩,Z2059,(R u114 Z2791 114)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z925,Z3860,Z925,Z925⟩,(R u96 Z1622 96),Z2329⟩,⟨⟨Z368,(R u96 Z3309 96),Z368,Z368⟩,⟨(R u6 Z1071 6),Z3945,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1794,Z2439⟩,⟨⟨Z556,Z3501,Z556,Z556⟩,⟨Z1283,(R Z4023 u45 45),Z1283,Z1283⟩,(R u70 Z1946 70),Z2683⟩,⟨⟨(R u71 Z714 71),Z3696,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨(R Z1454 u61 61),Z4124,(R Z1454 u61 61),(R Z1454 u61 61)⟩,(R (R (R Z2138 u41 41) u44 44) u58 58),Z2815⟩⟩,⟨⟨⟨(R u6 Z255 6),(R (R (R Z3179 u58 58) u61 61) u64 64),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z959,Z3882,Z959,Z959⟩,Z1640,Z2361⟩,⟨⟨Z431,Z3337,Z431,Z431⟩,⟨Z1110,Z3967,Z1110,Z1110⟩,Z1830,Z2476⟩,⟨⟨Z583,Z3550,Z583,Z583⟩,⟨(R u91 Z1356 91),Z4043,(R u91 Z1356 91),(R u91 Z1356 91)⟩,Z1979,Z2713⟩,⟨⟨(R Z763 u32 32),Z3749,(R Z763 u32 32),(R Z763 u32 32)⟩,⟨(R Z1502 u32 32),Z4143,(R Z1502 u32 32),(R Z1502 u32 32)⟩,(R (R Z2192 u41 41) u44 44),Z2840⟩⟩,⟨⟨⟨(R u70 Z277 70),(R (R (R Z3232 u59 59) u61 61) u64 64),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z995,Z3907,Z995,Z995⟩,Z1704,Z2389⟩,⟨⟨Z471,Z3386,Z471,Z471⟩,⟨(R u71 Z1150 71),Z3983,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1858,(R u114 Z2586 114)⟩,⟨⟨(R Z631 u69 69),Z3596,(R Z631 u69 69),(R Z631 u69 69)⟩,⟨(R u96 (R u91 Z1402 91) 96),Z4062,(R u96 (R u91 Z1402 91) 96),(R u96 (R u91 Z1402 91) 96)⟩,Z2022,Z2761⟩,⟨⟨(R u1 Z804 1),Z3784,(R u1 Z804 1),(R u1 Z804 1)⟩,⟨Z1525,Z4165,Z1525,Z1525⟩,Z2255,Z2862⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z2882 u52 52),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u65 Z821 65),Z3792,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1550,Z2260⟩,⟨⟨(R u7 Z286 7),Z3245,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1002,Z3916,Z1002,Z1002⟩,(R u114 Z1722 114),(R Z2404 u45 45)⟩,⟨⟨Z481,Z3413,Z481,Z481⟩,⟨Z1158,Z3992,Z1158,Z1158⟩,Z1881,(R (R u114 Z2593 114) u122 122)⟩,⟨⟨(R u6 Z644 6),Z3611,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨(R u96 (R u91 Z1407 91) 96),Z4082,(R u96 (R u91 Z1407 91) 96),(R u96 (R u91 Z1407 91) 96)⟩,Z2034,(R Z2778 u50 50)⟩⟩,⟨⟨⟨Z35,Z2904,Z35,Z35⟩,⟨(R u114 Z886 114),Z3831,(R u114 Z886 114),(R u114 Z886 114)⟩,Z1576,(R u105 Z2303 105)⟩,⟨⟨(R u71 Z313 71),Z3298,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1045,Z3934,Z1045,Z1045⟩,Z1768,Z2424⟩,⟨⟨Z532,Z3446,Z532,Z532⟩,⟨(R u57 Z1225 57),Z4010,(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R u6 Z1920 6),(R Z2645 u123 123)⟩,⟨⟨Z686,Z3658,Z686,Z686⟩,⟨Z1429,Z4112,Z1429,Z1429⟩,(R u121 (R u105 Z2096 105) 121),(R u114 Z2797 114)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3096,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u91 Z933 91),Z3866,(R u91 Z933 91),(R u91 Z933 91)⟩,(R u96 Z1627 96),Z2345⟩,⟨⟨(R u1 Z382 1),Z3319,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u70 Z1086 70),Z3952,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1800,(R (R Z2460 u44 44) u64 64)⟩,⟨⟨Z562,Z3510,Z562,Z562⟩,⟨(R Z1293 u58 58),Z4029,(R Z1293 u58 58),(R Z1293 u58 58)⟩,Z1952,(R u114 Z2688 114)⟩,⟨⟨(R u71 Z726 71),Z3713,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨(R Z1478 u125 125),Z4130,(R Z1478 u125 125),(R Z1478 u125 125)⟩,(R u105 Z2144 105),Z2821⟩⟩,⟨⟨⟨(R u6 Z260 6),Z3198,(R u6 Z260 6),(R u6 Z260 6)⟩,⟨(R Z974 u52 52),Z3895,(R Z974 u52 52),(R Z974 u52 52)⟩,(R u1 Z1656 1),Z2367⟩,⟨⟨Z443,Z3353,Z443,Z443⟩,⟨(R u7 Z1122 7),Z3972,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1837,Z2486⟩,⟨⟨Z609,Z3569,Z609,Z609⟩,⟨(R (R u91 (R Z1372 u89 89) 91) u123 123),Z4049,(R (R u91 (R Z1372 u89 89) 91) u123 123),(R (R u91 (R Z1372 u89 89) 91) u123 123)⟩,(R u71 Z1997 71),Z2729⟩,⟨⟨(R u96 Z775 96),Z3757,(R u96 Z775 96),(R u96 Z775 96)⟩,⟨(R u96 Z1511 96),Z4154,(R u96 Z1511 96),(R u96 Z1511 96)⟩,(R u105 Z2197 105),Z2846⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z2887,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z845,Z3806,Z845,Z845⟩,(R u96 Z1562 96),Z2264⟩,⟨⟨(R u7 Z295 7),(R (R Z3258 u123 123) u125 125),(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1009,Z3920,Z1009,Z1009⟩,(R u114 Z1731 114),Z2410⟩,⟨⟨(R u91 Z503 91),Z3424,(R u91 Z503 91),(R u91 Z503 91)⟩,⟨(R Z1184 u32 32),Z3996,(R Z1184 u32 32),(R Z1184 u32 32)⟩,Z1889,Z2613⟩,⟨⟨(R u6 Z651 6),Z3633,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨(R u91 Z1411 91),Z4087,(R u91 Z1411 91),(R u91 Z1411 91)⟩,Z2040,Z2783⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z2909,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z899,Z3837,Z899,Z899⟩,(R u96 Z1615 96),(R u105 Z2309 105)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3302,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R Z1054 u69 69),Z3938,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1775,Z2430⟩,⟨⟨Z548,Z3473,Z548,Z548⟩,⟨Z1269,Z4014,Z1269,Z1269⟩,(R u6 Z1925 6),(R u114 Z2676 114)⟩,⟨⟨(R u7 Z695 7),Z3666,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨Z1434,Z4117,Z1434,Z1434⟩,(R u121 (R u105 Z2104 105) 121),Z2808⟩⟩,⟨⟨⟨Z162,(R (R Z3100 u122 122) u123 123),Z162,Z162⟩,⟨(R u91 Z942 91),Z3875,(R u91 Z942 91),(R u91 Z942 91)⟩,(R u96 Z1633 96),(R Z2352 u45 45)⟩,⟨⟨(R u105 (R u65 Z403 65) 105),Z3323,(R u105 (R u65 Z403 65) 105),(R u105 (R u65 Z403 65) 105)⟩,⟨(R u70 Z1095 70),Z3958,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R Z1821 u44 44),Z2467⟩,⟨⟨Z574,Z3517,Z574,Z574⟩,⟨Z1309,Z4034,Z1309,Z1309⟩,(R u7 Z1967 7),Z2692⟩,⟨⟨(R u71 Z732 71),Z3719,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨Z1486,(R Z4135 u45 45),Z1486,Z1486⟩,(R u105 Z2150 105),Z2833⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R (R Z3205 u122 122) u125 125),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z979,Z3900,Z979,Z979⟩,(R u65 Z1679 65),Z2372⟩,⟨⟨Z453,Z3375,Z453,Z453⟩,⟨(R u7 Z1129 7),Z3976,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1846,(R u57 Z2503 57)⟩,⟨⟨Z616,Z3583,Z616,Z616⟩,⟨Z1389,(R Z4054 u45 45),Z1389,Z1389⟩,(R u71 Z2003 71),(R Z2750 u125 125)⟩,⟨⟨(R u96 Z784 96),Z3761,(R u96 Z784 96),(R u96 Z784 96)⟩,⟨Z1516,Z4158,Z1516,Z1516⟩,(R u105 Z2209 105),Z2853⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2892,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z870 u50 50),Z3823,(R Z870 u50 50),(R Z870 u50 50)⟩,(R u96 (R u91 Z1566 91) 96),Z2268⟩,⟨⟨(R u71 Z301 71),(R (R Z3263 u123 123) u125 125),(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R Z1025 u5 5),Z3924,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1746,Z2414⟩,⟨⟨(R u91 Z512 91),Z3433,(R u91 Z512 91),(R u91 Z512 91)⟩,⟨(R u96 Z1194 96),Z4000,(R u96 Z1194 96),(R u96 Z1194 96)⟩,(R Z1900 u69 69),(R (R Z2619 u52 52) u59 59)⟩,⟨⟨(R u70 Z667 70),Z3642,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1415,Z4103,Z1415,Z1415⟩,Z2049,Z2787⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R (R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59) u61 61),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R Z919 u27 27),Z3854,(R Z919 u27 27),(R Z919 u27 27)⟩,(R u96 Z1619 96),Z2317⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R u96 Z3306 96),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u6 Z1065 6),Z3942,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1784,Z2434⟩,⟨⟨(R Z552 u44 44),Z3495,(R Z552 u44 44),(R Z552 u44 44)⟩,⟨Z1275,Z4020,Z1275,Z1275⟩,(R u70 Z1940 70),Z2680⟩,⟨⟨(R u7 Z703 7),Z3689,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨(R Z1451 u61 61),Z4121,(R Z1451 u61 61),(R Z1451 u61 61)⟩,(R u105 Z2112 105),Z2812⟩⟩,⟨⟨⟨Z188,(R Z3104 u122 122),Z188,Z188⟩,⟨Z954,Z3879,Z954,Z954⟩,(R u96 Z1637 96),Z2358⟩,⟨⟨Z424,Z3331,Z424,Z424⟩,⟨(R u70 Z1102 70),(R Z3962 u45 45),(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1826,Z2472⟩,⟨⟨Z578,Z3524,Z578,Z578⟩,⟨(R (R Z1320 u89 89) u122 122),(R Z4039 u45 45),(R (R Z1320 u89 89) u122 122),(R (R Z1320 u89 89) u122 122)⟩,(R u7 Z1976 7),Z2701⟩,⟨⟨Z746,Z3742,Z746,Z746⟩,⟨Z1491,(R Z4139 u45 45),Z1491,Z1491⟩,Z2170,Z2837⟩⟩,⟨⟨⟨(R u70 Z274 70),(R Z3210 u122 122),(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z986,Z3904,Z986,Z986⟩,Z1694,Z2382⟩,⟨⟨Z466,Z3382,Z466,Z466⟩,⟨(R u71 Z1144 71),Z3980,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1850,(R u114 Z2579 114)⟩,⟨⟨Z625,Z3591,Z625,Z625⟩,⟨(R (R Z1396 u27 27) u32 32),Z4059,(R (R Z1396 u27 27) u32 32),(R (R Z1396 u27 27) u32 32)⟩,Z2016,Z2755⟩,⟨⟨(R u1 Z798 1),Z3767,(R u1 Z798 1),(R u1 Z798 1)⟩,⟨(R u96 Z1520 96),Z4162,(R u96 Z1520 96),(R u96 Z1520 96)⟩,Z2250,Z2857⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2900,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u114 Z878 114),Z3827,(R u114 Z878 114),(R u114 Z878 114)⟩,(R u91 Z1571 91),Z2272⟩,⟨⟨(R u71 Z309 71),(R u96 Z3294 96),(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1037,Z3930,Z1037,Z1037⟩,Z1752,Z2419⟩,⟨⟨Z527,Z3439,Z527,Z527⟩,⟨(R u96 Z1204 96),Z4006,(R u96 Z1204 96),(R u96 Z1204 96)⟩,(R u6 Z1912 6),Z2630⟩,⟨⟨(R u70 Z676 70),Z3652,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨(R u96 Z1419 96),Z4108,(R u96 Z1419 96),(R u96 Z1419 96)⟩,Z2060,(R u114 Z2792 114)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u91 Z926 91),Z3861,(R u91 Z926 91),(R u91 Z926 91)⟩,(R u96 Z1623 96),Z2340⟩,⟨⟨(R u1 Z370 1),(R u96 Z3310 96),(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u6 Z1073 6),Z3946,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1795,Z2450⟩,⟨⟨Z557,Z3505,Z557,Z557⟩,⟨Z1286,Z4024,Z1286,Z1286⟩,(R u70 Z1947 70),(R u114 Z2684 114)⟩,⟨⟨(R u71 Z717 71),Z3707,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨Z1462,Z4126,Z1462,Z1462⟩,(R (R (R Z2140 u41 41) u44 44) u58 58),Z2817⟩⟩,⟨⟨⟨(R u6 Z256 6),(R (R (R Z3180 u58 58) u61 61) u64 64),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z962,Z3883,Z962,Z962⟩,(R u1 Z1644 1),Z2362⟩,⟨⟨Z433,Z3339,Z433,Z433⟩,⟨(R u7 Z1113 7),Z3968,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1833,Z2482⟩,⟨⟨Z586,Z3563,Z586,Z586⟩,⟨(R u91 Z1365 91),Z4044,(R u91 Z1365 91),(R u91 Z1365 91)⟩,(R u71 Z1988 71),(R Z2721 u61 61)⟩,⟨⟨(R u96 Z768 96),Z3750,(R u96 Z768 96),(R u96 Z768 96)⟩,⟨(R Z1505 u32 32),Z4144,(R Z1505 u32 32),(R Z1505 u32 32)⟩,(R (R (R Z2193 u41 41) u44 44) u59 59),Z2841⟩⟩,⟨⟨⟨(R u70 Z278 70),(R (R (R Z3233 u59 59) u61 61) u64 64),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z998,Z3908,Z998,Z998⟩,(R Z1716 u50 50),Z2390⟩,⟨⟨Z472,Z3388,Z472,Z472⟩,⟨(R u71 Z1152 71),Z3984,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R (R Z1874 u5 5) u45 45),(R (R u114 (R Z2588 u113 113) 114) u122 122)⟩,⟨⟨Z633,Z3602,Z633,Z633⟩,⟨(R u91 Z1403 91),Z4078,(R u91 Z1403 91),(R u91 Z1403 91)⟩,Z2023,Z2762⟩,⟨⟨(R u1 Z806 1),Z3786,(R u1 Z806 1),(R u1 Z806 1)⟩,⟨Z1526,Z4166,Z1526,Z1526⟩,Z2256,Z2863⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2474030 ok2474030)
