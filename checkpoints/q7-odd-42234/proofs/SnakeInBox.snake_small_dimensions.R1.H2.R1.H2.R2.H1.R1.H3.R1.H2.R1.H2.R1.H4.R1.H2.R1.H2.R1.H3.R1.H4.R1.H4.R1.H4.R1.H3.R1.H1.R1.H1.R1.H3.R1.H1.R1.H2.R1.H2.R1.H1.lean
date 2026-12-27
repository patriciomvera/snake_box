import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1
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
private def s2314743 : Store4 := (node (node (node (node (node (node (lf 286727) (lf 24831082578) (lf 286727) (lf 286727)) (node (lf 100616656707747) (lf 3473791) (lf 100616656707747) (lf 100616656707747)) (lf 35738356228129) (lf 1117015867454455960)) (node (node (lf 663569) (lf 3326211) (lf 663569) (lf 663569)) (node (lf 1417261) (lf 14362001425) (lf 1417261) (lf 1417261)) (lf 127007486189767) (lf 123710025195735)) (node (node (lf 119309428007061) (lf 3309873) (lf 119309428007061) (lf 119309428007061)) (node (lf 3825508373) (lf 139650460008506) (lf 3825508373) (lf 3825508373)) (lf 1053962173398221003) (lf 13208364209916567371846)) (node (node (lf 12819095703) (lf 3227993) (lf 12819095703) (lf 12819095703)) (node (lf 4094124077) (lf 17047683198) (lf 4094124077) (lf 4094124077)) (lf 745555) (lf 1639371844128178220))) (node (node (node (lf 172037) (lf 208915598639164) (lf 172037) (lf 172037)) (node (lf 31338833174565) (lf 15033171973) (lf 31338833174565) (lf 31338833174565)) (lf 141300197728441) (lf 120960977551514)) (node (node (lf 1220629) (lf 3326221) (lf 1220629) (lf 1220629)) (node (lf 1433647) (lf 109961363914776) (lf 1433647) (lf 1433647)) (lf 57729796874311) (lf 8265145767599913156766)) (node (node (lf 120407060603027) (lf 3277113) (lf 120407060603027) (lf 120407060603027)) (node (lf 105015642742935) (lf 126457259802696) (lf 105015642742935) (lf 105015642742935)) (lf 14832738501) (lf 62129454243881)) (node (node (lf 123705863954589) (lf 3514795) (lf 123705863954589) (lf 123705863954589)) (lf 139101174472861) (lf 1531274456344330260) (lf 69826438291503))) (node (node (node (lf 40134926082057) (lf 1153061708313116862) (lf 40134926082057) (lf 40134926082057)) (node (lf 128105521160359) (lf 10201653272) (lf 128105521160359) (lf 128105521160359)) (lf 6644392003) (lf 8389369885)) (node (node (lf 47832446984211) (lf 3490073) (lf 47832446984211) (lf 47832446984211)) (node (lf 12819226795) (lf 119858042454056) (lf 12819226795) (lf 12819226795)) (lf 114912455614601) (lf 123710025212065)) (node (node (lf 4093878293) (lf 3195205) (lf 4093878293) (lf 4093878293)) (node (lf 35737953443865) (lf 15302606938) (lf 35737953443865) (lf 35737953443865)) (lf 16040730831) (lf 132506789388489)) (node (node (lf 2886000675) (lf 3457387) (lf 2886000675) (lf 2886000675)) (lf 34638576148511) (lf 122609976533143) (lf 140203773452495))) (node (node (node (lf 918828892453732484) (lf 141303956250817) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 58827831861283) (lf 1867911) (lf 58827831861283) (lf 58827831861283)) (lf 1026932878448541828) (lf 69825498701915)) (node (node (lf 7895918115861830975622) (lf 3162407) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 91882494649641645356941328) (lf 126456051843126) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (lf 58829979639883) (lf 9445746397715736690848)) (node (node (lf 2214846487) (lf 3490127) (lf 2214846487) (lf 2214846487)) (node (lf 1531963) (lf 2031844) (lf 1531963) (lf 1531963)) (lf 101553310987325458780586000) (lf 7181459499)) (node (node (lf 774711505958748292) (lf 3539315) (lf 774711505958748292) (lf 774711505958748292)) (lf 140200686117023) (lf 53332287234073) (lf 141303419363561)))) (node (node (node (node (lf 9518817198302440767492) (lf 17249018089) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 127005875314855) (lf 10201636888) (lf 127005875314855) (lf 127005875314855)) (lf 11806208975238779502624) (lf 12765570287955625001034)) (node (node (lf 1712273) (lf 3482023) (lf 1712273) (lf 1712273)) (node (lf 3288703013) (lf 15033573472) (lf 3288703013) (lf 3288703013)) (lf 127008023044291) (lf 123710025162959)) (node (node (lf 7969822186296669536392) (lf 3473717) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 169328817504276) (lf 123158187999296) (lf 169328817504276) (lf 169328817504276)) (lf 630859) (lf 13208364209366475784230)) (node (node (lf 1318945) (lf 3440987) (lf 1318945) (lf 1318945)) (lf 68723570860061) (lf 5839151171) (lf 69826572574827))) (node (node (node (lf 1220741) (lf 69826438225983) (lf 1220741) (lf 1220741)) (node (lf 57728185999397) (lf 15435874309) (lf 57728185999397) (lf 57728185999397)) (lf 7121298999747529801888) (lf 68725987057755)) (node (node (lf 1946361877) (lf 3260687) (lf 1946361877) (lf 1946361877)) (node (lf 7449485359) (lf 15302066200) (lf 7449485359) (lf 7449485359)) (lf 57729796874309) (lf 1843297)) (node (node (lf 120409073901723) (lf 3440955) (lf 120409073901723) (lf 120409073901723)) (node (lf 855785096552431766) (lf 138551887888456) (lf 855785096552431766) (lf 855785096552431766)) (lf 6376005711) (lf 1621357445551554600)) (node (node (lf 106113677893785) (lf 3309923) (lf 106113677893785) (lf 106113677893785)) (lf 1135012671898615964) (lf 52232641470535) (lf 132507192090831))) (node (node (node (lf 110512261243017) (lf 141304359002353) (lf 110512261243017) (lf 110512261243017)) (node (lf 128104984289417) (lf 12214919222) (lf 128104984289417) (lf 128104984289417)) (lf 111063963566275) (lf 123709890977949)) (node (node (lf 84023517546408279781031942) (lf 3244315) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 16040583343) (lf 128654135607336) (lf 16040583343) (lf 16040583343)) (lf 128107668906181) (lf 123709890961617)) (node (node (lf 10537361557) (lf 3211591) (lf 10537361557) (lf 10537361557)) (node (lf 136902151184567) (lf 138553095848026) (lf 136902151184567) (lf 136902151184567)) (lf 14966972615) (lf 128108474212521)) (node (node (lf 11208532131) (lf 3285391) (lf 11208532131) (lf 11208532131)) (lf 69823216672815) (lf 999917878962077846) (lf 8855513644349823500462))) (node (node (node (lf 647215) (lf 9482770506747171700928) (lf 647215) (lf 647215)) (node (lf 102816082665643) (lf 16107233392) (lf 102816082665643) (lf 102816082665643)) (lf 56629748359235) (lf 53332690001951)) (node (node (lf 18143619768341) (lf 3375401) (lf 18143619768341) (lf 18143619768341)) (node (lf 132503030849705) (lf 138550679928886) (lf 132503030849705) (lf 132503030849705)) (lf 113813212455107) (lf 6913024035)) (node (node (lf 4228112411) (lf 3375445) (lf 4228112411) (lf 4228112411)) (node (lf 1414164371814563866) (lf 131956831289446) (lf 1414164371814563866) (lf 1414164371814563866)) (lf 123709085573321) (lf 131407411765419)) (node (node (lf 30239321546787) (lf 3219847) (lf 30239321546787) (lf 30239321546787)) (lf 140200551866543) (lf 123709622509721) (lf 141303419363505)))) (node (node (node (node (lf 1204359) (lf 16712016057) (lf 1204359) (lf 1204359)) (node (lf 127005875364007) (lf 12214902838) (lf 127005875364007) (lf 127005875364007)) (lf 141300197744829) (lf 122610379350219)) (node (node (lf 1812127763) (lf 3178761) (lf 1812127763) (lf 1812127763)) (node (lf 499757) (lf 16107044881) (lf 499757) (lf 499757)) (lf 8486466157489772093574) (lf 140202833862815)) (node (node (lf 50031738724379) (lf 3408183) (lf 50031738724379) (lf 50031738724379)) (node (lf 34638441930775) (lf 131954281152576) (lf 34638441930775) (lf 34638441930775)) (lf 6241755205) (lf 130857454854342)) (node (node (lf 53330676293663) (lf 3277151) (lf 53330676293663) (lf 53330676293663)) (lf 68723839311917) (lf 5973368853) (lf 69826572574799))) (node (node (node (lf 188423) (lf 1720444884026638398) (lf 188423) (lf 188423)) (node (lf 89464347826474012186542088) (lf 16107217008) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 9445602264933327044768) (lf 68725718605901)) (node (node (lf 85771907383428) (lf 3162391) (lf 85771907383428) (lf 85771907383428)) (node (lf 4228243495) (lf 16644243480) (lf 4228243495) (lf 4228243495)) (lf 99135754491495030974873608) (lf 12986944728738600517712)) (node (node (lf 1286173) (lf 3277119) (lf 1286173) (lf 1286173)) (node (lf 3825655849) (lf 15302574166) (lf 3825655849) (lf 3825655849)) (lf 7449731147) (lf 128108608659625)) (node (node (lf 7084274890716363292816) (lf 3424615) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 35738356244511) (lf 103366625961301253300994070) (lf 132507192058031))) (node (node (node (lf 630801) (lf 141304358969569) (lf 630801) (lf 630801)) (node (lf 8560118005452542083208) (lf 12886007872) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 5167980613) (lf 139103322218653)) (node (node (lf 100615985504407) (lf 3211553) (lf 100615985504407) (lf 100615985504407)) (node (lf 62125695688745) (lf 139649252048936) (lf 62125695688745) (lf 62125695688745)) (lf 7969930299079227113608) (lf 123709890896033)) (node (node (lf 12684894365) (lf 3408201) (lf 12684894365) (lf 12684894365)) (node (lf 106115288604825) (lf 128657893703776) (lf 106115288604825) (lf 106115288604825)) (lf 1712209) (lf 136904835670185)) (node (node (lf 1351717) (lf 3441009) (lf 1351717) (lf 1351717)) (lf 106115691405495) (lf 5973401673) (lf 1974385))) (node (node (node (lf 1695879) (lf 9482761497348356702400) (lf 1695879) (lf 1695879)) (node (lf 129205167038635) (lf 17046757502) (lf 129205167038635) (lf 129205167038635)) (lf 56630687883331) (lf 69825364451415)) (node (node (lf 84628054252196339615170568) (lf 3522857) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 132504104607917) (lf 117660227125306) (lf 132504104607917) (lf 132504104607917)) (lf 129206375243971) (lf 15638241477)) (node (node (lf 6375858207) (lf 3490133) (lf 6375858207) (lf 6375858207)) (node (lf 104466222637226) (lf 131957099724906) (lf 104466222637226) (lf 104466222637226)) (lf 132505178579145) (lf 15772237994)) (node (node (lf 56628540153895) (lf 3441021) (lf 56628540153895) (lf 56628540153895)) (lf 7084410014100092207262) (lf 136904298930377) (lf 141303419117745)))) (node (node (node (node (lf 1597587) (lf 141303956054201) (lf 1597587) (lf 1597587)) (node (lf 8486322024707362447494) (lf 13422862408) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 106115691323553) (lf 122060556427466)) (node (node (lf 10134659219) (lf 3195149) (lf 10134659219) (lf 10134659219)) (node (lf 11879686309) (lf 92369177608216) (lf 11879686309) (lf 11879686309)) (lf 48933166964805) (lf 140202699612367)) (node (node (lf 10404368998033204142098) (lf 3522871) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 1396146674501730326) (lf 117661166649416) (lf 1396146674501730326) (lf 1396146674501730326)) (lf 13758980293) (lf 1071984270166769830)) (node (node (lf 53330676293657) (lf 3408225) (lf 53330676293657) (lf 53330676293657)) (lf 106115557187757) (lf 6241689621) (lf 61030076833839))) (node (node (node (lf 1237127) (lf 141304358756543) (lf 1237127) (lf 1237127)) (node (lf 101716168335525) (lf 16912523388) (lf 101716168335525) (lf 101716168335525)) (lf 5033730115) (lf 6510321693)) (node (node (lf 47830433718291) (lf 3375385) (lf 47830433718291) (lf 47830433718291)) (node (lf 11879702695) (lf 102265856147496) (lf 11879702695) (lf 11879702695)) (lf 114912455614661) (lf 12986944727638820388896)) (node (node (lf 6241361947) (lf 3440961) (lf 6241361947) (lf 6241361947)) (node (lf 31339772715033) (lf 16644751446) (lf 31339772715033) (lf 31339772715033)) (lf 100949364644900102929465414) (lf 136904835915977)) (node (node (lf 1335331) (lf 3228009) (lf 1335331) (lf 1335331)) (lf 69823350956087) (lf 12617996332616565440534) (lf 131407411994831))) (node (node (node (lf 9887797121271134814212) (lf 141304358772929) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 32438613270563) (lf 14630469639) (lf 32438613270563) (lf 32438613270563)) (lf 125907840344261) (lf 1135030266232406172)) (node (node (lf 118208171532435) (lf 3391779) (lf 118208171532435) (lf 118208171532435)) (node (lf 62126769446953) (lf 117659958689846) (lf 62126769446953) (lf 62126769446953)) (lf 8560262142083443753096) (lf 9445746397716005191888)) (node (node (lf 14832607389) (lf 3162443) (lf 14832607389) (lf 14832607389)) (node (lf 864792845495894168) (lf 139653010145376) (lf 864792845495894168) (lf 864792845495894168)) (lf 53331750395977) (lf 7449960547)) (node (node (lf 95119098552483) (lf 3391859) (lf 95119098552483) (lf 95119098552483)) (lf 106115691372719) (lf 48934106505241) (lf 62129856913489))) (node (node (node (lf 927837191354318982) (lf 3219847) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 129205167022243) (lf 12214255633) (lf 129205167022243) (lf 129205167022243)) (lf 113812943986883) (lf 69825364418639)) (node (node (lf 119307817394327) (lf 3260715) (lf 119307817394327) (lf 119307817394327)) (node (lf 8855301943827497320592) (lf 128655343566906) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 129207314800843) (lf 1892455)) (node (node (lf 14966595743) (lf 3424599) (lf 14966595743) (lf 14966595743)) (node (lf 104466155389082) (lf 16644964464) (lf 104466155389082) (lf 104466155389082)) (lf 8855378520966094717072) (lf 8389484621)) (node (node (lf 88858040197222780681601030) (lf 3359103) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 9371810785588483047582) (lf 1117015867454570696) (lf 1153054011731607728))))) (node (node (node (node (node (lf 286739) (lf 2072825) (lf 286739) (lf 286739)) (node (lf 127004935774371) (lf 3506559) (lf 127004935774371) (lf 127004935774371)) (lf 35738356162593) (lf 1794139)) (node (node (lf 1187977) (lf 3350935) (lf 1187977) (lf 1187977)) (node (lf 3288703019) (lf 14362484822) (lf 3288703019) (lf 3288703019)) (lf 127008023060679) (lf 123710025195727)) (node (node (lf 101715631349897) (lf 3375413) (lf 101715631349897) (lf 101715631349897)) (node (lf 169328817668132) (lf 109964048269376) (lf 169328817668132) (lf 169328817668132)) (lf 1679437) (lf 13208364209916567371814)) (node (node (lf 14966579351) (lf 3277145) (lf 14966579351) (lf 14966579351)) (node (lf 4094124061) (lf 139654889193596) (lf 4094124061) (lf 4094124061)) (lf 680003) (lf 1639378441600598060))) (node (node (node (lf 303109) (lf 17249050845) (lf 303109) (lf 303109)) (node (lf 57727112241189) (lf 15033475168) (lf 57727112241189) (lf 57727112241189)) (lf 106115557105825) (lf 122060489179290)) (node (node (lf 1677893651) (lf 3162383) (lf 1677893651) (lf 1677893651)) (node (lf 3288719403) (lf 117657945423896) (lf 3288719403) (lf 3288719403)) (lf 44535120453641) (lf 9371954918371161129118)) (node (node (lf 120409073885339) (lf 3309881) (lf 120409073885339) (lf 120409073885339)) (node (lf 104465954168998) (lf 128656283091016) (lf 104465954168998) (lf 104465954168998)) (lf 990906280989769924) (lf 57731273269289)) (node (node (lf 106113677910169) (lf 3162467) (lf 106113677910169) (lf 106113677910169)) (lf 1135012671898730668) (lf 1531274456746983444) (lf 110620845065368920025317422))) (node (node (node (lf 79790579942186610048679940) (lf 1153061708313116862) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 101716705222821) (lf 11274616839) (lf 101716705222821) (lf 101716705222821)) (lf 13356277955) (lf 105181121531399715726917660)) (node (node (lf 47832447049751) (lf 3522841) (lf 47832447049751) (lf 47832447049751)) (node (lf 16040452267) (lf 123156577386536) (lf 16040452267) (lf 16040452267)) (lf 128107668906183) (lf 123710025179297)) (node (node (lf 6241361941) (lf 3227973) (lf 6241361941) (lf 6241361941)) (node (lf 11511056563710617518104) (lf 126458467762266) (lf 11511056563710617518104) (lf 11511056563710617518104)) (lf 13893198023) (lf 132506789388457)) (node (node (lf 6644097059) (lf 3195245) (lf 6644097059) (lf 6644097059)) (lf 69823216705591) (lf 122060287959238) (lf 140203773452463))) (node (node (node (lf 647175) (lf 141303956119745) (lf 647175) (lf 647175)) (node (lf 10994520702001000833058) (lf 15436144742) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 1026932878649892996) (lf 53332690034719)) (node (node (lf 7896026205551489900678) (lf 3211559) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 106114751783085) (lf 128655075131446) (lf 106114751783085) (lf 106114751783085)) (lf 58829979607107) (lf 9445746396616225063072)) (node (node (lf 4228128799) (lf 3178833) (lf 4228128799) (lf 4228128799)) (node (lf 1414164371881812010) (lf 16913301628) (lf 1414164371881812010) (lf 1414164371881812010)) (lf 101553901283135817486237712) (lf 61030076801099)) (node (node (lf 1026915284114751620) (lf 3252619) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 105015911309487) (lf 12691792317210438467608) (lf 132507192074449)))) (node (node (node (node (lf 1204357) (lf 17249018073) (lf 1204357) (lf 1204357)) (node (lf 100617059360931) (lf 11274616837) (lf 100617059360931) (lf 100617059360931)) (lf 11806208974138999439392) (lf 12765570287955625000986)) (node (node (lf 1204243) (lf 3514795) (lf 1204243) (lf 1204243)) (node (lf 401453) (lf 1867793) (lf 401453) (lf 401453)) (lf 127008023109831) (lf 140202833862871)) (node (node (lf 7969822190145161576584) (lf 3506485) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 1387141674337337364) (lf 15302393920) (lf 1387141674337337364) (lf 1387141674337337364)) (lf 5436448837) (lf 131407277777095)) (node (node (lf 53328528793629) (lf 3490139) (lf 53328528793629) (lf 53328528793629)) (lf 4362575917) (lf 5839151123) (lf 69826572574823))) (node (node (node (lf 1351813) (lf 210015244632158) (lf 1351813) (lf 1351813)) (node (lf 89462576903014139050622984) (lf 15436128358) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 9445602264933595545776) (lf 53332555816989)) (node (node (lf 204821) (lf 3293455) (lf 204821) (lf 204821)) (node (lf 3154468903) (lf 126454038577176) (lf 3154468903) (lf 3154468903)) (lf 44535120437257) (lf 53332690018385)) (node (node (lf 120409073868947) (lf 3506491) (lf 120409073868947) (lf 120409073868947)) (node (lf 104465886920854) (lf 139651399532616) (lf 104465886920854) (lf 104465886920854)) (lf 7449747535) (lf 132506789404901)) (node (node (lf 123705863938201) (lf 3342691) (lf 123705863938201) (lf 123705863938201)) (lf 1564735) (lf 52232641470487) (lf 132507192090799))) (node (node (node (lf 6198790635083801870468) (lf 141304359002337) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 6789194545579406164104) (lf 12482723847) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 1613893) (lf 139103053766861)) (node (node (lf 87421443301523) (lf 3277083) (lf 87421443301523) (lf 87421443301523)) (node (lf 8781505959783715651750) (lf 131952670539816) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 128106595131529) (lf 141302345474265)) (node (node (lf 12684861595) (lf 3227975) (lf 12684861595) (lf 12684861595)) (node (lf 101717107875993) (lf 139652607492186) (lf 101717107875993) (lf 101717107875993)) (lf 16040714439) (lf 136905372803273)) (node (node (lf 11476967587) (lf 3309935) (lf 11476967587) (lf 11476967587)) (lf 69823216672799) (lf 122060220711062) (lf 9372026984762365821102))) (node (node (node (lf 9961593105864873607174) (lf 9482770506747171569856) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 129204361732267) (lf 2031623) (lf 129204361732267) (lf 129204361732267)) (lf 47834058006599) (lf 69825498701903)) (node (node (lf 31338296188951) (lf 3408169) (lf 31338296188951) (lf 31338296188951)) (node (lf 132504104607919) (lf 139650191573046) (lf 132504104607919) (lf 132504104607919)) (lf 120410416455883) (lf 7181459523)) (node (node (lf 6375596059) (lf 3391829) (lf 6375596059) (lf 6375596059)) (node (lf 105016045559963) (lf 16644882534) (lf 105016045559963) (lf 105016045559963)) (lf 132505178595529) (lf 15973834954)) (node (node (lf 56627600613411) (lf 3375485) (lf 56627600613411) (lf 56627600613411)) (lf 140200551866527) (lf 136903762043081) (lf 132507191877809)))) (node (node (node (node (lf 1335431) (lf 16711884985) (lf 1335431) (lf 1335431)) (node (lf 6715398561535624495238) (lf 12483338298) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 106115691389105) (lf 122610379350171)) (node (node (lf 5570224147) (lf 3211529) (lf 5570224147) (lf 5570224147)) (node (lf 11879686315) (lf 2031633) (lf 11879686315) (lf 11879686315)) (lf 8486466157489704943750) (lf 122610245099727)) (node (node (lf 50031738740763) (lf 3424567) (lf 50031738740763) (lf 50031738740763)) (node (lf 31339772698647) (lf 16644571200) (lf 31339772698647) (lf 31339772698647)) (lf 630853) (lf 130857454854310)) (node (node (lf 35736342732825) (lf 3318163) (lf 35736342732825) (lf 35736342732825)) (lf 68723839311901) (lf 6241804309) (lf 69826572574767))) (node (node (node (lf 319495) (lf 1720444884026638398) (lf 319495) (lf 319495)) (node (lf 89464347826477860678582280) (lf 2031621) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 9445602263833815416992) (lf 68725718605853)) (node (node (lf 85772108734596) (lf 3211543) (lf 85772108734596) (lf 85772108734596)) (node (lf 7449468967) (lf 138548666662936) (lf 7449468967) (lf 7449468967)) (lf 99135754527523827993837576) (lf 12986944728738600517664)) (node (node (lf 2214830107) (lf 3350935) (lf 2214830107) (lf 2214830107)) (node (lf 3825655833) (lf 126458199326806) (lf 3825655833) (lf 3825655833)) (lf 6375989319) (lf 136905372803303)) (node (node (lf 8264866511433774596240) (lf 3457383) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 69823350956091) (lf 12617996333166656897046) (lf 140203907735759))) (node (node (node (lf 368669) (lf 141304358969537) (lf 368669) (lf 368669)) (node (lf 8560118009301034123400) (lf 13422878792) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 11953832472922519257092) (lf 1135030266232520908)) (node (node (lf 118208171548823) (lf 3244321) (lf 118208171548823) (lf 118208171548823)) (node (lf 62126769446959) (lf 102266795671606) (lf 62126769446959) (lf 62126769446959)) (lf 8560226109437932765320) (lf 141302345474209)) (node (node (lf 14832378013) (lf 3424585) (lf 14832378013) (lf 14832378013)) (node (lf 136902151184553) (lf 131956428636256) (lf 136902151184553) (lf 136902151184553)) (lf 53331750412361) (lf 8855486620552901755048)) (node (node (lf 2751766563) (lf 3457393) (lf 2751766563) (lf 2751766563)) (lf 106115691405487) (lf 5973401625) (lf 7584211049))) (node (node (node (lf 1433759) (lf 3162371) (lf 1433759) (lf 1433759)) (node (lf 102816082649251) (lf 10200743953) (lf 102816082649251) (lf 102816082649251)) (lf 56630687948871) (lf 52232909938719)) (node (node (lf 84628054252200188107210760) (lf 3162411) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 132504104607913) (lf 123157785346106) (lf 132504104607913) (lf 132504104607913)) (lf 129207314784459) (lf 15638241445)) (node (node (lf 10805829787) (lf 3539285) (lf 10805829787) (lf 10805829787)) (node (lf 104466222637210) (lf 16644915306) (lf 104466222637210) (lf 104466222637210)) (lf 132506252353741) (lf 130857655943338)) (node (node (lf 56628003266595) (lf 3473789) (lf 56628003266595) (lf 56628003266595)) (lf 9371810785588751548590) (lf 123709622395033) (lf 1153054011731804368)))) (node (node (node (node (lf 1597603) (lf 1153058409375531192) (lf 1597603) (lf 1597603)) (node (lf 8486322024707295297670) (lf 14362001413) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 141300197744801) (lf 999920078253801626)) (node (node (lf 10403094675) (lf 3244301) (lf 10403094675) (lf 10403094675)) (node (lf 12685025453) (lf 100065759117336) (lf 12685025453) (lf 12685025453)) (lf 57729259987013) (lf 140202699612319)) (node (node (lf 102815008792731) (lf 3178809) (lf 102815008792731) (lf 102815008792731)) (node (lf 1396149973036613654) (lf 119860189937736) (lf 1396149973036613654) (lf 1396149973036613654)) (lf 14832738507) (lf 130857387475110)) (node (node (lf 87045020344130017658339344) (lf 3440993) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 106115557187741) (lf 1531274456747098180) (lf 69826438324303))) (node (node (node (lf 1368199) (lf 140754603065566) (lf 1368199) (lf 1368199)) (node (lf 101716705222823) (lf 17046741118) (lf 101716705222823) (lf 101716705222823)) (lf 6644342851) (lf 68725987057741)) (node (node (lf 30238650343447) (lf 3408153) (lf 30238650343447) (lf 30238650343447)) (node (lf 12819243183) (lf 105564391079976) (lf 12819243183) (lf 12819243183)) (lf 119310502125765) (lf 123710025212121)) (node (node (lf 2214830101) (lf 3522881) (lf 2214830101) (lf 2214830101)) (node (lf 4362543145) (lf 138552827412566) (lf 4362543145) (lf 4362543145)) (lf 14027448523) (lf 136904835915945)) (node (node (lf 2617548835) (lf 3260777) (lf 2617548835) (lf 2617548835)) (lf 69823350956079) (lf 122610110881991) (lf 131407411994799))) (node (node (node (lf 1417373) (lf 141304224686273) (lf 1417373) (lf 1417373)) (node (lf 58827831877675) (lf 15033171975) (lf 58827831877675) (lf 58827831877675)) (lf 918844288368394372) (lf 1826911)) (node (node (lf 118209782145171) (lf 3178789) (lf 118209782145171) (lf 118209782145171)) (node (lf 91880723694654925561987088) (lf 119858981978166) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 1663051) (lf 8302034753247350751392)) (node (node (lf 8117414157133615939732) (lf 3195211) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1116998273120780456) (lf 15436906598) (lf 1116998273120780456) (lf 1116998273120780456)) (lf 62127843418185) (lf 7449960523)) (node (node (lf 125905424130211) (lf 3424627) (lf 125905424130211) (lf 125905424130211)) (lf 106115691372703) (lf 6510288969) (lf 7584161873))) (node (node (node (lf 139273) (lf 3227907) (lf 139273) (lf 139273)) (node (lf 837765199746654370) (lf 12215001142) (lf 837765199746654370) (lf 837765199746654370)) (lf 118210990497987) (lf 69825364418591)) (node (node (lf 101715094462601) (lf 3309867) (lf 101715094462601) (lf 101715094462601)) (node (lf 8855301943827497287824) (lf 131953878499386) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 129207314768067) (lf 61029942616163)) (node (node (lf 10671579287) (lf 3473751) (lf 10671579287) (lf 10671579287)) (node (lf 1548349) (lf 138554572243056) (lf 1548349) (lf 1548349)) (lf 8855446076609906966672) (lf 8389484589)) (node (node (lf 88859811084653856798556166) (lf 3383707) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 9371806279240076607646) (lf 1008925627905540248) (lf 9445818464106941382832))))) (node (node (node (node (node (lf 548883) (lf 2040037) (lf 548883) (lf 548883)) (node (lf 100617059377319) (lf 3539327) (lf 100617059377319) (lf 100617059377319)) (lf 11806208975238779568176) (lf 52233044189211)) (node (node (lf 1319057) (lf 3416479) (lf 1319057) (lf 1319057)) (node (lf 3020251173) (lf 14630469649) (lf 3020251173) (lf 3020251173)) (lf 118211393151171) (lf 140202833862875)) (node (node (lf 6789122479188201341064) (lf 3391797) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 169328817668116) (lf 117660629778496) (lf 169328817668116) (lf 169328817668116)) (lf 5436448843) (lf 13208337187768711561254)) (node (node (lf 14966841503) (lf 3359067) (lf 14966841503) (lf 14966841503)) (lf 8389107771) (lf 679955) (lf 1957999))) (node (node (node (lf 565253) (lf 140754468700348) (lf 565253) (lf 565253)) (node (lf 31339370061861) (lf 1867781) (lf 31339370061861) (lf 31339370061861)) (lf 141300197728433) (lf 1810525)) (node (node (lf 172051) (lf 3211535) (lf 172051) (lf 172051)) (node (lf 3288719399) (lf 119856968712216) (lf 3288719399) (lf 3288719399)) (lf 57730333745223) (lf 9371954918370892693662)) (node (node (lf 102815008776339) (lf 3359035) (lf 102815008776339) (lf 102815008776339)) (node (lf 104465954168982) (lf 131954818023496) (lf 104465954168982) (lf 104465954168982)) (lf 1695823) (lf 62129453998121)) (node (node (lf 123705863954585) (lf 3195235) (lf 123705863954585) (lf 123705863954585)) (lf 1135012671898730652) (lf 1761367) (lf 132507192090855))) (node (node (node (lf 79791760533807327459983364) (lf 140203706269886) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 128105521160357) (lf 11275395112) (lf 128105521160357) (lf 128105521160357)) (lf 13624713411) (lf 123709890977997)) (node (node (lf 84022336846697872777953286) (lf 3162395) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12819226791) (lf 15302197288) (lf 12819226791) (lf 12819226791)) (lf 119310502125705) (lf 141302345490641)) (node (node (lf 85837127663781805736280084) (lf 3342661) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 106115288719529) (lf 128657491050586) (lf 106115288719529) (lf 106115288719529)) (lf 14966972619) (lf 136904835899593)) (node (node (lf 6644129827) (lf 3309933) (lf 6644129827) (lf 6644129827)) (lf 69823216705583) (lf 122060287959190) (lf 9372026984762366017742))) (node (node (node (lf 385055) (lf 141303419248833) (lf 385055) (lf 385055)) (node (lf 10994736874783114616866) (lf 15704580202) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 1630279) (lf 53332690001999)) (node (node (lf 7896026205551422750854) (lf 3227943) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 132503030849709) (lf 131953610063926) (lf 132503030849709) (lf 132503030849709)) (lf 12175256455500821782594) (lf 7181492323)) (node (node (lf 6375612447) (lf 3211601) (lf 6375612447) (lf 6375612447)) (node (lf 1414164371881811994) (lf 17047519358) (lf 1414164371881811994) (lf 1414164371881811994)) (lf 101553901350691461298487312) (lf 61030076801067)) (node (node (lf 1026915284316102788) (lf 3449251) (lf 1026915284316102788) (lf 1026915284316102788)) (lf 105015911309471) (lf 123709622509769) (lf 132507192074417)))) (node (node (node (node (lf 1335429) (lf 17249018041) (lf 1335429) (lf 1335429)) (node (lf 127005338427555) (lf 11275378728) (lf 127005338427555) (lf 127005338427555)) (lf 106115691421873) (lf 12765570287955624935450)) (node (node (lf 1543675923) (lf 3547567) (lf 1543675923) (lf 1543675923)) (node (lf 4094009381) (lf 1867921) (lf 4094009381) (lf 4094009381)) (lf 7896134315035445444742) (lf 123710025162911)) (node (node (lf 7969822190145161560200) (lf 3522869) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 1499191) (lf 126456722931776) (lf 1499191) (lf 1499191)) (lf 6241787981) (lf 128108608413863)) (node (node (lf 35736342749209) (lf 3342685) (lf 35736342749209) (lf 35736342749209)) (lf 4362575901) (lf 6107586627) (lf 62129856897103))) (node (node (node (lf 1613957) (lf 210015244632126) (lf 1613957) (lf 1613957)) (node (lf 89464347826477860678582308) (lf 15704563818) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 9445602264933595545760) (lf 8389369947)) (node (node (lf 237589) (lf 3326223) (lf 237589) (lf 237589)) (node (lf 4228243499) (lf 128653061865496) (lf 4228243499) (lf 4228243499)) (lf 48933166948361) (lf 53332690018337)) (node (node (lf 837756402579759250) (lf 3522875) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 1515577) (lf 119861129461846) (lf 1515577) (lf 1515577)) (lf 5302214727) (lf 136904835916005)) (node (node (lf 123708011454621) (lf 3359079) (lf 123708011454621) (lf 123708011454621)) (lf 35738356244535) (lf 47834326425623) (lf 140203907735783))) (node (node (node (lf 7379382255801213173892) (lf 141304359002305) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 8560118009301034123428) (lf 12483354682) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 4899512387) (lf 139103053766813)) (node (node (lf 100615582834835) (lf 3490077) (lf 100615582834835) (lf 100615582834835)) (node (lf 1450033) (lf 16644374568) (lf 1450033) (lf 1450033)) (lf 128107132035209) (lf 123709890961569)) (node (node (lf 14832345243) (lf 3342663) (lf 14832345243) (lf 14832345243)) (node (lf 136901614297257) (lf 15302656096) (lf 136901614297257) (lf 136901614297257)) (lf 16040845519) (lf 136905372803241)) (node (node (lf 11476983971) (lf 3342703) (lf 11476983971) (lf 11476983971)) (lf 96111964126363120197550110) (lf 1777753) (lf 9372026984762097385646))) (node (node (node (lf 1302663) (lf 9482770506746634698944) (lf 1302663) (lf 1302663)) (node (lf 102815948431523) (lf 2031751) (lf 102815948431523) (lf 102815948431523)) (lf 56630151028807) (lf 69825498701855)) (node (node (lf 84626873552489231146975240) (lf 3424553) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 106114751766697) (lf 105565599039546) (lf 106114751766697) (lf 106114751766697)) (lf 129206509478091) (lf 7181459491)) (node (node (lf 4228112407) (lf 3424597) (lf 4228112407) (lf 4228112407)) (node (lf 103916399583387) (lf 138553901154406) (lf 103916399583387) (lf 103916399583387)) (lf 132506252353743) (lf 15973834922)) (node (node (lf 30239724216359) (lf 3391869) (lf 30239724216359) (lf 30239724216359)) (lf 140200551833775) (lf 119311441666201) (lf 141303419314385)))) (node (node (node (node (lf 1597575) (lf 141303956185305) (lf 1597575) (lf 1597575)) (node (lf 8486285992611741450374) (lf 12885426181) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 106115691389089) (lf 121510733373595)) (node (node (lf 5570256915) (lf 3227913) (lf 5570256915) (lf 5570256915)) (node (lf 11611234469) (lf 2031761) (lf 11611234469) (lf 11611234469)) (lf 1646665) (lf 140202699612375)) (node (node (lf 50031738707987) (lf 3473719) (lf 50031738707987) (lf 50031738707987)) (node (lf 1396149973103861798) (lf 138551351017536) (lf 1396149973103861798) (lf 1396149973103861798)) (lf 761933) (lf 1071984270166769830)) (node (node (lf 53328528777241) (lf 3342687) (lf 53328528777241) (lf 53328528777241)) (lf 8389107757) (lf 6241853509) (lf 69826438324327))) (node (node (node (lf 581639) (lf 141304358887647) (lf 581639) (lf 581639)) (node (lf 89464347826477860678565896) (lf 2031749) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 1597507) (lf 6510321741)) (node (node (lf 1237015) (lf 3227927) (lf 1237015) (lf 1237015)) (node (lf 7449600047) (lf 139648178307096) (lf 7449600047) (lf 7449600047)) (lf 99135754527527676485877768) (lf 12986944728738600452128)) (node (node (lf 1946378261) (lf 3375425) (lf 1946378261) (lf 1946378261)) (node (lf 35737953558569) (lf 128657222615126) (lf 35737953558569) (lf 35737953558569)) (lf 7449731143) (lf 132506789404873)) (node (node (lf 8265006124671624773776) (lf 3506535) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 35738356211759) (lf 12617969311018801217558) (lf 140203907735727))) (node (node (node (lf 630813) (lf 141304358904033) (lf 630813) (lf 630813)) (node (lf 8560118009301034107016) (lf 14362001415) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 125907571876035) (lf 1135030266232520860)) (node (node (lf 118209782161559) (lf 3277089) (lf 118209782161559) (lf 118209782161559)) (node (lf 35737416605737) (lf 105565330604086) (lf 35737416605737) (lf 35737416605737)) (lf 8560262138234951729288) (lf 123709622460577)) (node (node (lf 12684861589) (lf 3457353) (lf 12684861589) (lf 12684861589)) (node (lf 136902151184537) (lf 16644833376) (lf 136902151184537) (lf 136902151184537)) (lf 62127843434569) (lf 9150666052579047833768)) (node (node (lf 3020234789) (lf 3482023) (lf 3020234789) (lf 3020234789)) (lf 106115691405471) (lf 53332287348809) (lf 7584211025))) (node (node (node (lf 1695903) (lf 3187075) (lf 1695903) (lf 1695903)) (node (lf 129204361715875) (lf 10201735192) (lf 129204361715875) (lf 129204361715875)) (lf 98530627489893313900199942) (lf 69825364451407)) (node (node (lf 84628054252200188107194376) (lf 3195179) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 7084346957107568115856) (lf 15302344762) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 120410416439491) (lf 128108474179749)) (node (node (lf 10805829783) (lf 3359063) (lf 10805829783) (lf 10805829783)) (node (lf 855787295844155546) (lf 138554169589866) (lf 855787295844155546) (lf 855787295844155546)) (lf 132506252353737) (lf 8389533803)) (node (node (lf 56628540137507) (lf 3506557) (lf 56628540137507) (lf 56628540137507)) (lf 9371810785588751548574) (lf 136904298930329) (lf 1153054011731804336)))) (node (node (node (node (lf 873787397950718084) (lf 2072701) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 1384489) (lf 14362386518) (lf 1384489) (lf 1384489)) (lf 106115557171377) (lf 122060556427418)) (node (node (lf 10403111059) (lf 3260685) (lf 10403111059) (lf 10403111059)) (node (lf 12684992677) (lf 102264782405656) (lf 12684992677) (lf 12684992677)) (lf 40136939708425) (lf 140202699579599)) (node (node (lf 120407194837147) (lf 3211577) (lf 120407194837147) (lf 120407194837147)) (node (lf 105015777091751) (lf 123158724870216) (lf 105015777091751) (lf 105015777091751)) (lf 14027432133) (lf 1908841)) (node (node (lf 87046200935750735069642768) (lf 3473761) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 139101174472891) (lf 1531274456747098132) (lf 69826438324271))) (node (node (node (lf 1630343) (lf 140754603065534) (lf 1630343) (lf 1630343)) (node (lf 97318121824393) (lf 139271) (lf 97318121824393) (lf 97318121824393)) (lf 5570617411) (lf 68725987057693)) (node (node (lf 47830836387863) (lf 3424537) (lf 47830836387863) (lf 47830836387863)) (node (lf 16040468655) (lf 109962437656616) (lf 16040468655) (lf 16040468655)) (lf 128106595147973) (lf 123710025212113)) (node (node (lf 4093911069) (lf 3547567) (lf 4093911069) (lf 4093911069)) (node (lf 4362543129) (lf 139652339056726) (lf 4362543129) (lf 4362543129)) (lf 14027448519) (lf 128108608430249)) (node (node (lf 2885984291) (lf 3391851) (lf 2885984291) (lf 2885984291)) (lf 69823350956063) (lf 122610110881943) (lf 140203773485263))) (node (node (node (lf 1679517) (lf 141304224555201) (lf 1679517) (lf 1679517)) (node (lf 32438747488291) (lf 15033491552) (lf 32438747488291) (lf 32438747488291)) (lf 8412634141899923931268) (lf 53332690034775)) (node (node (lf 118209782210711) (lf 3227941) (lf 118209782210711) (lf 118209782210711)) (node (lf 91882494582086001678942224) (lf 123157516910646) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 50032947060803) (lf 9445746397716005191840)) (node (node (lf 1302559) (lf 3260747) (lf 1302559) (lf 1302559)) (node (lf 1116994424628641944) (lf 15705342058) (lf 1116994424628641944) (lf 1116994424628641944)) (lf 62128917192781) (lf 7449960491)) (node (node (lf 125905692565667) (lf 3473779) (lf 125905692565667) (lf 125905692565667)) (lf 140200686117047) (lf 6510288921) (lf 7584161841))) (node (node (node (lf 270353) (lf 3260675) (lf 270353) (lf 270353)) (node (lf 1053937981860438178) (lf 12885426193) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 127007083520195) (lf 105784551419033653416149022)) (node (node (lf 119307280507017) (lf 3178801) (lf 119307280507017) (lf 119307280507017)) (node (lf 4094107685) (lf 16644522042) (lf 4094107685) (lf 4094107685)) (lf 981897982156300482) (lf 61029808365639)) (node (node (lf 12819095707) (lf 3490135) (lf 12819095707) (lf 12819095707)) (node (lf 4362575931) (lf 139654083887216) (lf 4362575931) (lf 4362575931)) (lf 8855446076609906933904) (lf 8389533773)) (node (node (lf 88859811120685952352403462) (lf 3408255) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 1581121) (lf 1117015867454570648) (lf 1153054011328954544))))) (node (node (node (node (node (lf 548899) (lf 2072805) (lf 548899) (lf 548899)) (node (lf 127005338443943) (lf 10200743941) (lf 127005338443943) (lf 127005338443943)) (lf 11806208975238779568160) (lf 52232909840411)) (node (node (lf 1450129) (lf 3449251) (lf 1450129) (lf 1450129)) (node (lf 368683) (lf 15033171985) (lf 368683) (lf 368683)) (lf 127007486173379) (lf 123710025195679)) (node (node (lf 7969822190145161576596) (lf 3424565) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 169328549068820) (lf 119859653066816) (lf 169328549068820) (lf 169328549068820)) (lf 5167996997) (lf 13208364209916567142438)) (node (node (lf 8191210140627843104918) (lf 3391835) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 68723570860077) (lf 6107619411) (lf 62129856929895))) (node (node (node (lf 1122437) (lf 2089087) (lf 1122437) (lf 1122437)) (node (lf 31338833158153) (lf 1867909) (lf 31338833158153) (lf 31338833158153)) (lf 106115288670369) (lf 6510321755)) (node (node (lf 1946361877) (lf 3244303) (lf 1946361877) (lf 1946361877)) (node (lf 4228259887) (lf 123155503644696) (lf 4228259887) (lf 4228259887)) (lf 48933703852101) (lf 9371950412022486253726)) (node (node (lf 120407194820755) (lf 3391803) (lf 120407194820755) (lf 120407194820755)) (node (lf 101167352037526) (lf 16644636744) (lf 101167352037526) (lf 101167352037526)) (lf 5436465223) (lf 1621357445551800392)) (node (node (lf 123708011454623) (lf 3228003) (lf 123708011454623) (lf 123708011454623)) (lf 1135011022429847708) (lf 52232775720983) (lf 140203907735787))) (node (node (node (lf 79791760605864921497911300) (lf 141304359002361) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 101716705222793) (lf 12214255623) (lf 101716705222793) (lf 101716705222793)) (lf 13624729795) (lf 139103322218715)) (node (node (lf 84023517438318590189256710) (lf 3195163) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 16040452263) (lf 126455112319016) (lf 16040452263) (lf 16040452263)) (lf 128107132035269) (lf 123710025113761)) (node (node (lf 10805813403) (lf 3162439) (lf 10805813403) (lf 10805813403)) (node (lf 106115288719513) (lf 16644784218) (lf 106115288719513) (lf 106115288719513)) (lf 16040714443) (lf 136904835899561)) (node (node (lf 10699552938607316860963) (lf 3342701) (lf 10699552938607316860963) (lf 10699552938607316860963)) (lf 69823216705567) (lf 118761685827734) (lf 9372026984762366017710))) (node (node (node (lf 647199) (lf 9482770506747171700960) (lf 647199) (lf 647199)) (node (lf 10994736881380318609451) (lf 16107044871) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 47833655337027) (lf 69825498701911)) (node (node (lf 1253401) (lf 3309863) (lf 1253401) (lf 1253401)) (node (lf 106114751783081) (lf 16644489270) (lf 106114751783081) (lf 106114751783081)) (lf 12175328513094859710530) (lf 6913024067)) (node (node (lf 2080595991) (lf 3342673) (lf 2080595991) (lf 2080595991)) (node (lf 1414163272302936090) (lf 128658296356966) (lf 1414163272302936090) (lf 1414163272302936090)) (lf 132505178595533) (lf 13355938164155175485482)) (node (node (lf 1368103) (lf 3187075) (lf 1368103) (lf 1368103)) (lf 140200551866551) (lf 136904298930391) (lf 141303419363537)))) (node (node (node (node (lf 1597573) (lf 16712016089) (lf 1597573) (lf 1597573)) (node (lf 127005875298467) (lf 12214255621) (lf 127005875298467) (lf 127005875298467)) (lf 106115691421857) (lf 12765561280206010400794)) (node (node (lf 1812111379) (lf 3383707) (lf 1812111379) (lf 1812111379)) (node (lf 368677) (lf 15435874321) (lf 368677) (lf 368677)) (lf 8486430125394151096454) (lf 140202833862863)) (node (node (lf 1269787) (lf 3359031) (lf 1269787) (lf 1269787)) (node (lf 34638441930791) (lf 128655746220096) (lf 34638441930791) (lf 34638441930791)) (lf 663629) (lf 131407143297191)) (node (node (lf 53328528793625) (lf 3211615) (lf 53328528793625) (lf 53328528793625)) (lf 8389140541) (lf 6107586579) (lf 62129856897071))) (node (node (node (lf 73735) (lf 210015244501054) (lf 73735) (lf 73735)) (node (lf 89464347790445215167578120) (lf 16107044869) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 9445602264933595480224) (lf 6241869853)) (node (node (lf 86321931657363) (lf 3522835) (lf 86321931657363) (lf 86321931657363)) (node (lf 7449468971) (lf 131951596797976) (lf 7449468971) (lf 7449468971)) (lf 99135754527527676485877828) (lf 53332555800609)) (node (node (lf 981871590655615122) (lf 3162431) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 4362543159) (lf 123159664394326) (lf 4362543159) (lf 4362543159)) (lf 6375989323) (lf 128108608659657)) (node (node (lf 123708011454617) (lf 3408231) (lf 123708011454617) (lf 123708011454617)) (lf 35738356244527) (lf 12617996333166656897094) (lf 132507192058063))) (node (node (node (lf 7379454313395251101828) (lf 141304358969585) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 8560081976655523119240) (lf 12885426183) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 5167947843) (lf 139103322218701)) (node (node (lf 118207768879251) (lf 3178785) (lf 118207768879251) (lf 118207768879251)) (node (lf 35737416622121) (lf 138549740404776) (lf 35737416622121) (lf 35737416622121)) (lf 8560262142083443769540) (lf 141302345474257)) (node (node (lf 10805813397) (lf 3375433) (lf 10805813397) (lf 10805813397)) (node (lf 136901614297241) (lf 126458870415456) (lf 136901614297241) (lf 136901614297241)) (lf 8781650092566125297862) (lf 132506789159081)) (node (node (lf 93469629776035) (lf 3408241) (lf 93469629776035) (lf 93469629776035)) (lf 96114251522628260181950494) (lf 6510288983) (lf 9372022478413690945710))) (node (node (node (lf 1433735) (lf 9482770504547611443392) (lf 1433735) (lf 1433735)) (node (lf 129204227498147) (lf 16912539772) (lf 129204227498147) (lf 129204227498147)) (lf 56630687899719) (lf 52232909938767)) (node (node (lf 84628054252200188107210772) (lf 3457321) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 132503030833321) (lf 109963645616186) (lf 132503030833321) (lf 132503030833321)) (lf 120410282221763) (lf 13060772241828601151522)) (node (node (lf 6375596055) (lf 3473749) (lf 6375596055) (lf 6375596055)) (node (lf 105015911211163) (lf 139653412798566) (lf 105015911211163) (lf 105015911211163)) (lf 123709085556937) (lf 130857655943338)) (node (node (lf 56628003282983) (lf 3416479) (lf 56628003282983) (lf 56628003282983)) (lf 140200551833759) (lf 136903762043033) (lf 132506789224625)))) (node (node (node (node (lf 1335443) (lf 141303956185273) (lf 1335443) (lf 1335443)) (node (lf 8486322021408760414342) (lf 12885991488) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 141300197744825) (lf 122610245001371)) (node (node (lf 10109185061857406386195) (lf 3178765) (lf 10109185061857406386195) (lf 10109185061857406386195)) (node (lf 12684992683) (lf 16912449553) (lf 12684992683) (lf 12684992683)) (lf 44535120453701) (lf 122610245099679)) (node (node (lf 10404224882845128286226) (lf 3506487) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 1396149973103861782) (lf 139650862661696) (lf 1396149973103861782) (lf 1396149973103861782)) (lf 14027432139) (lf 127558852591782)) (node (node (lf 53330676293661) (lf 3375457) (lf 53330676293661) (lf 53330676293661)) (lf 8389107741) (lf 6241853461) (lf 61030076833871))) (node (node (node (lf 1122439) (lf 141304358887615) (lf 1122439) (lf 1122439)) (node (lf 97318121824421) (lf 16912449541) (lf 97318121824421) (lf 97318121824421)) (lf 4765294659) (lf 8389402717)) (node (node (lf 30238247673875) (lf 3277079) (lf 30238247673875) (lf 30238247673875)) (node (lf 11879702699) (lf 100066832859176) (lf 11879702699) (lf 11879702699)) (lf 99135754527527676485861384) (lf 12986944728738332016672)) (node (node (lf 4093878299) (lf 3408193) (lf 4093878299) (lf 4093878299)) (node (lf 35737953558553) (lf 131955757547606) (lf 35737953558553) (lf 35737953558553)) (lf 7449862223) (lf 132506789404841)) (node (node (lf 8265006124671624741008) (lf 3539303) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 35738356211743) (lf 12617996333166656798742) (lf 140203773485287))) (node (node (node (lf 630829) (lf 141304358904001) (lf 630829) (lf 630829)) (node (lf 1400875) (lf 14362402902) (lf 1400875) (lf 1400875)) (lf 125907840311491) (lf 1135028616763637916)) (node (node (lf 100615985488019) (lf 3359011) (lf 100615985488019) (lf 100615985488019)) (node (lf 62125695672361) (lf 109963377180726) (lf 62125695672361) (lf 62125695672361)) (lf 8560262142083443769480) (lf 141302345441441)) (node (node (lf 14832345237) (lf 3490121) (lf 14832345237) (lf 14832345237)) (node (lf 136901614182553) (lf 138553498501216) (lf 136901614182553) (lf 136901614182553)) (lf 62128917192783) (lf 1925227)) (node (node (lf 10773096719422698307588) (lf 3359091) (lf 10773096719422698307588) (lf 10773096719422698307588)) (lf 140200686117051) (lf 53332287348761) (lf 7584210993))) (node (node (node (lf 1695919) (lf 3195139) (lf 1695919) (lf 1695919)) (node (lf 129205167055019) (lf 11274616849) (lf 129205167055019) (lf 129205167055019)) (lf 98531217785703672605851654) (lf 69825364451359)) (node (node (lf 88520954929289) (lf 3244331) (lf 88520954929289) (lf 88520954929289)) (node (lf 8855234388183685070992) (lf 126456320278586) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 129206509461699) (lf 127558718357668)) (node (node (lf 12819112095) (lf 3408215) (lf 12819112095) (lf 12819112095)) (node (lf 103366643761306) (lf 139653681234026) (lf 103366643761306) (lf 103366643761306)) (lf 8265082710607389065360) (lf 7584178253)) (node (node (lf 56628540203047) (lf 3539325) (lf 56628540203047) (lf 56628540203047)) (lf 9371810785588751483038) (lf 136903761928345) (lf 1085498367650955440)))) (node (node (node (node (lf 73733) (lf 8389369917) (lf 73733) (lf 73733)) (node (lf 26940786663461) (lf 14630469637) (lf 26940786663461) (lf 26940786663461)) (lf 106115557171361) (lf 999920078253801626)) (node (node (lf 84672462880915) (lf 3293453) (lf 84672462880915) (lf 84672462880915)) (node (lf 846773498580123812) (lf 105563317338136) (lf 846773498580123812) (lf 846773498580123812)) (lf 48933703852103) (lf 140202699579551)) (node (node (lf 102814874558611) (lf 3227961) (lf 102814874558611) (lf 102814874558611)) (node (lf 101717107859607) (lf 15302459464) (lf 101717107859607) (lf 101717107859607)) (lf 14832771277) (lf 62129454243913)) (node (node (lf 87046201075363972919820304) (lf 3490145) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 139101174472877) (lf 1531272257321074708) (lf 69826438291535))) (node (node (node (lf 1122313) (lf 140754602934462) (lf 1122313) (lf 1122313)) (node (lf 128104984289447) (lf 10200743943) (lf 128104984289447) (lf 128104984289447)) (lf 6644359235) (lf 8389369933)) (node (node (lf 47832447000599) (lf 3473689) (lf 47832447000599) (lf 47832447000599)) (node (lf 11745452199) (lf 117659019165736) (lf 11745452199) (lf 11745452199)) (lf 119311039013063) (lf 141302345490653)) (node (node (lf 6241394717) (lf 3178821) (lf 6241394717) (lf 6241394717)) (node (lf 3825541145) (lf 123159932829786) (lf 3825541145) (lf 3825541145)) (lf 14966989007) (lf 136905372803301)) (node (node (lf 6644080675) (lf 3441003) (lf 6644080675) (lf 6644080675)) (lf 34638576148527) (lf 119311441649815) (lf 140203773485231))) (node (node (node (lf 1679533) (lf 141303956250849) (lf 1679533) (lf 1679533)) (node (lf 58827831894059) (lf 1867783) (lf 58827831894059) (lf 58827831894059)) (lf 1026930679425286276) (lf 53332690034767)) (node (node (lf 6715326495144419672198) (lf 3309861) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 91882494649641645491191824) (lf 15302311990) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 58829979623499) (lf 9445746397716005126304)) (node (node (lf 2214846491) (lf 3342667) (lf 2214846491) (lf 2214846491)) (node (lf 1116998273120665752) (lf 16107995248) (lf 1116998273120665752) (lf 1116998273120665752)) (lf 62128917192777) (lf 7181459531)) (node (node (lf 125905692598437) (lf 3506547) (lf 125905692598437) (lf 125905692598437)) (lf 140200686117039) (lf 5973286937) (lf 13577312605488242360368))) (node (node (node (lf 401425) (lf 3293443) (lf 401425) (lf 401425)) (node (lf 1053944579064430763) (lf 13422362641) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 118211393167559) (lf 105785658228184424664121374)) (node (node (lf 119309428007063) (lf 3211569) (lf 119309428007063) (lf 119309428007063)) (node (lf 4094107669) (lf 138550948364346) (lf 4094107669) (lf 4094107669)) (lf 1053955576194228418) (lf 61029808365607)) (node (node (lf 14966579355) (lf 3539287) (lf 14966579355) (lf 14966579355)) (node (lf 68723839311931) (lf 16913465468) (lf 68723839311931) (lf 68723839311931)) (lf 712787) (lf 8389533741)) (node (node (lf 96218610196643) (lf 3441023) (lf 96218610196643) (lf 96218610196643)) (lf 35738356228145) (lf 1117012018962432152) (lf 811091))))))
set_option maxRecDepth 524288 in
private def p2314743 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1e2c2378d69993e20aa6b3cd2b062d2f5618b8bd50629229e453806a90870f744214d658e821ff26b1cc6d0d65267e4d0899e9ac300640958d169abf06644ba8d5d9ab21aca6adc3851041356664c89969aaf073413e4d558f9a1daa6a9ccab10413546655882a9a9f1acc6a6c8211a9727b44cc4d49810a020c06a834f0215351e3c386e50e0135163c2883c9a871f843b54d418f0a20aa5facbf500d534fe0cc86b29a7b02ac1834d3b83e21c0a69cc5db1a6f157c358488583e22004381888513b134d61dc8887194134ce4ff891393ca244a698c9ff136327944d84d2f81aa0d1c0854d2d81aa042a695c97d1342245a694c97713de2762692cd251529349e2e88d1c9937326c68e4d25900a2a324bac0bf0b65223e4b480bf111e25d42d94d219a420c12691c57f0b35348664c89029a3f1e244154d1d8afe167268dc20f0e35346610787169a2f13fc311493b940a101c446c88d1275345627f86209a271e543804d118cce20aa687c46f0e0934363ca87029a1702fc684c3ad062d341e2c18585174d243e48789fb117134163c287f6893b16d424e80f090ef27a443b4bb5976a01aa681c28d0512102a680c7670a12139267fc0a7060930e60558c3899fb0df42034cfb8e7a1c4244bc89700b133e632d86de99ef15fc67ac0ab0b3933ce3a086f6975b0eac1b8487590ea2eb2678c46f0b5d33be4fa888b0b3933b61c7882099d702ac1824ce980d61e8c4558993139525664f38958874b111428c846087470e9402d83a293f320844f5888f13f22e72673c5730ff933961a283a18412094a1cfc3a1073d338e3d8820d0e2533861a2832299bf20ec41f83e117b932de2458cb699bb148422d4cdb8912336c38885cb0f621ebc06e807899b7006c24487110e2e1ec41094cd9969a179c5984cd799ae2c742f38b1899af17ac2f88b2e99ab14842304cd38f621fea668c33f008203d2667c661168d33362e284bf0b9519360ba8181085d192e326864a9997151c29d87fa99930f7c3da8842998f0f7441f4cc586a2330e0d7810a998317cc3704ca589021c42482cca5120932fe39a8712997b1ff415e87f299770804193495593aa255265cc68908fe172265bc7af0e2132d6232871a9967079c18a4cb1877220b2657c1e70e2532b60f38326995730344f54ca98f163062653c7a717b532964f788ea9947199c650c3b9105d327e5fe85ae993b27944bc4c9b978216ba64cc9fb12e9325e5dc882a992b01ac1e688a9139224c2649c5510dbd3246237870098cb14a46324c33804a008461948ad932a220e0358883115926b61c28364929f26b44fd894e991f161c32e860a92d725ac4f78998991b110c2474c8b901a0c92644c12b06f123c644688f0990f1e7c41548ed93ca23b2642cb8f1041320e24185c6971f2e3c4834c81971e25b263fc3d1064931f6104871298f70f9c1b94c798cce20ba63bc69d18eb1f0441d4c7389061c42638c32d064931be4158c6d981a265a635cc63117531a6162807897732ee44fc4c6798c624da632c52b1055318e4f7890498c317942e24c5f8d02171262ec57518b71d3c3fe48c193422302443c9ff110e244c18a4c598906172262bc37b06e531563ca870898a7243c4fd893498a30e3c20348c593ce2312627c5e70b89313641785371059312e1dc831498931a2c41f4c4780d6046445288c793d2231a622c32508420dca621c5af0a6a20aa620c791105530fe1798430987b00940108c3898771ecc2b687f8987315fc2cf48ef86fe2082444c88911dd30de400890313f6275a61ac69309f2188a619c6370b4530c632d882a985f1eb441e49ed93de27b2616cc0d1205309e1a48c26985708241934bef804a00845f74885910a26ba614c65b0b89309e1ee8324984b1a5c2e54c23869a0c9a610c4fb0c452436446890c983f0d4c1798252983b1eb441d4c1b9206306644789f910590e7e1cf80609117222c4b84c17860e30564b88c139342242a608c9ef12d5303e23285ca981b27ec4fc4c0b8d2a172a604c6291041301e2368700980b15b436f48e593c62392601c363124b223c4924c018046008418349579116255a5ffc4730b5e14dc3804bfd92f227944ff4bfb94662fe64028a2497ef120c38b4bf5914e252e4f1894a97e71b944004bf18b0e19bc23985ae97df16042cf4bed90b2179434586e097d7232c47cc9c911f12fa61c2830297cf27ec4d64be58872141c272845312b2279c49f4bdd8a962f725f1c7c30a9601e25f0c2790ee52f7e101873b0e2d2f76164807897b7213c41d4bd98f662f5e424883a97ab030c0608b9497a702ac5534bd1862a1c0c48ac915136727544d94bcf86de188a5e6c3eb0d3e21125e5c14d06e52f26095861c978f02fc18b4bc58ba2166a5e1c1f106292f065dc8974977f17342e18b84977b2214482830497771e9c41e487990f2029443b80089773223c4b4464b8c9601825dbc5470ee12ed64528bb380b22ec643c8898975f1e1c3814bad90e600225d5c4fb0ee12ea60568ba78012016443989e7112d2e96004896313ce21ca5d1c9fb121d2e8627c8b9f8d3218625cec3c310592e6e24185c2973313d42244b9786de18725cac1f503ee2e4e004806b10ee27a44524b91914a01aa5c7c88713e12e36222876a971711943824b8981aa171a5c3c2090e2d2e1659c85cf16a9) (q (ReplayFast.packedGroup 6 0x270e532801c9377294c00e49b9948200724d5ca63003926a6530801c9327291400e4933949a0072037c06f003901b6036801c807b00f400e403b80760072038c071003900e601c801c80b324cc02c400992660022035c99300d521fe4c9887e913b272444e48819392220243ec9c910f9269e4e489ba92bb27244ae48ab93c622aa43dc9e310f526964f189b89303278c4c0491f93c6247a46ec9e311b922d64f188b4912b278c44a46ef93d21bba4d0c9e91385256e4f4895a91eb27a447a48cd93ce2332497c9e7125d23ce4f388f291c3279c47048b193ce22c24b0c9e512c1261e4f78da8838f27bc0e3498593de261a493c9ef124d23664fd88d8914327ec450493d93f6261204bc93d012d24b649e892c918724f44614539934214e20a2c9a10289262e4d0898a92fb26844be480193c220024d1c9df100125864ed880091b3275c40048d793ba2002377c9a50ddd23364d186ee915f26ac37748ab934e1bba454c9a90ddd14e64b08538838f23640e348a191ae071a0a2c8cd0289025e457809680d722ac035489d915201aa02cc8a100b1226e44d80589103227402c40099102002243fc87f001121f643e800890f721ec0044cdb802a336a5cac0331729337e01e8db499bb00f466f4873804621ca622c3e7188931563728c5499ab0d5c6fa4651807a1942646c3571bd12f961a38dae97c7215c66442df807a2f8a063c031018d01fe03f82de85bb01fc16e42e180fe0b820cdc07d0335067e03e819e833b01f40ce42db80fe0b6a0ebc02303ad032601880c8818b00c406241fb806607ea0fcc03303f107f601981fc88eb00d423a4477806a11da229c02508a515860128be4808b02042b0401f803e0112021c01f0085159604085648ac702042b14047803e011a2bec2951bdd021e0438e528af717bc6a44579807a3232016c02d19b9124e0168cd4811302242be4491807a124a246c03d0919123e01e849088bf00f4247404f805a117a01bc037009d15de044857685f702242bd40b1811215e2014c02901610bde04382f685eb021c17a41b1810e0bea042c085036106de04281b6809700dc025404d806e01320d9c08503652f7601e8bdc81bf00e406f40e180720382071c03901c5086601d8218842700ec10940e58072039222dc02d08b502ce01480b285f3021c17c41e5805607920dac0850369085e01d8216843700ec10d421580760852230c02d08c11176016845c88c700b423141e38056078a0f0c02b03c137660428dd89be300a46f84d9b8a32366a1d2c02d074939562f385c290e71b9c374800903ae21cc4f388da9ca70a4c17c4e5183320cf42034e4f82b21964726c05f0751392e024810a9c9309c427c87709c8f122c38d4bf38dbe1b640d785fe93b327bc4ec8bf29c8b13e43b54e438a9a14fc3fd4e418fea15043fe4e3f8f0a1fd271ec4f90f721daa71dc4f90a9d31b61998bc693ab31b435b49c193aa270271cc4830b9538de16183709c6b01240864e3383be0952718c303120f279448349bd93de26f2717c1470859229670e879b113301ac45289e911321dec3bc80589c5b11542244e2b82fe0dca714c5730dbd389e13883709147228c0354e2589da1daa711c685107d388632d883e9ba311bc6e84e1f8d1e20fa70ec63d1c370e5c4104e19856a0acc18a4e1787963856336882e9c270f245da4e1182860c1244fc0591326227a707c6711c1b161c2d74e0b82ae1b6a36ac6d50ff938260bc84309a5702fc19983191a5616da703c9ed12ed381634085c29c070bcc3a787f490ef21dc0044e018e0e02d423285c897630b6c02c8bb111fd250e4f189429bff0a9c15283149bfb09dc1b84dfb83a21bda6fcc37b06e137de4b2894193d225024bcc9e512f216ca6fac7511be717dc40d4df1813605240584def8396078a6f6c049020937ae0e683709bd301242fb810a9bcf07d437487029bcb15c43fe4de38ea217ac40d4de18f2a20aa6efc27906e1377623d85c69bb71a544224dd982e6051c0d94dd7834e04a40c34dd19ba21c026eac2f30fe9374e3a8881a9ba31ffc2da4dcf90ca15d43fd4dcd8aea1ff26e5c45509a937264f689ce9b8f0afc3b6494793ce251a6e2c2090645370e1e183649b832e744168dbf87662b526b3c20f06550fd66b38db687e70fd403983f29b7b27c44cd863d104204f43594dbb879636e633d882e9b6f02fc2ec85b49b6b12346d9c53d0a961fda328c3e517b91086327865100c110462108411064536c62e78d229b5f0f6c06883249b5b0cd46d5c3ad062936a64ec880097a31b945e84c69807631a26d3c7b507d220f26d2c2bb0fe9368e15d87f89b430fbc34f883e9b3f29b403c4d9d8302172a451c9e71145366e22284fe9a53200469485ae9b3301ac06288a9139222da6cbc3e706553656423883a9b2709e43b84d918f4a1fda6c7cc810b3525b64f2896c9b1b13ec3b54d8b993a16ba45ec9e5117936166c28a009b0f33b41978d8692a727944a94d898dca1e5469d4d8793e2244c18b4919927a24626c2c9b30e01360e00c809d1a2d36063db883a9aff0d442144c1d909230726bec46f1af716bc380897b936625ea69bc5d51a6d35e6698882a9aef080c3894d758f0a1daa6b9c4650b5d35c626d876a982728043ef89d393aa274a4b8c97118260c126b7c44b0b3535b61d9882c9ad7) (ReplayFast.packedGroup 6 0x17745358a9315622e444638f3906623bb279ccedd1da60c1279bc6371ab627c4483896d070a30cc5358a931722231c78b8f35823202b4799c3090b3a3cc60e98f0e9e2f1614052859c9df7396c77d8f171e513cbe4d988d69e5b17dc39c881a9e571d2c40d4f29900a2d32621c67918853c9e3bf8896993f19e464f8c869e2f3c5c78ec80515893c5e1d98f231e2e0cfc1e18f1d0b9e3c1c792c5cd1dd13c7678b833f065a18dc6ad89f112da30cc78389eb13ea267c4f88c9d12da0f0c78e86670afe16cc35885af11b200c472c4f1d9dd2203c78e4f178c6e356c4fa899f13d630344f88c9d120e25b41d983c507860f1c1c28c0106063b7474a830503a602940558f170b9a173c7838ee91e4720145854f07900a2aa2774cee90af63c744028b311e0e2b7a78bcf251e4629f45278f169e4b199c2bf85b31cc600c478b4f239e3e15ec79088051e122b7a790ca5515023c5a78fca73147e3c5a78ec805103617bc5984efb959a2d541d983c507860f1c1d5881d06c218dc6ad89eb13ea30344cf8f1b065a0cfc5358a9316262b9c5588efb1df214ae359882b0d620624295842d0862228c14d88cf074e04c40cd4ef987563be278dc6371ab627d44cf89eb181a27c4483896d07660f141e183c707560e141818edd1d2a300418281d3014a02ac5358a9315ce2ac478b8b131e330d1c77d4f17889e2a0e3358a82889f228c2278b909e2b02a407a4f138e6a31ca227c897089e21da788c6671dc53c3e2c1858510ed3c364518b91114e21ec44b8635089d3c2e0e6827a9caf0f1c72b4c29922227f418b882f016a30a2784c3550bde206c783cbe501aa17142e38325064e1a4c38683d900260852633c37d18cd3c162bf8b3c9e072c5c1d68aea9e0325c468e4eff81aa320e2f68c829dfb083c2458ed89df73a5c5c24ef98cce3a5c59c4ef796b62fdc58f4ef5850e0d9a779c31715cd3bc6087861c889f160c227859a9ddf201c5b04e53862e386472980c69ddb3a945734a8398ca1ac22bdca7b14ea15ec5414eeb8f162c325f5c11917d60992774c35506922a6a773c5830dd62582633c0ab1ca2319c1824ee584de1db2771c57f0b653b861be8191080d3b7e2bf89609dbb0e0c76dc0ad06093b6600a801100753b5e46388f504ca3b561b38ed3811e046225bc041096d3b460cd86b4988f0abc6234ecf9d8e0d92766c6e70dd22e4a765c4830e6a3b263d287109d8f24b450246358c7218d45d94ec596fe3b0e4028b629d831e2c5ce4ebf8876114a75ec0f1118626da683c1d303aa341a75dc955117d305e0558c1719e93ae64038eb790062d8275ac5830b0a21d2759c6350ab13ac669c8aae9d5f157c2f086b09d5b03540834cf58bba33d2755c58f10f53aa62a48be50d453a9e24c84970d613a9606a85c49d4716344c34ea183361ae274fc1ef03d62e4a2acc5590d613a765668e7516f13a6e16c84049d330d1c74bc0d506493a561c08e9383aa0c0a748c235046606ec0fe4e8f85b20d02746c58f0b1a044c5c94e5b9cb63a2e403880516fd397e2e7857f13fe280c4b68c9d1cbe2582744c9851d0f1d7c3044e858f1631bc69c4e838b9e174458e4e8197fa20aa73fc6270b3939f64468a049cf70cd418a4e798dca35f273bc3c3178539d616c833b080939ce1e183169ce31b943ca8e6f930e27f44154e6d8a961232735c72d0e2139a629e85769ccf0f1c1e28bb49ccb04545d34bf590ee22cc0624477806a0f14415853517ea11da731c08100fa1ada730cb4d166219745a04e5f933e16bc72c86b093bf0b644ef4e59887e149c2ce859b014a125c2858e589cb7396c5b04e5d90f6232272dc80316c53966229893f128e21d437484769caf0f146cc4e53916a229a6fac98713f937be0cd8de9910223524aec19b09ce257446a4dbf90062cea6dac8cf033536a64b689889a93256c2734d0d8b0e16ca5a5cb4b1a1a2cfc3388b2e9a1b19843338b2c96972d6459e865d169529c6135876e94df2d543148b4694db1a7434f801494d314fc2a484d694cb15742ab8bb494c70b0c16381ce94c3083438d4a5d84f21db252bc5450ed5294e39a871094a300f401c85c681c7060c0714a4d8dca343251dca45147529261d983c315a929164178a391b7d29060bf812c94772bb46508ad2943b28745af4a39878620ba518c0730d4928b6038806d0d4928ae0c180e09447060c07240838106009a50ec77516b9286651a8a9500c1285e55280bf15b5284e06d832494230bdc506c2930ed928265aa8b390bae2ac24fdc05d025927be01e803b0e3516b62d6831893d32b9c4dc81cd064527860e589e093cf2b7c1a78aa893cb0eb419a840493c713ec224434183320d0420549e1852a07824efc3ad066a07c44eec31518a6101200eca310039276e50e89e293af285c4f049c99422277a4e1ca3913b926ee51189da937328d44eb49ab947627224d4ca2d1385264e50c89ba926728244dc457d945626aa043ca27135101ee506899280f3284c499402b805615f201bc2b7010d009e01380368097009c025404d804e013200fc07b003d010e03d8042808f01ec023401f805e007a021c02f0085011e0178046802b005403c4013802601e2008c01100f10076534801c93c7295c00e49e194a200724efca4900392776537801c93b7297400e49d794da00724e4ca710039))) (q (ReplayFast.packedGroup 6 0x2fa41828e9503a63d747d386291b693e2e31b8f8a9f4f0e144838305015a20ac1c289071f260f141e380a51f4a2a1476b8ee710ed3e963c88fa3900a2d7a7d0c46d0e0d3e7e1c2833f1f063e764f88f9b920e33aa7c1c6371ab53d4e5f48f531f0536163cf846d1b0a321a7ccc5890b5d3e5e001808f070209927cac2250fbd3e4e010802306113e463bf8e669f1f074c7a24f8d993a16e27c5c08100fa1ad223bc82f078e28e423b8e570b713e266ad8d4b0d613e1e3148d5a94cb02045324f8580a604ec09983091f070d9c0e982649f030cf46334f7d8a0a3de64018ec29eaf15fc2d74f4981ae0c92768cb91113a18d446a8ed09e6f17ac5cd4f31927a265a78dc33f19fe3a545d94f19876639d61be8e749df30ecc417438187023d22776c54309fd333e7bc86188a0b01447ab881d10d60ff45668b55199e0cb419f833115ce3bb45a385051ec13bb65aa86371ab627d44cf89eb181a24944f8890712da0e1477c882f105a0d941b18c4d0cb619b41578eec9df32ac45498a6b14662d541d583c7078a3be478c8a1f15060c242ce8f311509333e5aa8acd070a3c6c66786371ab627ac4928c0d06ca0d8c416882f055e3cda6f4c0ad1a3918ae3158f7c8abb1acc3588161033615746f44e5186fa39427bfc5d50abe34dc09f86b69efb04443054f7b818a16e265ac1e719693de60bf86209da329947684f7783363dd644e88d49ee7084438d4f71816a03c2458c20b0645032645880c89edf1cbc6394c47860a0d941b180a502d6311a7b6c627168d3dae3c28f5e9c230e0c7084f698a2a2eca7b3c8f504c933fe1c18cfe9ecb3d7c1b14f6386ce3d7e12b876c9eaf3bbc5bf4f1996263c645584ea194ca3a82560c5c501aa2ac21c3c387050e0d8a542c3c7078a2e4253bcc650a6a12d2521c5170aed282e1bf8199080d01460288f248af703a4359452b89ba1822028c57b1cb601442958ac314ee290c56086291ec2356c1e383c3078a0ecc4f889eb12da24f460686611056160467a86090a62228c48d83428a5701442bd8e5b06620cfc2958a85167e2b745aa8aa7141620bc4aec62d12b92a167b08adb168e2a945058a598c6e3d7a4aeccab1ab514ae7908051067e0cec198832d0af6396c1e283c707560d8440e85050c6e356c4f889eb13ea24f4606899f0a561984415866112da0f1c1d5858112c2182430585310ec61104088895d0b9e20145988f071d2e2b7a4aec59b0d661ac4285895c8a5729645428adb160e2a94505852b0b9e3a5c5964a0b8cb63cec5a54505878a0f1c5a38a6f14d62a4c2c086611ab627c44f589f512c224f4606899f0c12182c41585310ec611040888883113a257c46a84e70336141435a40518af6396c1c28051158629dc5058a43158218a43308f611ab60f1c1e289f113d6241c49e8c0d06060c144158db58b0202944b08609037e3d5a028c0511e41362e4ff846f1b1501462bd80511cb5287e7318a830d66228c09d8db480a30e140288f61143e296454286371ab627ac4928c0d06c620b44178c4d055e19b447c4f618c5219847afcd5b1eb332ac4174ccf8c6e356c4f58c0d199e20ba028cf5907660f141e383850c6e356c4f889eb13ea241c49e8c0d133e30041818edd1d2a0c140e980a501563d6c3308581105618244b085310ec611040288a3d89ce257c02c8a3d0011014602885050d6a066c46788a31ebb201452f4f5b900a2d027acc3c5078e0e1431b8d5b13e227ac5a38a3314d62a4c483893d181a19842c08303060a20ac304896103a602947abc53108822e4a0b3c167012204627aac1710cca2e427a9c1691e7124160ea8e950516241411a4f51802601ea7a7c01313713d364fa899f0d65156631d85588b1702342c585b29e971e545b54f4983aa0c227a2c3c5078e0e143358f449e8f1d841324f4597222ecc3bc8ed69e870c0c74a8f4183a62e9a79fc58b012216ca79cce95060a220404788cb023115ee2bd8f249e6b058c3594f2597023bee4028b648af7396c77d857b1e433ca45aa476593e227ac4838961124a0d941b181c50eca099402981d5023202941844c03870a23e462689ff13fa241c4f689271dba3a546ad83650c7e3ce4462889691f30e1444e88a3119623e46ad863f0c82225c74a82871806240a47cc9f113d6241c4928f3906c915ee30183850c6e356c4f889eb120e2494606836506c620b44178c79055e196c336866b1e6e15ec2e685db0bba23e453b8a43157e2af444e88cb0b863ce4241832d158e206c3c5874b159523e64f88603070a23e4198833b1e0e3c9456a8f1f9e762c1247cc2af120e0c0c74a83051e72074c2c888cb12c223e43b282648af718dc6ad89eb181a20bc335866d105a0e144928363055e0d944fa899f13e2241c4b689ed0c0630cc78b857b14ee290c44e8b911196046405683090b3a06f4787457b92da3c5c417866b0cda196c41682af18f2241c3018f1f06620cec19f857b14e628fc79a457b8af63c8456a8ad90bde3ba279ec0ad06113c8678b86031e423cec5408f35913a2e444658f349e7717bc7524f21949e3c2452a4f1f92da3c5c417866d0cb620b41578c79120e180c1818edd1d2a0c1479c81d3015623244658f1f1e4223e42f782651852171477380d5148e21ea79bc66b0cda196c5668eed8c6e356c4f889070c060e1479b85cd170a) (q (ReplayFast.packedGroup 6 0x21da560ce9507862b9c5498a6b1466196c1c28d5b1c221df47338679167208bc56044dd86c61d74416443f9cb60e147688fa7087e17345bc8a3314d62a4c26e882f13fe27f44838c9d13da249c6ad877f06c60d943be877502722ecc44b88b3118a3f2c19f8331156217a459c8fbf1caf059c77144dd952629ac51985cd09ba0cfc55885f30bd22c9c59c89798afe0e044ff89fd193a27b42d7846b0ddd0e063b1857f078620ac68f878b0f220e0437780a513e2395c4bc44dd9ec60e1426e822f167217a4558443f9cb60e147688b79087e20bc4ff89fd120e32744f689271f26356c3bf836306ca18943be877504ae043c09c8a9316e6225c3b68771118a23cc2a3862d168e059c30e8681167215fc4b08fc30b713f2e09c83851f262fa40e98a93112e23cc7e4c2650c5a019479c443f870a0eac1e18fc9065a0cfc5198a9514d62a4c5738ab1064a06bc05a80d516721d8c2bf847713fe27f464e896113da3b8c2dc8d5b0efe1bbc21f84730c8218fc2cb8775112e0c240e988cc9f930f0c1c28f63060a028457384dd1f8f08bc59c8ab1035e3ab27e2c8e5005e3a427e1c43f038a233413286f905421f327dfcc9d0b0e044c08a8961018a07142dc843f10e9089611283089e9b15fc05285971e99089611481d3044a09943ef83670a4e059c2dc44778afe20ac68f878b0f220e0405080a5021a395c01384950dde27c464e89610b7210fc23b46ef8d56356a1c0ca85070a0e0418481d312ba356c4f8896d12c2168421d86ee92bb190431f8e668eef18c43198e6689bb29ac3bb85871526257426e4c0193da18b46ad44dd90561e445f481d31d2a0e141828c01150a3b74052862d1cce21dc6ad84dd13d624f43044777878a3a54600877713fa27b44938d5b1526190431f87750ec91dde5358a9310561e4468f83c5078e2fa40e98e95070a0c146008a851f7e25dc76e87771dae356c7e0c92d13ed3efe1c2830513da249c6ad8e111dad3d8e1c28903121a249460689f7105e20ac68f8d5b0efe1e143c88b730efa28cc5358a931cce04e47b14ead868e3ab27dec88b13450b4e16984049f7706bc36e4f1b867a33aa74dc3b31d35304e5c88a8518253aee2e88b28896f1c94055833f1dba3c6c0cf855b08a2334475d84b6915b22b433e4cff808215fc055833f12da22f448389610b3e03c41838cff1d2a114421d80b91e813ee6223854309193e9619d8fa49f6f258c0224fb5878a3ece3c9882c9f6306bc1a3842c9f5f255c4854fad88a212ba79ec1af0bd234ba1c1c3831e793eae7528ad49f5317a47524fa79f3e2de45898fa587663a6c73e882e9f3f0cec5894f919d4a2c1274dc37d1d353e3e055859e9f171f7c1bd82cd08513df62f28b9a9d3b2c4c1be8e9c9eeb1c043ff85ae98271e4c1688c128af727fc501896d193a267c68e857b1dc53d9e15482b304653d4e45188a711fa2394748828b00fd08c61198231051201fa609cc1310593d3606285b29e8f17b47524f458dd207ac3814f1f888a146422e4ed180a23c9275fcd4b0d693a8637587809b6b3d346ad4d73933e1ad253ec6b102ca1ae253bc4671f31296604680c6949f0a9c1194a1f9eea067250ac1c51e8d1f6648383048a0b02b42288e6680a3014479485048eef0e1411783c30c7e190473383810b2e029472b8ee28ecb227c47d83851ea51d8e481890d181a27dc4158d5b0f221aae31f86411f2116461e283c7150a399c3bb8ed684b32e443c48f6680a314140288f1c83fb15fc6b940519efa141402881fd1ec20e147cf8a590cb619b433586670c6e356c4f889eb13da244c606882d0b220abc5398a8104b217bc1988c288b2300c40198a3f14aa0c6c79d8a46855f27ac4928363055e0d944f889071f2601ac44e8b9111f6232c3b285851e1e04640e98f3c85af2e3c6ad41fd870a0eac1e383c5076607f45248a1514fa293c31b8d5b13e227ac4fa896d120e30344cf822f153e0b5c5418a851e66287c32d86671e3d0b5e1a785cf1d2e2c12117c33f19d507f61e1886103fa196c3338f9f0c6e09641178a3f148e3cec52a425994e629e479d8a80845f0f0c32d866705ae0e146ad89f1120e27ac49289f313a625b4414866b150a08bc12c877f1ab627ac4928385078e02b43358a85118e1984052811906ce0f1444e88d513e2241c7c989f5133e0ecc7a28ea1038a16444b042d795ca2abc79d8b3684b33e4c1848229044a074c787859d0d561f7c7d1422f870a3e4c3308be9060a3a5476e8f8e844f2e3c18241fd870a3e7c7c189f5133e3e2c6da81fd0c523d744f58c0d105627c44838f9313ea267c49e83b3078a0f1c2c0862b12c218247688fa508821d8c02b8d49150907f67ae8f8313ea267c7c589eb181a20ac49289f1120e23b41d983c507860f1c1c2822700a6015c0ea83810c6e287c05285cf0bb629dc5428883114e3ddc4638967112a239435a8119003e158c1b3878b05ae1f6412c81fd045d29de3c8879f15ca2abc5928b371dfe2da2113cf8313ea267c7c589eb181a20ac1c289f1120e3e4c4a9896d0c6e3e9c02a80ad061208a411381d314ee3afc7d28a849d7f25b44a08f0f12c23afc2d04a778bb629dc2ce8f0f15093e9e4158385120e3e4c1d983c5078e3b467d28ed11f4536d67c189f5133e3e2c4f58c0d10560e144f889071f2624f449283c5078e) (ReplayFast.packedGroup 6 0x1d9450c47d387860ecc78385051f222922282cf0710c63ba47ad44b78cb6189425b85048ecb0f1c1e28883132a229c1c289071f261aac542896d0cfa15fc4b087d30a161d942d08ee70dda029443d47d3870a3e4c355877f1f8d1d9602b8fc28dfb0f145fc8f5d0fae13744f889eb120e249476e8e950efa1dd473386750ec913761e187d71eba2fe41d5865b06c2356c37786250c5a19e426e850587663c8a26ec8630dba069c0d6880515be2d0459883490c3a284c09644b790c63eea23bc0a51e850e0649489ff09b908961c282250b9a17d42f385f108ee09641c0882f13fe27f44838c9d13da249c7c98d5b0efe0d8c1b2877d0eea04e444088cb096e0cfc551862d1cad12de1c28f930272227c47d8be903a63f221c0c38504b20e0419f8a3f140e2a8c4bc8aa087030e1412c86a917f612dc4f889eb120e30341178a3f07022a8a12cc07d14e6096453f44b79ab618b41c287750efe12dc3be83c71f4a220428288d5006200bc51f8a55033e3b8c0798535918625fa23bc38514ce28bc5488aaf166e2c9419f822f015615fc67f80411212240c48588d913fe222464c888b105e28e441585af0b3e0f1c1e283b30dfa14d424d8f52844b0e143548fa3044a20bc4ff89fd12da241c4d889ed124e3e4c6ad877f06c60d943be877502721f5c440889f1766225c46588fb12ca3d7431684770a56099475a80650f260aac4b08119000a029446687210e0e304c0228497093e167a295c90703a60714184859312c111de03380691f2e0462112c7d71f4608944f58c0d1a3e11dc316858113d624f430484db181a20ac3c288050ed62d7223bcf5d044a27ac606838513e2241c7c9852b067e0cb41e18fa5100a2c2c5468aa91682218c0d784771dd108966ad862d04491d8e3738960844b3e941e183850fae2fe47ae87750efa1dfc6ad852b067e0f141e3864112ba1d8c440889f0f22232c45b88fb105627fc4fe8a01193a249c4e9880516162d0455488631dd215fc7a682248a570f141e383851eba2fe43eb87d313e227ac4838925127a30345f483051d2a20ac68f81d30f222e4447a826506ce04d40478bb31dae21dc3188e8d0a551f5e4028a8a8fa70e143ba877d1ab61dfc5fc8f5d078a12dc7338791105627fc4fe8907124e18b43b24505870a356c3bf8775096e1df41e2895d0ec61e443b28ec7105512de1e283c3078e384409c8909120622244928c0d06ce20ac3c587910fae1f4c25b826511f623dc7e2806a896f074c0e0822c887f0a6c17b42299cb60e14768843f16f228cc5358a930452173425b8ac10a0a0cfc55885f30bd22c9c59c867b0cf2097674e857f070a356c3bf86410c7e1dd4440889b1766232c5c88fb513fe27f464e8961124e0d8c1b2825d0232059c00285b508de22aa560c4b7152629ac51983850ce2181459c89f10bd2241c2c8c22f1561141625b8a9314d628cc75684b7152629ac51983851ab6190431f8879120608bc47c8ab10cf617a459c44b78b9a2a4c5358a33096e164419f8ab10be617a45938b390cf21bbc4f8896d0efe1aac69185051a391dde0568e66896f0ecc1e283c70b9a2a4c5358a330d5219d43388a8511462ce446785e50bd22c9c55884b7171e1bba2c8ca9314d628cc1c2877713e227ac483892517d20c1474a81d3045e3b7455885e9167219e42c8477787660f1c2e68a9314d628cc1c286a91ab61dfc3be86ef0c8219e44408b3911aa17942f4819f164e2ac412cc0ab045e31ac66842298cb61ddc12c833f06622ac457382290ce22b02114cb7906622b9c19f8ab1152629ac32d83851d4a2ce433d867904523a764f58c0d055e20b2114cf9f067e2ac40d78a9314d628cc1c28d5b0efe18943be86db0aa219044408bb311962e446098fb5045227fc4fe8907124e0c24769836484b31ddc5bc8a9314d628cc1c28e9d0cea19dc30289f113d6241c4928c0d17d23a541b18fb5105a074c12c46058cee19d41c28d5b0efe1814318863306ca2ecc4968b91140a3ed274ecb79152629ac5198e9d1d5b21e44f54e9d96f22a4c5358a33070a356c3be864110f224d44818e9d060a08bc0508ab1035e23e40b5867b02de0d9459c89291d5a244c77948f9870a300c79c8ecf1f6921e61c28925181a0d947da8c4d02d623e23bbcb790cb60f0c5738777067e2ac47b189f11d4a241c59c867116f20cfc5588f6313d624944f989d313e20ecc58981af07862b9c4148a9314d628cc32d83851d4a2ce433c8fbf0afe236443c877d0efe2866733838304523e5243cc57f14d62a4c5428b4712da0f141e38a330d52154436d86490c8a28641408fc70a163f0c2d08ee70dda21e27e3c3c5078e228c4b18a851cce011405685d11e653f0e46380550a1616840528ed7023207141b34fbf952629ac51986aa9f4f1dd45b94f639ab61dfc1e18ae7152629ac519865b12ba19e4560cea516711dde5bc8a9314d628cc1c28ac11206243449289f71ab61dfc3be87751ec62d1c33a87769ec718941e18ae7078a2a4c5358a351466196c320895d112e19e44798b3918be170c30c861d01b6111c087803906ce06e41324ac187662c4c1e18ae7070a2fa418281d301422b044f58f630ce23f1a7b1c925060a028474a83b316260f0c57383c5078e2a4c5358a33045e3b740528ab1035e3ab459c86790afe2a1446c8ed70dd6)))) (q (q (ReplayFast.packedGroup 6 0x1f7a7c2c84b10751436285850d1a453d8e2f685c4844b19e41124f5385ce0b2a79cc20507b20ca2799c2770ed92f663478bd89e3b1c4438b87b104253bd629a80f0911711bc020871d0156174c2bf89091206242c4aa8c991116230425a8cf10b3a33442a8865b0c4a062436f88150db5279616c89e49de7268c4be8db69dd311bc6a34d218afe174c0558d2112e93b5e2bf8cf11ab234e276ac73909193b4e1eb8853107d3b3e3db87ad14393ab646c89ea9d3b173c2bf8975178233d274dc17d07e13a360f886e70632030443d4e578b6a38fe4bd87049ad311bc39180410e0a253e4a784b499ff1d2c26c4cd788e211cc5c94c6b8b02189c67a4c158afe174c7c74c138afe174c05589710b3d300e2ba84d697f3110c2484bbd8aea1b8a5d7c98712212e561668e3e971f2ef44884ac186e60a5c1bc4a9586fe277a131c2ab0382098a548c3930326102a546c17901092a261f3837093772a240098011137529fe30e862302b2146c0304a2f806a2ecc51740bb9746236418b83150dce02dc05d8b9494e70e143168a67860a30542ce4a3f90b2312251ac17b01bd28be2998a1982e22e42503c31705620c62233c58908ce16d24b2c209069a0942455c74900921352064c6e5175d009e72d825d1da203240138b610b9a0d8440e83a310ca0f0c1d58a35152a2b9c4558ab10be617a40d78347010610c414d82eb074e05640aa8105016a0344066896513d6356c3168b4712f215b43418bf292f3004c00a803892cb2ce42bf8b2710ca32642d985b50cb611942378bf316d61fbc3f5871091572a4c51985cd070a0ecc1e386a9067e02ac117890312162434492888b118227dc6ad862d0c7e19044bc8b2700823344078819f119e23444628bb302ce3bd2013cb6104ba3b441b08e5b103a03241d188651a4a0f0c1d588ab15ce009c55848f9835e0432455c25d1da20d8472d881d01920e8c4328d25070a0ecc1e283c70d52039c02580ab045e28d45358a931206242c4868c99118227dc6ad88ab0c4a18b43208b27168e177c6688189033e1b74467865b0d02228c59c846b1ead233633a8c869157097447c8ed08193396c12e8ed112ca22ac0648b6091570ecc1e183ab119903262e6838507660f0c1e383ab0d52039c055822f1626240c485890d10ca222c46089f71ab61894316863f168e25e42ff8b270b4a1a0466888ab019206242cf842f0dbe112c3f786f692f330341d98b1310ca2a4c53585cd092a15d42f2874116721fcc2bf87850b3e2364415843b08a619e44a08a8492cb2d841d983c3075609747688965119b2c4c43288cc92cb396c1c283b307860f1c1d5825d1da21aa407380ab045e28d454a8b13121624340258865118227dc6ad86250c5a2d1c47c8b270bbe33444558189085e1b8c36e82eb0ada15cc3f78687002a257622d86f6920b1e9438948f990ca34942ba874109b211643f987fd0f0a0bc403081ad0dc61b84312865b1aa2356a466cae71f622ac2455ca93067e242c4608bfb0082145466888ab027e067c5b588d10e4624145d948ab8082242c460833f19a203c45738189016a10bc6b382f103c10326020833f19a203c409f819f0126032446748798bb22ce23e9c41d19cd1d9633a882a8d5719c45984027835e0d1c218829b074e05640aa86e3021a15d401346058ae61b8a295c44308b51416178842e89bb160430544b785e21fe212ec001045109660de828504c908a678e8acc844b1e442358d6880c73b54184402f837e075a000ce5b1da21aa411482251f4600bc03185f50bce17c45fd83850b9a0964000833f147e2a8c55084dd0cf619c412e42af983227aa000c3850b9a096426e800113e227ac4838925181a08bc1b2882d147e2a8c0b58671055d00061c28d5b000218b431f8641120608bc51f8aa30cf623e2031cbf90fae0e147ae806313e227ac4928c0d06c60d947da882d189a05ac3c482af1722160447a8961038a1dfc132406380c60cec1988f5d067e196c1c286a91ab61dfc302863f0c821dd444080591766225c4658967096e19ec33c857f17221e4c1688fb513fe27f450089b112c2249c4e9836306ca14ac1558119000a233439087df0e0e11bc02244b79e0e14147d58b0480c71f5c5fc838500c612dc5fc8001126a240c74d86aa8003356c320877f0c7e227c47d83850eea18b44928c0d10f20d8c7da800104c91aae6ad86410efe2fe431f888113220e1431680630d5208bc18285930b2e1aac79c88f90cfa0d9401a803112521bf664e85b48d5705ac33d816f06ca24a448983170a0a3c8a031c06700c601a433a8c02896f27c44f58907124a30345f48e9506c60d947da882d03a605ac3c4826511f63d74035402f9f4608941c286a9096e17342fa85e70be20964017833f147e281c26e86ef150a27c44b689070d561dfc799877d0eed00be1c285cd04b22fec26e86fd1216243446089f70dde00c40178a3f015603c237ec3c5078e0e141178edd17d20c1474a8a3f03a602944ae86ef1902113a26ec5cd0cf214cc2948cd715461c94020822f1f5e12d225bc2251f460e1426e89f1120e3e4c4f5892513ea1bf419f83c51eba1f5c783877d0efe1dd425b87650cea2a1473388f5015a3e1408881448ecb1aa437e84dd13e227cc4e989eb124a3d743eb877f0efa0e144838f93067e20a432d87d30cf2) (q (ReplayFast.packedGroup 6 0x1604539425d904e09723e2c337215919563e280770f8d194e329805d0ca91576731855c925f0e5c4974f4d81563d32013c21d004d0006413800099af00d466b4d078046341a028c82700a13a7e0198e9e89d313a48494d698bb235a2690c3331a4101f603e8f769d270cec7494eb38bb63aca52bc54d14ad344e3728d129dd31c7c7744a198f624222040c081143144463db871a9e730d1479c4a15850e2852785c2bf1e1543362a190cca0d3072c8344a35813a28d2887cb670eea2da2886c4d50a7a1362885cd250026004400a857c93af34940098011002a275a652cca52211414e04e9052a21334940088015002627ba634cd2518d13b660098ed8a20f230c4b9510583a2112c37b510387860c52880c6371b61412682485b4a1ff0e3c87ec32f060543ee33086290d6143e61f38322a1ef17b426c50f581560ccc18250f386fe2792878c66b190d43be1dc8f988b5b16b44ba50eda01a2792875c201064543a600b8028a1cf185c1b950e58f4e215c871c3d7107943863a884d8a1bf006c24650dd87ba338265fc7ad197d436e3c887dea1b30dec86bcd5310594356399871097f333fc5fc84d6a1a707940e74fcf867a3f3a788c5cf1e2143464ff8c9d1dc5433e3308ca0a19b111c22f50cb8e7a31ca864cc9d13fe328a863c5870ce233c2862c82f02da16ca861c3932183190441050bf8c7e11442cd50bd8896168285dcfdd19413c9e43a8f26a17335c430450b7866e02ac1c78b8f215942d644189950cfd0c2e055830aa1670d146e24c439932303462150b199023fe2857c391080942b61dc8bc6a15713ec30c4b878e622e1a854c8cf0339429e0c786b284830cac1208324a14b04ac1bb50a39366280468850a1a01a101a84fc12b0c4142764c38911178d426e2c38df5205942666068c40a12f0434085809901c9425626b8bf909b1424e22b876b0a961122848cad31602362457c500f864e403c192508f87d21efc42242a7854e3eca846c8210efa0e2444b4f7597ce32647ba4cf78ba633da845c5d91af93aae34b81270c3916362c68eaaa1131cdc843c2070e2524be1c28395079a24bc44b413d8ab21ac43598553027a2ed2842cae30eea2b92841c69f21030f8441f507f909a41f63e1907b87be20f253dca7b0026004400a89c8a0f30bcc3fe5077905a313480d82a9172141d62ba88650dc541ce23e803ca0e301644e3878094eb173c0568a7f12d63472499ca750026005400889329f330cbc18a4a7f832e18e43594437886e3e62005c00b14fd25e600589789dfb002c77e4ed980163b62037c00b00dd28b60058a2c80db002c0364039801600e2038c00b00e100ee005803a94a3002c528403d801600f24f7c00b13dd10860058420873f002c1cf464b8016192a030c00b00c141be0ac814d06e941b6338882aa0d7146427e5069852a09ea833c14f085d28662948a18a0cb07040fd48318cf60ef441850638cce1ac267cc5b50a6616ca077c5b319f203ba6fdcdfb061541861a283d11b89417e1a28328a0bb17c4795505b81ba0c925f4c74d10350b5e16b8be8a0b31eec79950578f6e20f282ac8491079414e0bd80e0a0a31cdc63e4caf8f0a32ba827c46f0b0e19742d7504d8d2e1712825c45f0b95412605a832aa08f02f43398ee2a0670104819504581ba0caa821c679190d40fe81f8214a08304b430e503f858e371a81cc587207140f63ca882ca0770b343fb4cad816a32b23f8c7f104a940e633885b2a06f15b43f95035833203ba819c469096508d61458234a0630f9c41e502f877a2ed2816c671105d40ae424883ea053161c32e85b29caf11bc72b502789f21ea43b550258c6e33b24b2c73b12c9408e2bf85b4a043186480fc54d0ed540763de86991089406e0b18165105d406642287e1107d405e0558ff8a02b0d1c06a8c7ea02703542f48c5ea0230f9c422500f858a0852806c9ed126d402e1a381af08514026191832b01aa0d7a802c2b12009401e0dd8302a00b0a9420250038b0a261a800c08d174d3ffe2268ba699f3062467c4ffd8ba625d27fdc62d10413fe62c0862d0b393fde2af87de9d270e2c7494ff587160c0c144c28908091c661038718812f029404b4ff38e6e1c4a7f8c27706f13fbe29987009fdb24dc7f5c9ed19d93fa62f485c49fcf09dc3b94fe58a96170a7f1c2c907f13f8613b83e906f13f7e31286dc9fbb0e3c1dc832f13fe28147edc907122622341818315043e3f627acc62d0ce23d646764fd9871e10127ebc32f076e030c18b4f4183aa3d0276dc38d1db511ae33c846b0b5d33f619783ad19f93f564178c4d11593f4e1d483729fa31b944d14fcf871e02ac31b8305120e27c4676449d8afe174c0558c13060a240c4858c99118212724b8c0ab0ba625c467b488f8b02174c67b8671111d243e078890f06313f362a185ca9e5721847954fcb84261c4a7e4c2130e353f1e38e86f68b3316642574fc58f36228a7e1c3cb062e05bc4174fbf811e045a7ddc7430ded3ec6330882f0c160eac7d7c10f06e523e62fa88f89f570aac4514fa5887213927cbc919063100763ba801c801b16040064f95882a1b7279ac6691e69289e09486230ed20de2007c46f1b6d00360558a728017289c007800b001a20144dc4f93873a0dc23c3c7870dca22127c8c2bd05ed3b861d88ee09f1f0f1c70a4dff9bfe) (ReplayFast.packedGroup 6 0x4866129825105320be290bc7bd1089485605886daa4271c4c1088ca4a4231cf438a520f8a7a1232906c2f519bd46ee3e087c312f129b6438883a8daf29b42e545f98106042408286d70bf1238634391ba85571eac17487f6850b06ec155828511c131be63786b4a41715fc6944fc585720bda7d6c79d1f8914362868faca4130d1c63f520787c220f2902cda7107a1ecc4bc50778c5a183a0d8c1b1053d400630e8619024613cc030421f871e401420283031fea087c470c1fb11c2075a37fc3b90dfe1b9c8004f69871e24e44f889ff1fb2101c676828b20ee04fc7b44fdf871e24e44f8840719da06247ef4bd5922625843738bd4a4070d3c1a6804a951b1b8c54686d8a0030e3c197882d13fe27f45028907122627b44468315062e33b47fa8305200e050c28a9000a1bb082486e520187da46ca8ffc1a507de03440c34d798f2a35e452651fd93da23ba736c7131cda1c5a8fdc04b09a109d613a8012a3f31c6c389872f091947de3e1883ca3eb083c10087548fdb1fb436e51f38eea2cd28f8c39b073201828f7c72f1949137e26f8bb49edb0f441914289851a0a22692cf6d16a9002e692800a9e1334947844efd9a4a3bf2009cd25002500466928010802b349400a4a6d9a4a29b2328cd250ca11086692842099b7349466d4cdd9a4a33721cfcd25073d192e692864a85bf349416f404b9a4a012a026cd2500992f766928bdc80c3349403051ed9a4a0dc41b98271024601828f5c7350f5e47a62408714a3cf349476c8011002a004c01e87149a5b0d2c69651e5853a078a8f1c34b1d2d3d3e69280151e9d367e69286990d36367a8f0cd2523c21a7c34e8010a3c3349434f869d002629b44dc51df907a424c19551dd96fa0ee458840e38b82038a8edc6dd0dc2147c05851d99a4a1ce426984cf0bee012a7a8cd25002a3d4288bcd25064e1c5c88b8712a3af1dd45b351d58a8e474e3118c0b0c3247460a691b09c57061471551cf858e084a8e6c019002e118402f81e2a397175467851c98ee21dac161827a80f334940098011002a01e28e3c2c104f547164d98a010f1634428e1c1f10e461c125f4c35310c22fa24bdc46f0bb23ba44bd85b6a383150c22384fca37f192430e51bd803613dc13e51bb9a4a13cc0308649023a18728dcc73b0e252fde39e8bf6a36f036c19551b583b6298a8d9c7c3108946c60bd915ea35f06148d151ad8e561c4a8d5c72f0e2546a60918376a34f09c43b651a58d12448a856c74f2159468e0be861ca34321946ea48e191c2236a8cfc1af0dc1467647988969f7f183c304816b1f7d466e3d9883aa333349425b8420a32f34943fa87f305e215cc210839f1049465606c806ca32717444f8896d1a4546460c0809e97f32fe416ecd25048e012a141c28305b9463e1ab8e34a31b1fcc521c53b1485462e1e1831aa313032c0365187901e202436c51858692460e0c181850649460614982f499c30814670517f9026094a8bec5eb219945ee1018250a2f308443895177930e27f441951618bd645828bac1850e261c442a48c688b730a741b8416d8cf620bc0b685b8a2e7371c191517199563be2674cc0d127a20bc4158609056a14c4674516f8f621eec50e516d89f61232661c355198545ae692874b0aea17c479586d906aa0d4c025916999fe135c2218492a2cf1d2c2f884cea2cb146c27f516197363f928acc5cf0cba1ac28a3c32f1a1145160c083f0a22b188c30c814d02593f9640288030b8617148ae88091fca44f48a091450a86433422384d922c221140c08c69222a25e416082bb228e033c0248a51039e079402f915909fd451e69285c3088e150c2e2915d101a20244028803228e012c51a8017049a18740f1851b22c7016c32c51619006170c2e2915d1fca4514223854310a63de441b916101a6454a8b0c9790f7e0b0c27f805d00be146c1d4861d06e2457e04e812ca2bb349441f91171075456e19b83ad14154566422876d03020b044bc515799da2c2a7f2cf79100a3f9450e49799a4a00444bc4fe59a4a452c2e280b510a6201458591531d4a034c0678adf1b0e0eac4228fe50f7e25e28aacb4f161a3f3c5555153900a45465a6914f961645367e78aa8a29718dc3168b3ea28f34944bc8a51228e037a8a4c0cf005204328a3d115116145162e28f79100a188c30c817b013a05340968d25143a44746c9908f0a960054528514384e60dc28a0d13f0c4618640a6851f0cb144fe29d851705f544f61d286230c32053489dc5210cb1351e7978d46a2730814191503581560cf481a41b7836a06dc0a78049021144de0aa83a8a26b0d341bc81cd042944ce160876ca263095c3b9512f87da44a2896c69d22571ef441d51298f7e20f2893c3550859449616487c8a24711fc2e140ef8afe02fc05585d306662f1c4888917182223044be859d0c4a03ba5c7cb8f178d270e6928013002a00444e1512189aa135c28e8460a233214488c8c48a23f150c88ec76b1439446e15d8252a23334942f3868b0b8a20ec2e1911783022f7288acd2507de0fb46348013002a0044528897910260c9a7f2c69d107e21144058fe4a227012412a50ad8092094a849c2c71db1422606e85c49eef3f3c54d4ed99a4a3b6272ccd250d3e29b4009801114f600ec01c832a94e71ffc72c492f871e24ba3c3c7210f0d000610e80008f8f))) (q (q (ReplayFast.packedGroup 6 0x4c5e1be93169f833f041b1531b95ea23bc585531992262b345b58bc315cd368e1648da287f701dc1fd531795fe2ba458a8b6d16f6277c5675315802a4c4e00992d29d6f3adc0a4852108c62d843a5928ca623052424983a500324c3e311814d02fa04b20a4c6f1029127ee5728acb1fba2c420a4c9fb02920e943b8836f0c414b0e3a587390f9927ee3788149074a4b0c9869021074a27ea986c2c90ed505263788148a61734c481e53098022151484f5307a00e087a959cb7515d22db46c48ace9573097457c92b315a62bdc55c878715f54c162e585c30bde28d25bbcb771705424657b909115714c0e3e591089f2b105c7ca53018a32111422d52ff95fa09745c052fd96a62d3c5a88add25be2b0a97dc36515f94be612e8af0a5ef17446b552f59656174459e52f38eea2de2978cb8116e62c9c59c8b6b207a11bc6988d12a5df2c145818b0d1dd22c42976c37d06c94bae5b98b3916d615fc974c6e51bea40f25bbcb770eea2df2973c07707e14b96349801500222942970c4850079187e221848c88370274070436b96ea1e545b64149874a052420d861f06d54b6e2bf8d7a86d70dac412441b88364a327e4c73b1f914ab62ed8b2e8837106c9568b6125c20e9496183ab0e3a1d2c399804f002a1864349865b16ca4aa496d52e380223d3a970c3a525862e7c96c52df83e20322956c2c905763adc95652dd95ce0cbc58952db93fe20ba956d2cd251a1fe430fc80916c1052620d81490c3d27ee4fd86208c3f0e94961861f255a4b3c4fd86190d062d843a892be8c3f0e945cf89fb0c3e4b6600a92d38022021a4fdc015002227ec230520b88de482a0a4ceb7074a1884969928c8137026c0a452d7925a200296acfa716fd4b4e03992cf0e962d82968c09d146a052408652cf809e118c00c89faa59b131c28e8462a55f14743fc44bd897a110c02750d3871e2c2a37ac2d91615106e20d801b255e434c37a92c9259a004c09481850c36366c279827908b61db439787410f994b3616292cb84e6073a964c3e907d6004a869d2af0836006c23083a5009e017c30c8185002631a41398b610ea2434a1b5c36b0c414b1e5628b5b16ba2b7c81e8d311b114abe37892aea2670b2489952af803611841d2805d255d4b1643287f8a55f4abc961c18502fa186a957c017255d4b061f783ed00254afe7688af48293052409651c58e3a1cfc3a38ed115de2c045788af715f22bcc57d846f238a344a95ecb27167217545aa52bb9da22bfa95ccc0d2079106e378841aa56f1dd45bf414f8212042c0a78028a56b1b943814a6d87ba29b2959c57f15e14ac626484bd0b85106e20d8075074a005c00d846100ba4abe09686208c3f1a6430f52ad874a1882955c9ff255326c4953cb5d16622d6c58f846f1a253d2e7a58b72a54b2d743ca8b5aa543215436c441b8836006c95092a38e961cfc02752a18de2106c00d871d08c20e94027805f0e6a1d3c6c986210c320dbc32d869921a6079c5c08b6b1af22d7294fcb831676199c5ab529d90de2cc2945cb4f0cce2cca20dc41b100a4a2a94acb7d16d235e45b8528f96d211bc592528b88364a2c00d871d08c20e94027805f0a3a12f439c8751252a4a3a94dcb5d1af22d6a94ccb5d0dca2d6a94acd930c420dbc0f29294a52f2d642e78b3ca52b196c0e781e7100628745c18b751af22db220dc6f108353e9e7d38b78a51f364c32a854e89972ce43338b5488374a2c00d844b08c20e94027805d0992132c20d486f8cce2d3220dcd93002e0eac30c86210d261a0c1b58b85251a2094014886f0836105c1e8810d15524a3c6088c3916614a4e31b8b4ca517006c34c928aa5234a442e785d3154d4a4659785dd15454a2e30c84eb25154a3e4888ae7156231b459c528d943a2d8a945c6f108c14a2628e845a9d9b048c0aa8376817702ec46c83c91d994a1e2908448a50b0184941c4f30ed54a060c0817b06f149fe16283f8a4fb017402f83a6a4f721948cf43bf877e0f045c8527983de1e643815231802648c2302c8650c0949de28e85210dc5351e3728d46a4eb0b9c939c3d9086149c6179873704a516b64bb89110b5949be3d487ab12f149b63fc87f3056e0a4c3a182f4a4d7348c2cd8581165933062ba8cc0a4d31edc422523b840648ea933c7110e361cc4109526581b2172a931c5c30b8a122c0698978a4c31cc43894e6582223992908c4832421497e1628212a4bb0e94269525b87de1a44422525982fe0de4715829704f9495e57c877515f546ee108832b23761704530525586421c6a63dc10f18f5494e06a9251868e0ca282ac7b520a9493e026824aa49b0814195524b87da0fbc00a5249840a0ca2922c34b248947a63e091e8a48f08245fb524587de490e06883289fe71eb47f95241891200f28ddd045065646dc8dd9237007141161f79044a47f122c32883e307ca442291ed0930e2d48ee3988716a47303741ed832aa45b122c1ed83d9245948de244871aa46b0f441b9523384120d1439b92329ee3230c7b8832aa467445c8595231802200544d54f1583263c52917c0db0b9548b6009921ea4571eec3dc8978a4531ebc3d88978a44f237444d52258d3e0374911c70f0b9548863d688571081472627d91c8803b00744d4521f8912122c008803ca43b054404249db802a004400989daa43723bc1b286251de1) (ReplayFast.packedGroup 6 0x2b7a9fdc79516da0e3c58653f98afe33c29fbc01505ea4fba951c2b725454fd61498370a7df14fc2a687f8a55f2c3c6508ae2a54709a416192af00c1439e4158b73164e2dac59c8f1f93fe1b944d88c90952b333c810938b002911764278da6809f013c9a28803254609d6378928c809f4d14027814921ce2a545e486190c3a4004094836d053a09d4404883e84eb146422e84f9009e3c7c9f282749e3f146422e84f900de3c7c3b64a958292013c9f986f1152a4fd2873c04f0292439c9f786189e3f1f34961872d1e3d439e0a4804f1bbe1bc487393f5a13e021a9f9cd930c2e4f6a9f7c51923d94fb69f7861727b60de4138827700c205544dc93ed26114fc68738ab8a7df18841b68770a7db060c04f53eb8afe39c2122c201064609140e753e99d6e20aa9a8c7b510ae4d429c7cae7271e2ce29f3c12906f14f96958820d00254f8e13681cea7c301bc038806d260547768ee8ae4a7bf21945f953dd961a0ee457053db84f20de2963cadf16160ee496353d995be0ee458553d580264ac453182b90ff14b2e009820b25634b2c00952a18d0a4a8292bc7a7250935566c9807115731dac9c587cc952b1bc41d2404fa68a200c0274a3180ee28c225ec2110645013e37884bd268a013c3a892bf268a1bc402787390ea21d2c230805d074a124c25e8149152a4ac46aa8b6515a22ae2848c25d15e935561a48d54952b4d14378804f0e721d443a584c908c201741d292cd092612f40a48ad10e3a42445b28a951a6142469ea8d55864a46c43104cb193e227ac4d88c0d15be2e748484b019fba32c254aca9504ba495a568d38b2042355254acb0116de2df45688b17152a2baa9ebc385045d4f5640b834f151912f625e93d390064d1296fcac516162a5456f52ad96464b7c55e4f918f7e004a25ec149268a388c22586f108c2013c25e805d00be13243a5875126724ab4429883f107a49f434d8f91085610bc1aa81b2a55b388c9568b4d16c64f1c4f8896d1b622cc2956ce23169a18dc5b14e839d064ab458c5395a72a2cea98bd31716294f465bd863716a54e369c68b6c9c47214471153cf9822348a9e6ca4d16e5362e5aa8b2717024af459c84cb1b1631e28b8d17111dd4f2e2e184651a254f264778cab1ad936b60f88daca78f20841c28ced15d94f1699c8ddb0a96117a9d0c38527414f0e0688978a7831a0430c535984ae30343b687851b812c4677c8b11105534c69598d3126b14efe05f8e728cfb1fbc21843cd8f2a1b946898a4d105600d4158853302e222744c889310cfa0f34648802715794ef676c897906514ac634092b0a7770cb419453b9813a00e2781cf0316014ede57f863715e54ed657b83b31619132e2658b80a70b4e144155365a4da1db2996d3651ada4cb4579502189f240829d9c2e3053d09d613a931ea76309d40e7501f807200ec82f4eeb89f2407a588ceeb162101e64eb80791df248c29d7c29b074d4e0603a93810d2e1872927c3450022081479c82e7019a493a9d6c4f90d06186298fc76d21264c7c3e653ab86c605a408c53a9966625d455553a7964a2abc572928f1b6d3d0e3738f4285170a2c3ef53a59672174c55853a386ce0d941568264a70f2bc49ca8d5a824300440909386a7430e3c5764e2f829638ba9cfc35b02094e7656b8cf115c1419e0aa9066a737016c090806f04f54e667318a86a72f2bf45668b6b16f22c4c54a8ae6a72b18dc597539396220eb457246f58dea2b12530d10914c227ba9c8c1f70182335a04cc09900714e3e6908ab0a71b18dc5a7538b8ed60b0c3b8538995ea2e7456f538784d601829c2d3850f162b9451c8afaa70b2bdc51c8ae094e31efc5384c39967630e4559538383b2073a9c0c0730f9a3b929bfc0730f994df66ad8af4a6f7356c57d426b8f7e09ac3b65379824e01b29bbc013010d4c469889375840a0c8c195834b08354dce3e182070e354dbe422936f0c314dc6173842aa6df151c6cd536d95da0ee4569536b834e41d29b4c38506cd4d9e13a876c9dcb04740938ee500c14d9658b8b051a222c22772cee500d94d4e59a8b5126a631e29b1c325064600e41058978a6c31ec417592c49a8330346a0535f84220caa9aecb550bba2ac29adcaff07862ba2263c4c9098e1b629accaff16da2dd4574879517394d5e57a83b316154d5657f83b316294d4e57c83b3161d4d4617587f8a69f1a6c98a534d802204b29a5c4930db14c4676c897906554c361d68b0a82931bc40a44eb79d6e1e2c3c48b669d6f2da43ca8b7093f7280c4cf89fb1a722c0a0a4d30d02924c4475b534990064a329a3c6830a9d117639f874b08b94d163788b60a62311143b89133171a0dbc311818526214d0e1388770a6834164946533f80264b9299ec69526722f7441d533b96762ba46368ab2a6731a542e1414982921bc42495337a26609c499ac76d0ee213e43e65333830225e2998c35d08654c36378930ca5f34be459e532f8c221dac2a687cca65b34445784fc1870a3f046ad532b9ab62bf2987c01909f64c3a994cad1045e2ad2993c64900c14c962bf8b3aa6471b242a7532193d630344168b8087f701d41fd4ee996ea2ca459d8b6d1dd22dea20bc2c91075105620a84170dc14c7e0e7806ea33f21648cf531d96762ba40778ab2a623153400a530d9d6e05249888611261a06142498a570029)) (q (ReplayFast.packedGroup 6 0x17a493d4eb7a04e35f46bd81290c4643342e18eb38b96034c30045b98b720782709d0cd0b9537e66be8d7b0252289c8df8ac1250935f63d58f329af700544bc904a84eb09d45c04cb187a249421e6c3d3254509d61e682750cb61d0438e9408974f17446be43cd8e3a1d0c3a082750cb61a041e6492f872a20821e6ca3314d62a4c5b58acd164e2dfc5b98b550c6e1e546bc85db105607ac4ff89fd140625b44d889ed133e3c5c6588e1d1d6611a43bd8ba686433c7c68842758e821c7413a8321079922863ca8d7a86430c845c044e583a607ac4504321864209d43a087430e3a180c5198a6b15262dac5668b2716fe2dcc5aa86e50f2a176c31b8df915ce0f4470989af136a26cc4f689bd12ae267c5008e1d104240f44158a830ef21dec0b8892f00b20ab44af8e990ece3e94558903309c9384e5b98b6b1962293423281e70b86494c3004df9866207c46c48d79135e26dc335866d13da246470e83150ef21dec7094d3189ea01c245cc4f50029226602f916286431c743a0827506420f365c08b6b16e6132c3ca90e6864309d43a087430642186486685cb0b86180406a8b8116d62b345bf8b7316262b9c3ca8b00864309d43a1871d170218944358321079a0eac5b58b7f16e62c4c3ca8505a64233b21e6ce4f06e60dc40a6865900be147c93682c304fa37ac80443218c4a2dac5668b7f16e62b9ca148d8884eb0c843a087430e3a14141e693df0ae61874091827500c10f3628283210e821d0c38e88992782433430e83fd0d52180c2e585c3016a28d42e68b81061a2a4c5b58acd164e2dcc558833f008202ac07888bf117226cc60683cd207922662f481af0fd914163a085050e3a2e045198a6b15262dac5938b7f16e62c4c9788b390afe17441de83bb1a6211bc4f88c9f21862262282c3210c3a04a43a093c1219a2f243a1871d0b96170c05a85cd0bd20d7c06f86f30a0a079c191836f07c6073c4bc84f5007114165b58acd164e2e045b98ab11f3e293402080ab1d79106e14e83a88643191432480610e821d0c38e83210a0a09d613a83ab25e109d6178886523e2508c217900b034e2b041b8841b04da0a5413a832a8a0b191432480610e821d0c28285c3219a4714379941c8a0b1914324806105e221948f885050d9a17a41e8933086432dfc38e87410c4a0c8459c8d3113e2509a698ceb716d611bc59343218e3a1d04322864900c218941908465219a3adc4f889ff104250946fc83ab1a6233b458b4df9a38a119475b89f11bf220828e2c623025609b4134803d090a052275bc9b119622e02190c6450c9201843a1804f0e3a170c2e586cb0d9217a475b81811b460fe44bc80db06421bcc9f18b9900713ade1af8625158204ac30a8a350646079c22480391bd60dec41089f113624f345b54d31a7f620b2658cb6b1a262dca264c72d2519013e0969345009e1484a084149802a04a4311412da7a61bc48e28149268a04b4711913c825b506c02785210de2118c9a28751281a118400d801909924b341d291c50c4a052438e913d0c4619248d8812d00ea01cc0b98ab9042a1b8440b886316ca0ca46988eb719624c6aa0dc04f0a421bc49a2940d074a471489e864928360182a18c38f162509d613a8214a85f2924781539f81064e7a282c6490d9a1b2c2828060a3272c9c57e8b131672464c477542d98921b2c99c542b8da210baa14c9af13da509e6768b12a84b33b4587542390ca0bc48f8842f085606bc1ae5421a56a1c1c2378b22a79b4f345c0541f807a00e42e4541d85e247c414f54118e5a1ce423151c5a68a013c3089411238a1a54349941d0e8a1ce455c9348a83b013c29086f108c54a565658b6915ca07c494a5419a3e20dd28e2d3451006471434d86992822013c30885210de21184a0c8014a8374d0c94651c5a68a200ca089345009e14840a486f1283628c423084630cb2006c39c805b265e09f483791c4a8371bc4a08804f0c22124c9779419a7164a32a08d345009e1484a06c73f0e96118aa00caef157a2c8456b8dad160509d615f9400809f013c2229345100609d430c51c5a38a4a329fbc6930d2e00528e2c72d08aa4712977c6830d0e0052967d2ef161d29062378b1e84eb013c2228a95148209d2954c371056e10aa951c2eb085d2906027844525464d143a5873f0032118c02e8a410c414a8e9a28803268a1cfc3a5846300be013c2228ccf281a188409192cf02924aa49fb8693002a20249519410a7ef1d34352807710124fda954d2cf268a1ccc3a5873f009e111454a8ccf281a2d9496686210246196c0a4871d10c24aa4349801505d64a8c3fc83710f0a0dec5b19417905627f44f69415a5262082954cb650cb64aa44ff92a51055503634c845d00294b3e9a28803009e4d14a0684450d0e1d2c39f92cf0c41504e2e885d31541503e58f85df1551482e58f8b3124162d6aa06c04f0d0e1a0c00a934510be1114310812325460524711938b0e661cfc340874b0cb61c74a0686c708c6017ca07941187520dc2a07c85f05d61fe43c28b65255620aaa06c85f0e7e4b3440786e2a55f20ac3ca92aea8170bcc1a284288fdb1fb436d540996e62dac5938b390dca1e5496d54078afe2ce2986d30d15e94b6e23785d125b5501613e9403857e0b0c38d540185720a7a9d9c39904d24eca9ffcae707722c4a9fecb0b1942) (ReplayFast.packedGroup 6 0xd1450990eb010d510e9a28086931b0f649ba464380b22634321544184f2073aa1fc29d1f4950f67f1876aa87719142b786d8a873000c0de836306ce0ec408c5437878e20ca8d4d1a9024650d61608372a867244418a49bb802a26eaa14d1f107a610baa13d133227150966ba882aa8470d148758a13203d50760ca8e66a837225ca08ceb5130d5036158882ca81301c427f53ffa04e4fee9fd8012a393006c8e453fb8f564d9a137c1d904de0a7a9f8c351035e10ca9f6d41f019e1712577caef11de2c0a9f1c4f31b254f56279815700c14f4e1d58378a323412c8c88010a79b13ec8138d7d02914f062798770a73f35f4009538f93b226ba5e7cbcf0edd4e06095904b186a0de434b827700214d166c98ddf09e647c22d4c3bb0b51458e27d9162a66b47c48f64f5180223d42993ced115e543064b185629bfb47c46fe50af8c96400216ac2d5215d40be1cb90c08b53430c817453392b6252221ec5330b5210f423a531990ca4c260d78cc0a59b0e74412524f82e6051c04251f587a20dc2810cac51a762b7a809c0b501e53e6e06d847b00793bc62af8b2a8443201c11043298d0e187213acef1135908861108b80848b190431f889684434b343a48b2726322dac1108b790f1609d457e8b7f0e3a3e6c1228b3908de404c4ff89fd193a26c44f6892719221c1c37481e726120eac19480b50ba23742809d2cd0e922dac096822116fe09d457e8b790f164c649938f9b048a20b46b6882b07562c4c32d84cb24a21bcc191824123ea404c80f84f901ae493a7cdc385152629ac519832d068a0d2c5898ab1076627a67cd8f68848b4c64993827516fe0884096824513fa27b4995862524a22b4481084f327024b8c8998a1326c5091698c92cd264e0c345b5822116f21e2c13a8afd025a20b46b683ab1626284c92889e9048a407a993c22125a94c665b5822116f21e2c13a8afd0e3a2b9c1e18b9d13fe27f44d889ed124e379c984cafd16fe2de45498a3325aa4cac3bf8757135a4ae428a813904ae1db43b8889f09f223ec3e682a104c94b36110827504ba2bf2951c0cd0071457e3738700a0272ae4568862300ea19248af4f43a07e4b3410593348987172c26185c484432e0413a92a3204e1d043a187d10e3a2dfc5938afd04423b424c8c88312ce15922c8c87d1321088657e8385159a2dac3ab802725e2241c4d893090b222ce42378f43065a0cfc7cf8ab104421e143b692cd06462f9489992e284432bf41c28a93146620b438389fd044227b4493830926560e1c0a1851520e13d0e2378953120e25b41c28a9314d628cc1828edd0ba215fc28680a51e8625822c8d0130b214c265668ae706624c62978c92913fe0d8c7b5882c82cb05bc0b252cd839a40fa95cc38506c53a363748e8c949f07bc527416582ca03ca2b2c4b3096a142c2b252a38e3a09d43a1874117022dfc9518b6b16e62b3457e80271da20e14978903d0d0227f430e8927021e4bea951cb8116fe18945b58b7326562b3457e89eb004e4ae28eec38513f13d3e8f892349a6320bc41591dd0f164f725cbd3ff1701288e9938b288bf313fc84f426d8e821d0c13a92cd0de609b41f483e707d608649908f4f1a621a645cb81ce84db013c80c86990d3609b42fc80132562369c1398deb10ae0de409183a88bf31a6434a848f0d3617e451188571b4e4c249514a2386f61a1434a92bd0d32196c1d4805d024605540a883790c4209f427f82bf0032288c19580b516722dfc5aa8b130c6e3b8c965ce0719d9288e32d8a23273e4e3a2fcc37106e609f40958617089201ba136c6850d2a1a64247869b0cb6017c5608577025637c430b8449137209b46fc92cb27aa0dc41ad8a230bf20dec9c753278c6e2c72990d309179134c67a78d31173d4b363a182750c4a1bcc9668f1f264e215c727932107560f9c5bf8b6b159a2c4c5738ced03e227c44898f98a64f3c7c6d39331264e393c1eb90190c261a6c1bc801304f94c9e998932107d64b2499353318d32466a993cda704fa42941bb89b90c26466c00a532186e6184c80c52cd80be22643428855203220ec6d383eb0fc61ecc9ea8d61254700544dc52538f661fe213ac80704e93bae1f283e300253ade0f88d89122a312a6c5c379059604a40094275809e09d475b92a31b163bac9299133030a4b8a951cd9304f246fc27984f90eda077403087cd024644cc9ed4d8ba4a2362c4dc52539dd62ae427d861109e64fb49f84d8b8256412c5e48623266e44cc27984f900c2362c008525189f611243b5854b157146fe6c98279039e13e43b682c70f99458e23d8448a1cf187430c812309de0182825c12b17922b041b986231e3e056428d8658a06704a4282cac10a093ade13a92d49bf30e646f593e28a0b002c1b9427584ea35f481387410a0a2dac59392e30d0e1a5c5aa8b3916fe196c715837b0c6e15fc4108e072395141613a87410e8614126c5c181206514168138d7d25c62dfc5b58df916723adc2bf90271afa4b8c094862309e618743128505001623848f683ab1b1514168138d7d25c604a4138941d15821db458983ab0f0a141275bc12913c21dc482584f321ce40026fcd0271afa4b8c0948623219a3adc6ce8df8a1cf2784825806102b20dda825c29d06ed40ce0ab809ea0171db413890099e3e40027d2d1331bf93c7e32293269d7b))))) (q (q (q (ReplayFast.packedGroup 6 0x2dfc5b0826d16f2088438e81b104d62e840908755159a09bc3c287bf01b24b8ca468b55170a18dc096426f844209aca4e4121844209ac30c861d174242ac0d88b7f16c209b45bc8b6b0e3a1d2459381210f0a1efc97183e104de2ce4a468b550c6e157c268426b83622d8413682210e3a09ac3de87bf25c616443aa80d9291a2dfc56687850c4a2de45aa8b85025b2ce45b58a9314d628cc99589f112da26c476f8db11e2e34747a286e70efe144c5d440d98f7e1ef409686f301b116460d8822104d61ef43df92e307c205743c2862516fe2d841368b7916d629ac51988270e3a180c3a48b2704de2ce42bf846f0ba24cac26889f113d615542af896d12c23dd433f8f170dd21b9c2c844d18ba215fc5498a6b14664cac4f889f312da25844e98d1d217e3c5c37486e705162ea2137c2210e9228fc759426b836204b41368221250609ac3aa86fd28aa09bc9718a1107c2514442c91410cb251740ac8153029a124421481870bfa03ec07f84d08dfb088441d88591c7509ae5b092830c4a06c45bf8b6b04421d24593826b167215fc23785d11c8a1f8497183e128a2216432c8153029a4cac0c389f1016a1bf23f0c22104df0f7c422426b9c8a1f820d8cb6104da088413587bd0f7e4b8c8c990ab0c3a1864093811d09e61da44dc806103ba0e8c13781b0a32708841368b6116fe09ac3de87bf25c61e1457e8b1306fe2de45b58a9314d628cc38e8625104227c44f5890713621dfc9cb8b390afe464c5668f450efa0cec76e830511b2226c05286e710f54e5e5bf8b6104da0884a31883f10e250b43658c5f01ba05ec9cb86230e924332135c221293a2d84a508b7f04da2de45b5826b232552865bf826d04424e5ca2a8a6ca3272ce42bf862515fa2c4c1bf882113e232744b68a9314d628cc3a48b27232611bc2e8844d08a23c9e2da8d1d17d702342bf837f104227ac05688d90dd23c9a135c22110762fac4388f1f1c8a09ac971549f875a3e02a4ed0ab1742187430c812189e63b9409092e2a8ef0f7c1f092e294db29b492d947710893b7e76f8b38a937151c27f5499966a2f1c55654979f0a191c42586190a8e449441f52e780ea4b9aa4ac3ed10892faea318dda84df0474093806104de01b2151c405080e0a8c0af8beaa9272b7467a8a9aa923152c2a3844900e1523e03a80730f91523642c9080a3f73c7c4708618a3ab152c8ea51638dce114a6c1c09d1b06188c28d861c8bfb17f48fd40d9a2c6130c4bc817b01b2037401c862304321da40e7545da1564f1644c91c89d673acc6bd88990c3218740bd945c9d6708846bd94632392117c75993c49eab1b9c374887719ae3d542d74e3ba91a11fc8a08e3a82434d9c090806ea91b088441d88710fc3376c3f0946307be130c6bd4a6d94da2112a45c2c929130f8498a547f907e0b24a105465907e0b24a3254558f7a3912a10d24b07de4c4a9b2c7bd25194ce60bb8181021509be0ec81cf047e09ba8fec2ed0851423e2798ee48fc30f7ca31897884f733dc59d426d84422d8413d88070fc2367c6be826c8fc308845b0827b100e1f8413688070f4e423a3f0cb61044209ec9988221100e1f848fe826d211f423c9e6876d25c609e492b51fd900e409c136427b96c2201c5b08741164e2dac11093650d2a2ce42378d9f0f6a0a84342869b0d32196c57e8743159a2dfc8fe827b16e61b94a108ae7122a4ce2a10d47d107947f65bf87410d2a1a1495e8b551672196c57e8b2710ae2c4c9fc863723fa25da9b2cb61100e2bf45b08741164e1d0c5668b6b04421c745bf945528d62ce4237857f26624d9457381f128fe2c4c66492e328a21e143d39421271e2dcaa3fcae716d62454a3683ad0dca24445b987a728f151565bf8afd16c21d0c566822110aa215c5aa8b130c6e23bc4f8891328da51549b2546da8fe2daaa2acb61204e2dcc292822110ae2c4c5bf8afd10aa2d543a08b270bb61d0c5668a9314d628cc80c83ab0c6e23bc4fb888d13d624944f8890712da4ae478b833b1db63b847fa825f04c2113a9b2d36520320fbc971536587da406248acdad122a470a92bc3eb209601b213dc7a724ae51543b6936726ca12dc9a8827aa69b187436f8d1782e6051c9a64c3b98762fcc30c85730ada51b261dcf1f0c9219141788c3b1a2d521e28d8622a90b0fa482a54838c262b0299cc57f130e25dc4b0899b14d62d5499c86371a5236f423986b31dc625d40b0807ca8f70f841ef947aa9031ed441e547f9b5a2b9aa3ec3ef07da51ee99892e2a8f30dfc4938f64a8ef0fb4971547587ce48148ef547180260054043546b8d2a51c4a355473a8de2c7aa38d45309864cc480c87b5266551be5ad93f91661345e9a680151a2d51b645c84fea8d71a54a29933120321ed4a318d7aa8d31ed4a33c3ed10794ce62e68b8526721a548ae85c4a8cb0fbc4e154638d2a06040be945d0c455186949931aa8bf2b145858dad15bd51762618e12a8b706b436f545986a210c2a2bca5d00dd515657786990aed495e02e805f24ad2bbe3d3883a952b13ec54a4a239652288c57754538d2a20eaa28c3e10d3621029cacb3b272a2c144778af0a3471a6c8d1544f819e00e22aec55d1dc529f63c787d514fa2e42110c22116c124ee49d903ca89b09c4852544b857e073410d5449825601c2a23c3b306fa4bc2a22c5c308f6) (q (ReplayFast.packedGroup 6 0x222e2bf8b308af7004400a91152936017428d9040813b02742bd94a3295a42422bdcb5b16c6036404e8b4d111621b440d94ab013a2d3484880d90af5222e5ad8b63013a4afc06c857b26262d9404e8af50c6e222c7ce878b1ab632ac9694f9d95ca2abc9bd838506663e72989c0d90bde4cb45f9488b813a18dc57a92bf1e76222c5af878b1ab627c44f989eb13ea289452f8a8b163e2aa4a07896d13a630344cf855f0e3e02ac41685a315061ae414584512839222e2f585c50b86511406e847f08f60f64989457b96ca222c99692910af54cb62fb8049227a450426c457b8c6e50845988aa9253a15ec688528b92c23da24f4c33d13d11f663ec8f68813b02745a64eb3865e30a26c3c0b51b0d027675994a126b252ac2e285c30c3a186404e91b102f6111c2a1941f00ba4ffc27f4eb3a9423acc9c6928a9d673acc5b14f5f9bea3be2759d4a126b22d9431b93c713d63034492932d1d66187457a8785021e3d7c9b454a1a9462d349ac94a5294152c63c28d10a94b0364430881b0bd6187430c9451219a172c06e91b11c5e0f644bc85470a761fcaa50c0d926b2187430c94a10c6e396aa50d4a11cb637640878af510c23b441c28d5b05e627ac218892507560d92a50c8611cb62d9457a810f1da20e146ad82f313d6332c49283651b860eac56f8be526214d665a694a110c21894a52880b101a2fcc2e185c5224611ec096851b09fe19640ab815315ea3b4471a9359295f2e0ca4ed4a7162d4d66a578a49293a29249e38fc126b227aaa57c5c501b603749ff941ea94b52843128af510c25292a53cfcf15695286a5094a701b2206c57a8ed1295b0d5c98b54a7a94e52ae2f79316a9533f3c54e54a78c4a2bd4a52cb65224a2d8aa50c0d92942528e1a992bea94351fc17992bea93b2acc7c08b14a5172bdc5b68b6f251645c4586547fa8fe05640a98432a8ff1964a35c51f0ff951966f88104a8c72c7ca2ec72315894e5e06d900ea62f2c2c57a8b65169a2aa41d98f80a5833b4457b426b9f7a166a06cc0d9100603644028b5b01b220141354beb86620cfc54d481792f200440a744c38dca11de7978c9084d711dc06c939704d6205c5f58751098617ac2e1915d10a64b0496f8b5ea5834c5c57f4beba582036240bc26b272e11dc40b8b6301b21d445af8ac515be2cc42bf878716ba492c96f481796c611dc135939701b21c745af8af5163e2b7c598846f070a15fc6a38b5d24962c2c197850d1c462144973883b0f7e0fc40bb91db0bea2aa405f849c84d74e5c06c84771eea09ac5f588511076205c9b29464902f2874a2a947e8dfb0fbc1f68b5f163e2cc4237857f1a8e2d743de86fc84d7036413584c30bd6036c06e85c308fe11ec8ae8979283e205c1f688b084d703641358bf3102a20fc897912d07de35ea5f5cbeb16c61d445128a5f16be2a2c57a8ac5169a2cc49498b0b26360e142e7857f067627c44fb89611e02327444680a51dc339d477083af1ea92fae38e8b630a1b3a0c5128a5f16be2a2c57a8b1f16624a4c585931b0afe11bc4f8896d12a632744b08d1d0a1a16d43738beaa72f0364a2e875108ee1c749cb8c3b251a4a9ca318b630eef2bd45128a5f16be2a2c58f8b65166250842bf846f0ba208943bb5463a30e4eb405847778ba2189478f8d5b050227c44f5896d12a6303468e850d0eee20b29cbc0d928ba1d4423b9397101e2fcaa2ec47721212f5657a8b1f15be2d9459894210afe0f0c2e8846f15be2a2c52f8a25271227fc1128bd4a8a3187430c90cd26094d365af8b1f16ca2cc42bf85d108de3eae6b582250cf63eaa4c6d2a70c3a4eb4058934d00e62632a16c25d16c950865af878b16c94dfe03a937ea803218c215535595fe2e0c5ab8ab3162a4d547c0427b84f62aca9cbcb6311162d92848d09116c94d4e17b8430a5bf4b7c57a52d3a7122d92135c0d917e62054135494f929e1c02960cbf3102a20fc135883b28c644b41648d7a97ab32744d88bd50b6a0c4c3834fab8f162bd45458a5f144a2c2c9ab837f1ada4f243bf877d13fe27f432089b1124e225c3838fab06c54a9e27986450c31492e429883f10760f7c1f087bd26293dd64298cc691173a0c58f8b5f169a4a4c94e8ed7166111de23b80d90e7e2d6a379c33f182511de06c873f0de6329c5b280d90e7e2d8c06c874b1eea30ec39f874d144a297c58f8a8b15ea2b14598857f0ba20e144458aa90fda2c2c9ab833b1ed225b44838961217e0c1476e86e708ed1fb63f6867c9117222c11751d192fa268a33ec85f0e961d340418355035e17d408586e1212e060433e47ed86921d2c3a68083035e17d4085810d0fda03343248028a327072401d512596164a748b84bf397e617127bac0d90e7e1bcc6538f749d674d4c3ca932c8de7036439f8eb30de63dd63a692be9d67036439f86f30e961c7461d8ba1a5322d945d08b309c77006406f4c3b8bce317c5f9c5c3219a04b25d0d2a70afe3cba3f0d2a516c91bce06c884f10761ed4998946b107e1cfca4494210de51bf6960924b25a51bce39f878525321d343a5871d16622d6c2bf88d7100226cc48c8c91280117f614c829d085d09ae41d826b107d16466649451187513462b9864517e509be79791c284d7475489240d984da2de406c8b7303633bbc95b412d8c324744311412183be0a7a06ccb61100e) (ReplayFast.packedGroup 6 0x4e5a972c69725c946ee1f691baa4b3061492c50778b0241da731c7b720ae31dc41d869f1cc54e6e3db885110761a3c41e81851cc744cc8844c478a6e311a2aec5cf0ab904f6731813c8dab219436a537b8fa209728c8c12b23211bfe01986fe94e700d453949dd865e277284cc6792131009e41380269daf176c76b4c9f88e6327a33ec67d0df93ade19d8eb6a5530f4c95452d182f64b429bac07326e946ee3e191baa4b301cc92c519990ca46628b5c86122d53f9688c8fe49cb31a7472c4a758c7229d20f9c6e903e549e63729278a06b177481a51598c4e45628e9c69523a5465e4329196812f161404b53598ba24fe29a6c7bf28ad4c4e348948c89cb1ba4272530f82464e6a96fd30f215547fe34891fea4eb0d1493a504f8baa413a8b3c57522cd3bf61088efca4970d84a174f858d0a3e128dec077237941ae222906aa31f18dc889cead1ab519a61a89112833715fc67a86b10d7219a40cd4777892a45743bb517d8cd2064435941f38f1e07cc38151698f1a2e423bbc09d15fa027430187770eae2e145198a6b16d62d5459c8b7f286215fc7c1863713e227ac4fa86f312da3b7c492899f08763c5c2ce86e910fe21f400480ad11f6232c4a2845300ae142c9d186b902be046272ecb85146629ac5b58b5516722c4c5c084cb0afe0df41d98ef913fe27f45018c9d12c2249c4cf8f110dce1ba497d8a7f02ce3cfc72e51618cce37828aec09d1ddd454604e8b8516aa036459c8b7f170215fc31b87a70de6112c5b086f70eda41a416088448eef1ddc5aa50419d5a4f1a3bbcb6b16722dfc5b9857f0eee3e0a04ec80301393b1e1d98d6d1d8e4bb27efc5c522fa172a570d3a915c13e6e2f585c51f36170a7d5c7fd1c8215da7cecc370609319e56e8c6715350276402809c9f2b20ec41f93310f6a4b4a793cf270e461c7c5654f27964a1c8455e4dad84c234026a3cb171706529c5ac4d0ba126094a66ed38d155630e66ad8c8119ed190e61c85110c852e3e0558333171d2fd63c583c3105a27f449389ff070a27e4320863f17e933262fb918e987717d45ea4b9587660dfc49c89ff080a2e544164bf58efe225c46288f319912f561ab881a974b0ecc61d4a9d95a642dc54e4599920e254c2cc8308931b11bc2bf8907193a258418493f90b6a1b9c37480a502de2fd248ac46f0afe4f1c37989f108a211344b68c9d1e4d1dde3728eac8de7363c9e3457ba5ce211224ec153030d027604e8b62882b217c2ba8ba510350fd642f85f110361bcc2bd409d813a036424e83f50bce10543bb886310360d4c8484777813a0fd420a849d15ea2d6c6858b0a882b179c2e28e5510a245721fac49d013a03641fa886316b62d7c57a8415163e1c7c48a8f75251a1ddc4c6942c922b2cc458f846f16be1c7c2bf8bd51a8e492c5ae441590c617c420a881b16ca0d4c12e46fd90c617d41aa881a882b218c2f8881b06aa0d4c0258e2319ba52341ef8f95082a13542b4801509250fd624e809d16b62d7c598857f122a17342f88b1f0e3e11bc1fa8adf0dfa21447d58b6487eb17d45548b0b261a0cdc1fa491596b62bd4585849d013a24544288d0b96ca50849ab8275905a4f244fe8625124e09d2664c9131b8625841b18167142a07dc8c5491595ea2c2c1bf849d16be2d6c04e80d910360cb4664830d069a24544f38ac51c4608bc1d589071fbd33261968b0b15be4b7c986835715522f1c4898fde8dfb12749a6809d1c461bf441d4c3b86fe27a25fcc3371a1524561a690908acb11942a884ce893b027442f8565065a24541a4916b06aa30ec57a8adf16622aa458f80bf070a127248ac565013a217c06c89150bce171461d8575174b1bcc37086d902a605d4042491595ea159448a8385069a0c345128a5f15162c2c4f38b31158a15fc117890311b24a646538b6526ae27a248acaf516b602742b2832d01b2289452f8a8b16162b7c59883ad0afe0fd45d283570de62b1458f8dad08de244c48a8f692532329c5b24ba5865a2cc42bf83f51552174c05f8bc7122e25f42da846f0af62c7a1fac5f10bea2c7c1fa8aa88de7217c2ba8cc10db2040c8b4457b90be15d437086d902a6021403a8bf90ff9159657a809d01b2217c40d857b199217d42f8804d0d521b545ad83850b9a1f445128a5f19b22aa458f8b65158a15fc2378723008208bc379833f193e2424481844d093a255446c80b90aca1ba45d246d585e6094c12a81c923ca1b542194cc990be388c9988cc9291115ee04e8f9d01b2217c40d85f50af60e145128a5f15162c2c5548b65076627a22bdc85f1c46329c5ed933107da0fbc2bd4f9d813a036442f881b0bea17c43548b5b1616336456f8aa9163e0eb419b857f07eb02fc23783f49dc30cbc1998a9e813b02747bc4ceb920634f2286c38519d5027657a809d0a1a0e1477089eb28293b86429883f075620ec49289ad021e188c2a3948a8a1b14347bc4bf393ee22348ad450d8a1a0274820916117e617bc8a8450d969a2d6c82080d90c6e4f1c4f889f712da32744468f9d0ffe2c2c5128a5f16be2a2c57a8b311f9e173c5548f170a1a2b1419d8ee08a1b2d7c996850d0e3e2c7a7cec6371f3a4f1a969c5eb1af605f40c08e130c45410604e8bdb0f6a329c94c884f266220fc7bc857b02fa06041f086230c3a146ca4d8447181651847cec9f112c2))) (q (ReplayFast.packedGroup 6 0x16461ef8589909e5202268c5f700921d4453486a5030605e464644b39bea2c42227c59306090a0600880150026264a0cdcf79033607e64028af483372014445918f169905be3a687f480c716242388d28807f027406c8b6b033605bc0fc806316f22bf43018b610dca201c5bf8b73167215fc5498a330b222e0497f8bf515ce0a041c2844f01ce180c2bf8a9314662fd457383450f1629ac2688b270ba21c7c112803f13e21bbc978403f8ba211bc4a989b1131a1c1c0e881e70dee0944225803f0965134685581af068a17cc02486db1c6a33142b480d1013225e48da9366889f15fc3128f1f10420bb40ef89f10dee19a44b6844b178a2c9a140d2ff15fa2ce45588c39254e189485593ad0c3a414c79c87cd1dca4b8a031cb610dca2dcc2cf8b8110ca2bf44038b7f070a29ac5498a331672018c4818907181a27c49789043265640bc1d583c3004e2a1431f8ae7159a2ecc1a282f3050210ac673843102a20182031cb610dca2dcc2cf8b8110ca2bf44038b7f070a1ba43738b390afe29ac5498a3300c60ec455881af26122c9c268846f0ba242fc64f844f21561b7c30e845b0aa2043c37b81d111c60c2499580a510ee2a144d692f1124e26342cc89fd0df62e72471c9f113d624946e1898c889f189478f859d1e2e0a045d4406392d225b449289f100c507e604e8b61100e02740b7819b167215fc5b58b7f11b220044b089eb120624b40fc92d50b22113a46bc2ed03be19a22c8c85928aa51dc41f41f9813a2ce42bf8801125a236448189eb12c2066c5b581f90b3e113e0318b80876302ac60a91050611018e4ff8afd070a29ac5498a330c064cac817904325e218fc7338a85078e0a3c14388c700c507e604e8afd167215fc4b089ff11b227ac5b58a6b152628cc5b981f907622e021dfc29d0ded0ec6817903d20861dec3bc8e6683f3066c0b78865013a2bf459c857f11ae26cc46c890313d60e145b581f915ce43d455883b10c4a20821d8c1af10ca07e45738b39077e1b7c59385910a821fac23794770862470c1a88acc82df3ae40b7427593fa35b20b7c09d16d605bc3728b610dd21b9c57e8b7f1626066c59c857f01b20ec49d2827516f21dfc22780ad0c82430c4f8896d120e168488283828cff1164030444f96f22dfc1be8a6b152628cc2278b810f1635b43be89ff120e1dda227cb7316fe0df45358a330c06113c31f8ced13e227ac4838913124a19fc47b88e32746451c0878ae723fe515453687bf25c519fe46e867f10f5238e46488f702ce4e8a227cb7316fe0df45358a931466180c3bb8881112e240c48388cb11e621d45d1892513e24e8c04588ef021e059c312914728aa42ac57389b914da47fc7c84275813a2dac0b786e516e61ba43738b7f15fa2c4c1be819b14d62a4c519859f04ea2e04a238907089e18fc3208776889f0ecc9e48f6b1f810ec604e8b6b0dca2dcc37486e715fa066c3548b390afe29ac5498a330c06113c5bc83b1015a190467790c287631ba437386e50efe0df4471863f0eee0ec448183b31951238e1be857f19da27c44f5896d193a249478b887b119223dc9d18167023205ac2d943b186fa15fc3bb8881112e240c48388cb11e621d44928c9913e24e8c0b38f3f19f20ec2227c09d15fa066c59c857f16d629ac5498a330b3e2e0464f944712da241c13a844f015a19042ce444f86fa1ddc31f93c91e2e45c43d0867b089d09d604e8afd0336167c5c083b305023c7c8e48275254e18748fd878500c24ffc987876c8eef225c44d887511ba19fe052830506120cec0eb459f90aa2bba0b7c09d15fa2dfc589837d167215fc5498a330c06236440089eb120624b447790c302de14542cb830506120cec14788811136232c46e943903ad07e6a3e883e82df027457e8b7f167215fc4c3897711ae26cc400892d11b227ac4b0837d03361aa45b58a6b152628cc30188ef218614540b787d10eea1dfc96a8bb31102225c44d88b3119623cc4a1944703f20ec4239853719f21c240b3936903824e8a0fcc57f130e25dc67881f8876323bc28a867f02d60ace1d892ec83f315fc4c38977100224b446c89691a523b8c238816708a64bb42cf83b1075a3d320b7c09d15fa0df459c857f12c2066c5b5816f17020ecc97892ea82df2de41be857f11b227ac47785150c4a430c4818f1b1562261c4bb88d71366200449689350d5229ac5498a330c06209c1df8b2708de4d642da816f016a0acc391867f00d214dc38481e703f20a3c1c390fd06060eac9dd8ae683f32ecc440805911a2238c46589c7033a059c3c08cfd26d209840fc467f8cfe263c4ca8bb311060ebc1c342b3930e25dc23785b502de235c4d98bff08ee1c1415990b4877f15d42f992a08337027457e8b6b167203643018b8522ba2d843bb83fd100e2d845aa8a6b152628cc5bf8637070a1ba4373857f104230e44f889eb13ea25b464e8925133e44049fc8f17089621d443d88770dee233c49f88c903a2066c2858a7308a616d44c6855302ce0efc4d64777813a2dac8ae86e516e62e145aa8afd14d62a4c5198b390c061ddc5898e5d164e396c413881d0c6e454448a8b78a7f302b431c859c9cdf1e2c73753a9815a16728aec09d16aa2ce42bf8afd231e02748ae8b7e931b17444c64f558ffe3d524f4c38f13d122963ce88a4a11b1dfc8465397802e) (q (ReplayFast.packedGroup 6 0xed401f83d106920c8c192933500ba017c9f19285207e49bc3a68ba9144d28c64029349100a00fc4018a31100a200c5a68ec316ca2d6c5af86670c6e1e2c6888a2514be397a737d0d11bc1326e2bf8c9a95a313ec568925127164cbc89e4e5d857e0932704c71f1fed365e76c89791b2e29ea703cac104f937d61c78e8e88e311c48af4dd382460de237fc32f0dfe2c926e6c69b1aa30fac41f43b5900a0ed20cac639032a1aca29ac5cf206a14d477143b590060ed2677c3eb19b928c65188af719ba4c545eacbd502563f8266ec12927b6337257bc3e915ed3376039869b24ae32f627d814897ab1efc13b934d179f13ec3b94a318d32407427c87bd179d0ed672d8a31076a2d345b2863716b62c2c94e94211aa233b21daca31076a515450e43b5807e2cc45858b4d252615fc2e78ced13e227d44b68c9d133e3f3c2ce8f1722fa02841da8adf13ce0f9c19290f9016a32f41638ee30cb640421dacc9d169a2c2c5458a5f144a2d6c4b086e92532331466e865b17aa0ed47aa4cdd977a4644a384cc58f7e3cca65ec9790d362ef2654ce2b158244dc04f4bff864a44d41954bd5865e244c64e8fd71f320c5c9c885ae81270ee41978b251c2e0c5c4168c4d0126394a5cac82b0f0a2972592c3b9065e4a2a518cb3110062c94518902716ca2f545ff4a31964a200c01f8ca90d4a28c4715817f030606147278379158218841d4805d02aa027c5ca4ca990062c9401f8bbd16ca4c546be8bd516762ffe5b6929f27d62dd25eacb5b16164a749498b5d166637820dac1b502a246a25dec07302521874311851b1c9e226432c837702ae46445cacb6f09fe006c13e4b6f89f609e40364b33995633b2592c03f08ba213c998934f109e117441f8af7a5920fac96c4a718bea425a48ac857122a4cc46cf94772901245642b947b107d192e12a82510572086a308c61114e2192a3a3c8610fe5165e4b6859c83370fb42c4403f8c0600fc32d8079167228cc5498b6b15fa15fc0cd86870d061a149718b8104421d1c48a86e516c22dcc4038b7f070a28a45bc878b17ea09744158ae705ce3ce41a289ff13fa081405a824d120e32744f685b303a24cac2cb83089453219417587ab0fe92456342822116722dac3428b810d0e1a0c971857f0cb624547378b78922b15fc4c3897726b22c9c43282eb1b991d1e03c803f03361a1457e8b390afe2dac32d87470dce1ba45b0880717022c4c1d9837d14d62a4c5198b7f22e23be428a864113fe27f44838927070e1dda3a3cb811ebe2c4a0cdc079167200fc5c2819b16c22d542bf8afd1466196c4038b7f0c6e4cac7c4891513e11bce5aa8afd0de62dfa0cdc07916aa2ce42bf8afd231e3a2c0cd46c3869649220cdc07916c10336899905480f300fc0cd807903f21a1434186870cb628a43a388031df61b0c06688050dab1ffc5988b5f25ee2c7a066c0cd100a01345b18b31163e2aa41c2935912ee318c11786d515891b0e43185f10d862a044028a8fa6f62d7a540c3531ba528a640186850d061a1c32d8a8114522a3c8858b6f161a2db415093b522e220bc31f864113fa249c1c392b9113e23ec50a4a818cb61a145408efb100a4d5c5988b1f105e2bbe5fe93589503196c34286830d0e2a0477d8b1113fe27f448389ed124e201437486e716c64d5c5858a8b14be28946ad8385205e0e1c31f8776950317c442f874b10362a04402832d16c62c2c5458a5f144a2e945ca89e712261bfe37f8c4a950329b4918407980f21d1e4028b5a8e8b1d345ea407983f2200c03c473f8be22ef203cc03f033601e472d46c3819a1d2c54040798d0e1a0c342865b00f2218c39f86c315de1d1457b8b310e8e4be257bc57f15ee174497a8e6f16491d1666a874528592bbe57787470ea22cc4a098af68d87218c32d86fd15de0d4c40d85cd0d8617c40268af713b60b9c2188c6904a52bde2bf8d2908de4a3c7378b2a95df0e1412e8f05186e4ca239fc079019a263c2bf89a312fa4d64577873f0e962c7a577ca810afe504c4d1897d100a51ca540c5f10aea2fa44cac04b2129033643186fd035e0d542fa85990e9a020c84b810d021603344bc802905d60f6483346d58e9a12ce1a986d517d101e603c8a81167a286c52a8b05167645c41d9837d0c7e190477c89ff13fa241c4b089270b0a160c2c9838706c60c2444d81bd10f501e62bf89a3130e25f44fe935900f2265453684b31df529b642f874b0aea32f24cacb031df22caa4c6cb0b1e362aa20b7c2e902dd066e01f819b100626345998b4f0b9e2bdc3ff865b271a2db45368995258233747c48d5b09a227c4590896d193a440424b85ae932b1a6434d8853132a442a536cb6d169e1bcc57b498d900607e44c68a6d1952196c5778b3d166e2cec3c58d51270d2bbe4c68ed10cb62bbc2688bfe995332a43a58ba91da132a6401865b17ff20147418b63252651cc5e2c3851c0e2082577c80515dd2ea6430835305e6390c35281851c112bbe5b1929318722aa2536c1f9131a200c4028b6316ca4a4c89249b9900a4c5a4c6c6990d362634429888b132b0f7c41e87bf100a4a624c6c65b03f226344c7c805166126367bc8f290de71ffc2e78637278e1bcc7c489f1004a24564b68c9d14e616ba471c77f14c9222e00880150026201404346ef90062db22cfc3df225116661aa85f71e55) (ReplayFast.packedGroup 6 0x4aec26a8f27036a4c9a26ac0d5069e3a3474b42ab900620141da8093013a1a5c349865b069a0aac102832309aa0c9c06a8d4726aa2d44a3044d5a2660aae1fb93bc85130ba41028252836b3b44a54409385120ed40da8803100a26ec049865b16ca0aac5b18b4d14b632ac75b42ab8d2e1a4c32d82aa812726ec4018805076a13542f581b5051244e42e189fb16c62d3423280e716ca3adc4f889b101262c3456a8abb161e07c462a4093a53216940494b5193d630348aa8de116a22ab47e78b0e9d6f18dc8ab4e8fa86a0dda737c4fb27ee1eac7f344d5836a0a241da8803100a26ec5b18e6f169a2d9485a85ef09a939be772865b0d261a5c5b282ab96c643f415549bb900a06d41da8e8f161620144018b63229a2d3240bc7fd0fe60af417a44d5836a3c8c7bb8fcf15562a8454c8aad0e463ada155cb0915ba42ec56141b585120ed44dd82ab16b213544018e6f1706419ca4e86930d2e06d226ac2ab16b20ed414489bb10064094a5742ab900a0ed414489bb0bd60aac4018e6f20ce1a4c34b81b509aa441472d41b58bd60d5c024881705d206d48568c8d021a0afc0678ecd0051419e40185eb20ce448c2e185c506ae2ef423d80cf12f2294417481ff2159441694c8b0b089e3dda155c3b505121d344dd85eb100a200c737902509aa44e432d86930d2e2d8c1559104a27335f489185c5177a25e2812c8030bd60d5c02490251afa448c5de8816a04b012434986971afa205a737c5eb069a3b1c81290352246377606e8978948b294406f8ddc85573ddc6508a03148a267c15549bb93763bea543d3050c450aae31b86b10d6615440cc82ab126526ee54388050512200c1da89bb1cde17bc85ad2991cb62b7c585844f871e0ee41978c2913da318c4c3844f1041024e4f58c0d13e2244c5128a5f1516024c56f4e6f9cde13524ddc803076a3b9432d86930d2e42d487e8d7d137543f631b90fd220b35f44eb50fd99da27ac6068ca11afa29ea85acd7d13853b966be8ee4950f0ed44018a87100a39bc5a650259d8e0d3461185cb1fbe0c94100862307ca31a409592e09d8f0d3481a8ec721693b968138bbd1af53b1e1a69035220939be585914d16c52a1e1a68cbb1dc9296e95793dd105d29164fe89ed0bba40945594a2383a2093a4fdc5c30b8a3b0c23f913893ab176c2ee8aa09373170c2e290cd1cdd13565108a5b150e2c245ab8add154e0ee44f442fb89ae135428e82fa85130a244fd82a3900a4afa144c9fb051226e466a880310d90a264028b651006180c1da89fb013a196c8ae8289100a2d3469889fd13da288c2ed82a2851321b42f78357100a206c5a6928d0e3a1d5c1448b6485472d6ca108b5f15522c2c58f93890332157c4ea428996162d6c5af8af5148a27fc4fe8a05120e244c4d88927111a0ecc3c5837d1d8e0d8c56f8cfd228e43f46f3832f032e024414482a2a2bb27ec8ae9091900a42428aec803076a27ec04e86970d260d344029315284e4a328a8ced924313c9e7688aec96433c9c5b48ac70e4a2c827afd295256618dc7af5139946a44d631191650c39419e2e291231b06419a4fdc9fb2253200c892c8052519404e80985caa20b1a4c34b85bd1db2308a85ac6930d2e4cfa81ac3e322713e469858d129ed7077c37b4f5f9a724ab45904f4d83e235e2761c5c30b8a111c737ca350c45378e1f183e5262927ee6f188051ef220741da89fb0bd640d473780871d8642d481a85c52246419c06989791dd746fc7d28ad1853a07924fdcde3100a3de440e83b51dd62b444fd8087102642d41da91bf1e9a079444c94509e9b09e47a18d930eda0c8c27c82c90f9927ee1da88051ef23bac5688de3103a2d3431b9381025630d4409845f1ebe2d947a6865b1ed634c41c789fa9e9b0ed40958c3528a2172c9328f909dd720147bc881d076a39bc7758f4ca1a3170c86686189cdf20145688f789bc73de440e886d100a0ed473785eb19aa378c1a68ad1206a294483390b58d261a5c009913327e5419e2e29123177a037a81ad381025630d481a86972266004281ac12b186a17145e48bbd1f23393c7d289789ed7354c6984e6f9ef2201440e83b51cde01345688f6b1f22204c4078279002e46fc6c9876d232613e43e68ff7857a094a7c8ceeb07693dae0438f4d270204ac61a8813101e3d7c325802b23ca42927afc0db1eab0f8c1f28ed9064d2b4640e8ad09e9b021c9c0812b186a117c2e185c70d2e44cc4bc4e6f9ef2207440283b50bde2b447378eeb84f2364c3b684f9219a1f3416493f30b8532ee06a8cba9cdf39bc0434ee58bde3cec74b83e325c93b0e1da8ad11d8609e48df8d930eda079427c943f0f993b0e2f580871f364b941f193809d1f3cec06a834f1d2e1a4c775900e9d1b31a41934e6f819e04ac2e38c3508bd0546218842b02a206ca1dac3b5131d221e443882c844f089c4104a319f7a33d21dac3b514622184402803f1cde16449988dcd262939be4028b5b076a28c440188051cde3a345a64e6f900a2d3401f83b507a20d2419280b51d1e20142e78b5d16ca199c7374e8f900a2d341da8a31100a200c7478b5b1d1b2d8c31b8861144a297c5b28e8d0cce0bcc3a68e5f29621fd2746c6370b9e15fc5128a5f15162b7c5b28ac50cce0cc464f8e5f1d3a34446dd8aa90f42229c2cc9473241625fc48c8e8c9d1f)))) (q (q (ReplayFast.packedGroup 6 0x1cc03b82c321260de41b8824f0246106a769cb3b171e2aca766c2bb0ff505be7f1816e9d872cf45758d211569342e61d8d0b1e3e34c61778e409a171b7c927861c99bb2f24139826921ce01ba4ebc9d71386276c9188a7b216e24ca65ec2bd056e1db2171c2e328512f3e43186fd06aa06bc2fa909717171d4c124843096ef0d4c9b84a7186aa06bc53846d59a622cc44ff857f12c21b545ad4b51869a308c6348324964315fc56c4ac98c8a3c7c8f89337148b3c7ca268ddf135527ee5e490ab288527265e493ad200226ac0098fa5053a46fa4ddc4fb21564d0c78f49ab810e13ec855864508c61dac4f19491091d26a61a790529327406c20347cda66e4a322bec32f044d0ed6194812920964f6c036432980e601d465e409382520f945608f1f0651002e1da800b0d2a02747698803012605444278f95267a20fa0d9c3d7107d024e34a88031fca06cc4059453107e0fa41f38bdd01264b4a155cbd5251906ce03a8bcd07d63374a47415180ea2ef2049c547150d002e1da8093001602743498697100a06cc2f5815117d24afa0dac2eb0fe90546402865b29464c540a88b65169a4e144fe89ed1cb618dc9be41518bd613541ec83250646170410282b900960bec4048150836720141da800b013a1a5c349809303664afc430835317d20bcc3a685ef0fea013468541b3900a200c1da800b013a1a5c349865b0126528c98a8b4d251a06d40d981e58bb62c7a0dac3d914260c8c9b182bf058e2f3a0d9cb4d16c618dc9be89eb13ea30344cf93850d623bc45be407b81560c22005c093076a06d44dd88030556002c2f5807b0d261a5c402928d10c216643a5804b03662914009827307a60bac1b8839916a21fd20d9c6970d260064095801122423a3c2e08ecc80f70ed400585eb10060aac0da809313f61664892400b8556200c4dd81b501260ed4041800b0cb61a4c34b87cd10c220145b181e5042e01ec00c93f707a60bac2be82cb0fea203c40892a9086247c41cd836d036613bc01481090c421704943457d8f0a0b0c1b8837b0af901ee22f899300f507963e6801307a60bac1398371073207949588a6303ce1fd438e929b16c9264e430812b00223a3c1e982eb07360de416187f5101e20442e38431019e06ca2bed41716c901ee4d5899300f626a42be89c90e463d323e6cb2116ee4fa44ff8a031362267c97e92b31ebe4212005c803137606d404983b528a2226440281e50016005c3e683d507a608640e7836f0c463f7c86680df0bde170a3e6c00b00360aac40289bb036a200c5b180930f9a21841da94510a0a048c982865908ca117c2a5853d0a0614943f9871d16b62d9456f8ac917160e5c1ca83cb079239765128a5f15162ed2005c803076a06d4a2888990556024c72e83d507a635ec13e800b0a9e22e42428a86801704ac00590a49cbb0aac40289bb036a200c5b180930f9a21841da94511132412c55d85050a9e048c982865908ca121400a82eb28d61c7440892a906f62b245ad4b8b96ca3e445ae4ac9a5322d94a0a8adf13e226c43828d1303e22b223e6c803055644922a7c03d0072172a155c803036a024c1da82ab0bd62e2c2cc87cd0d261a5c737854f273e29423e6c5c522463b0c51a87cd0a0a005c1ea80de97170ed415588031376024c5c586930d2e201498a83d304ee4f0499a4d8b89f64e2a5c5c5eb0b86171423f847b0f9a09e494088051dd64c525a8c1e514c51f36a0f809927020f4c8c842ab900626ec0da8093076a20143e682ab0d261a5c737854f273e021a2a7c6970d264e041e9801085570ed4a2888990a9e0aac00d8279204e079422f81cf260a08640058e8e85570ed415584f3150e4f3401e47cd9006201404983b516a2200c3e642ab876a0aaca2849bb876a024c4018353036a20144dd86930d2e2e2c79385eb0ea23cac32a931507a60b9c7728e5d04e607fc6c54e5d948a04ac560837903c63972772c0490cd2094c01581c91dc93c9e1a9928d17d20bcc3a685ef009a094c12a8c691db20afc0ff8ee5a3ca0dc25c5c3b513762014049880316a31a5c349931517160f4c9f949bb900a0ed4049880306a606d4772945113762d42772c805076a024c4018353036a17ac3a891231e5617149968a350a0a0f54587c3d3262926ee1da809310060d4c0da9451161e1f364028093137609e46c993450eda13e41e987cc9d9b027c1cd80b29d8f2ba45598e8d866634f25c5d31507a609dc9c08bab010d2d469468b0f90c20bcc3a6947e957701d4039812900da052413e851b283126ee1da913d01264944043854fa70204ac1ea83d3186a35ea155c6590246188c7ef84fb007106d604983d110060ed41a48c7f01ba0c8c74b8805036a1a4c9de909305720afc79982aa836b06d404983d1100620141a483b51d2e31fc06e8abb16c60c8c4dd92990a0a37640f3928d10c210c421682eb06f647c476c941509d6159c4f889b116b62c3c2df854f0f0a518c3814b0f9036170c38e8b8a957717ac7cd91231162004a4ddd33509e6364c81f42ab86f237642188861251906d61da8093069231fc06e83d114260c8c763903521d63b6480f84f5090a188c30c81231006196428f85210a9e278c32a886105e61d343fe40938126027432d81b5100a0aaca308e5a855727ac6068a3b16c906d640183b50126027434b86930556) (q (ReplayFast.packedGroup 6 0x48f45304281891a29843dd9376841b1c4c10681cd27ce479a123c71b14c207349f3416f96622d9494e8f56813b1c5c84987108127151c2a1871080f31c4c2a587168017002c03c88510d0a388c04e83e907d620140b79331012505be03c88051006002c342885110760274711936515ed024e96492d880f3002c04980790d020272049c8051006002c04986810bce39542e282e302de218c123912322d650ec4bc83d30501091e34085c505c6434486686451e3e47c48e2837107a20f4c4dc8d7b035e14f4370416f8016024c34085e70b8a2014123816f0e9610520b7c09300161a04402880302de4a3499b900882df1a040b742e38252060428242478126002c3408e550bce1714402880321a2433478f8623238a04a412389b905c6190c55a88b085c7188c094928d287a26a2123c00b01261a0472a90cd0c4604a42f390d11e3e4714324862508ca171440288031e760214123885f156a1b8494c85510ada35ec10583e31fca0dc41bd82e31fca20844f889b125322d6c3f0870085c72ca45b68b8306d62b3c55980410bbe253a123c00b01261a0472a90cd0c4604a44028803048e2f743b5928c848f200c340880502df26a49464093900a002c049886302de091c32d86830d0e0d642f88adf262a0b8c4ca881125520dec8f886450dc606bc54b4359900a2c3c402835909664c546be83f486b3218c56f9315179e2cc45548d2106f60dc45bb827707e9091e049800b10c6201440182470be245aca1d828107aa0f4c98a85690db21f3478f4281a3e21414825838d06e204a4091865508f1091e049816f100a002c123808306b219f41fa9027071a35f41ea828087eb3f945d0438d921e4cd21acc8050126200c005928d15920d641ea89fa848f024c4028803001612cc12383d5251a0d6656489c8848f002c0498803100a12cc1a985050246091c8f8806105da5002123c90f251905be005886307a20d2463f8323048e05bc3418687277905be1a483d10016218c4dd816f035e17cca1d91f10859091e15f82b906f210c40d7905282df0d241e8800b10c6201428289bb1be21bf40d785f50fda2e2c086409380160e3442f80930d061a1c247816f0be21d2c2ba881b212a28dc123835902061cfca418f1e82df123c00580930cb60e34402816f1e9a3f945b28d7d1f3505be247800b01261a1c341838d10be200c321804d13ae05bc3a6880307e9123e00580930d060e3442f848f0be21d2c2ba881b24064252247c00b01261a0c343820b0cb60e344028f4d1afa20147f2929916622c7c5ad87e125b5082e30989aa81270e34402800b0daa082c049848f11633f949638b64891f024c0058805071a082c36a8643009a396c45883ab07162914312848e948b190c3a6885f0c3a04a492783f924fe1b74174917e9163190c3a6885f1006141409483f513ae15b468543f585d23b943fa4093801620141c6820b0daa024c1fa83ab1ef222c4312848f16c922c62b6885f0c32461c2a387f2891f434c3f090d687eb002c1c688050416024c52280771e4e123c19286d507ea1412247c85f102239021fac0b520a60d3c19181e7162d082e3a583f48127200c402800b01264c541f1904b0a0a0e3442f848f116226ec927905310261b8436e832b0ae618541058463089200ea458ca45100a1b540058093262a0f8c1a788b1201e0c8c05a81e7100a2c5e58f8fe525322cc45ad857f0ba2395a522c00b01260e3442f88050e9a184c32183f5135615b4522812b249e414c36f8c230c8a3c7c100846305de52443fd4a458c3a188c78f82ef199526ee2829053064926ae4bc8b508dab0e3440288030016409c80482711afa1db43c28b6316ca4c5409483b50c3a0ddc1d5862521b1190e42f874d1875185e3c290d6871b2014401800b0daa0e349464613869a40d21c6c8050d0e1a0c98a89ab04ee0e341bc86130c2e190a36ac803100a4a34402880300161b541c689a9921e1414825812323da26ec20d91bf010d243e02f864520011b5600588050daa378c9d693371e3d1b5600580930daa14146f8890f1e860cac4d48322921f17c43a8834d2622206c19293ad0da6332482946d590062014005890f0cb61a0c3438b65262a1b5494689ab87c63ccc13b909319120cac191834f1455243e4018805251a002c4018805148a31b41c6904b126626ac4e48ddf14ba2c5c849890e98db0e3482589331356272413c8a5d1e3e2c5c8499382948b002c4018805012627243248f1f04e22c5c6f18a452096106c4dd931e962f392478f4ab5a4de1dba4cac8630be22a0437e899485c715bc36391f105c646a40304479805601846fc93b3010e11e498a4a979662348455442478e96091c3fe4a379fc63b341fc4643a13e2a546aa438da2664cdc1fc8f1f0d0e40021c5cb3d162e2bac55a838f171d09ee59d8a3717062a5c58a8ae91566374c63685d3071a0e2c4888c110c8609ea00ec0110039374e58a83b91da511e62b4847911724d1a53dcb0515aa2a7c4edc57f1ff924ce34383b4921f4ac44f08dd308350a0649989db0502442c53d8f51017e174c0558333008207c44874fe59fca2c7a33ec67d0d0e29c2259c85f0e9a12cc61d804c9fcb51745ad4fdf90be1fd27cdd2ab14b53e5682983789ebf0ae43fa4f4d8d061a1c98a4f2785ea0a4c778c29b06e13bae78f90e69dcb) (ReplayFast.packedGroup 6 0xa4c13e4359801602c4894880307ea0d6439690591c7a4c521acc0df06d6027435284890b764e041ac8a5087eb002c34183f50e5a416498a43f58d060dac04e83590d060fd41c5404f8162002c02787331006037c209801b19c6004c3438129030a38ac9ed854e8e1725e43f6454f9c9e26a468a4413801602c4027873301be200c20987a51d92469c94281230e16153c6c6803a92672c541dc8ae8921f2b6459085ae8e170dac1fa91e68827002c058804f082601cc094818508f1104e39980df06d6104c01d801109930ca464444138e66037c00c8015121e1ec41b78fde81bf15242a68710809f200c058804f100a037c094818527b64a3206fc00b01be013c40293410025013e00580df0162104c39684c920b24c54094854f00da13ec3b5804f0e16278a264c4130992002a209c8050825243e35292410139104e20980df0162002c946890f0d4a02741b593812481243e9468413001602c409481850a9e00ec27d8ccf1163393c1b9454f8306061465445058d4a487c04e44799c0e0de2209c00b01be02c4343809d06d60e2c89283f58f7609dc3b98c8909f600f21c5c68725de004401d436f857a0ae43894329857e0b0c38940df9006002c058854d0a9239ac06f81498a9e4a3206fc00b016215242a687111c7a1a4c341807700ea013c33e8a2d26422264727827d214902c606f800b01620524399885f0f5e40da171c48b1ca909ee37e88630be2135c540804a8293200c00584790163037c00580b10e660b8c0a4801b19c6004c0a8c1292269052600580df01620b8c42f873301ca00ec1fa8eeb0c8a05248f882f1065200541ea864d1bad052606f800b01621ccc17180e500763bac13d83290292111c0a843298e6601cc134836b06e1054613d800b01621ccc06f82e301ca0fd431282811006180c388809d0e2e1e143d88129100a1aa41b983ab07ca084c32181510716434c86b427b801602c439980df05c603941fa862500763bac140880310be1aa4301837b05361fd43c287b1002a052409484470a0a1c5c1d583e50426190c13d90d707150b8e3d2900a848f006c00b807307aa1f2c1234281a4823952058c0b1225105465c18ae9162a0ee413d40b181be002c05881510e72200c1408809101e476c0bb835885030ed41ac4151816209e4401800b100a0b8c1d5836b025218741bb862506f60a043b640b18016054439c872d01be243c058832906de4164008436f86de1eec98a436f9b1a27ba194d00900b6200c0398329126601b48c88177016620242fa86e082a3200c005815101be200c8048271065224cc03691af07565134312837b0eda2014140c7851cb6435c5b2415186d60b8a072c12b06de2f2206fc00b02a21ccc06f88b1002e006c671828100ea1ebc65b8079194a1c44101820f039a483c04183f901ca21843fd84190826103440d837728ca17ea4d5c70f0fed26a602e8e4c92f32d5c2e78b3a929f2c247cc8adc9163002c0a8873305021ebc04987110c46121ca24428182a2200c06f800b0e660a023a3c8990cb209f40ac90a48a9f13e43a34151900605442a791248e8f1ee45f046138a8e150c68d454f9c7a002a1b7d4871ac1054606f815106de0f541e9801286df200c005836f0e5a4a340a8880300162ef41ac436f81be200c005828186d60f545de415181be002c0a883d507a60dac140930282a3200c00581510e5a4a34140c00b0e721cb406f854f025204ac1b78bab0501153e00587390e5a200c06f86230c3a146c27d86592266055c8c8806d0503153c14041519006037c005815106d702746348bdd0e25037e00580df0e66184c65b836a8c27037c401904b00161ccc309807500ee1ebc03c8ca50e22121c29e807104061d1c3998f2719bd1fb694f8b5716762c5457490c90b5d184e005873306d70dac30988611006412c005873305c600ec1fa8899157600543e6c2eb0dab1ec43fa436b80161ccc1b5861399c640cc009436b9006412c005873305c600ec1fa836b088e052431187b102461c4c32c82b90a3e1fda01dc03b007a1c5a1fac6190c3a04a404e844700790dae401889900161ccc38b87110f62424c13e81291c9e0dd206fc00b06d6200c82583f50c2601d424585c30b9617bc06f834906462014407820f227a5244388461390060fd4402928d0c26002a1fac00b10060fd423cc80508f119f62438b9887eb44a4005880320960ed433e82e320b21ce41fa467d90061cb41714415a53e2cec5748d2115650dae005880506d61054401904b227a1b5403a848b1c7a170c2e5867d0bde037c4078d188dab002c1b588032096201489e84150c2619f45de8e4f22864c0a33ec89927c24904224851b0cb250148374613a0960ed482c848f802a004c2a744159792186430e848f091610542a393051a36153a247cbc90c3a200c0918129091e4c0c66e837108364f9492085c3101e0e32247c61d024604a430c8bc9215613cc2a791ed08364f921b5c36b100a002c40184799c7a4a3220ac07700ea22e430c436b8016200c8258bbd082a1ce41b58e4f05c60dc4981838d04e641ca20ac803100a10521b5c80306d50b8e82583b520b20054009803d05c51056946904b100a002c1da905907eb0054140438d8e2e1c4416387ca86d72014946904b100a002c1da90ab05021ce4171803d06b329743dd801285c7))) (q (q (ReplayFast.packedGroup 6 0x1dcc39c916c819b021c5ea8695007e021c066861107fa1a545c287bf17aa0a8432d8b0f14d62a4c5aa8b3916f22dfc31b86f3061a3dcc232932b13e227d44b68c9d133e34746b086b10d6602340b080e90aae3662379c6370d2a2ce42bf8a6b0542196c57386f312ee266477189750d621acc061855700fa36f409d85968de72f544f6932a8c2321342cf40cd8d2a021c5ea80cd007d132661e8af315f62bfc9db8a7f11c5033634a8b85010e1efc5ea86990cb618440668b5516722c4c57e8b7f0afe18dc47789eb152a32fc10884c90e251846043861110e244cc82b46118d2a2de40438b13170a1efc34c8a9d04221c6c30886f316c12a7634a8b390afe2f5457e87bf0cb62b9c54a8935153a2d645664a9d97aa2a7457e4b59840e49845b04a9d875a39d254acc9917462ce457385af075a1194888937303ce39ec56646f3a3562a542464087810e1bcc005885320f91bce04386950de600fc54e8b5925a92a7642683df073a0dc4161883c8de7021c83f8b0f25a9021e6bf87b5010e002c2c4884f0e663692043c695010e00fc34a80871afe52140a4cb7316aa2c4c5b58b7f0dca18dc6768edf13e1021e34a8b851afe1ed434d86990cb62d843958ce306d61c4c82a8211153a05240438afd16722c4c3798cb2953b1a6434a869b1afe2d84395809d0f6a0dac82a8465170a196c54e8b390de615fc6a94cb38afe32cc57344c189821fda043c01907d204ac82a80871d1d35fe89481b09af74d240d84cb59226327418a8cb51ead35862bf85b099670eb41978d291002119448c8cb30e29355610391b89aa734a459c41b196e606c45bc48e38d6245f447147198e7a1c625a7cb4f163a4d645974d4380e601dc1b592689a43215c41d4d1b96aa2bf45bf8b1315624cac8068e509a2b08248f44d0b9912188a682c3eb108932fe1088cbe99bf0d2c024828899bb517c57a46f586521db21a0cb5f169a2aa456286f506822c2a654c3ed249932262a18447226931b61a88e4a831f063c53245118a22142c3584c5388fa1122611c04b09a52f861988ae6979f33bc9714baba1562eaa5ded0ab0c3a117c0bd8c0a97571864847861c96b309b45ac40638dce018a5d0c2b70fed2e665b98b7f122a4bca251c4650946404a5c5c2ed1c652df62a88d0496ef1ed483d4b598f6a215c0da4b51885a4ebc2184b3d87da1b0a309c69500ee122c2bd922f0c252cae0939134965328d42e54b1787c24422264c7b7099213ec2468dc7222113262648d430582415a14fc2ed085208e414f4b0f90ae41f24f2cb0315ae279455e4ac995fe4bb458a4abb85de1fda55ac1a31afd2a76194836f06e226a454bc5770fed2986103926094a311f42674a45825a13fc89a805d236128de3d6928c8af71f042bd4a2d8f5a2f6a45cc3ed23ed184e88a88b90c2650224fdcf4900d9005634c869b002915f61c7857c93df45448498ff693af4b9c1f88c6922352726427928c93870c5c6298c5093771a6463a420d8e6608324dcc0df0126188a3e6c7bb210d1d1e104834d222e371233eca9d15d916ee0498447013913263dd8772803b013c00e869b05570fac819424782520fac209401d809e002c00e8733109e1174998820d8f5a479a00ec04f003a002c106872d0d324c541f48bd523ee211c946420d809e007434c800b041a091c00883e90991083600992c90f860832123c805009e007434c800b0556211c123850587d247da155c04f003a1a6400582ab048f005401d41498f8601bc23e8710803b0074027800b07161414123872d0b76052400945f99b2a4a322ddc00b0e5a0074282800b009e0e2c98a804f00161f04038867d1b2a44f2282c00b009e0e2c00b812b1792004431187c109f213ac6ca874687170fa48d94247900a091c009800b009e05263e08d950291091e027800b0076091c1b591b30029091e3e084870e210076027800b273621443428e2318ea200c1f492c91386005400e40b184221c52043c9a91c9e17e2027c0b1010e1a1c00582470e66013c34b8ba9030a04a4039918507161e949ed8fca8717002c0278247010e01cc05886870d2e04a40c28733175246141c580df1006196c209820d1c560de43c2880506f6073438b848d0b323b0ca0b8414882701cc23c438b8e66006c10987130f4a11e2043c00b0162091c39980df010e0d666718012810f013c00582470e66218405880df013a0d64352880509120dac28284c9010d0d6606f87cd00260e2a123c0b106b20614094800b009e05e403982470e762b04404881126a5091e40280b106b21a5c123868700ea196c20989b908ca1234223876b0f0a16ea4dcc0b106b21a1c34b84131d060614094824727b6002c40181830cb61c443c289b900da322404f8e2b0ed202841bd8ccf0c4a27243f68b3d16b22df44dd8b2a93932dec59d8b2916ae26ee68e896b1a6d26e627d844908c6333a209c0b106b21a5c02781850252091c9ed800b10061a1c0c1865b082601b404f8e2b266a02840aa837b09e602cc667876b09a21894249851f0f0a476423289b90fda2cf494b8c9a93732cec4bc8c9a8fdb354c41545bb9d062d94415854f93fe32740b744638a42118a209c24709f602c41ac800b009e0614667847d0892148499a424781620d640c281290d2e01cc027800b08f201cc03a87cb0036091c76a820c87eb) (ReplayFast.packedGroup 6 0x2dfc31b80d928aa4b8c0728c0b01ba034c0938ae681cb039406c8b551dde2dfc31b808715fa00f400a801325c606c406e83ef070a2b0c55880ab18e2089a0d8cae7010e2bf400a92e301ca03645aa8eef16fe18dc01e80131586049e5588385066602ac11340e581b22d547778b7f0c6e021c57e803d002649a43db848b075651dc58988ef06fe27ac4928f6481b32d547778b7f0c6e021c01e801316e603648ea8ddb07560394605877516f2245456580d51a35039601e8013010e03648ea8ddb1dde00542a192d50c46245474d861316c103667778087007a005400992e30292039457380dd181617140d880d916c20cd444c848f08f612ec89a86f7024e091a072c03d0026005497181491bb62d547778b7f0c6e021c57e825b1816034c55880e50f9224545898bf311dd03960728b7284b7021c57e803d0026005497181491bb62d547778b7f0c6e06c43e48915162623bc1bf83ad13d624941b2810f1a1506c601e8013002a4b8c0a48b731dde03965bf89e5043e4bca043c03d002a004c0729011010e2dfc53f8b7304b61ecc979408787ce20fc8088a27010e404497189d702a3489482240e5802a004c7778a5516aa3bbc5bf863715ce00f400a80130362245458980e50f66376c1d5943125ba33b44fb888d080a0b340a88d87181505460a8853d04da1fda0a8c48b091205449714613802647546ed83dd28aa184c06c801508fe150c242853d0c3204b444c802d0fee1bdc17a8243046e0c9a579c9ed124e5184564461380ea122c30984eb23a52bb63958710959747549738dda810f151c0434ac399de034c54a8c0b177a4f1422f4a9581a63d8a247c57908be180437b801b23c6078219ac0dd18160524755936f199e1bdc2238247a32641120a4c18102fa342c60540118022123a072c03d002a004c0728247091d00f60a48a95007e38f40a48a95002600fc93492df07561edc41d8afd16722d545c2801525c62a74565818102ee2b9c5898eb916fe21c4a3c86371586244447787130e222fe44f881e7091a2ac44b68dab1a3a0cb419a80a100792b3e0508dec848b1dfc122908c959749a43db8b1695871edc39a8737091a1db48888abf839a084a54ed2690f6e0fbc8844a95829200540098a2714ab2a545e74a2794aa4b8c1f58a271a092a563de84f9173e188c44c8123250929fe18683e7203a0ed46cb4a558f7a13e485782710edd05260a48eef1731208e33481c90435199644d889710f6208c0608a06855704641b3421f8f5a34820a4c21f1dde052212dc01500260aac971421f80263bbc4f283ab0df22e1459c8b5516262dfc31b801514aa26648be893712222dcc2bf8a9314d628cc67689f113d625b4483892527f23c5c3328afd043e0fbc95c92e304be098412d85251e192796422883f0f5a21c210fcb1315ce4b7446c8dab075a1bb410f4665970a3bbc5bf8b550c6e2c4c67689f112da3c5c59c857f27f2241ca18801314aa26648be893712222a4c5358a3313ca1eb4808884515ce4b741d58f99196a3fd480390050cca3c3252acb7f0c6e3faa123c2470252006c89a49e59dde21c40098c75002a373497149d7a0220f9c81587c891c70a5413e42df970e0824426924505bd21361049260806b00d4018902314a9208e4518875018233e237acaf9075a2b8a34dd30d15bd03f61018078810f208c30c40158026021c00591b32266021c00980fd001601cc3e1801d23660b1400a883b00ee291440585c481fb004c039808700161f0c00e91b3058a005403b80fd1a863b5488840fd80ee021c00587c3002646cc1628073003a00548fc8d9517b64a32043c0131dde021c1ef8915108a1efc96a40879dde004c34d83ed16263bbc5aa8b7f0c6e004c043869b07d22bf447789f7111a27ac49289f112260dfc59c83ab15ce0d948ad810f156244cc31183e915fa0b141648b1300e601dc89a8c89002a302c2e180d928da03f407f89d715991a6e41f88450f6a21c234cc9ed124e18461bf921a83fb30740fe4087802616947778087007e2f541f4861125a91a5689988448c231ed4422458983be01820fec7b504da21246d281fc899344fc92e41fd8f6a2124420408780ee16943e1801323660b14039838b002a47e45b0403d9bda2b3200ac0190e36111c88a40138d361a640438013002a004401e81fd00164c54396809c83fb021c6cf40cd8f4e1fca043c695010e1efc066800b099207f474187390de9132600587bf0d321a541088f730e261ce46c5848c83fb021c066800b0de6184482b884710a616243df8bd505421a5432d88e3099207f4582939515b22cdc55f837f21d907f6471865b0d2a0a840438bd50f7e033400586110b12415c4298847099207f45848637109a11945e28f56909b39ac58541fd80161bcc3df81fd27a22b94565939311de0cd465a89f083fb0dfc00586f30f7e213431b88ef13e227d44fb896d193a267c44691011a6e1ac422589e50aa207f48ec4a4b80623662426cadd15860eb442690f28993292c5768af114fe11947ab8977193a30444cd84c894ff39ac57a48e3810e033400586f30c22415c42388530b122f5434a865b16f62cec58a8aff15d22b3c1d688e308ca3d5c4bf888d1ce9238e308800b20ae211c3df8e6b16c52136a3c89368de71cec3e6461180161efc34d86990d2a0b14160836b2222)) (q (ReplayFast.packedGroup 6 0x34b68168bfd207134561f683ef1a2a354a0dbc0491d4a03546968179036d39ee426803b04122e1c5ee8181064d39ae31487ff1d11395e009876d0ed6471c02f91c0948f1a7c34e8d52806300c40198319148d0ad641582b5105d3946399873b04b930fe1a88c3e9c9b4c4c428859f1c97354c347912a974f16043388ba6914319c44504e4990c6206a719c3ef1aa5388e5e288d91206381e5858df986fa263266ec91319b9378e973883d0a9a20fa6edc07707f1357e2eb85871abd375e02490e09ba7303449e8fb09b9f06642f086b89b9b01044c84dc78a12183a6e0c293049d36ae5418da580fa1aca60bc6270b02305a6cfc5750e9e135a42ec85d10493666179874f1b9d3176179886518b9365e4be85b29b1720b473e8fd89b0f40e43388e809ac7161c3388d6a9ac325b46354d5980be205a60fc74d183d300e2f88c028fb30ee419787d89a6b19c469a4c038e96300a6a9c88b25c52f565ab8a2717a931662f28c589a87056432b451d8a3a148436f4cb58fea32d43f940cf81a6033c1ac80388dab0dbc36a4d3f8b82060c04e4d218bd6346e24187391a13170c06f809d0306171a682c37b1ff533e68e7871699df26cc9e54ce599063c4c069922880772e1c24482090e6201e442691b70076359c8da8ddc99c727fc41940858db21b840a9808499a7152c26b4a0d90c617c4540414193da30442c08ffb0b360a440a08513112e01644e38a0d1d42261a506cc110b36144c78b8a0d10e932fe002808f20ee137429784e695d7199c32e8aeb00262b6a53cd0a3192119f653c8a0f148e2a6c56a85d3174a02ac33e8ff9003a2b6a65ac57700be0bd2659cb6500262d02644ca55155131c68e0876a989f1d6c3044c1d8a8a26aa605cc0d219d2fce2218f1c97ab2acc58a8ae917062d240cc85dd0cc2358c86740158f4a416400a8712979f199c63c8bfd1ead2f16782801310952ef61b787f496b312349078b58973f3c0c925936c942f285c5964b999ff22d8a5bdcadb07722c1a5acc7af0fe52c765518b2f1a7e2c1258bc36f19a52c3e3468c4e95f73fe457cd10701e92b2e0f8846d0f1a1c1a561cac1226e0dca54ecadd0cc22b6a53fcdc126da20b252ac0bf0bae40a251bc46908da2e4a513d14b1692189c5ab49d593aa2c742ef8aa6943f3a9419383250d1a1a246344a0d8f02279637689868fb30e3c3ec49d7a3a23b8a3a3c73b0e8d272622389bb812613fa4d5c1830d41245646b867e906b094c12882ed03c50a7e63e8b8707b62f7214ac47d08aa134a065c04906a220d417992710cd23b640d180cb00b60a5414e81df053e10cc99c8181020a00a48e689150e1e12fc55d491589a61f9c52940cb80920bcc1a892710cd2080c48a81a319ca20d403081e30196464c23e845509a626ac01e84330302055408249ab8fce499a065c351015e032a48ac05f0ae2078c22c89ab09a5208e1a880491046094a352c58116811a8635080130d4903265bc8b6b01922dca110c01304411f2642587c90b39212e2c0857f165920d610382e704a520568a588208f93452c3138b488f8b01dc03982e704a631a421440cb8196068c6f646998a82153437046959ab216ca342c0cf24821c6a008c5c501a60042308c38f05b23fb4202448f871e0ee46768f691fb627da1f8c33d071e18b44b84285867a0ee43e2825b92263da2123c835106e061a043c16302c20c5a01fc2851f31004e009803f0d0a002c9cd8803145a449201fc08728aa096c0098685010e3604123883b107e1efc97183eb007d096e009884b0d32021c342825b091e184401f425b8026212c5bf869915fa2164589808715ce0eb434a92e30f92205412d83f1016a034c4888d09066e2ac240ac01310961a6401f87c98026212c34c8afd10b22c4c5bf885516f22b9c04383ad0f6e0fc449b90f3159a24443e4871303ce3e623e4c73116c11a5600980870f7e1a1434a4699810e2f545e74613941a1fd2123c0130d0a31241238011030205f462f8c0b0c461794866461180261a142bd848f04b60374008457b8f7e5252247d26907da2a7212dc0130d0a317c60585e50d9642ac22f40d993b250ca043c08704b62de499880d884b72dcc06c80870fa24adc4dd80130d0a525a0a4c15f0266287a06cc0d900261a14971808704b60524624425b81b24b8c0438dcd007e0364971808704b62dfc5b980130d0a20ec3d692f287e3004c3428698866b1de43bd889a84db0f9c41f425b80261a1441f8647235d06c61be8edd0eed03660098685010e07f412381b101b22dcc59c8b6b15fa15fc37288d912c227ac494877516f21ed45f1884116260eac3084247882e31220d8c1b116fd07f63e1883a8363004c3428f8503fa1f0ca4b40d9810e004c34283e9107d021e009885510964b5201ec1a328b100561238212802700f4009800b01b21edc41d885324d2021c00e801504b63a6c8a281b10c3a171413688150e2506c601e801d002a004c00580d924d21edc41d8853010e096c1f881b10e721c4c8d1826d91323c2c3b6425b9c7a2a720d8c03d0026002c06c87b7003a49a496f80150362123488887111f92091e0e6876c81b300f440280d88363007400589bb10a615ea06cc03d010e002c00980d9146e20ea093cdf1020d0396223848c81b3021c4e4803c810f200c01ec015007a2d540438afd1dde) (ReplayFast.packedGroup 6 0x2bac56c404f801603f404d804f0f0a3554093404f801603f40098747046e013c40182af0c864d22093c73b0486004c65287130e22080c23e806d16561a1c268409b80161cec1408d5518fa004c027800b0e7603f411b81271aa6026c9a482811006004c65b871113723a0c232810f02dd026e39d83570bea30ec341809313721864096809b0da6041a093c0fd06ae002c39d801300ea17ec2fa8643034a1a1c1c68d0b02f6049a2fdc013001603f41d08281046e1cec027880300262d947418b9f0e261c440f384650bf627fc4fe891313da253c5e793948bf72d945cf8c6682df2e7c579897702dd0a0611b80fd0016004c02788030f0a4d243218eab05020aba1d0c5ef01a64132157cb6514fe27f44f6946116c50a061ab80d1185509fe3408f7318be0b8c522423781fa200c11b85ef17d24a32121d07b18e508de40180fd251a002c39d86fd06ae004c027886105e651fc5d486190c3a28646658d171aa605f461f40fd80161cec4018013269203f41a9886105e6286411b823b141a2ea4a3f861d0c323764665843102fa354a11dcbe9096617ea11bc00b14321d1c179886106a62fa439d85e70bd632dca3f804d1aa61fd460f86970e1e4c1430e40fda692002c11d83a101fa3cdc90886971d5503f6005823b0e8e4d2439d80fd05d20abc07e804d046e090c9a482e90026013c177827f0742073a07ec04d0742002c11d874726921cec129824f0502006c07e83590d2e1fa6009804f102629142e242818016078c02f87e90bce1a0462f828105c6360a3f4c32d0026013c5cf88031a8e4d54a308fab15a627b440c8c288743002c11d874726921cec1018207055d08de005823b0e8e4d2439d82e9046e094410182af8016004c0278a87196e490469f85e7262d08de9a48013009e002c11d8747173e1cec401823723721e143f4881b0bce351c9aa82af28c108ee005873b0026013c401823b009a2bc41a6820912ca0e84736829903c52bc65cf8b6516c62c2c5548adf071e3c6c85b8907166a0e04578423b900643cc9a4800b0e76004c02793170be2217c2ba881b0e8e08ec3c28eab14fe1a1c5b189fd0db227b431293c684771c4c11d87faa1e7004c77d4a87802e43cc6a9921f01be2a1a879c69716552a1e0498a869657006403a8b2aa1db122438841fd907e31d40fe90e787d6354a162c2c50431123e19d848ea173261485c50e1a29643668588ceca1a325b47fc50c987863d8285dccf5155142d603a81a70d1a476a857c17723b542ae34e919aa14b352c7fd4aff962a2acc5748b57293e2bfa851c7bd0f7e354a84fc11b06f1423e63585811f7942363308de089c3080c5fb44df89c2137a52bd0571b02061452b86a0a10f196c6534e3f88de38fc6784a2b864a0c8c515801704294216327839e9b5f36bc6a9507f875a2eba82ac26d069e0f9c1928183240940ae56c858715b5388e94c898698f301d403987ce97b32f6471194691c65319e5a68c791661027e04f806c95a72b546338ad29c474154805902a97b7354c35087b517b5035e7118af48073035c01c507d977233d2355c6ab1681337666e8b5a9ebf0b1c7af507b8bd61ce42418f3720e7153469f506f90a6438a833c1af10ca10ca825d469198d41164f689851042182c1bd810f06e940fe807883ca06710a49fa8fc59f8a0c8a811c2eb24e5331e66393132045409e374898699f333e43885025930a313a495c3691256183a0c7c6b3031e1ac2811c68f1aa53686896912f1b42354a76bc65d1dad407e0c286a0a03b0a6417a49c7922651b23c1c9c70f05404e25c9288a0171a3c805500f8a9a1a82806c77d1cc9402e3488d529257262c49550018a92060c6a94fff8696490a736c01b1cd9333e3d487ab1aa523864708cce9ffb18b45a04ddb80ea376a5d7cbaf06292ede5db876c9c8f1ee47234ff7907620f46d38ff5830a354a185c38f06153fc61a28c7e9fdb0f8c7f84fe78b0225827efc37706e205f41fc4fdb8f1641b27e8cb0515aa3a7454f4bc1965e2a9c67b8bc11ff931de63b883f23ee1a7c6a94b7195563f445564b6996d23f445b84dcf8abe373a7e5d1f106e52f268558bc900d93bd62e98ef51dc52b0e6f88ac2969f32744b68e830f922d3a051c5810bbe3fe42cd90bf0152028c7ff4fc984f20dda5b7d0271afa469c3b5876d1aa64a145b78bc9215e055c8c84fb190ca516a751c6e71d453e6e1f083df1aa5103e207921c9b83486403989ee83b307646e093829f0b2dfc5c08b1327922bf27b9c4891ecb170c3448d3f8b8e34fc2e14f6396722ac42ec8b269ea305d436d4f4da4561dac82c84ed1aa53d2606f809c9e872ac42ef8b269e772d9478ecb4d0cc22d02640c58119021682789c183212d3c361ea83709e0b1ee43dd8d529e07471c16087cb87aa354a03cc71300f21f2a777c5cb0b8a120c3004d9d830a3672038c78916f101be39b82f3049901b6036807100de354a775c7a50fee145c3b54ee5a06e354a76cd1f107aa10ba76ac1af0be631b2769c2090e6e2412766c3550bde206a754c5ef01aa171c75485c49d8718b45a34eab8f621ebc6a94ea18dbe1b742ba85fe9d37120452941c5925226241b283630c1207142208509050e3992744cb7f0fda2e02740c85920f90bde14982f6827b198470b82b5027939f642a868b1081367e2f980491b3d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x213c3514b2ba53217d42f785f700164572233ca1d109e119c38e8df31fc9119e40e800b168218b43528b5b25322b147548b5d1a1e079c0f584670b9a17d42f785f71cc23c245988b1f12ee409496d4467a1f207e450e884f00161a945ad929916ba1de43bd8a8b144a297c595881b16161d2c19388d9163e02d406a89d912062cc44bb81b10ba2119a687ca1d109e002c3528b5b25322d746a2881b0e96415458f81f9231e2d344ec9119135e343c5984d458b9a17d42f785f71cc22cc471f8b1e81b320745b0800b0d4a2d6c94c8ac51d522d7450e8adf03e239545b2884f01b217342fa85ef0bee39845988b1f1fca38fa06cc81b0e3a276406c89af075635148104e5596b62b7c5b0800b0d4a4a645628a1d254a39542cc8fe5110939565628adf16c2002c5a0862d1516289452f848f16150a8e009801d009e0a8a3f4c6671cc2004c5b247c790ca3aac81b81b48b7f16fc50e88650dfa2aa43e38b1f141a45ac82e857507021ff4885841d1c551f1e50e80ab1662207424a84b31d522b14020838122163fbc00e8b6516821aac3168ef5111e02d456f834918fd0e06562881d1d522cc42bf85d316ba1de43bd8a8b144a297c0068385168208bc4b880131206241c3208b651766310c54283808b7f2874432881d230e39542458489090606d40d391a301a606042df8aa90dc21b742b98b6110360cb4a0787e901562d0432b8d430f8e2f2c88551a3961e2d828c9c3e12441395650e91871caa2d828c8ceab21da036a8c3c8650d121a340daceab036a354a8c2c489091603741ac80daa2db0d2c8b64f498b8e170c0698f48a2ff28646a940cf8912122c067517d9d561fda8b6c0d51855457e3bd8e5ca0eb17cc83a50c58cf643128aece831096268c4be8f089d532b148af915d251a0cc456f8b6110c23aa43998be51d561fcc8bc87110a7a354a754d15d22be4a345628b6110c20cc456f8599163e020c7548fe500162d044258b5d16622d6c2e8846f11422cac5b24f099cc251ca754cf3d1e122cac754516587b20f6c6a9515f958a0cec585515d95520cfc56250e385e20182420d00b1081087e42b87ad0fe614fc10f4fef90ae1eb48714c87990e05ec00b4c87a77205ec0974c5b85de316a3cfcc870f3e3fba88bd1170645456e80d819ea2ab00ac3b64613920a184c78550738cee0ef44174c3f835e219461f4c73871e3fea5cdcc73090641cc5cd4edd89063b728a8c3d9097945362ba8865162e3aac6525145841242cc1a29116a28702ac8704a579cc6295a724c3491c91407e2a2901ea27f06040704e3183920782620c679188138162418e049abb189c76b4cad9c62360a5f8cde113fe32744d885b7195a31524c8c6290cba357482745d98bb211bc2c3895112ee16d45f880bd1321434605590d0a27323644b4859ca26f06bc1a38430a2571d043f9512592fa3b8a891cc0d1c2d0aa629b82a9114537de2298df70ac532fe2c0860b0c1232fc08b806709cd446e1a2842a98b31a340698c58a22b083c01c4db9877a36e2888c793077620b2663c8510692331c1ee9467058e0c8a885c1f915f944264298f7507ba20f48c2900e8d470d3c2fd85ef01aa3a5c00585c71d4a15240c286a2a20f036c2e55105a0361aca853c66d214d43f6398829f2165050660881411ff106de1a585ed036d42de052830682e3402c41f416b82d605c497d4edd8bca3d926fcc497093e166a423c84710792be657c859c988f3b746234ba98bf62ea212dc32f04b51c2e413870a97e70ff46fc4ae18b4a2b825e7c5cf179d228637288a08c230cec308441380362fca185c33d061506560928412825717740ca411f8f6e1daa036c11f00d90496092806c81b7036c03640af815e01b2045c12b00d900a6045806c80330064014412f803204ba00bc017025d038600b80e0a1630fbc634507b954a3fec559504da1623fea7c6c1db049609343a4804c9e6f062436d4f1f8ad211fc267457b80ee01cc350857a9dc321648978cc68cfb19f456c4eb1867a0b5a6a3c5d91ac52a865508aa71a8e3ac26cbc84b16922ba499d8ab31676245c05f85d30ce2365a5c1c62d111d24ce4998b829d5b09dc1654d51948e3544445469f90a6167c736912d0d3e222a736c8530b3e20ec41f87bd07c2222a725c18908152b86570939d0b6633c405f8aa09c6344bc1f78e4a9b4b21446c183eb07d2392a6c1c851107e20f43df900a9aab19c456c83b91609351e55386611549345e31b8cf49a171f346334ccba6b64cea509ca1321d601b2470cf1f11c132e62e285cb0bca117a528c45514a132160d785f30db5319e6a987b9194930ee2f28cb8976b48ec9334ba981aa0d3c0a7c083272e053a50fc0d5143d2cd67c689fe96570d5442983dd064620fc41e8be50a9a424a579d04513f92bc60898bb495d716047568ffa84b7096c7cc4ad3a1f20f9c428883f107a1a443479092950f199c4b48c1112da303462189991b7a36ec15a8da4948b1e146b849b9990a0c0a4a7c37b044d20667b4838f1c6117ee1a785ef1d4a2e2440c8a130bf520662f78b8909163a940c284d48bf749042e08d66899306141b5438d900a002c1d093491c7a1bcc6a942af84aa094401b82b905f2017c3b891c109910a064308dd4846f39b441a41e39d561c520b7c1e300be3eaa093cee115360cf456a409b95ba) (q (ReplayFast.packedGroup 6 0x11942438b5910be2d344378ed10baa2fcc0fc84c1803a2d021c0c0350981083650e820d16c10aee38a82bb143a1c3477e832b07024612386c2bb0e2a0374195870d04120c94039848b006a02c424a8a1d16c20d24587880d19691c5638a82bb245a207424587191aa60fbc1f280350162125450e8a5304122bd45a68cb5063a21aa57ac0dd2345294e01a87128e3300d410887130e2b28741c0c73316c10c7607e910a8577287401a90d516c100d65b08a1d1d5600d459880dd0bf62aa45878b4d01fa07e41f2832506923f3c5854035857628745b087ad16ca1e140588b4d10de34442ea89ff13fa280c4b68c9d133e4e645a685a5143a1f441518637187a00d40a08b40857728745b087ad16ca1694755878501621994585838f0e8e078e24a808303c603442fa834f034a042a0f1caa907022bd400e8b410d5618b43f640b1943a2c7c05881b58f5e3a6a058cb1f036a1c6459882bb143a1cd4058847d0e2202743c287ad16ca2d840f18b4d1da234440fc89fd07ca27b419283491d6d078e6018c2b009502c650e8b1f0e6a294c0f18eab0162354a0f1c2bb03c6012c18e8b61143a300c88580fd16990c7650e87351a320f940ca41e3943a06d40f1831d064a0d3c5b0431d8576287439a8df3063a0fbc95f431d9d5631a438a41e383c63d5419241e38e6a34640f1832b042206546a941e3863a0f940f14a53963e28745298d45165537ce50e8d4596c230ae42f834f1e592cae0da8a1d0e6a2d345b0834f064a03f41b583e503f1294e2328b1f1552294c5b0871916622cac5a64bf38b0e18a496585ae965703f40fc85d7143a00742bf86371a2e2d044b4896d193227c47078ced16ca3fbc5854a538576012c50e857514a62d8453685f110be354c67f817924ee1182529ca1d0576012c5b085750be2217c61541b58e320aec50e873514a61194240847d036a2c2c5958aa90096414c5b08bf314da17c42ba885f200230ae9a58cfe97e702d45988b4d1356175c89a8b410cba161c31492cb0b612cae0688359254506d6529847d0902287439a8b6122ca21841a481b5222a0c8a529c7190576287439a8a5301a2012c38887850f5a2aa405a8b31143a2cac6018b6096572d945a685d71b0e2d041518b6094a728747558a528e33287439a84831a321c6406e91908e33120c2e385eb16c10aee50e82bb069a2d82260d05114390aee10491eb0e6a371461581811aa63aac15d828909821c6253ac85724a522e60ab86588deb1a5c3498d5289c703f45b041b18fea39043e740fd943a06c4399800b168228740d887330e962c7c40e80fd1d52176c006821f81b22aa20d8c1b11616207407e8ea90d52087c55486f500262d045958e3f163d087e40e8ea91da228744308ecd1662004c5a088b9043e06d43d692068363207407e8ea9158a0e143548a1d1a8a2d043148c09137227c44f58023051e074c483893d16ba297c545877917e629d40d884e30c12196c5168f3a97e703645f94d4581fa1aa40098ed08deb03f43548ed081fb1bd45b28e55166203f45858d45009e2d0207ec6f516ca39545988a1d0e9a0bcc4308be91d9a1ff42e6855101fa18dc5a086611f111bd60098b41143a213c3a686f5161637543d692990b02463a37ac01316822874427874d070a0d846a286f5166135166f98d45067a2aa237ac013168230244f5893d13e218a450e85870cba258430492990ebe1eb47f987f520a2079c1668adf0dea277272ac6a910de18dc50e874d070a1fb48b8878505022c2a6a2cd45163e37cc5548e3f8bc200326f9ca1d0bde343c3a28adf109e43245b24d45943a1d3431483850bd62cac585822701562aa466a8d0f1736213c56f9299089e2d92595ca1d0b322aa42ee800c91732d343148385143a0d842c388b916562c7c2cc897115512cae2c38b5d16b6413c4ec897691734a64820420d8e66213c45c87ad145a30bc3f983ef0a7e0832332c073143a1ccc09e834907b645145f2832506462aa406e9053041e0e0423c910a827b04f45548355029d04f62df8b4d15be199458f85db143a29d49498b5d0ef6289452f80ab066633d44b48973182230344868999060a0e148858fef003a2d9409e8b4094eb0a8c35246658b7e4a4c50e8b4d0b3234845548b310fd23a722dfca1d0cca1ccc2df87c68ccb287494c80d91552002c5a086a50c5a02ac46c89691ff216842e6940f08962fa42ba804b19fd119e0208af8829f2b7c06c80e716ba1de43bd8a8b144a297c0a785cd0bea17bc2fb8b4d25262cc458f87e908ce15fc9498b4d143a1ccc5458a2514be1f441518b41028225dc4cc8f570d6211946fc8711150e1eb45b244678afe0cbc6768a7513e2244c64e8ee712c23f5c3768664829f287456f87331516289452f881b109e217c4308b6525262c2c869848f1a8a4f6456281e721ae1e148dc40d99516289452f8a1d25322cac0a78adf01b22fa43a28b0b109e002c3528b2516c9053e595800b168218b4233814f16160e3c6f9414f88ce1f845b2834f00162d045958b5b253228745f485991fca2c7c0a78ba71661119e1a78b2b143a213c3a284669be72d943f087ed0cb63a9435540d9958a2d845ad929915be03640f88355161635145b2801316821a9446c89eb18e535165858adf1516289452f93d904b5053e5958a1d01aa053c687c6430e8a) (ReplayFast.packedGroup 6 0x2abc0778ae4801f179c6d291f30be207f42f3803307ae0fac1f48d5310a2402c41d87b31b4a4b3c2fa8827178a0eac1f3877516ce2ab40078ae312fe0cdc48c94988067179c2f885f50b9a21446c18033047607f441e845d107e523c805868f05861bbc41f865b1ef2209c5e28ae112ee30444be8013221e2da45b88cf70c5a285c5a2897b16351bbe7ca91de8477360c11d86ef0fa2201450e488b8eea003e5918aad001e2b8a051c62d01451bbe11d87d11b06209c2f38bc50be21c6437788031dd24e3c5ba46ef8e321bba11dcfa31b06200c11d8b750fc320140a7423b914a07e401985f10bea179c2e680130fc22d0c555880316da0034445833f161a2b1c402823a914b2144617488b96da0fc4555486f81562a923f0c0330dca21442f385f50be21f8441385e70bea201466380d68fc31b944138bc50b9a1be44d1897d1c422b82019cd830bce17c458c80330fc11fa60f8907e88bb214422e81708fc3179c6df471990a247dc0b845058bce17c458c8033900a00ca0fec85103fa141480545d984ba07e2227c73b18f909be4f889ff1c2e229210fd0e7107d053e5b08035043e2d842ec814f16ca17742e98b4d22322cc20a7c26f15be053c58585d90b9a00d494c85d3089e2cc2137c8270bb217341378b1f143a2d843a580350bba2d3442f857514da206c3f992030f9e152c601470599a61f3a2eccb61006a002c5a0862d029e2c2c05590d8828318b40a04591952a354a294c7852075138e1de8e14863b1a34844426f80662d8206cc3bd132500ce06c8b4100661c642c08adf029e2c2c1c78aa9006a4a6409e40fda1422082019c03301f9078e02e85730a422a32019c0d9168200cc598814f161617342f785e722862aa207ec0331662125450e80fd1a1e2ea207ec0d91682053c5858aa9015618b42ef90d8806700cc5a080d9806a002a019c03315be164423780352532161c06c826f1589036606c8b4d0b0e00cc56f859108de00d494c8a1d0c863bcc55440d98b2211bc0a78b0b14a6199c32e8cb2806717442c8846f029e2c2c01a8033069a0364554833d01fa2d340278b41015618b40068c9b03f219c40f140fd8b222d74019834d0ba211bc2d286a901fa1fa45f88b6481fb03f40fc859108de053c5858a1d0026213c1f38b411c42294a0f1cad316c900ce2e88591092a053c5858035253228743e88ac51fca078c01981ef0e322aa40208b5d15160c742718b6500262d042c389870bb1138e2378d131f2226d44d983bd12ae28048218dcc863b053c5858591006a4a640cc89911682004c5b287e114f1078e01a85d1063a087c01a84951fca20747548ac50b2211bc94c8705136e23c452f8a8b136a255c46089af13da053c58581e3143a1f440208d6902ca08cc2948b5d059e457c6e6863d19d90c762c8846f006a12547f292990e0a26d44be9358829f2d8401a800b168216043169299143a21bc5b2814f169a0c74889910a863b218422e900b0365053e5b0886f16ca00d40058b410b0218b418e8a1d10c2164494c86a909c607e4837845d07ae06cc3d9814f17b62cc44d5817f0b9e2ffc56f8e9d155234a42cc8a4090df2d8401a800b16821604316831d0b2221bc5a68b5d01b237845dc90ba90df16fc5b0431d96c200d418e8b6500162d04330886e863b2d8418e886f8b7e2d3218eca1d16c2196c43081b306391c6601a80d88a67340429984748e2b17b40248cdf1a5e068c7528a691aa51c363198e1a8b2300d45ad44c18ada29d20a7c5912156420c445413d986e43d201ac03516c204f43868b610982013c5628a1d029e1eb45b280351fba2b7a386c4c1006a2b7c50e814f0f5a2d943c28b61173a199600e81f8898300d45b08b41098204f609e8b0a8bc327f483644c1806a2b7c50e814f0f5a2d943c283b9105a09fe4fe89ed18e5053e5b08a1d029e217c5a68861161600d456f866516ca0a8c75b8b41181627aa0a7c03515be19945b28a1d16c21ccc3fa87f3059a154413f81f90e1a130438981e7029e206c1aa8b0b27b20e3c4ee414f96c200d4409814e89832d945548b4d16c21c6458f85e10e2a130238ccb4d103a00d456f8b611a422cc41518a2710de3a7238ad0fb1ac2266a386cb6104fe07e450e87330fea0b343f98575003a2c7c5a0862d0e1a2aa42ef80ab1ff225b44f88ced0b7e2c2a386cb61143a00d456f866516ca1ccc37e8b0b27b21c4c1c7870c84ff28745b087330fea0b343f9803515be19945b283c309c62d342ba8b1f070a09fc55486fd16161c4c386c1e713b909fe5b08a1d070a0d84399803515be2e3c2ef8333166200342f3827f1681199650e8b610e66213c3f98665169a0c7442781fd0a7e3fda332ca1d16c21ccc42787f506de0aea1c0c8551b4e0aee805883a841b069c43287eb0ae63b62058c691232500d65b080b1069245440588035143a1ccc43087f30e2214f43328d52816302c45b041e38ef22d72058c81d07023aa41068b6516160aec598803501622874399838f0e1a45e46a9871522160ecc768885f0fea0b342bf8fd903c624e44b0875916b91c563868a1d0e6600d4058849505760e0438a91791aa6006c38c4af58c5a326a529c5d517e51c661f2873322f23c9c23c87f502f6322a38ac733091a1c42386ca1d0e6600d43888a1d0e660e0458582bb166208345b280b1092a))) (q (ReplayFast.packedGroup 6 0xe1441085150efe1dd43eb89271102227c55b88cb11be23ec4c381d704b202540de93aa92cb27b481783851042249c2c980a5130e04640b4896485570f141e38a150555259695c89ad12ca285212cc38506ca4da415682588b3f21642cf8b5896cb21643db83de96b321641ef93130f7a354a5a2c9ed070a2084009888b1d852d0e5358a3317252cae3f987f50e261c442b6857506de437c10943df907a20ec1ef900a816302c43e34b238f4e1db258dc7431ba92bc64458a3314d61f5c49392b9135a097c0888af09527004c4f68a92962f2d347c38b40956f0a3c913802e91172c5c44590f29533037c2644a8f97d62adc1998a9892cb019408c488b93da222c7c18f288c271e94309876c9117222c58b800b18c62c6c40289650e661cec547496590c620141c286fd10362aa42f886ef00f608bc0268adf03a225945624b1b870a0cb41aa830501563c1a445c88b1e452c5e6008f5a952720745138d5a911727b46768927076626b409c851525720e1c3eb8c63070a2a4c010808f113e225c47d88c51116164c08c8065142a261a549c30506120cec01181bd151b227c54647d78fae2a4a586c2eb10ca06bc6d1843095ef017c02d865695cb1d1c0054ae38bfa1bda570d0591aa52b4e059801925460c92563c72b0441155e2ab865f0d612abe8b28324955b27b48174aab9ade1bda546c8df03ad2a2e440889b119621ec21c8fbe94f712f49e1832494f317dc2b24a758e263ccc109497b960a25ec53d4a5f9056297c41649db8d562aa456f89db166124ce58a8ab312662ba459d882d017e174c4ff8d8712262d245fc86648b2f289c425859713fd29b6316867122e1297e6aa8b7a94a715bc22c84d88acb36c42e7844b0d6215947ab4a4193fe25b42e78c3d1cbd27760fc89ab870a089a4c9c0d3161d26460d38ed889271ce42f880bd0aea1664402827b0096453423e84d909264daa266c6fd06aa06bc218842d24fa0a6c030815902aa1b8c47c84cd010525ee3388b06902f18b4230c6710fd9078e1b8810387ca0f8c6a940bd8e96217c2ba8d59017a17c43a5885f103615d40f1873f0db2040c0d28a69082729b46a941e388c217c43a5885f103602f41a785751006003c40284930826110c0058c031a8603ec08185c70dc2078c34c87f288c302f42f8874b10be206c2ba880322ce33fc08186e30dc215246ac8817162e354c3438460902f1d2c42f85750be2206c05e8cff02061b8c6ac88030016118632b805b102d078e32d86a71c561fcc5b28785173e337467140bd8aea217c3a585f10096300c26c844303c6201423040b9817a02e45c949579a2a0d346e249179eae4f3c4bb48479b2a132442348a590a6214641e917510751fa62a48d948fab1c4424585c5108a06041b5478f8cba357a3b9c969193240e23b2c7d520c51d162328e0e8e3315143b946ef870a43d236ac9f112da1a942ce469b8e761bcc3d28cb70dea2eac6a9468f900a4a4a339c7a50ed919be3d5876c8bf30f741a381af226e10b414d8fc4859f0cec16783bb0f3a362a2dfd07311463eb43b245058cde19cc453445d89ce18221f8c32923021fda1f4cc830bda120c7b7872f01a6170c2a6923c84cb1b5465a421f907620f41f48a4683fb402c10f400f900a003a0e2c78f22d103be03a90ae81af0dec1c2837103f100d61649332806720eca33900a801f003c6c180330b7e396a007c033001e21441d583df07ba0f848058adf1aa639b401a86990a961f040fe81af0b864a645548917166100d6019803507be402c73685f8806b0f7c1f08d53201621448cd403390a200cc01a83ed201620ec019803507da0fbc6a98851195a03ba01ac8511c3e00cc4288cad006a211c04640358066214441f80350d220d3c8498322811b053c5b1403590a2312438c8851006632b494c8035104e035a01ac85107ce2b4c136883d18920d3c348900b0d1e0b0c3774033806600d422e83810f662bda01ac03310062d8c58580131682003c428911903fa378c598862d07e22aa43a280350e6630bc2648a2c806b2b1434d81f910062d8c8698b0b15be0cbc5128a5f1516004c5a08b5b19ba1fa494c9087038900ce72d8b0b21a600cc34d808d273600d2046cb5f006607e456f832f0efe004c5a08a2514be2a2c5ad89df029e1d5c0fe82650dce1ba4282890712260c141819147011a21ca282c929201a4bb2132c32f0efe2ebc4c3896111b207dc0fa89371252240c67e8363060a04ec132877d233907f600986a48067369450e400f83fa00cc428800f07da0fbc8058c751aa5003e0fe800f03f200cc2fa85e70b9a21444028803101e2b7c2828aa90666229248bc333213914160fe939b0bce141459d48a58756209c5e280bf178e244448b8c6312fa25d42da865b08ca31d404e83e11c0d07f635481fd100a33620fec1fd10a232b43f08f7883fb20140fe488b8c5a23ba11dc37d171d07f62f3800f03f2209c5e285f10bea2c7c5ad8adf155211bc6db897712fe388c48c8bf91c9a2c2a077c7b32691003e007885100660fa4805883b07d6354c2a083e70756179c2fa88032639003e01983eb07d2354c428900b10761ecc6d283e703fa209c2f38bc50be217d400789b512fa03bc8f980ef1116475a077d3a7166d003e01983eb07d2354c428900b10761ecc2a083e7075617d42f3800f166e) (q (ReplayFast.packedGroup 6 0x30848ca412790060abc3a388051df61bcc39d81271d921c443dc8d5302ea090c69f85e70bde0fcc0ec8697227a278a0bac73b024e1c443c2871703ce1d1c1578efb0b5e27f44f6870a824f200c1578747100a1cec1b38175024d08ee56c8a9b15b602ac2e9867115e9049e0938efb05f21e1438981e70476007424689f112da244c64e897b21de19f4574423b83f22e7c1d08b1515d22acc11d8b3a87431f5c4458911220600c456a8a0f13d22a6a17cc9330b5e27f44f6888b0cca175a0bac3670de61cec244848b0486354c02683a103b21a342f38b0f232a05d410191db101a48620ecc747055e200c39d8243009a049c4028efb0de60fcc00e83a515fe4e8410181d90d1e26e417c8a2287e727545138bd522ae27d436a899f01562a821d2d195024e00749bc8aff2742027c34780a1044d0e863798d530e8e200c157873b0f4a24141019195161e0e8400e86970d364de41f99283093a19621d0c803232a2c3c3d28243024e289c5ea83a10b8a202c8c6876a8743200c8ba817f013e028456189dc86cf11943a382af0de61cec1ab83a506ce1c4c0f38203089e190c240921f0bde0e8406985c502f2042c11e876b1dd64702240c803100a3bec741848116161e3c488897721de026c487478f93da222c67681f9003a452a227c8051df6113c38589f112262b7c8778b0a8e17200c402848d003a07e45cf8e5b111624445858f9915bd12362eb8b49162a2ba459d832f1a69113e227921e86cf119440188051df61e143d287b91aa6113c24685af13fe27f464e89ed124e0d9c00e81f9173e222c2408ac925de043c61043678bae0d9c75d8b3a8b5f297c00e8a7e89034c94385444f900617bc069881b161e21b21d2c3570e76012423e8481074a1e943878dc0874b01241ab85f70e761bcc633933919aa200c40282af0e26080c8c48c8d02120694561886d0ed60e943b68dd720d21fc219bc5af193a2d344cd8d37163d0abe19b873b0f6e0d5c22786f3114a1f540078013100a0abc72d8e831662209c5e280130f6e1c442328e610b5e25dc4f685d796160e3c7fd8b40855f4554157444f909e214219bc73b0f6e1fa4379844f0e261f540f3871108ca003c0098a9f066e2cec5ab8b49108e2ba219bca9f001e1cec3db88a5089e1c44232871303ce1bcc3ea8013066e2c1c59f8b2d142e2b6c0cc8b591386196c1d59268866f2a7c007873b0f6e229422786f30faa004c19b902b01362b5456e8ad90c5206642eb86b31332261430484db023d0cde54f873b0f6e1bcc45287130faa079c3888465001e0cdc584884716090cde54f800f0e761bcc3ea8013066e1e3c597858716a61cec37987b70e261f540078b2f153e02fc388846503ce16d47cb897e8f1f2a7c007873b0f6e229438887130de6080c3ea86290f1e4a445528b1d0cb649a45168b371b9e2c6463383eb1cad2a963148feb13312a7e007873b0f6e229438884650de61f543f48013153e2a8c5538aa5156619749488bf2908f19745ac47e98e221fa44234b598bae34aa3eac7b7148e398c40587d496a71cec3db88a516121bcc2e6880316ae0cbc1c78a270afa26e45e981d106ae201440d884f055e3a0c5a8ca4724c50abe02482ae94431f5c59f858116a60ccc5108b57144e3fe4113896912e60e5c3be88d9121a2adc7464b45920e3c6a4e1c32f13852bc63d6885083fb21541c08da70f6607f2563c2f306a242b2036c06d00c12a360d783450be61d2476a80491c6a235c0688a5300c205540ab87c51aa615a45348c84942b219472049c58e86339a2efc0ab0bbe33422fec69f029d07862fe81e0923f38bc643474d854e0b6a1b3cb491c1e2cea0b7c35310c20bcc3a68c1f04aa07240b741398bca381208ccb4511162e0404ac9ed11160d9c1c288210a2a04641478023012a1f5c4938a6b16260ecc95c89ad037a04e444f8897138a504414787610f0114362f4940686cf222c04a8a6b0442046401187d7124e27b41c28821051e14541b3850d257206f483887610232008c4f683851042145414787d72835143608c802313da0e144108515051e1f5c11083671102248444580e707fa318c1e18027156e0d0c1828593130d0d9e445809516f2249c6318385103a0d84098863d027238445aa8365065a21940d783ab16a1096608c89ed051e0e1441085150fae008c5464221812a222c5bc89ed111608847c18b548443222c1c282211562318c117422191162ac41b38221159a096457383330a190966432834504b114364458ab118c614321b3c88b15620d9c566874316c10d9e63193d684430d9c4458a6b0a4a046401180950fae27b41c288210a2a0a3c1108b470c66399c578907084432b1c1108e3d029d0d9e2b688651116318c1c28ab1045e41e456643038ada15343f942ab820a041c2f9808284b30bcc8b28431034e31746a9804d0511046663183850612008404a87d7124e27b4410851502860964155888120e2232c4c3876106c60d9c0b4808f1ff60462155cc63070a0c244f6882102860c0c5a2888b124e0a1c1c3836702d2023c316807b0232232448f8b8107860ecc155496590ca44da155c027068509666318385061227b42c98820812b27b43eb888b14662d143e8824511e623148178b8118020e14410892718c6000404a83090b2602944b2898705560d9204ac02313da) (ReplayFast.packedGroup 6 0x1bfa452c1d90fae2e92451c1d90fae29f244fc7d703b222b22d4c1d90fae16a244ec1d90fae399244dc7d703b23da244bc1d90fae3eb205dc1d90fae02ea441c1d90fae33a22c6c1d90b1902060ec808091031f5c66b487f8fae28ba43ec1d91e1d21ee0ec8eb48c6b1f5c31a48778fae0764623487583b21f5c542487383b21f5c683486f8fae0764733407d83b201f2436c1d914c921460ec87d71ca5212e0ec887e80130764004484783b221f240ac1d910ed200e0ec887a8ff7076443a47f183b21f5c5c847e983b21f5c45347d58fae076445147c983b21f5c441478f83b21f5c44e406b83b21f5c03547738fae220239dc7d7113d01663eb80588e171f5c44d46f38fae2eca36ac7d7112d1a6e0ec8e5e8d1f1f5c74f467d83b221ca332cccf0ed5179e32185990179174e23785d1193516be3918c908b2f1f5c0ec8adf144a2c2c562848f16c5153e3da8e7c89e31fe46d182f489a317cc61144c9864e44fc19144c58e7a342a25fc65b0d1a1a249f4882f1aa609dc5d644158bda105224ec1a301a6041a246c3d306e90e3642b90ab071912062f685c285ef0adc17b444f83b20ad46de8daa82cf0d8c1b4813702cd109642c868b0db910562ba927b161a0fce344868d1aa50e9681c831120590e860d79074871b2f8c6a94367868a39ea1a9cbe5066f3aac90942fb8e7a120c2f68f48851b0d1c1ee8e96850320ec41e9133148d09663448fa884770d2c65d42218aea44aa0eccf5d14d505d63eb86291042182430582910a1204dc838416f966a3f6a096c4391282114a093c27904e2049408d84f100c1038e039807503c63f7a059c60912c2262204dcf1701821dca018c2af0de61cec40288030e8e049c018816f141a319c0ba82211016026c3c287110e2611f410181d904b202cc0718c7100be08ea071c01d26f2027c071812d0c3a13cc32c4259824e05bc39d86f318ce088440582af100a200c3a3803102ea026c3c2871108fa1c4c10181d900b608ea0ecc1a3231231b204dca0d1df6076400e809b09a244f48a08dd683b3283403a83531df61cec10e8b4b105627fc4fe8c9d13b601240d1933905f607646648c6d08fa02846f880990b2e0dcc0dc90e912f207e409882588443200c093816f141a0abc3a38031100a3bec39d8cd504421c443c2809b003a2d2c415823d93fe32744ed409b83f2026c4ff89fd1226222c66542218e76049c1a9881b02de33544018a0d055e1d1c01888051df6131414087850e1e20d412881d103961dc426d823d003a07e41b3809b044227f211ed29110962d2c513882b13fa165c4c2823c8503049c39d8353100a455412a82ed04771cec389820302de11f42328031024e28349488803055e1bcc63380750e8e3bec3b5876d09b63c0c785801d024a212c5a58a2706e60dec20a8821047627c44f58bc112da24f43e4823d8c1221ba0bac16f024e0d4c39d87a51e56218476482f3097e1fea0b7c1270e7605bc3d2828082df1cec093835302de218c37e804d055e1d1c0188803100a3bec379828d02ea08f49ad8d96851b049c018873b100a05bc37e82af0e8e200c77d801d16c608f65988b410c5a08de56f888f155105d611b820302ea1ee46a981a711c20bb421991e504a905d63888e4501ca1daa0b7c031100a0abc77d929d0e760abc77d8747024e0ff4018816f0f0a1c442328e83100a05d44bb8f57166105d640182af1df61d1c018873b024e0ff40b787850e2211940ba882f100a08f40fc888b26b508f6741801d1096289c7d181e5866e2cc20bac0311d060abc402854e82df200c402816f003a07e404d89fd1116396a04dcb9d013620aa0b7ce8310962d2c513882b13fe27f4501896d193a27b44cf82f924d616745b180e71f4600945a680ad10420e542ae8b308063049c1a98803055e201477d86f30e76090c0188ecd0dfa17bc4308f49071a122c5138d5301a6068c2e2810b020e196c264816f02ea0dec71581f9070a396a0bac7ed16c505be0508a270f0a1c4c11e8ab506f6396c41086d503ca2d32018c73b0486049c3a38803100a0abc77d86f3009a05d4244848b1aa605bc018801d0d2e0a341d083a50f0a1c4c10193790c46187404f84f311710e9672d81f9100a222c4fe938887430abc40281270e76090c026816f02ea122c3798d531df61d1c0188697100600740fc848906a628d48ca861d040618948dc82510f0a07441b3838500f627e454d4367a6b6306c763407b9ab60e144f8890700f50a360d3828c82df12cc0b740318062069c346828d8bce218c8ed40319006201410e8fa306ce1e4c51389d505f225a44b98c11174624344cc8aa101563c7456f833321ea3a345108bfb00620a34095818e86cf200c40282f912d2303478e882a85f3289c35290bb16990766212825304aa080c8f241758e76090c0938803055e1d1c4028efb0de62f7c76487170e22079c3c287b91aa634fc6ce85cd0bce02240ba8a271f46076435282f90742172c32d8c9721763ca217cce2b260a0dca0ecc1f905f20e149ad8ae903b22aca17cc36705f202d44f585cb181a30c21d0c37b144e194c94091f10d4a1da4291844b0b3625cc608896d121a26644f88aa1104243d45744367944e07e417c89f113ea244c4cf918b15362b5c56e8a9d1d5d0be683d881526b62ba40ecc333110d05d66128697146a)))) (q (q (ReplayFast.packedGroup 6 0x202c26e814713122614214896d13320bdc635809b1c6a2aa209ac63713fa27b44c2888b104207e41bd801d1eb61604330860b22ae043c91a4015900a0052047c08f026a045a00ac015047a3d6c0c78adf1e523bec33085810c6e084c4fe8a0313da26144cf814f1042182430585090eae04dc148809a84273ca477d86610b0218dc4158785042625a449e86091ae2053a109cefb1e521984415821316b61e2c5af42139e5218dc77d866110564a943ab8e17056a16043e88b1f16b6176c85f90f10b361fc4226895b1342139c304898b0f0227d4497418f9e5208f47ad818f002a090c4308733029e00c43d289050fe63d7c5218213039a1dba121cefb0cc20a8c41582b504862d7c31b882105221e443be8adf1c2e387472e42439df6198431b824313e90a8e31b8a030487267c5af8d39163d063e7948015031e3d6c11ec01d03f2002c5a082a2831f063c77d866127f9063e31b89fd13da08f40c78f5a847b208400e93a0831f18dc77d89fd13da053c3ab88210522280c4cf89850b021984304860b0a1204dc04dcb1f144a34e44fc402b93fe27f44b68bef028100564028f29005600540058f5b0b023bec31b809b15be2b1455483391da207e40558cf5044e25a41bd8dd28137026c77d800b103a1664511409b9df6002c7ad86610c6e201456f809b01ce3e8c562833116b61e2c0f88a9d144a1fb441588870efe1df41cb8a0307920f2c4f4886d1ae5026e33085810c6e2aa454785dd015633d45fd8c17044e25a4608828f072e30344cc818f16bd005639c8243100a1ce40158efb131e005450e85d9013620ac5ca878514e9026e7948efb100a00ac00a85d9003a263c39c8637047a17dc2b28b30802b201439c802b1da207e400a814e805720140158031029d00ae41a8f291df628ec00e8f5b0cc2201431b802b07fa2b7c59885cf111e026c5ad402b906a3ca477d8a3b003a3d6c33088050ea218dc57485f706ae01240a785810056006c5ca8279224227f42488ddb208900ae32591e50056288241acf291df628ec00e8f5b0cc21604402863714f2296c4ff89fd12da27b44c28c6b19da053c7fd860906f6136c6c9875115522c2c1ab8049106a3e9410d4a5b94f217ac7948efb147600747ad8661100a1d4424a882b0f0a296c5ca8ad91e663e8c10d878b1ded2b6677d86610bd62fa49fe4a5ba7d22fa452d4a798bd61d445cd4a3b9e523bec0fc888b13fa29e451d86611eb634840054a3b8bd63bec56c8be914752b6677d8d21270929e67948efb1f0627c44b6888b13fa26644bb87510c6e263c51c8b21292629e456c4ae99df63ca431b898f1fa233b47e78f7713d62ba4551418f856a063a157c2af16952d9e8708f5a91ef200c47b4493941a124a2b2c9ff0aca280a5b1c12506e52d4e5a9819c96b31e4c0f6888696af31943ea90c096a71e3c46a4b4d808a01644b341398272002a5a5c7b70e261db455fc2bf157d2d260e482149687213c3998af0887f10fc2164b4180623b4259fc77f167b1df43794b3b8efe1bca59bc7d5166b1dfc36a4b2f9b922082596c14b190d2c9605280ad145d2c56545883e931f3ca44c786670cba3bec0098f5a809f00c40274b0d907e20ec3d98f9a96131ce465243e187c200f2583c74f0ae21362337c21b289619ba0b9c17302f6042a582c34b1c692646962856d0ae626446a9491f869231fc1e8891f24692bfe43181af224d2bd63c887f08acb25b464e856495d330346514add855e053a56dc3c91f652ade2238ab695af1bcc04045b993c216e20eac1d50da92b563ea8a5483370f9c41e854d033651d40c1817f17fd2ace1368ca715652b2641e901f0ed52ade2428ab8956744bc41d83f7107d1a8603b80730d412a9e4c2897690bb0e7c42e4aa5a046354a550c46f11411ef602c894487ef0fdc3de8a8a87ef4dfc1fb4a9d83e22a7254fcb4119122b7a20bc6a11aa6105c41f4a9da19e34cc6254a9b863e027a545c3ed1c652a1e05a8e72950b32dc75591791aa51e0e02c878294fb170c24591da80e344a40384a6b9aa60f9423c407180e22dca532c0d5167a478252fc69b105d210e42b884294ab1dec3bc86d489972d5459c84cb0cba004c5a34a4b97c22b322b2c99f0ac929064ff89fd12c227b44c28ea30dd220843048803072e0e54284870a889f266c227409b8136161c64f80631482270c61986e90d36200c6dd82b50fd129062c3909b130e25841e58977133227f452a844e908f211c4654a3788620bdc1bc46ff865e226c48986fe945f1fec36a4a2d935e26cc4f68a01218641cc513c7d50da9288e7fe859694433e947ef4a17a3e210aa3ebc7d71685283e3eb8ab693f31f5c83849e98fae37ba0ecc1d90fae2a2a282c1d90fae14124f1c1d9148105060ec87d7028102e60ec87d70171276e0ec87d71fa916fe0ec87d70b7d07160ec87d7038909be0ec87d704dd137e3eb81d909bd0aa63eb81d9055127560ec87d71929096e0ec87d704b520663eb81d91031123e0ec87d7091d270e0ec8a86831f07640c749798fae07647a0493383b21f5c51b40a383b21f5c05147d983b21f5c3ec492783b21f5c6e642858fae0764142414983b21f5c0a442458fae091219ac7d70669243e3eb8a4a8eef07643eb877691c31f5c5d848b983b21f5c4f448ad8fae2fd2453c7d703b22c9237fc1d90fae) (q (ReplayFast.packedGroup 6 0x9b404383b718a109b60639147011d090e459865f0cc6087e3f880c7140d05460a880d7002a004c7ad8f29043e2c7c5af877516ba1a7c89690d3229e0a8c2f7865b1c4220ec01a85c4843f087c06b8f290bd62a0466a914e847b24f426e421f847a035c0a8809b002a004c7ad858115be2b145af878716ba1a7c89690d31616277c0fc821f0f7e354211ec0c516b5054606b8015109e053c3d3828081af031400a80131eb63ca44c780d701ce201411e8b310b0218dc0a889f113ea25b464e899f031e25820a8c63719da2d6c5128d5d02a108f64028b31047a035c7d18805018a00540098f5b1e52090c5ad904f12ee2c2c54981f921ca053a121cb1f0b322c2a11ec80516623ca42e7898f002a004c7ad85810c6e33b41c78b6717e627c44f589f51a9e25b464e893d133e064488086090c16456475385110a5a08f42b1918f12c6231404741518b9e160431b815118222614556859b0efe1df430484390f7a114a0a8c5cf0b0218dc4bb899902a216744b681e59b7a1dfc2ae41518b9e18dc4cc8977015a15741ca824281af00540098f5b1e0e3ca463589691932026c4028a9f1661031640280c501ae263c04d8f290c6e2cc456f8e9d1551035e40280150bfa454c062c015018a1ce404d82af0fc10316062801500263d6c794880502a2263c0f28fa301ae202482b814e83cb213c61740d78b0218dc06b84651d9e1c420a8c805018a00542f78c7716a220243e1832901bf1db40a740c5802a037c2f78b5100ee01cc3e182c106d61db406240df81be201400a80131eb616047948637131e0544427883710123e8c388846501ad0546402801515ba037c741898f100a026c00a8f290c6e020c0a88811101e4ce420b90970f8206246da8d4f03f20e3c8378b0a82a3201454c8d81029d037e402809b002a1ce4157814e81af3a0c0f240c58e5a053a04dc0150136035c0628839100a295c0a740c581ae03141a7809b02a2202406f8a7a82a3005404d90570fc1035e04d80c5069e005406b87c1151629ea06bc09b002a05445458c75002a05441ee90110136480479486370e8e035c4fa899f018a00544278fa31e52026c2fd898f0c6e34e41f783dd07562c245818611157905464228014818b026c00a80c502a2066e8dd8a4682a3005404d80c5026b054409a884482a31f043e181511aa504d654580e9891649542e540d7900a4c6a062c015221203140098f5b1ff6201486940c5802a4424402809b002a03145a18fa2818b3ca431b89f5133e4a444c78b1d0d621544359801500263d6c2c089f112da16742cd844b193a026c2af8aa9033203a458185b108ca1ce44ab91d8813704d4405809b102604d204dc01501ae026c8848013018a0f9c0fc8805274204b44f88b16825b241c4c640c5802a035c0cd409b826a00541a785f7013603141bd838f16060f74429842d01f2309a062c0d7026a17dc04d8b1901ce17344c7830d002a004c7ad85811e5218dc40e8ffb1a9e27c44f5896d193a2d3c49e859b1dc6162c304850702c2031409688b28137035c4c7801500263d6c794809b05463e8c402826c854718dc8528d38813704d42e680d7131e0054794863701363e8c69c899b193a2014a37409b81360e140fc426d909e053c65387a71591090e2c086371ff627c44f589f512da24f44cf859b0c12155c2888d390872114c49f89590eea139a11ecb31031f173c7ab8c3d14e6456209ac01501ae44244c780131eb616047948637100a04d40c790d31ff627ac492893d0c12136c11e83ab07ce20dc0fc918f257244c494c423d864a02d411e85cf166108f67fd89f1193a40a4598418f826a035c00a823d033504d6402801501ae44240c7834f069a04d211ec015100a063c06b910900263d6c2c08f290c6e0eac1f38a8b07da07e48c78fc12532095c55983f70e31066e41f9183207d063e00a809b03f2213c40280d7061a004c7ad818f0e96206c196834f252200344f3418f802a07e45498977100a263c7419472826b2c2c794863719da27dc446838f0681035e09a8805002a004c7948637103a035c7ba82f912da27c48ab40d7831e00540098f5b103a1a745238a8b06460afc06b8ffb13e225b417c418f802a20346d0814e826b00541a785ef01aa3a9474b83270d3a42c204dc84f033609b200ac09b002a3ca477d8637100a04d40fc801d1eb619840c78b0b042719842c0863719da0e3c4f889eb0fda25b4606893d056a41cc304860b0a621f543f8893f118e023c87085a10bb610e4283845282d31984606893d105e0ad4878860b02d227520c7c1f9003a3d6c2c0830d07fa218448f837b1ff61fb44f58c0d127a20bc15a86090c1605a429889d4828f1e940a7413581361f4400a8f290c6e222c7c189fd13d604d449e88051df63b447c788d90e8e2b9494c8f5b0eae1984304860b11060ad4220811521e21ba43f48a251005026e00a814703f2026c09ac5811da22b947ad409b9e5218dc00a809b13e225b467a8fa3028e07e41c289eb127a3bec40281351f6a3b447c78ae51e762aa47ad882b1df218ac351879100fa2cc42e78d4e828f3ca400a809b13d624f477d8805026a18dc00e8f5b0b02198430484db284a053a04dcefb1f463e0c0fc801d1eb619844028637029e1d5c410839506f638748ab877d069231fc1e89235123e035c0878df1190e) (ReplayFast.packedGroup 6 0x13c0058805028d002e00a809b100a00740188083009e031406f885f0bea003c77d800b1eb6035c1a7812d029e054c66780770ada1db48c087f882a704b46a987ab226645ca096c1a501a2042a06fc85f0bea1bf40d783550216037c0969339030610c43f7927a825b0d540d7885f154a29c206fc5f5035e0d5408588f910be01d42b68a7124f61b8c2a2854908c6055c22490e92545031600a804f10be026c0188083003a20140078efb132603140058f5b01be035406b835511f204b409ccd530ada1a2475e412d835e0354175906708622b440aa82c50582073c084c019289d037e062800b1eb6005400e8993013600c404185f5100a003c77d85c50d12135466180d78c5a20742cb40c5802a00744c9804f10be1ccc05eccb71d562ef46a9404f8062005400e8805001e3bec02780bd018a264c0a98d5301ae0d5440883290271035e00a801d018a264c02781531aa602f404d8031010617d4007881d01ae04b406f8257057e0b0c0b986850212317c5618f5b03f22e7c3168fc082e7005400e80c51326013c0a98d5301be0afc01889e1100a4ec40a741538d120b8a09cc14f0eda2b145858adf0f0a2c0206fc04f100a45bc06f412d903a005404d801d0062013c06280d7017a201404185f5001e4ce47f183f90582037a06bc0830bea218c0d790b511f229f40858df10d1217046a9940301ae00d4634871a81af218c2fa83790999031605e801d013600c404180150bea20140079091048629c443181af06aa4ce40b98a36817b013c00e809b0062020c00a85f5100a003c77d834f143e17641218f6d07a22bfc47c820f07362b4a027c01d1f4600c40738805013600540078efb00161d4c5628f5b0dfa18b42eb8b0b13d618441dc89e716b630341d58adf1fb63a5c5984031803a00543218fa3100a013c7ad83570bea026c0078efb029e00c45ad9421017a27ac6068fdb10562cc432d8a1f0b8617149c490cd156e364ca2740bd900a053c018804f1eb618b400e80150c860d5c2fa809b1ab620848ab81f906f6218c37e81af25522bfc9f880bd07aa09245388d530d121a642e190cd22390076402809b002a003c77d86a9003a013c7ad85810c5a2c7c554940f015616740a7896912da00c46068c9913e22d6c6ad8821218e07e41bd90d3166233647d28863096642d425f8d530b86152c88f401d900a026c554940f158a02ac062896d120e3fe47ad801d27ae07e2062c805158a2aa419f80ab01362c7c020940f103a00540078efb0d5227c44ff902f01ae0ff443180c515be04b47ad86a51ffa2e647fd8af9111e053c4ee897318220dec80d8b3119b23e94461819f185203c446783c9016a1f5458785251aa504b64028015001e3bec005801d03f2394412e8613029d035e00a800f13e240bc49c8929100a289477d8b0b18e633b47ad863f029e00743ab81f926ae3c641c389f8818b02ac4028349017a3ff4005801d03f2222c45d814f01e238f405a8aae817b356c41081f906f6007448f409b900a00542f8800f1df6026c0fc80c50bce217c3a5881b11160e144bb80d7017a0d34524812d009e3d6c4bd8f59004a2a8a027c04f001504b600a80c501ae04e40968f5a81af45ac10c86890415031604d81f9002a003c77d80c5141a0972062c015001e026c0fc8efb04ba026c00a80c502723d6c00785f127423bec7fd89f1120e27b45858f1b1552085c1ab8a1f15bd031600a800f0136031477d81f9111642444fe826d00161aac5884025914a0cf40128c131435031600a800f01362834848409b802a007404d817902a608dc50688630be23924062873901ad08de00a800f1eb618b477d82371661054e00a8179141a218c40e800f0136054c00e8f5b0c5a160477d86fd1f461ce43558b31158a053c5ad80d71fb62b7c4ff8a25066207c44898319018229020bcc015001e026c0bc426d806244a2121c015001e05e677d801d1eb618b42c0915713d6303449e8b310ce241b40a78a450c11054e00e85f10bce15d442f821902f21b64370808515ee493c0a981771fa505e62f885e710be1d2c40d8243003a003c3538e2b02f226a46a1873e848715d403a80851c860b7453442198e9615d4249916b04f615244ca409b803a3d6c00a85f101364694096916b04171a34209412d802a179c585862d19da0e3c09689f08137005400e8f5b0c5a17c40078efb013628345858ced13da469410b8adf063a082a10bc3b91d65026e00a85f11a3600747ad862d092a00540078efb0d52085c585809b16bd085e00a85f1234a00747ad862d0b02218c0a780d715be2b141988219042e0d541218a351f920dcc1bb82711e05090e00e8f5b0c5a160400a800f1df61714587865b097e354c4fe83d304ee411210bc8630be2003c40d92a9042e2c3c6a9421986f647c441082271372140c4f88021015a02944bc89610dce2d6a10bd2a92586354c508864c82a3085c10c82c714b9035e1a483d1123e0c94191839b190e4f6c7f68214818b0d241e8891f064a0c8c1cc839b190e0de415f8d56813733b44f58c0d13e6274c56282d90c222d6ca1083bd07761c8446687d50fbe1df47db4015900a3ca400a80131eb6026c06280d70b4a054442985810c6e2d6c5128adf161633b4197857d1f9e27c44f589f7014a244c4b0893d111a1b9c3748815100622cc46482430c16))) (q (q (ReplayFast.packedGroup 6 0x2c5aa8b7f00263c945c28b3909960b5419d435589c60ad43ea433b8afe18dc4108d4f13e227ac0cc819112da32746068c430b3a16cc2c58ca1056a243a16ac00b07fa50c215fc82100da315a15dc393032e353a140c5871e7e268c4c5860a84e711fc240400f801e1c42009c01302f109063a780490be6425211ec00b25b905e60058b608027004c42a87a702f244cc15d4179802621545dd40cd979a297413b8d53148e09ca009c00b0f4e05e41c38b13019a0a04005884916fe2ac400982c126ba450a0bcc00b019a2ac45aa87a70ed6136c00982c11672161c6928807057e36a467a40cd801628cc3d3876b09b62c8c00987570fa208f43a08d2504822e1416a8eb9019a2dfc15f88571312262c589896d13ea05e493542d580161e9c591876b047a090459c8b5509b6004c1608551100e0afc4c2899922b109063a08013070e17b412085170a76470483588ab13c21bda120c5ed0fee0adc14982f50092135c26c847f20d508f60058b550f4e1dac5938eb90482176c11e424180162c9c5aa84db00260b0459c84cb0b0e09045b591cb154e0afe005801305822ce42c384cb16fe29bc304424195da1cac007423d80161e9c3b58a431646095c009823d070e0a045738b1310922dfc5378241148e09dc65e82bf15fa1fdc8d683ad06fe0d8c3a18929138e2b32120c7a70ed62114120913322160fac52e8d5304e713dc2a1944f0b95090600587a7108a0e1c5eb8b7f16260dfc1d5882113d624941b18257164508f600587a700262c9c5aa80d51b4221245bf8a6f047a21145458fcd0ed508f60058da110922dfc18683871626209c519865b148e29941508acd286220846a7833b047a27c40cb8191126e266448385590d62154c3ea878f0daa24c474a83cf05a908f6005801313da046488581fd14de208207dc0fb011908e62b784d281f7002c11c8a8907ce03ec19582bf039637ac1928ec507f207f41c0820904820d2c7f886f726ba112c139943106a908e61f380fb065608e40e682bf06da11e211cc00b25aa0f9c1bc837b01f60cac76280130472104411e8381148e006c6b381c906ee406437b80750b96171425d845e847b3b1407d81fd021e0dec1f3832b058e404432d80130582452c410823d13d510460fe83e7065610441c082c70d424042208c00b03fa0f9c1bc832b0026006c6b381c906ee01d40bf849120321bdc2258bbf06a90e0610a87ad15da1cac808854924b2479a11cc00b03fa0dec1f38325065632a41048241069608e437b844b04e628241aac013104e452c5e28d8f104109ce52385c52022172c25d87b30af103ee1f3801301f60d541b840fb801603ec1f3801304e601dc16182bf056e404481890f90aba0dcc20883f907021a8406d85c101aa26a41af85010e86112422a8a968abb002c00983e701f609cc1619011056e01dc9dc8c8700ba14042ae86a10b82112422a86f10aee1fdc96a427388f209f402d8c8681f70f9c009856304e603ea2b1d28106ed03ee07d855d83fa0fe600592d481f73b1407d901107f203746a987b30a8b002c7d343f99d8a03fc05a800b00260b045b98b3914de132c2c38d0d12ee2614304875f130d03fe0058b8481f7002c00983e707f243e405a82c10cb6060c5238d53201e03841a380fb01fe09b459c8a6f162633b44f88c9d1a1a4af43a08a6886ef0dc41bb83788a5b16e437b406d80da1db204fc0af013d14261eb830d202240c47708c451cb23072136c00b107a09b442245078016415c136926889db1f244e64181830a060431193d5013d13569a18060899b1ed46a944bf80162ce443c8974887f10fc21844b3823227f4688449380260b0209ac19b0269118e08c89fc887327fc1378d108397072c471442592c2183c0df84411005105e55f925f06e9104e2c389d6880705641d443f9839a0d546f5422d80ea01cc53541d58776138c3598a8308061f540ea822c8203035475285cb091248fc74b832b1ace040454d81251df90fde23f8d5287e3359c0ca43ef87ae49a20b3d06502cd0fb638187070dce11d21efc76b14861fda1dbc1bb03ad0e3e3c688a2871b225c5ce438790ae0e1c5bb8a46870f215c840838c86ef052c00b40858aea179404243578fea1b143fb4355965a0de212dc38f260e096a1a7c34714f50d364328e2910b90d2617989c480db01b43b543419c4a018217cc86505f20e7c32785730dbe108c3fc42f9824e15cc432919710ba1fbca15412790ca0be2036c27704e2049c6a984ed237a01b2198c3d30f950cbe3be8a2685f3466441242e390b23a0498983df0f82354a16ec0831e7909167da87d504890b166ec940a85833d6c5a342af87e63ea2148c2f320cd09ee060888084db402c43842498fbe0a3c28786f284871ba4401410586a202bc08242379d5646b210cc3d9085d085e0ed873122f5082e0c18f5083f3002c57341738c6205ca0e7c2f706e9002e0058f78831b16044ec41799042430c148851313f105ce4c48dc682a710140b1840a81bf179406f41478ce61e941f840e58bd206bc21240df89061cd468c8f7301b6171a06bcc5d187e17fa062c2f11db1026e0358900809f0bcc9f84031831a0ef449d401593e227fc67680150c66295200ec3b904b5005683988cd0fa9003e04980e48017005400e85f50062013c42f80c500161ccc40d834f1656) (ReplayFast.packedGroup 6 0x1d9c68084db12be16e400481290372354c045847f1c5913962c1858517f610f44a4881509ca1bfc0e98cea8ac31b947388961130e196c330866d0cd626fc4ff89af207a275493c82ad0e461d9c26d85610b8e1894135422b86aa132c9f5407f84520f3c10986e500163c840fc81f103320f2c1e4807f110a35e452685810b0a160c2bf866b135e26dc3f887e90ab2318c4de891912b622d468081bd0ac60c6474680c680ff07e40cc83c9079608a410981f107fa0f3c7908bfb0e461c842b18e5b0c6e1e9c03f80ad072e089a03fc7790ef6295419a873b0faa2254480866b21e2007c03f8e7113fe21cc476822a8f4f02ac37287790c6e089c51883970b0a160c52a86110faa34f461690f0833308a410981f903e2002c2b1888681fb10040cc8bfb09b20cf46a780fd044e19b433583bb014e289a3c6c5a920791e1e04583788f03143c28a851320c625ac6d847538e3a1cac3a9476f84ae1d963b384db0b8d1d5649e8c4e87eb0f441b88f6d255210ac6f583f48ea73624109475180e6072c071474d9e4219842c08e708e973ebc26e4747820203549af87148e7f04a41b9473990b64b3239ac1010e671c543d891788e5b3c8428b85db19ca0db238cc2bf0b851c5634b86931aa51bfe196833f1d2e0aea37ec33f05751bd605a80d51e220d520c8c1970322289a378c23d081241441144591948e16420cdc855108103a654587c1033603a2283c7cd0a0d1b8e3728797180d1b16316858121711b0e0bf8d528d571ecc42146a78eea0f3a083c35108660554083423798d208da352c20f222d1a8e28787de8cbb17ac6a9418f8cba063a170c74d05c1051e39581468d0b122455b465787a21a12036ca5d00d9186653086188c07180c35346538c06195a00bc603002d04be301812e8c43180c32944fd8c0613f2160c6210581187630e82c08d434de4160408b81160b0227ac4f50581185630a82c0823b0474160412382460b02094c129058113be27782c08d2f1a5c16046878d0e0b02341c68305811a0634082c08c93192416046478c8e0b02322c645058113e627c82c08d271a4c16044eb89d60b0227dc4fb058113ce27982c083b3006c2448cf8831f189c0c740218042076234fc62d197d128e2ee8764893f127c251424987721bfa012c37d0049008e01182488d3b0f245ac4685868e40ca13dc0c304f5197e2c38aa086a71cd41a9464b868e36ba321c159179518c62c388a08a17142c6fb462b90ae2c32311c0211649038e78680e289a3134426740b997f602e2077c18501dd17e642c85f88c371d3c38a4619909a2ed230bc6611cd5184601189788c031d2448a40cb8e7a032a2ffc721159517f61ec8ce084e71a74139434fa2ca0d3a2fdc023141d17de3978a508beb179478f45f190ae412a2f7c74911ad0a563978294853f1cc414f45eb8bca4692147c7ad235900be147802e8bcf21245ec440f8886404a0bbc177081d176622a88aa8baf3aac82845c78c320b022e0c61b058116e631182c08b630f941924599a0120b022cbcfa907e608142cb453d8b9614f4666845e8b2f03541a583268b170ed479082131c120db2064c3b5042608a439080c88acb0354361409fa89e027a04aca39012a27f2005c00b1e95035e00580d68ac7002c52544cb8016132a2aec00b1ddd156600587d68a1b002c286416b801605aa2a9c00b1f0915260058ea08a87002c744453b80163d8a29bc00b1e85145e005935c8193002c0644511801651b2280c00b1dbd138e0058b9689b3002ca1844d380164f7a248c00b27491206005932a8823002c97f440980163e7a013c00b004d0d7e005835e8807002c434440180162c4a1e7c00b16e50d6e005835a86bb002c1ae43b580162de21c8c00b10cd0e06005886a86ef002c438436d80162c9a1aac00b16710b5600585fe857f002c30042bb80162ac2141c00b0ea9084e0058b6a836f093c1a8804c83033ce4768405780160ff400987d116aa2dfc792863705aa015c2e6935d0bb62c9c7658b6b03022bf47c2917107660dfc47785370f42196c356866d13e227ac4fb87d51d4a244c492888d11fa51b4204828306c5060600582d500ae004c9ae85cd16fe3c941fe818100162d541608361042506060058b5516fe18dc0098f25286220844f58c0d036e3a940c08b970c2d06de32d86f51cde2e54417827701164f4a02bc00b05aa2d545bf863700263c941fe80570cb6198416081b70f0a333c7c283b5075650c486b41b78016004c1fe8b5516fe0b5402b8f250cc20b0432d8637057627c44f58907124a06047c2800b16fe2bf41bf80131e4a0ecc5aa86610582196c1fe8ed125f63f3c43b810f15624b743118c2104763b4c06d81b71c25060652e8bc9057e22c45e482bf1132100c0c042bf9b1a022a0c0cc351d1e30840c08d528577002c5aa80131e4a1984160865b16fe18dc4778b6f2215015e005863700263c941fe87570fa245c4885836d1942138c415882f056a2e54573878507560afc03583550fe223ec4e587a30576015c1339431001618dc51988211a9e27c44f589f5033225b44cf8ab10a22478c2cd8acd09ca21f215dc00b19422b9c41783ab056a138c15d8a330daa0e444108d4f13e227d40cc840111da267c55886b101aa478c5ab832b159a1c8c0f381d4857f2a0c4cc89ed057d0db631b8b3285ab)) (q (ReplayFast.packedGroup 6 0x16e41b2837d8b86172c2f480b505760ccc18b4365888e3bb2174d10b021e46c44d685c5125217a448386ef05750a7e34085c70c3a052c8d88c610b96111c866848b09fd0a3e4b089ff0eba2e72143c6ed0c4509be2c08ee712c21bb43b0875f113a24aa11dc92913fe08ea11acd7f047a07e48858401075a0f3c75c808d1d8a046449b89fd04be124c2c0811912221dec1be81f9075a2fec7cc81e7051e084c28886e503ea23647ce8903015a08d487f425f9d8a10040fc8bfb1e4a226c81e890704b508ee1b28363022604443ae825f0daa20cc33a87d4846b075c46e833483d70eac217842b035e0d72082c865009e1d0c1798b1b009a06c4163824e81631cac0584009801235fa03fc11102262b52004c0091e4a0f3c03f810483b3182479886b280c73c84313858104260d54265850101fe0764031899b1a52456423784730a15041610986e50926396c08284930b023c8472d86290ef2084c3728bfb0c560e1c32d835501fe0764694806311b211bc4b4845327f2250c19a41d981fe09aa082c4d915d501fe0048f25092605e47908e5b00de151431485810e561eb45788857080213643788ced137227c40e8896d155501be79085170bb603fc1f4836c801335fc00481790e560f3c037822903d6442c1438cb71e4204142c0816300fe0cc40dc81290d2e07562dc861d0a3626ea0dccd5306b20ca43c3416383b21ccc66d410582f21cac1148287196e3c84082865b0cc2336c3968e5b00fe1dec3bc86370662058c4b689f110420dec1b98371011604a44f093e482c718dc68b859b0b3a0aec22583e90a5a0db40dc844d0c45041611482871e4208ec4b4899711d2240c0b189ff13fa3b9c4b089850dda1d7c08285150c7209ba082c1790e5608a47908cf50c120aec39a83e90e5a158c1b6810527f2166c78b859d0d6212ac3088623095208d20b1c23b120623a44cb896902f21cac1148bfb105620bc15a87850eb21d6c3cd8f6f0e26268c1b6810503ce262c2ed93f904de09ac67a86b30d62182415d816309521cd403e856303a90a1e3e88f2117f60d5426580ff0afe1e0411d8969132e240c9fc826f1b62064434d86b11e6a20ac15a8b57092e1d64694426f8fa22fec31286371d8a1e0c39c8e93080108ee60688d90eb220aa0f5c06f00a104163bc8e5a81fb003415d406f80de35fa064c1a9020901e6104807880df05e400480c90e623c841e78bfb01fa01bc1aa84cb1cb645140fc857f0c6e10e434d89610eb23442037c3ab14321cc465b803b1aa607e41e1910b00de080c0dbc19508f212240bd817f0b9501be3988bf70e2e122403781db032901be17981b700dd03f60bc8a190e623c8472d8637032232dc07e8d5303f20a7c10480dd20bd06467908bfb06aa132c52f40fd9e4218dc17981790e622fec65b8d5301fa1e143ac826f0fee3dbc876871312c215dc10185810a3e1a8438a861c81fb1dec10e8bfb105a435c4ff837b070a0e5c483910b066a0f5446e8ab505760ccc74683b7110d032600481790e622fec20080c920a207e438981e7003a3a2a064c40102f21be44138bfb0f0a3aac3d780c903f2138c11e882d13fe2814483888d04b6396a064c4011e4208245c384650192442c081803b1ffe0cac1aa84cb057602d429a40c987663e045e782bb22da0d52004c82702f23c841e78bfb0426002c00481eb0192100411588071d8a0e042a2877b0ef218dc3a180fd05420ba43fe87f5037a1544164837b0fda435c410866b09c627d40c88565133e145c35c40fd9e42209c00583cf042608ac0bc88071d8a08ec3a18637070206c4177827d050e0dec86b83ab09c6478c15d851701f908ee31b8401104e13647e790d7057608ec271428789b22eb486b41bd8e8606c43fa82c91c6d03260bc8807001203241e78213045607ac1fe821d00163c8476281bd03f20f441a28325206a43ac06e80db0e2a11e46a984f5024612142e3913b089106f63728bfb050e27f481e90f11c2e0f243e487d50fe2257c52a902f072e02b44f889f3120e3b9c4b089c1061221f40de8d00850f18dc3bc877b0eea2fec60889ed13b240bc52a83350de621ec4d28287207a43c470b83c90fe10a1e0fa8bfb13fe280c4d8899f1bce315439484a50942126c2d186b10d7202ac33689e883d7442c0bc80c9079e084c372800b1e42201c76286370902463c1c289f30b0a160c3f690d7138219b433581d3878a04ae3e4855912be36b2064c3cf0e9a084a004c3cf1e4208a4004807f9cb613643bd87790c6e208420489b913e2089c0e98ee70c4500261fe8051221608a41e782130dca002c0bc8f2100fe0c341e8822b0b4a405415d85170ac216042c180091bc227fc4fe8a03136226f44cf812b03d635e462a8723019201a4272853283d72fec0f5887b14aa396a064c3cf04263784501899f13fa26f44ff89b10dca002c5fd80c918aa0a1c29386b10c4a18dc39c8ec4850f11d44a4894d12b61f2468090a7050e18d2004c5830b0a0c341fe910b1e422fec336866b0d1e00244ea87e9207a252c4ff89b1149a3154391843c801316145fd8f210cd6160c336868f0cb608ac80a82bb07a20a842728009092a1c8c02082bf149a170c4db846511e23e4437f8a4e89cb095c1568f9306e23b141bd863721ad00261b6865b0b02160c2c286e517f6139462a89af137a) (ReplayFast.packedGroup 6 0x191432491f100c20bc40a7871d0e561d0c109822903e207ac5e8414f90ca39043fe8331285504f60fc80a309263c94082800900ba04dc4038ec504d60f3c3bd854506c22fec0cc83ab037a07f415d90f5121226cc4e0823904de1f1c10986e5027a15fc1aa86810c3a053c51a8287981e3152137c743088d08e609486870c3907f643281af03da07f46a986870e7e1b7c2b991f083fb0e841b681af10ca0baca1485730c0a339c9b0850d0bd21c7410984c306a907b62b686830dbd06f605184931e4a07e40cc83cb07920eac082800900ba04dc4038ec50a8a21941e78bfb06f60e5c52a87d50a4a06f40d783cd03831cfc6a941bd90ca06f46a98235034e0d7421641bd89260bac215835d143206f20ccc00900ba041409b80a3100e3b142a2823303f2124c792826b079e1dec5fd81ed03fa0dec1cb882d110e29544ff891313623b9c18b80b503320aec74680b703761fea0ccc86509263c940fc83cf035e013c11481990ea61f1c0948687038108ce43281f90ac60ccc3a182f3057639041988c3e83fb21944038ec50ef21dec2498f2503da43d418282bb035e07f4119857f0a1a0d5434086dc846725844ff882c83fb1bac14341ed89263c941b08bfb1212240c4e08c0d174620cc18a83170cb602d40a788d90dca084c39587c70252069c0e0c3d5030d053e3ff85850b06171c26d876704c6070447b4137820a028c02e8009011a35ec3238738820b05e40fc823d0146124c27183cf1e4a3a2c2008bfb0ef61de426c889b003a1f644838ee7200e02b43bb40c585260b947ef40a38146396a059c3cd1aa5028e2c081f900120f3c0a78545026e3c940598229020a219411c80a3035a069c3e3821303e227644d78a4d18aa1c8c232836d0aea1ff426882f10cfd028e1e781f900ba0d842c0814f0a8a1dec31681371e4a02cc11480c517f629544628239020a09ac004826f0f8e05740f68c11130a279405182bb03fa0d54338860b0c12045c3af900283fb1f1c40e91870465028e5fd833901460db20f6c0090d52031408283fd079e1de45fd877b0de623442a281f900ba16040a781371e4a02cc1148a55047209ac13787c702ba067c40e88bb11d625dc4fe81ed06da07f41aa91870466177c15d423387aa219475e85e90ae61b74321865283fb160433885d1106611ac1e487d483db04140048545079e07e402e8581029e1dec31681371e4a02cc11480c517f608e4135826f0f8e057437c8335134a22544328775092a15d42b187270ffa0b3419c82bb003e316498c823306aa196c0f684df03fa182219cc62d03f23b74447835484df0f3c0fc85811e4a08a411c886504260ce40f889d923e226bc1e68a4d18aa1c8c1b6856304421f3c2a68699263217342f282bb06aa19c42d642398e561d4c9c78212818b04dc792810504d6151400480b3045218b41e7814f103a160402e81f90262031410986e504de018411c83390e3a221219cc573079e084c3728865045216043fe87f305d631e46a9854d0a961474268836d0e46221211cc57310ca08a40c481a7035e0aec025833901520a7c3a0845904421ff411c82eb0a96354a137c13110ca160402f82f10ca609bc0c481af05760ce4054829f05d315d46b2429f85760db429b846684df2194a148ed9036226446a987e327de1b7a062c1310a8a00240828865029e017439587c7034e09bc062806084df04140048545029e1cac3e381a710ca02cc31683cf0b0215cc2b18397015a299c18285cd12061b8449e88d90cb63a1a135c545001221940a783cf17f61e14005872b0f8e1fd43f9815d05e215cc44b806102622952082c0b3045204dc792862d03f22fec2478400816704dc7928545029e160402e81f900120f3c5fd874301660d54082800b0eb2286465b8d53114e08d4200410581660d542a2814f0e8604dc792862d00ba00240828a19196e354c11a84e30477136486b42358e86219417981a719ce3b62082c545029e1d0c09b858100ba00241e78213046a21941798c5d19ce06c48f883cd020a06b42c442359e4a138c41689d913f902ce2a281371e4a0f3c004867101663c94338862d0b0207e444782bb03fa18243af9177075630fc27141fd930a1782059c62d0b020f3c3ac875b016504de2a2805d03fa002203fc5d106d901760fc8009079e2fec88582351afe3ae40468ec500ba124c058862d0b02084c372818d11b2268c4d78903131601fc09b82f309823e6c3778c3f057504de249858110ca08a40f888850e121c74391846506da15d411084d126a21ecc225900b1aa609ac98c81a717da124203fc7970f321d6c03f907680bb0f3c75c8ec50ef21dec88581f917f63c941e1805d0c5a09bc4ff823b07122e7451c8c4d14aa1e7433b87d480bb3c9475c8ec5011a35fc11a910b03f200241e7805d053e1cac3e381370eb20a3e2318b9c826f05745fd880112c224b44ff828f07860da41b18137071a295214fc05d221607e479283c3079e4ba4109405d801207e47928eb91d8a35fc11a829f0afe0d54340886500ba16e430e86450c9201841b282f10b96170c32685e90d9238eca4d84b680bb15fc1aa868110ca07e4174805d035a192436e85c70bd20d9459442e9a2160f0c174429fa2160f0c14f44478ea608a21dbc33305750a7e2bf83550d023b14885927d0232244414f815905d2))))) (q (q (q (ReplayFast.packedGroup 6 0x5640cd82290be23c940058213210a3b141bd836d01061c8c79e82bb0a6e01040fe839922160464095833f117627f41e38165106507f60ac819b01063cf429b82bb042608a41b687230be23c9400590851d8a18941bd83cf00c219140fe83a701563db47fc81e712d22f9c95a41fd8b020cb40558a6683373ea41a2874318ba04140268b8b00c105de0049085011a029c02e80df0332459401d872b19b600b437b8a85053a38c491c40f380ba0384053800910ca05e40bb80f301be2a141ed81a701ba00ec36f8d6719b615cc0f0895c81e705dc07080a70012219402e85f1033603cc7d4834505e607ae62e804d051206c20cdc3d9081a06c2079c17700ba0384004886501e61fcc3fa856d05d610740a7d05b1aa503ce004805d01c208a42f88f250016084c0bb837b10ca31e40a782eb058e25943fe8ce701e60aec2ba885d221602ac19f836d1d8a0c143918119120604ac4fe892502d650da0a7c0e1014e01740048d531d32028c0a7417782f203841bd800900ba1c7439587430e8208a4041836d1e7a0aec05185370082442c055833f045e242c46081618bbe03c40b0812b845208bc48489c113660f3c10986e506da04f42c085850b060e1c37192791e4a002c095414f85760f3c10986e504520dec432856d1f621b7c0bb841f08460c9496291b10a8e17042c0813d81560cfc7ce40e1814e002443280e10ada04f40a784d30dbe023498c817708460e7c6f282f9098e151c291413d8012029c0708075027a01743558f2506aa05640cc8213001607340cd9085011907362b688651c821fcc17982f10a9608a403086450a4219c4268836d0e464b6a0cdc57f0e861d04114836d1e5e16ba0ccc0090ada21943d791990fe61cac046413d879e05e437281bd042503861bd80a700ba00241e780e102f21b9437586ed042606643128e5b0e56451411483550ef61de43e3813d17ca188c15d833f1e01066639588650f8e069c5f2854881c30d542bf805d001217c4070414f90ca1b7c26984231ac90386792835506f6029c02e8009079e053c88591f1073a0234762810504d608a40cc82bb0922028c055833f0c4a19142908cf70ce225cc070890d1bf506662b98865069e06bc66082130dbe0db43918ba70c89053e1aa837b00ba4594053800910ca0d8446c89691206053c0468199057606bc1a3913720460bc46a983a701a238bc0c34199876208bc3a18228829f0dec432839f0ae6193c36f86d9035e035c15d822f0451029e0538178826f459421740a7900e002402e85f10012017476280a70e3a1d043958213029e0f6417589650a6e002476280a70e3a1d0439582130e8608a40a781990d0201741ec82eb12ca0aec43281cd026e1af419f819a839b017476280a70e3a1d0439582130e8608a40a7819900121a041b683d905d6259415d8041067e066c31280ab0b0216747b8897283370aec051800d22150666792826b06da0f3c372865b25b60d520a7c3cf0dca0db432d800920160fcc792835504d64b6a053cec50012219402e83cf029e084c1819165014e1e143ca83571e4a0bac0cd40a780ba0024432830322ca0f3c762814f04261b943bc877b0cb62fec0cc8d5305d625943fe87f5057615d435e86c70f6a0db40519275204610bc792910b04520cb41bd81190e4626bc4fe92b50b5e344c371883306aa11a41e3886f0d021a3c053858f1f3906661e7821310ca01d403986910d0e1a3463c8f2506aa2c6c110822906da1c8c32f864b0a75053e3e38a99230e01cc343817f0306359c8c1813d08f22f9419680fd221504f65f2849081c31c743958741042639e41b640a38012219402e83d10e720234070813d0e7e48d41b88123029e018417882691322354c2a680a2829f0f4409e83710e7e21942b9814f1aa61a0c27585c6827b1ce407d83d110ca47c42b9813d06f204a40cc90530d0203cc2e3813709d6354a0ccc57310ca0c94195841d083e04dc0cc86de820b21941a440e18e723b1402e80fb1e4a09ac0468009020a1ce407d886501c243f43a182f30bfa06c2070d1f10ae61ce47628865057608a419f80e101e604dc1f986df0db206242e685e506da01040558afa826f0bac16387f881e747c42b983d110ca3db4195841f0c0a16f436f40e1a3e215cc39c80fb1e4a219415d83cf06aa161c33880e105d64d8467382130e3a1d04372813681c30aec114833f23e215cc39c80fb10ca073436f8189034e107c21180f301c231fa0e6d1f107a221940cc841d18fe28ac0c181bd8e561f1a0ccc57319ce1fe49f7872b0f9d04f68f8857307320f44432814f04fa04f40e684c90656107c07081830dbd053e17582c30ff104f61cc827d07e6073436f841f1ed90416004805d0e7202341e8886505760f3c91a8371020a0bc4175827d1bd60fd4195842702f6414c6a983f3180904161e88865085e06b40d38017020904de845836c820b0f44432842b068a08a4196842f034e06b40c480f3020a4b142b9806104d20dd4165812f03ce0c7c36387f50aa21cac3a0821306da1b946b4853d06a9041603b909305860cac1ba812f277103ce11487391d8a0f4443289911aa61ebc2a0854d1c82085436c8741065617341b680b5008203cc45d8c11202d028e2a385c680bb0414004805d014604dc4038ec50a8a21942498f2504d607e41e78233027a) (q (ReplayFast.packedGroup 6 0x2fec2928ec50fa2125407089fd028201dc157853681c312545fd84011d8a1dec3bc80d720e640f41dd87d514aa03847d4853681c325b40568ff881af27c44ff878c814f002400a856d00ee028c02e849310aa179c3d9808d10821fcc3a1805b09e1005600480150d7a1afc32d8625014610041e780d70d021a2c1f9868d0b023c94070842105ca1fe475582130dca029a070cda31e4a028c02e83cf011a3b140588213001637842a989fd208a0b0c93640d7802a017400480e101ae179c80587ad011a08448d640d7801201740518401002a196c06b83550c4a3c9475c80a9879e028c200805d01523b1206bc62501ad038600480150d7a1afc32d86250146100402e80e101af124c323817701ae3c92070c3cf04261b941aa857f0cb6028c20080df1e4a180c005807318f21fe43f9871d174e0db43a780a705e9037e1e786e50afe196c02e80090bce402c04687b50442261c1b689770ba233c200ac05d001200540718f2480b7017c02d8652802b00540bc88071d8a0d5431280a30802017400483cf015205dc676805d014610041e78ec50152035c33c867b104e15fc4f889eb12da037c2a9875911b1037e2bf8bfb02062b040948d53054209a43ea81e314aa0a740568d1d0b4217442258cf306d9035e762882722e2442c0818ac10252354c13482e503c60dec2a187850016084416540a98afe2fec33891712216040c054837b0726295406b89fd130a3ebc30540d7856a16fa054c67108c220843aa89ea814f25844c4860b0c12043c3ad917707560ecc560910a802b05e4403805d0c4a028c2008009079e3b143bd877901ae05dc06f8d5301620a8405382131e4a1b9400585530206038406a82bb002a0b0c15b80a90b86119407480f30d9e1fd2054c6cb0d9249b200acbfb015211942e185cd21a20052079c6e505421de43bd8bfb01d202a41618ba081534f2437285810ef21dec0798c5501522bcc41540a98ef619d433b806b0faa23ec52a82630726430c054819313e627d40a289c10c0e1d9a079c581135e28b433a904481d32fec38e87410e020db451686751b09038619582c70572171436586c90ff1037e004805d0146189406e80df01c2038e42a8b1481c3084c76283cf1e4a002c2a981030656079c26c882113e226c414340df80ba03740ae80730012028c762862508020f3c5fd80df026206840a68a55030e0eac08180e922163c941bf889721ad037e39580d702ee3b1431284010ca6148437b81d10396106c7d481e305763ac488540d78c4a017c02d86531f520aec06b80dd063a172c36586c90bca037c39584890ffa00b601682990ded037e2498f2518f2002c93687f90aa60a6c07140d789263c9476284011aa602c40058553020609a41b8837b10422d144f840b18e562a12053ca8b0a9d028e053800910ca017407080b1104a3b1406b86df0dba15cc2b685cd22ca10bc21682f105d60cb41a380611aa60aec051854922160374006811d030d035e070800910ca02c4412808d014e01740d381af0576028c88581bd01ae0f741ec9165083206c42b6871d0e861d0436c853702c20b5206bc3cf04261b940d782bb035a062443288251d8a04641c288bb01be1b6406b82290bbe0db407983550afe04f206bc19b01ad037e0d782bb035a062443285750ae60db403085df05e2446c11440b181c2029c004886500ba0f3c31280b10c8e10842c082f101be03d40c481af0d9a1b4415d8127025610ac1968345045202ac14f874102f104ae0d38eab04261b942f387851e4a0eac5ee858122ee19c42e1835481eb0024058842105e2191c2c0805d0c4a03840538865079e10bc2199165068e15b40cc82bb0dc2084c05585cd0dca44e206fc8650ffa390436881368163189407080a70012219402e808d1d8a03d40cc872b01621f1c8b28f25034e502c217842d05e20cb41a381770576037c1aa84910ce233dc0068969221624f43a540df834e1cac43280df01ba336c6b3802d03c21bda07acec5011a0384053800910ca0174095836d02b217c407a81650ffa06c4368821882cb0bcc178808302ee3cf415d853702c903d6792874301063cf415d853701ea0bc40bb81658b020f3c10986e51d8a02ac7de8ff881eb1d0c114836d01063cf415d80410a6e1c741098865079e02ac19f816122160f4421781890d9a03d467788be82c308a419f80ab06da01047628119070a22ec0b04159879e084c372862506aa17440b281590e3a1d0c11481cd0f0a1f942d789af182208541e88119221508564b281fd99ee0aea0e6c865108612dc792865f02ef1914324806082cb21942b9856d0da24594a05842f04520bc43f5872300c2210c324865f1e490566109835508de17442bf83cf0dca189443287fd0fe60bcc175878504521c8c2d789af136a30444be8d230b6a112c05a86f7169205643558f25039a197c3244159a2ca0caa095c213011a029c004886500ba0f3c2ba874104424c643fe82eb01e60d54248812b0be21f3a095d31905761e1462e85750dca3b143bc877b0c4a2fec29286ab0a963c9426881cd089604c43248d2314aa1bcc3388969118a303464c893d1066411c14084dd10ea045a079c74110ca15d43fe82eb18ba4c6402582210be2179438240e1814e0024432805d01c203cc842808d02ee04ac2ba87410bca1ff421186e08257) (ReplayFast.packedGroup 6 0x20ac5be86b083270edc0fc417b818603042ac416f86aa3c842658e830d2a1ada0b0ccc5148d056e2c386270b9e3b8c2ce80b5159d02be0918fc902b602bc27d82c08133012471a8c6d042e026423e85d882ab033c7a440a98bda01240b08165021a354c05481550f89059606981618bda31b20acc7c314c1053e024874921ed051602487490ad217cc71a8a691c1504f62bf80c1062220b44ff89fd1dce27943fd8b34824f2fec6b188ad0c921a0c27c8126826f19c42c3846f02dd04ae398848b1e91049e2e081232215042e42b82f31baa3904266410982ee03d627c80e38d06171a070c5e91ee5026e336866b10521f7c14582a701360b8206fc865073e0e74842857307f6368c7fa834c81af042c78986dc8193452463640a9a1d20422053c4f90ed50236563874f05e60b1c41187af019502163a782f300ee15ac8be882280bf012422a80c90c010176390822880670cc41b94009801235fa018c36d057614dc0208f14802b12f40a7400980ba0024051808502f2017c046801510aa00ca00ac0851e4a002c004805d014605e4403805f079e3b140468fa90576084c20086a9014e02a448380150062207c78d4015879e01740518401002a021410981790012201c762805f0ef602347d482bb1e4a002c05380a91362241c3728bfb01ae27f44f689bd2186295447980e118aa03cc06f40e188ca11b42e185e506d9037e131876481af14941e786e50f3e1c742e38d9b0dee074418540a98ef21dec3728bfb137e27c44ff80d7218635b4416882b0a4a01a42978a55221621fc3b388f304ae098c0f18c5506f626bc6318f1a814f3c9476287790ef610045fd80a713fe233406b40a78b021b944b0408d900e3b141098401079e196c34586811e4a09fc6f0405f80be0234792405f80be02141aa80090426215406f408d86aa15fc042805f0cb60f3c738821280bf02141e78009014605e4403840100be21545fd82131d8a1dec3bc83551e4a1b94046850101ad0236792857f0cf239c202fc085079e002402e80a3002a05e44038ec50ef21dec02f910b011a00cc792408d8802002c079405f80be0d544038ec5042603ec792800b011a0db4053867115de41b2053c3cf0c3a048c2e3836d08de4c042e880a70e3a1c8c37b822903be076c03084ef0115029e37287011f2218c44d783ab137a1dbc1b8408d9e4a002c2ba874104421b7c36c87fd18f217cc15e924f1aa6151c2e084d9102d017e1aa88070426023488580fb1e4a002c02f846f06da15d411086df0db231e42f9921c80bf0dec1aa8ec508020f3c053871d102e171c30e814b01520ea402f829b1c8213fa054c4ef088a0efc030408b81161872053c6e517f61c044d989b11402410c06b4033907e00cc3d98a8a811b201c1b083a2810b028c75c808d010a03840ef82290e56102414c805f001201740548073039601d40e880a71d8a005407a836501c6078c2e3910b0c5a0b5a071c72b1d8a1004071835681eb3ae404680850e56002402e80a3015201cc0e580a71d8a10040718aec81c30214004805d01463ae4046872b015201cc0e580a71d8a100407080e38f5a3c943c2807503c603d2054ceab20a245e46a9856d203a1fda042ceb9011a1cac051805d0dee02a405880e300be0212054ceb9011a3b1405184d90e561bdc02e8401001201d46cd812724b646b457686f11e4a083c20780a90fee442c16683b3023224dc20241279d72029c762805d014610043c287ad024e1c3c095910b07ca0dcc0bd832a825703cc79241279d72028c3d68f250f0a023439586f700ea366c762805d0802346405480f5a21603ce08c8274815301cc03a8eb9014e3b1400a805d1c560f940db85c701520d52053ceb9011a1cac76280150146017400480a70dee0e8c4d480fb1e4a038c03a807307ca03cc07a8d19036e11e41aa80a9025103d6221840f0e1e116c19584bb041503ce395905115da3c9c20787f681c71cac7558aed22f2329429540a79d72023402e829d014e3aac070d0511c6246b2053c05d01463ae414e80730396029a054c62d0151029e03a83a30752040c84f40858e563aac8288aed22f2329430f84872419005675c80a71e4a002400a856d014601741e7808d005a084c00580850dca196c35f86c10d761a2418180e106aa1c7496d836c805b01dc03a87af0e5647bc576884d0fee121c01682f4810b00241e7805d01460054053808d04263c9400580850d961b4c070836d0dca3b143bc877b0a4a10045fd80d71fce038a074c67126b1038e5fd83cf0146100400a8525014e3c94762877b0ef2084c06b896d0c4a002c00486a91d8a3c942008bfb09b2150c86b83bb077a227c3ea85d11bd22952070c3cf04261b940538f2500163b143bc877b0146023400480150ada1494312840100ba1aa45fd87410aa6035c4b68fe709b2150c86b83ab077a2b0c07083bb113e2c140fe40e18a4a01dc2008bfb04520b3c793889f0faa1fdc2bf8a550a9602b485e84ce810b1b9476287790ef63c942b6852500ee18942008bfb0aa6035c64e89b1010a0d54070836d0e82390407184d908c1038e312817718b63c9c1d5823a81c317442d78c91218e08a438e8d3102ed02163128f250a4a1aa4042836d01c2096415d80318b4a3b14792840109b20cf42a190d700620eec44f408580ea30ec06a808481c3))) (q (q (ReplayFast.packedGroup 6 0x124c762836d076a05841aa81711e4218a476b4171998a0f5c42c817082c305841eb8a3f092606cc4229217214602240d180d3048e046c0308e131b26049422b816b8c42148a0acc23d008604441eb856302b21cc400487b7023e49a4523800e8223010c76283b5047a05e408881c50efe05aa0e2cec522160e1424983f918122d94790416ba2160e140e2823d02d60b8c790416b89260db40c980e7047a0ff42c086290abe27ac49289f1120e25b4885811913320e145fd85db070642fc15186b902d627a20e2c5630e62124c11e81d106021bdc22582e31e4218dc6408ffa82233b148858119135e010c249836d076a07e45fd823d04261c7c004877d0efe1dd408882150f0a1db412b81c526d108568858119135e0e146f381c526d226b49d182ad061e0f0447a8fa10fe107168858385092624b44fb8c090b3e3c820decde7027a1b9c401413d9bce1c0c38081f71265044638f811302220454379870b038a379c40186e708d21c02029c58d0ec6200a021c3b50326158c792805300861e14038878b0426019c0bc40118bd20042033c7310ed64c0437b81db0f9a0384007404380a63c94762836d076a064c0fc8563047a0cb4033862500861c7438f817904261904316863f027a0854416413d8ac6064c762836d17f607e411e832d13fa280c08c910b015e06f41e7865b0d020d542e8813d22490856762862d0786085488541bd8b8e187498081290dee076c2dd808a8087019c0298ec506da0ed43bf8ec51e4a010c4fe8119221618b410b4043832608f47628bfb03f2158c1968adb105620b45ce910b0c7e010c04086410de5010e31f8bfb01ce08741fe80430c660852021c8e110fe1bcc3ef889313a2010c4a984b50b2a12c2040cadb10560204416406780a60db40de8179076a1f6c1da8f250432156c2aa8ec503f22fec0c98563047a0cb4110882b0eea150c4ff89fd079e0e541cb89b1130a019c38580591bce3a8c4af858d08b908861da8f250432156c2aa81f91d8a064c11e8bfb0ac60cb4338867706aa17a40048067045e08844d789b313da28043bf870d15b62b5c416422f861e07dc86b87f10efe0e5c37942218b02196c2ad870708ca37e42e4896912da02d46068ba313e20c6c56d877f0e1a21fa033c2130e62019a10cc1f91d8a47748858217832608f42b1832d042b02bc00441bd83f23b147928193047a014c1b683b50ac60cb4065871d0e3e05e4004806784263b148ee910b17f61d5c057905903e606f4415854313fe27f41ca83970efa26143b980591196019a0f9c1db04065102033c95f042606f407083550b0e182430589610882139c45780670397000c08b40e18bd20fcc07041bd8cb619c41aa85e901c303849f640cba3ba442c0d78bfb01ce08741fe800902f202bc09081bd019627f450089ed13a63e2c41040cb95b620ac33b8675019506f600491dd22161dd43bf877d17f60ff41d58331105a435c29289ff13fa28041cb8913136226144e986f30ee61c2c02c87df1166232c4af88e1054a019418d8bb704f206f43b587b9042607cc751858d1006139c048860e837b136c8de8029022e031c30785ab0c190486176839904e20482057c1af02120cc4057839923f902be0d78177037613cc8f880af00c106ee9c58d530d0e171a084c4f926860422065c77f0efa01ac3f889010de60b6c1cb8b2f0fbd014e7928ec506da0ed40fc8193047a0ff42b1832d1e42157c065835500a606ec32d86610cda19ac0e581bd0fe20f2456d89ff13fa280c48989b10232267c88586370d7200242e6821104261c7c0fb8e01063506f67628f21076a2fec0de823d1d8a3c94790856303f2064c1fe80cb06aa0cb402981bb0cc2072c32d83b506da157c5fd821d042a1c7c10991dd2216084400442158efa1dfc37983971c3a435c4f989eb13a6303404d4211a0b2082c3dc83311aa6068c0698129030d082e82c8a5d0ed613e427d84f30662354c0fed1f116c5072e3368661076a1e14038882903161dac3b684f909e6095c0e58fc1221601b41988fca83972fec0dec63d0c762cea0ddc3b506da3c842af8ec517f618dc09d418b8f262bd209fcadb1c2e2bd4415413b82761ad463789970f261e44606877f1c2e0cba09dce1d0c7a3afa029c35507223c8476280e7043a0ff40c481bd00a60e5c70e818b027e04cc09d89f113e627ac4b689071226274c6068925127a0c246e1910b0376150c417878500e20eac216876b23e2136c30684f283770ed41b6855f0d5a303456d866b0fd2237445a81d102f2075c00181bb018e168c18d844b1f8e026a0decf211d8a0ed45fd80e707fa06f4336877d0efe27a20dec3911e423b141b683b501ce0ff40e581cd1406267c1da836d1e42157c0de41cd95b6385c415879100f9072e0c48ec501ce0ff42e686af0eea0f3c0e58213039a20842a189eb0f261e446068e1700f907361bd8385085a10cc88583310916391c11f8f4883971e2c2a1882b06f6280421989d3059a38220dec6370d61032e1da836d17f6039c33381bd0baa157c06586b7132e303484c91230efe2b6c19741bd9efe352c70e40cb8cce032c4cb86371a6d032e606909922462b6c03e40a78f72029a04cc1af0be60262042c0cb00ea02120dbc76b234e13cc030401187e600420d8c129199e01b20d0c08d1c05066e0a280a88333) (ReplayFast.packedGroup 6 0x1e6398884d00760b2403c40e382260aca009c0130011037e1d782d2819b45b415d40c189e606c416040a987ca061a046c4f501c5021627c85c680c7006c03b84e904f9010e397848319f100f615d8193182d00d6125824d0e9e013200cc23d0ac6064c02182f30032018c01a8e83010a1d3c563882303fe19bc05140358032018c2658f21006a124c7928563047a010c179819303f20cb401e8049010a1d3c0468ac7104606843fb81ff10b615442b88ec5015219bc00540a990560a3c501910b133e47c435b81890f8900f6060801900c6132c01a84931e4a0d5402181f906da00f43c280090f4a084c415846f015227fa01ec043047a00f405140a9993a26c405485b6807b018c01a8493047a010c792819303f200f42b140c18032018c265803509263c9402181930ac608f40668e83018103363ff8085011a2b1c109944b1ce21db41e740c18086158c0bc80c10e860332060c063006a124c1b687ff0032132c7908f2506aa010c5fd81f90f0a20ac4ff89fd193a27b48e585b314ee084c06087a5079e396c376877b0ef2387451740cd808608f42b18dd510b63b1403182f30fee290c066836d0ffe00642658f21006a124c792835517f607e43b583cf0dda1bac21c8c9d0b6611ac0bd85c705820a8429f86c2819b18940318035092608f43ff801909963c8479283550ac6010c17981f917f6064c07383fd1cb6270c68e869b05fe35340cc4063806a010c0c98563047a0cb462e829100c605dc14e829700121dc49808fbb02f1018e11e80430ac621940318b1b02f1018e11e8043065a158c0c98291035e00d42498c3f01be3b1403191f1221604644fe83fb07563c943c282c91066354c32d817d0c3902a6189870880c72194322927d03da0cc201ace5b0032158c11e804305e61f440fc819301ce0ff401a8f250152442c031810b019a02143a78ac71046084c0ff86e50cde0f3a066cf2106aa19c42c38bfb1d06033464e83a513fa27b44c2861702e9042e021823d046605e2031c0a9221608f42b1819303f2010c00c80351e4a0d542c382f301ce0ff44b0806304261cdc04280cd187e285419840cd93fe0d543388f211d0618a470b844e80c702a4885823d008600643e886f902f208cc03140a980320d5411e8563032607e402180351e4a19c404a403585e6215c1f081b30215006611e80430032004c05140198152158c11e804303260cb4004815b02f217a461f8865035e03341798743163628a450a8ccf006a0fcc24e85c9020e006422f415b865a08f42b18193008602a40048f2505e607e40ad803d807a06ce3a18178835313ec3b5403d85e600f43fb415b9d723c847628785199e1ea414781a301a6442c198842906f6056c0c381290c5219842a1415b9e423b1432d86970c52150a01eceb91d8a0bcc521815b0ace00f48858d75051d00f617983310ed6333c3f3803c82b7290c7d587e70ed503361798737019a035e7648eeb1cd23642066c73705e630fc8d08a151d5600d43468fe88153158c11e8043032602140468ac728961db405140698e9e17bc03081a90151010e0c98563047a0cb402180491d723b140348f250926160406b8f2102b60bec0bc874902ca06cc8c7910b0012428c3b680cd0ed506ce10986e5079e428c3b6876b019a512c128825305ce41a20b2c1a302c9056e75c832d047a158c0c9804300d23c9406b8f2109263b1431683b517f6039c1fe8355099603fc0728ff905fe20846a789ed031225dc0ad40e592d230444b68c991332079206bc493009206bc2f988591c6a039406b909702ae194c348856f233d03962f981af1c6a06cc072406980d200220d9c157019101a675c8ec50326158c0218049047a0cb4034865b0366189431b862d1e4202bc0d785f31daa4b4430e41b382f201a475c8043032607e42b1823d065a06cc17d8099099506ce3a485ef1d8a0ed44138049092a2fec19682130f16477488581b3105a0eac0e08f210722132c33085ed038e06a43008061221a13cc55c41c7885a0e6c06441c18e9217bc02481af0be6294c05780611fb605140548354836727fc4fe89b113da1dfc817877d10421b5438582ff128e250c10a843d0ffe21ec0fa870880d31d5c75c8ec5076a209c021849503f22fec0c98563047a0cb40d985a505f6084c3c5882b13fe27f44b689b113da04643bf902f0efa1b543b9870b118a23cc4a389591306250c0e08f210c6e150c17f82fd042a1ffc2c1887b03ea071c384826700d211d210ac96d12c2458c2d041c1a21626143ab80e70d5202bc2f185810c5a3a8c34f859c83670d540d981c102f2010c0c98eb91d8a0ed45fd81f90ac608f41968099042615fc31688ad015e442a0e0c043032606cc2f9856300920cb411e81af212e3ae476283b5104e07e40bc809904264dfc3c591dd1056442c4fe86c5015d06ce79083551d723b141da819301ce07e411e83fd01fe15fc31b89c30b3a4fe417f8d4f104232ac0e64171976e05c2064c5ed009203220b8c27126860cc430a941882c3176c33085810c4e34e44cd8999132e25b44c28c0d0b36182468f882b027e114422685311a91056610590590f720cc40e0413d89f20cc2088c9b112da176c3c5871f1e2e16743ff8e850cda04f2021ceb902f2010c088823d1d8a0ed40c9856302b21a9c090816082d705ac24941618426)) (q (ReplayFast.packedGroup 6 0xaba019c6810b4a05e4885806f1cb60e1435480c103f23ea415d80ab044e028c3128032818304644fe891107860a3c7e18e1913b501de72d811913fa24dc1c28bfb08020a6445283b31ada03642038c4d0f422d4a037c0a310ca1d042ba82af05d2069c34382f102ee1b7a019c68101ea171c86684fb0b9603749fd80da803f05e400f872b1cb63c9479080330c521984037840109b20b9c67682a5060227ac65b8785181a3dbc0ff826480df007c0bc80c100663c847928bfb1cb605e400f872b05e6028c037819880673c847928bfb1cb6007c37c81790c6e00cc20084d919da27c44fb8907111a0adc0fc82a5019a01dc885403382f2007c01980c19da2442c049c069014500ce0bc8033014501de395807701621a5c00dc129045a006c0ea40698e561e94339820b0ed6278404986f7171a091a019c2f30e561e946c88033041608ec37b84b919f500ce39580d6803f05e40348ed11e4a015c885801f01463c8472d863722162fec01989ff13fa280c4b689ed155a267c410837b072a0be2019d10b07fa3c8472d8637042643c404881f91c2e0a64060803306aa064410d8d1081831604330882b056a1e143b584db03b2182413e807c806706c4019839b23e206dc27987ab058d00ce01981d2812343c41fe830d056616043308169105e0ad44cb910513a9007e7908bfb1cb603fc2ee85db0a2e173c1b690150e82007c4fe81750145007e0fc836d0e82396c114821317f6028c70b90f103e20a641fe86370fa205d4475891117860c641e487d50f1e224447e88b7003e031c52c82310b0a0244113837b072a030436a866102e620ac37d896082eb1d5c31b87d113da2614410837b01821604330817481830304019c03305d61c5203bc1b11fda0b2416540699e4a01a402bc40100ae0022034c17900d201dc05182f31e42396c31b821317f61d0c0e4819901820d5426581910d3620ac10dc3ab0f0a0a8a0ccc7d1033205044fe41998cc218dc41581990f0a1b144cc40c183a60dec8f889b90182074429086f683a706c40198fc90d261c5433783310f563ab20e4c2f31e42396c31b8bfb0e86018c1aa84cb0afe1a6c186836107fa0acc0cc82cf132d01de1798f211cb618dc10981790e86442c240838502320b5c4f889f3044e24444bb899913fa07444e080a501563e3c87882bb06a219a412681e7220607e437a8077079e002c372908d207a3b9c0e940779e42066432d84cb0b960c945f28bdd07bd01a61798f210e86173407f85db0a2e0db41a88ac70cd2012414f81c9043601dc0348459160d0be63e8875713f2143c28986b10b36196c2c0803285973fb40428d5305f20f941b942b387a206c415183790f0a1da4165882a854706c49ed876d0ed606dc0d4827709f20e6c159406382420f4418982a328462edc03191f0865f0c4c151942323e213d4242845708910cae1a283d106263d3c2748a1285470f4480a82a2806706c42dc84f900650c8e1ab85c4863f469c1a041ff994220ac0ff81f886370f4480a923506e2376417b842e840f081c3dd83d304ee3d4a189cff10bfa3772188d235082e1c6c7239237243e0cc45b1416b9d7205aa02dceb900b5097e75c825e838b3ae40e2430f9d72194a02bceb900ad03ee75c80fa84db3ae413643099d722b0a181ceb90aa50c0675c854285fb3ae420d42f99d72393a17aceb908050bb675c839085cf3ae41c042e39d720dda16dceb90cb10b4e75c83a68587219416142cf8c5205a2165c65b0b710b2638a84f90b710b1e38a85b8858b0f9c9ba8fe085874b144c885731bf90abe4328ccf0fe61fd42b682ae85833ae439e84c507d6141a0aac15503850af611c82b9814e2b8215bc3b904b50ace5b18d5284d706b413542af85d6354a156c6a1030d0a9607f82a484433ae47628f210c6e132c07f82a1044108fe2c0823e854f38241f642a59d723c947908ec509960cec1aa42a3858a48d2150ceb91d8a3c8431b84cb1d3a0d5214fc5170c3603fa14ec865035e408c1574299872e19040568226852f0e5c32080ad14cd0a4e06a8f39055d0a463408f7c84d70e6c135428990ca0bcc1a2826f0bad0a1e094828184722b040bb427f868e44dc15c832284fb35844c4427986aa161c79080ff1cfd09d6338841284df069c1ed843084d70cc421742578bca095a134c66102c231ac1b689691a82432a133ca830d621acc5ab805500f9059606a826702ca3ce41fb42678bda2e22042c7150109059e76091031ce60f0c0b3411389c238e42628a35232a13ec2dc4085810a044a131c1291aa5096627d8685089105c6138817084af0c7432e409986a20262129c0010342440a125c30d07fa19c4862902d056a0eac4ea90b304b9091e28c84fc845f30441178f17108d087e40a821e8487198c04386b2843f22cc10f423f9d46090c4c3423d88ca383211dc673143241a2117c581182208ba119c1e7235903367928f2107663b447c080cc845f26142ce808f09b908860e686b284333c6c15d42178b0218bc9d441ff8f0a41420fdd05104121e14755832b1ffe02d42488d8683eb1a047d441c18bca1cbc0e041938ade11640c941e588020cf420482bb0b2e08a20e3c6810b85070e34085c48383120c7b241a1838607ea0adc6a302b5064e279852282f7048c030415b969a1f7a089cd5302521872085c4ed0f45) (ReplayFast.packedGroup 6 0x11344c282bb0c12013c26d82290e46197c81383cf045e057433240259cb618b479283550ce221943a08025057633dc0048969055e24f462e81a709ba043c02d402590ca4c640d7804f004a05fc004805b87aa1d049ed81e10dee116422a81fc804b1d04012401b803e21941098f251cb600b400786a902f21f4400d836d0c5a030c15d853701563fe44b4896f12e62f9c49e888912aa230c0048d7d01620fcc0ae81a7046a0f5406286df0452016c391804101e202d40c3810f0236137483b80610cea136c28e80d71b2611942248124816324f42c08bfb1cb60abc0588ccf0e86149418f8a5d00da1dac114839b246a136c27b85df03f241dc014815f0175030e085818d079e35f409c83d50185042e4d7891100360db480a804f03f208a45e187231b120eac1e780c31afa04e2083c7410aea17cc0b48d9f00920d2c2a58a53157601840d58144820b03742d840d7924e01040f78f670e0d03161ea81a710ca15cc10691f100da10b47a7835c81871a340d388650bd2034c75e86dd030e15cc0a6830e8163333c6a9833105d60b0a00dc0b30e82219400d80b1018a012c20a80c323e21074a3540c5803617943a0857510ca135c529847f061e354c175826a8187219498c81af079a0fca058c01b0bca219408282f31b320c3c0d6869904d500b600f86a91e4a084c88580772216396c08c897704263c94016800f003e030c1b680b101d20d52058c1a710ca396c08c891104263c9434680330bd23af406980b10dba15cc1798107061d030e0d388652216396c08c8911070a084c03a80b306aa18b44b882bb07424c640b4805b030606141148e7703f20d1c155842d02ae0b4a059c1a710ca15d434685e50dc100b600f86a91e4a084c885807702f2007c007802d06da396c08c89771222084c79280e906aa00cc0588743004902c611480831cee3cf40fc40339cb60aec29b800c805b084c79286a90e8201dc012c2af0011006e2f2857510ca1b641f982eb05d1003e00f817900661cac72d8bfb1e4a003c0b180b3018a00b41aa840105761a1c14281f90206006a007cf251cb605e4019872b003e1aa48858119070a24dc4fe800f02ba030c1b680250c4a02c41aa85d112e23c0405680a308020c0c1d98fd902163be2051c0d7014502c60bb8e5b023224445fd815502e20aec36586c9114a1ff41788400804b007c007868722163c9472d8033023a0aec01286871cb6442c08c8911070a2fec0bc872b0156229418284011206219406b80b1034e249436f81f91b8615cc1e1810f06fa27242e04171863a070c54381f8823b05e400f8033001e030c1b6815d1cb6442c08c89fd126e3c9439586a901ce05541aa85d10afe0a5c08e840107663f6477c810b1ad904760bc872b02aa0694343886509a615cc30e85c7023a05f49808ae300c1030e72d910b023224dc1c28f250e560a442ba8355018618944b882bb02e2100418183b30a523f62061c2910d0e3c9472d817305760096012840110ca069c2a4400f9cb6442c08c89fd126e0e147928bfb02f200cc395801f0d52030c00786250f8e10041818299076603647ec8ef9114a042e62882a92151003e0198eab1cb604644888f2502f21cac00f810b03f245e46a981790e5632dc007410b8466440a061ceab1cb6442c08c89fd126e24441c28f250e561be43e88f6f06aa484c0fc83c3277e39cc88182bb018605c42008a7f04be3134802810a82e715d472d811913fa24dc79281710be610041d98ef918a2196c79b402d818a1cac755817302ea05dc01681b11aa505d60b98eab0332058c395800f8d06003a0b9ceab01661cac2ba817302ee1fdc17282ef1e4e06d411b41738aea05d4025829502e505d68bf91eb0d060234101808a818b02cc0b1872b02ea1a1c09480c5047216e43248fb926021bdc17e8ec90ea103160d281290d0e01d439585750be617dc36d864502ee2b041f280c51b2213fc2dc41758e563aac0ba802d1aa606640bb81b185ca1fd436787f683333aac3958d5302c6003c395836f06ad00b605981630e5615b4341800f02ee1fdc01680c585360312007c00f0b8d05d62ba85f30bee05ce0da8174816702cc1ea8286816721943958eab016606b40b940b390ca1cac75580b302e71fcc3fa857321c502ce4328649073607b4059404f90ca04148f8804e82c71cac3408cb702e6058c0ba81290472075432487a5036d05d63958237037105ce3958cb70d020a4450c8d53025208e42dc817726023daa0aac5e902a905c62ba886526320e8434381771d5612da058c72b196e1a0414480b122ca058c0d380dd1ace0ab206bc8650e56184a019c01f0066396c5fd8f25042605c420080d706aa15fc12481f90012040e0d881091afa040c1408d5281af00cc00f80d7001105c6019801f019a028a054cfed1aa61a1c0d280d1015105a62ba824081af04240d886810c3a16e4324817709f606dc1388ccf250232e2066c10906620a8c667823900df19140b8817680673c9400f86a90426442c03b803301460d542bf8e5b023225dc0bc806f06da1744109846f26b219ec23580cc818f21943a182f3018d03360bc806f06da219472d811913fa254448882130d521f44066882d0f0a1e8458d876b045213e43918bc3124e07e415d916504fe192a066c8650786009c0fc82290e860bcc1a280c784de)))) (q (q (ReplayFast.packedGroup 6 0x8741fe80651c2e0f2c47089ff1402221c48989d303ce0c5c3ef8251016a15440ed805f029d022610983b506da1c7c790855f17f6396c4ff89fd1402244c4f689d3011238743bf858b0efa2382049c347035e31fc1a786571eda47c41078645011a4a8a009cadb0efe004a037c06f0579020656d8080802317a4095801081230d9c77f82dc811338646ff40818efe018c3be818b002501f638a8210804b179401285c280f7179401281c680eb0a2c17087de80e73ccc3b6805704e205da034c7f105a2056a031c77f0efa40bc3794057847203d46a9404f86a202ba01ac351035e00d2025c67b078e20ba01ac74903360322014cb3f0fe1009e1a2903501f60f741898a47242d007e1e8831328461a4c27a8485001e1c6200dccc507ae377c5238845242e428c0d180d3152a2d8c0c386d7219a02242bc816b02361352009c6f311c202043ef400d82f63d3a005c00b001a004c37887a50011004e006800b003248cc114833f057605e4004800b0e56003400c92330f4a19cc4f086f70ed60d4c980400b8026003400c832d0016006c15d833f067a08a420082f310ca00d40bc401b80360d541098f250016003400c832d01ce007c2048401045205e408380090afe0db42e88c9f08de0c34013897713fa05b407485b5020602d48858d6d0f0a1e8419381a9121e0804014402797f6396c3e881190282040c885401f80360d54005804b04260db479280090afe1744237800d00320cb400f8865035e408c114804f12ee27f47ab85b501d2196c05a80cd0556442c6f88027105a1e143b584f91aa645940c3404f97f6396c3e8811902820334885404b801a0064196800b02f200243a0931923060aba015c3d1142d007e43282f3001a006461f916503663902005c01b001a006472d8f2504263c841aa800b05764a4419f833d045210040bc80ab0c6e347461c8969221630340e49161079d002e00d8e5b0016100426c82a4801705e400d84cb06aa3c841098f25001a006400f836d1d0600ac1148ed10e46012c1e7800b0641012e8858e5b001a006431b935917fa0242015c213001211bc1fe80e71e42396c2bf86370ba607245e78c9f05fe02b488583c7078a01f46a7401f82f2006c79082131e4a396c0068019003e3b4488580ff005608ac1e7402b8c6e1f44025802b0121007e24a83fd01ce132c7908f251cb60c343e8821d158e0d0c07f81e7124218dc4d387291af20f3c0e4910b070a007c3d0830080970f441518be5199d006e0068019003607940068019065a0a7415d833f045205e40638008806b1d0c06381ea8037003400c817900360aec19f833d0452100401a8063001100d67908179003600d472d8629057612046b089f0806b0034196801905760cfc114833d08020bcc02787431e42396c025910b0c6e01ec0e8803504aa08140268715004a172c06e80db1aa613d4007401b82f2084c792800d0032006c02b805181ce3c8472d830d07fa405488580511ec2046410e83c5078e27f41a190f10faa246a00dc32d00ae3c9480a80692216006c028406981aa40540c0910a809f08047c6404b87a20cba016c7950dca3b9c68082611005009623d847f22ca508a00fc11913fa26646da901b04cd006e179874301aa1c542e58e971b664592006c0130019003e23d8e2c801b3c9400d8025001a003c72d840106aa138c7ac401b9e4a0094006800f0036396c15d8355170607e200dc02d0036007c0bc804f012500b6012800d001e00b45cf8f251cb610047ac8354805b007c00d80a302f10096006801b001e007c0bc8025005a01a41aa807506be012c039872b0d4a15d419b829507ca27ea03ac72b18fa2e1c32881fb1e4901a60168025003600340bc800f003e01a4039cf2502f2396c20084d906da0d5463985d1102e27c43c28c9d0e8a2bb2034c72b006615d42f981470bee0cdc06883e507e100ce63e8b87069619446e2402d804a3c94885800d001e396c2008a6d06a90096006817900361cac007801f10ca0a24012802d034e0f6c03482d5006601cc321830f0ae61484370852d0306359a039c1a710ca18142a4817f1e9d01a60bc801f003600344328025005a0f6c144804b0e5615d414a803300d206546b386a520a648d43e98f4e8067007c0bc801b004a00340078491221603f472d402d8e563aac909917915da354c243920f0fe5009643281af068e408c0128075069d00963958eab1dc900360bc801b001e007c0068025005a00cc039835f020a0272039c03302f2007c00d800f001a00940168073013b2fec2718e5b1e4a100445c82ba80e70f9401d403382f2007c00d800f004a00b43468f7d006500960bc872b196e3aac6a9809d06d60d647b78a1906de0094019872b0fee103c29640338066442a012c72b0bd2033c191400d82f2006c007801f004a02cc01682bb0a6e396c006910b046a024a02dc1d1137100b6039872b196e0042012c8650e5602f200dc00f003e00b472d8f250036100426c8009004a0d5433885870c5a205c639878513d61dac49e84db0c1100966be821317f6396c1f9858118e609244f881f912da009402d831d0b9a17a47fc80ab0575016e6be8ccf1aa629743b590cd09ee441a012cd7d04ad006e1098f2517f6396c0168361001e007c0bc801b06aa19c42c3862d004a0db423785d126b2174c48b89770156) (q (ReplayFast.packedGroup 6 0x2c1da8f25002e00d488583550afe084c3c5817900261aa45fd8e5b008208a402e805700be07e40f8869d0532221444386e9079601d44e889f113fe1dfc0318c4100d101d648989b1063209ec383405fa3e2003413891f480af19140c94041824205dc0c991f100c2048c7478056806b0d541098bfb1cb604641c289fd00963ed4620824513e2241c28083050dce1ba40528558802f3c9400583b504261e2c009805f006a08a402e801706da01d40208e5b0c5a1604792878b17f607c434e8299110a221c37386e90796022433a87f10ab2018c05289f112da26c47fc85a109321c1a044ce5b0c5a3c943c58bfb10560c044ff83950efa26c436a85ff0fa901061b683611e4a396c1fe81f9202a020415d85370cea19dc05580411ff225a44b78c0d111220b452789d4802f002c1da8213006a0174114805f0b4a004c72d849500ea02240fc80170a8902262c08f250f162fec72d81f10d3a0a6444288870dce1ba41e580a30cea1f243f8894d0112018a051ce5b0c5a1604792878b17f620ac18089ff072a1df4311870b1286085200bc00b1e4a0ed4109878b0102196c2f2831d0b8a170c2f5825708f609dc7f680db03c6052c00b40819cb618b4792882b060227f41bd8985246a043c26e40758016396c2a28047810e011c09e9342808f021c1cc8e26806b017c00583b5042605e40098e5b006a151415d80ab043a3c943c586a917f6396c1fe8121010e1604316804706da14dc38f859d12d225bc4b9896d181a2f9c4e988c313e220ac41688cd205e018c32d867711a223fc3f8819f00ea0ac424f8706808f1604055821d1e4a1e2c3548bfb1cb60ff424a809f03f20a6404086750cee028c3c787e90fe2235444a8063033e011c4f889eb117a02ec05b80ec814707dc1e48886813f1d2418983d10bea1154a1140878d02166201ac21d00be169400583b5042605e40098e5b07fa039c149803503f20db4043804f0a89021e38f8e5b05323c943c58bfb0b0218b404086750cee021c4ff89fd120e244c4d889611d46379c3be821f0bf642da043c71f0f162b6c03587e90fe2240403189f113e625b44d889d3037a01d40528f17094e1682040ce5b0c5a160414c8f250f162fec415830113fe27f41ca877d120e258438585fb216e08fa02fcf2500160ed4109878b0026396c208910b02320a3c4fe81f9105620b414983450cb60eac15d8a13015626ac312862d0a8a010e27d85c680573f6c4ff89b10f1611bc09b8707016a079c0f88cb103f1004e009800b05da3c8479283b517f6396c1fe805f0822010c1aa84cb1afe01f4688802b03f204fc14c80631a96088203ec3550102396a015ce5b0c6e002c1da87850eda0bdc01582bb19ee25ac251402b868e48245f28f4d0055010e005805f08223c8472d801302f23c941da808703f201f415d806506f615140fc8f2100860db40b0815880873dbc0218f0507aa377a03ece5b00163c941da83e906da05842a2905900f9027618882770919021e005805f08220bb47908e5b202a0aec032837b063501960558637044d017e7908e5b0c6e004c0bc800b1e4a0ed45fd83fd00be0d5426580ff005207e4150819105321a6c1e483cb039a04ec6a7839510d9017e00981790e623c8472d863700163c941da836703f2017c147910b00ca0aec055822706f6021c1b682bf02c23424245833106e20dcc1948262810f396c0058f251e420ed42a282bb03f2131413486970225019672d800b1e4a0a3c88583b505f60db40b08545040e01f202fc7311e42002c1da878500e23dbc6bb8a610c3243b41b6921f02c2465434b86a10aba18742dc809f09e60b6a014ce5b20c2213488587850965004e790800b1e4a0ed472d82130f16021c0058013082208a479283b504261e2c1768f211cb600a415d86370156017c18681f106ba089c443837b075610b42158dd9039d017e0558f211cb618dc17681f9129e0c6a014c5a50016004c20883b5042601741148f250f163c845fd8e5b202a07e40f8869d110e0f2c31b829900be3a14335802880bf07c43c5805f13fe26c47a28d3b0efe1df4373862300c9017e3c590f100be1fa4031894b011327c44d883ec80273c9400583b504261e2c7908e5b0026021e1aa84cb1a22020631b89e28027087410981791e423c9472d83fd0c6e004c15d8517015626ac885808103f2007c6358581059e25a2040c0ab1e42396c31b8f2500160ed4109878b17f60ff414c8087092a1c7c7428111011219b44e889f10101021e72d8f210c6e002c0558227072a0a6479283b504262fec3be86f30e16017c4a189ff12da08542d1858308a5019631b877d0f161b54379870b00be250c4ff89b1042a379c43d40139e42396c31b821d1e4a002c1da82130f162fec1fe80e70532004c1b6855f0e3e3a142ed866d0efa1dfc4f486f30d7223fc4ce899713a6303403a40139cb6002c1da877d1cb62fec00583b51e4a3c840bc821302ca07e4009829901ce0ff403289eb181a2cec02f4065853218dc3c5877f00c61b543ed805f13fe244c03289e918de19ac3ea81f707920c52032c66d010e04ea02fce1700c9004e14c821d0f160ff402f89cf13fa1df4009405f892a0a6431b878b13da1dfc031877d0daa1c2c4a1805f00ca27fc4d88de710f6261c10a86e70c45019656d90f10fe1017e024874906a2) (ReplayFast.packedGroup 6 0x43f4010800e804f132c7908e5b092618a41da836d1d06157c2a28f89023e1edc2bd910b00da1422010c3fd00160ed400f8493000a006c073849501fe132c1aa8f211cb618a45fd80e5000d007e0bc800300320014790800b065a0ed472d8f2505da007c1aa80290452104437e83d11eda31fc1a784bd041e02d4951843f090e062407c80f700420db42af877502de0f3c2c380a680431cbc6e5401f82f20014005800300320d9c11480170df9006e00181350031005e80a8410801f1bf411440059e42002c00183b517f6396c1fe8213000a124c314800f06aa132c76b80ff000e25a460880e51932266481480eb0d65001e1aa85871e42396c0038119231e25dc4cc818e801f000c00c8005051a3c8472d84930c52000c00c82bb0dfa31ac114896d004e27c4240400584263c8400583b51e4a05e43c5800506aa132c03e8d10800b3c8472d863700160ed4792878b000600641fe8017000a003c885836d02320e14000855f0e3e3a144e789fd0136435a00bcf211cb618dc02886610b020aec83e882a801f3c8472d863700160ed4792878b000600641968bfb000a442c208848102320e140b289f113e626644fe90d70576145c4b689c1214e3ed487883ab10ea3c5c3f48a1312b6003c01684fb079d00160018019202a1bf400f82288007396c0058003000a005c5b28544802f002c72d8545000600143db81790926396c790862900160ed400b83ef0cb61b144bb89991a720db43978f6f0e220d5407f823c802f000c2498581000a1edc0bc8e5b1e4218a400583b517f6442c0e28119070a463c16b89ab13e224444bb899900ca06fc052896d031e0d547b7813506da07e42ed85570486166c226821e800b002c72d85450006167c10980030926002c1da8bfb1cb60ff47908629002e0d84004800506aa132c07f8ed7000e25a4072893d1d3a019464781f906f631ea003c0ff09960d542c08e5b1e4218a45fd910104f24fe478b877d0efe01644a28453000e10dc5538020800b000c2d2801707ae124c2c08e5b1e4218a4005817904260ed45fd801b0452017400282bb0a2e33d44b4896f182225b45f389d3133227c42ab806312920e3c6628a47108a428c0ae87f105a207bc15340058016000c1eb84931cb63c84314901502a200140178283198a291c42292172146034c2e585790a5900be1398cc50b21006e00b80030926160472d8f210c52002c10983b5043a009c0fc801b0576145c01e908f00ca33d4374839512d2304433e81d71746266405b88db0486155c50387d48037396c005801700060a6410e84931e4218a41da801b06f61df44dc85fb15d5005e00184930b02396c79086290016084c1da910b05ae26ac8c78299014a1b9c00b82290efa184200bcbfb04261ba4373884b11be087401740059bbe51041bd805a8007002c79283b517f6396c00b86f902f200d40258361000a0d543388775079e004c0fc8003053201a2009cf250016396c1da8775079e19c42c3836107fa0c3404087850f261e4479986c512ee27f4816824b13aa17440ae91ef06d9001602f804b006a05e400b801300160ed472d80050a8a396c79282290efa0d845fd806703f21a7414c80690cea19dc59b40698eae18b42c086f910561df43bf89ff13fa1cec3b98961130a1b1446584dd0c123c14220815d039622a2033c1c100ce0204782865b01ba488c91c40059e4a002c009801702f200d402581c106da169402f822906c21be435483b517f6396c1fe878500e21e243c987910b02019c0fc8299000620a433b818b0faa01ac03188cf13e227ac45e891312c2303418a81e91152456c00285df10a1000e14c862d0b021e443c987890f0a1b1448889fd1f86062c03588c700c627c44f58961127a137430481170882000c45440679cb618b42c08091057614dc52e80ab0b3a25b403689f11a0a027202fc04b006a05e400b801300163c941da906103f2017c1aa85870ce201a41b6806720da27fc64e84bf05760d442c3906d13fe258464e896d0ce22fec72d862d0ba23d5c6918a730936032a033c21d0df2002c1da878500e21e4c3c8806706da0d543388587057614ec05f84bf1a5a09d44bf83cb123201ac18c88e7034101a672d809917060aea02fc017009600d40bc801300160ed472d854503821cc410e8e5b040e07cc07082bb0a6e160414c80ab1ff225a44b9877d11b224342fd8306809700d40bc801700163c9472d8411221604644fe804b06aa19c483680950f0a21340fc404b9cb60464488873106ce07e41478caf220500d60058d7f002e004c037803506aa05e400b86f900163c941da8e5b0822442c10e8119122227f40258fb5188201ac3c788e7119643f40fc80951ce6094c0b385ab25ad00d60bc801700261aa40058f251cb61694023841122160d9c06081f8802f002c79283b517f6396c109878b002e0d542bf80351fb61dd4338862d13fa0f3c18089850efa1dfc1cb86090daa136c4ac8ab90a4a3a8c273403580160ed47928017006a442c10981790026396c034854506aa0db41da857f0ba235ac33d822508de1c7c3c58bfb1cb60034114804f00be07e40f8869d0e0e1fc44d789ed00c5013e3228074801b0db41da83550afe17446b5865b1cb6013c09082d502ee01d4006806103f206b4093921480eb13cc08481ba80d3002c72d8545092a))) (q (q (ReplayFast.packedGroup 6 0x2b45488e910bc612b42d0402180160ed463290da802b002c0018e5b09b23fec4f5893d13e2241c3168581076a10043c787f11196235400a860b0cc220a40ce80230615005672d800309b2023c113400780060014003835f014e0052007c0030802396c4f68ced001e18dc790401f9cb60014426803b001a1e141d5910b08c620b200bc84d04122e1c32884652091004e1f380fb0f6e005a006c84d170e194401d400782021d1c1f18714800b002c00180050926001c72d840109b20ed410981f90c5a2bac2be86e70dd21df43bf8622800f00140068009000e0cb400184090452100419e82bb0026442c1aa82131cb613642498aeb18e618b44f889eb13ee25b4483893d003e045478b80970b4e137200fce5b00160ed43bf86e90dce2fec3fd867d07061df436a40138006002c1f382c5064a09b406890a2800f0014004800d06aa084c00583b50006100472d8493003e1c7c02e836d18e618b400989f1221625b41f38cf7000e0c2400b82bb21460d2c06881a51bd9007e004800d06aa084c00583b51cb6000c26c8401000a124c639862d13e227cc4b689b113a633dc15d801322160f9c00b8785214611c43bf80d1064a2bac113834b0dd2188c11482d90d45005e001800b1e6609b2009c0050926396c316800d06aa002c001840118e627c44b68cf713ee22344f58925193a161c10983b509b22fec18689ab01c6037c57580a50dce1ba40298881102a14144598f7a801b396c00184d9080200142498c7313e2241c006868b1f520862006c00b076a396c001800505c6368435340058016000c72d8bfb080213641da82131e4a1e2c0068f2500160ed4109878b02f2000c200800500260cb4204833d04520aec00b8355003e1c7438f836d009217cc529812d004227ac6068d6d105a442c1d58309021a06ac03081df04aa00dc77840219cb6000c20084d9102e002c1da8bfb00c6151400d89fd0232442c08480a913de01b200fc01706aa004c792800b076a084c3c5800308022fec72d80050d521dfc00f89f113e627ac4b689d3181a4444418882d18820ffc3ea86a30fbe258c36a80450c8202b469340178006004c0f2800480273c9400583b504261e2c72d8179000613642008bfb000a1aa403b910b00260d54010871d0e3e01741b6802513e227ac4fb896d120e30344469111106220b4620801b07561f5418488cf002e140c02a863f19ee0aec0ce8049069617cc205810d059a06ac2c48254802f1dfc00b40259e4a00143548213000601dc885800b076a1e2c72d840109b2205c5fd877f0efa018c2a287dd0fb6006c0848ab91406281426d888d1fb216a423986790a7100861aa8f2500160ed4109878b1cb6000c26c840117f6007c4f889eb120e26c46068471222220c462087e90a020c1437480a51005007e72d80030802084c00583b51e4a1dfc1aa878b09b22fec861877d00c6006c4ff8907136211c428086e90eed006e888883118821fc2009ce5b00061364200800f13e227ac4fb8907181a223406c800b00060ed420091111cb613645fd877f002623343f8877d002f3b6c379401383ea0862007ce5b000610040058ced18e61514312868100861a0404380850116469c0ee8a62800b002c0018f251cb62fec20084d9076a084c3c58005001b07e427182490fb2164c86b400580163c941da82130f163c8472d800309b210041528fcf0c6e0aec67690d7060227cc1d5865b13a6478c7a3858b05b208a2001c00b00060064002800d001e437411485f90df9003e0068003003205e400786fd21fa08a2007c179001e0d54005800d000a000c00c90fd0822004c049400f801a0014001801902f202441b3800e801b001400180190016396c0068ee10a8900360bc8213000a000c00583b51cb63c9400b82bb0dfa08a400d8355092215fc00f836d1a8e0084885800d0a89008638f8c9f0f16046423b8977135e27f437386e91ba23ed405c401f802e0aec00280030dfa08a400d849106aa084c00583b51e4a1e2c0bc8019092a007c8858009008219c4040401f84260d542bf8c9f0f162fec72d8119187225dc4fe863f218a20b4122887513e225044b6850122c6305200dc003002e1bf411482bb0426002c1da8f250f1605e40028019065a2fec72d801b06da1c7c00f83d1020a0c4c7f88f6d142614943448485016a14dc0f384350b8602ac01080091ff21df43ab832b12d225cc3bf810f025e2f9c49e9077012e04c438186e9147900862428689008e023427a86552645007e0bc821300160ed4792878b0006005c37e822900360db415d80050d5200641968e5b221604641c2853712a227f4055882d1f6a0eac1e38a13209a0ed4792878b10561c7c2d28e5b113e319423684af0a8a112c12c401b800600640028e5b013e01ec885862d070a0c0432d8024802f002c7928213000a000c00c83b51cb606bc00d836d0e3e005c1aa801f04521044015865723e2013c2a2401f8426006c1b6801706aa11bc00583b50e3e039c792878b000600641868bfb1cb60ff410e8343123a248c2bf85d100c6327c6b589f113d619ec4d88c0d00d6503438340178016001400180190526005a00dc005035e084c00583b51e4a1e2c0bc80030032396c5468411202a195c1aa837b23e2205c002800b02f2396c02b8544800b000c00c800b000a05e400f801b004e) (ReplayFast.packedGroup 5 0xed4002868b07d217a41c5801104520d6c04182d91c960432007c00d03f200140008f250926002c1da80030802396c37c910b02320eb448889371cea18b416b803f1f8100360008f25001a004c002400d82f20004792849300160ed472d800309b210045fd80052216046449b8ffb0c5a0a644f889eb1356241c49280ab01c60aec16f822905b23a5420580090d52067459e88d0801300140008f251cb6000c00582e314ae1512000c00b076a396c00184d908020014413800102f2003400380090452104416c872506da0a9400789fd140a27b44468c731fb2102c2a283ab03120ae43438014801f000c2008e5b09b20004413800b001a00240bc8007054a1aa41da82290e4a0b64208835517f636e462091110fe2018c4f889eb13ee25b449e888d1fb2102c1d58189001e19c43168cf702921372007c00b1cb60db4002800f1056196c2a2801580e63c14094818727b60de401c876908aa314a007c00b0f0a01cc038400d80020d54413800b076a000c2008bfb1cb6001437c81f909c61f6444d89071226096c7eb8937126a27b46068ced0efe3104888801e801305e441380010016000c17a83b51cb613642008bfb000a001c114800908220b64152800d13fa280450289ed13a622346768c7300c6054c20586250316062415c87df0d0e324a006c0030802396c26c8001104e05e400380090016104415283b504520b6412e835517f636e462091110f921f543f8896700c627c44f989eb13ee22f44e9893d111a3f64205800d0ce218b400a813309b9003635480030802002c1da82d9000a2fec72d80730f0a1ee4782877f0d461f7c09486d5008a02a424a8030800f00141aa800b076a000c2008bfb1cb61cc463e8785000e442c01984910afe005c4bb8c9d13da27fc031801a800f000c20080f31cb50006413800308022fec72d80050df2001c00081f909c6007444d881903ce241c111822902f2498415b8785183224d2000c00b0006001c38e83b50802396c0028179001a08a4392800106da442c77f800f057624dc6fa8edd1e41001e413800b076a000c2008bfb1cb6001437c800703f2138c3ec889b120e244c15b8937126a27b46068ced0efe44446268fc3003f1df40a18a268003002c000400d800a002c001882705ea100472d820922da2134398803b00f2003492382bb1e0a0eac54c910b009a05f408c893714163f6479082cd01de093c2e681df01fa05dc30e400782f20c342d2882700160ed472d800309b2100400286f9003e08a4208825d05b2003c4758937139e27f47ec8153081644441d58009000e16047fd862d13e225b401087e9002a23944c08197042e)) (q (ReplayFast.packedGroup 3 0x5e2000c00b076a396c00184d908022fec0008f25092600340fc800f06c216047fd862d053227c44f589f70afa26e4489893d111a02ac05280090d5200441aa8fd7002608a416c840b033a233c46988c5011e1092009ce5b00023c94249800309b2002c0088aeb06aa3fec4f8896d0c5a003c002821d00263b9c21d83cf1a460b0403f4013801a07e472d800309b2000479284930c5a26e40088aeb037e10047fd89f112260d547eb80090d5215f405280ab13ee223414c8bfb102a1fec46888db033a340c0eb40118012002c001800d03f2396c20080011e4a124c316857d01560aec05084d91ff627dc446800f02f2) (ReplayFast.packedGroup 1 0x60004204822900320014200833d0576001c16f8178800f000c0008409045200640028401067a0aec8b68f25000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2314743 : (runProg 6 (evenMask 217) (s2314743,get4 s2314743 0) p2314743).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z294 := (m.upC 6 0 [2, 38] (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z308 := (m.upC 6 1 [2, 14] (by decide))
  have Z309 := (m.upC 6 1 [2, 22] (by decide))
  have Z310 := (m.upC 6 1 [2, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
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
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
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
  have Z743 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z965 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z966 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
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
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1269 := (m.sepC 25 (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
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
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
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
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1587 := (m.sepC 31 (by decide))
  have Z1592 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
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
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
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
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1807 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1844 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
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
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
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
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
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
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3410 := (m.bitC 8 5 (by decide))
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
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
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
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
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
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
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
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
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
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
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
  intro h25 h26 h42 h50 h54 h58 h59 h60 h61 h64 h106 h122 h188
  have u25 := negOk (f:=f) (i:=25) (fun eq => h25 ((cell (p:=z) (x:=24) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u90 := (R u26 Z1269 26)
  have u118 := (R u54 Z2753 54)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2314743 := ⟨⟨⟨⟨⟨⟨(R u1 Z10 1),(R (R (R (R u57 (R Z2929 u25 25) 57) u58 58) u59 59) u61 61),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z926,Z3884,Z926,Z926⟩,Z1593,(R Z2275 u106 106)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3327,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1057,Z3995,Z1057,Z1057⟩,Z1778,Z2409⟩,⟨⟨Z569,Z3550,Z569,Z569⟩,⟨(R u26 Z1283 26),Z4089,(R u26 Z1283 26),(R u26 Z1283 26)⟩,(R Z1902 u69 69),(R Z2615 u59 59)⟩,⟨⟨(R u71 Z729 71),Z3727,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨(R u26 Z1486 26),(R Z4166 u60 60),(R u26 Z1486 26),(R u26 Z1486 26)⟩,(R u57 (R u42 Z2070 42) 57),(R u54 (R Z2776 u50 50) 54)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R (R (R Z3181 u58 58) u61 61) u64 64),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z953,Z3923,Z953,Z953⟩,Z1626,(R (R Z2327 u105 105) u125 125)⟩,⟨⟨Z421,Z3380,Z421,Z421⟩,⟨Z1110,Z4020,Z1110,Z1110⟩,Z1805,Z2430⟩,⟨⟨Z613,Z3585,Z613,Z613⟩,⟨Z1365,Z4107,Z1365,Z1365⟩,(R u70 Z1949 70),Z2654⟩,⟨⟨Z769,Z3763,Z769,Z769⟩,Z1523,(R (R u42 Z2142 42) u58 58),Z2824⟩⟩,⟨⟨⟨Z161,(R Z3261 u125 125),Z161,Z161⟩,⟨Z986,Z3944,Z986,Z986⟩,(R u1 Z1659 1),(R u42 Z2348 42)⟩,⟨⟨Z490,Z3437,Z490,Z490⟩,⟨(R u71 Z1150 71),Z4039,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1832,Z2465⟩,⟨⟨(R u6 Z650 6),Z3633,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨Z1392,(R Z4133 u50 50),Z1392,Z1392⟩,(R u71 Z1994 71),Z2685⟩,⟨⟨(R u1 Z804 1),Z3806,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1546,Z2214,Z2849⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3308,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1022,(R Z3966 u50 50),Z1022,Z1022⟩,(R Z1744 u106 106),Z2385⟩,⟨⟨Z522,Z3498,Z522,Z522⟩,⟨Z1189,Z4071,Z1189,Z1189⟩,Z1866,Z2486⟩,⟨⟨(R u7 Z691 7),Z3686,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨Z1428,(R (R Z4150 u50 50) u60 60),Z1428,Z1428⟩,Z2033,(R u54 Z2707 54)⟩,⟨⟨(R Z892 u90 90),Z3841,(R Z892 u90 90),(R Z892 u90 90)⟩,Z1570,Z2241,Z2890⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u122 Z3089 122),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z933,Z3904,Z933,Z933⟩,(R Z1611 u64 64),(R Z2297 u61 61)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3335,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u6 Z1069 6),Z4000,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1786,Z2413⟩,⟨⟨Z577,Z3568,Z577,Z577⟩,⟨(R (R u26 (R Z1294 u25 25) 26) u58 58),Z4094,(R (R u26 (R Z1294 u25 25) 26) u58 58),(R (R u26 (R Z1294 u25 25) 26) u58 58)⟩,(R u54 (R u6 Z1915 6) 54),(R Z2620 u59 59)⟩,⟨⟨Z739,Z3737,Z739,Z739⟩,Z1491,(R u57 Z2078 57),Z2808⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3231,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z966,Z3927,Z966,Z966⟩,Z1634,Z2332⟩,⟨⟨(R u42 Z434 42),Z3386,(R u42 Z434 42),(R u42 Z434 42)⟩,⟨(R u7 Z1120 7),(R Z4025 u50 50),(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1811,Z2435⟩,⟨⟨Z622,Z3593,Z622,Z622⟩,⟨(R Z1373 u123 123),Z4111,(R Z1373 u123 123),(R Z1373 u123 123)⟩,(R u7 Z1967 7),(R (R Z2673 u50 50) u60 60)⟩,⟨⟨Z777,Z3773,Z777,Z777⟩,(R Z1533 u90 90),Z2181,Z2835⟩⟩,⟨⟨⟨Z187,Z3292,Z187,Z187⟩,⟨Z996,Z3950,Z996,Z996⟩,(R (R Z1687 u105 105) u113 113),Z2359⟩,⟨⟨Z500,Z3445,Z500,Z500⟩,⟨(R u71 Z1156 71),Z4043,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1839,Z2472⟩,⟨⟨(R u70 Z664 70),Z3644,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1408,Z4138,Z1408,Z1408⟩,(R u71 Z2002 71),Z2689⟩,⟨⟨(R u65 Z821 65),Z3823,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1552,(R Z2221 u123 123),Z2855⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3312,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1032,Z3972,Z1032,Z1032⟩,Z1749,Z2389⟩,⟨⟨Z528,Z3508,Z528,Z528⟩,⟨Z1196,Z4075,Z1196,Z1196⟩,Z1879,(R u57 Z2503 57)⟩,⟨⟨(R u7 Z700 7),Z3707,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨(R (R Z1454 u25 25) u61 61),Z4154,(R (R Z1454 u25 25) u61 61),(R (R Z1454 u25 25) u61 61)⟩,Z2042,Z2742⟩,⟨⟨Z900,Z3868,Z900,Z900⟩,Z1575,Z2256,Z2894⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u122 Z3093 122),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z942,Z3910,Z942,Z942⟩,Z1617,Z2304⟩,⟨⟨(R u1 Z379 1),Z3351,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u54 (R u6 Z1077 6) 54),Z4007,(R u54 (R u6 Z1077 6) 54),(R u54 (R u6 Z1077 6) 54)⟩,Z1797,Z2418⟩,⟨⟨Z590,Z3574,Z590,Z590⟩,⟨Z1328,Z4098,Z1328,Z1328⟩,(R u6 Z1923 6),(R (R Z2641 u113 113) u123 123)⟩,⟨⟨Z749,Z3754,Z749,Z749⟩,Z1496,(R u42 Z2121 42),Z2814⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z3236 u59 59) u64 64),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z975,Z3932,Z975,Z975⟩,Z1638,Z2337⟩,⟨⟨(R (R Z472 u90 90) u106 106),Z3422,(R (R Z472 u90 90) u106 106),(R (R Z472 u90 90) u106 106)⟩,⟨(R u7 Z1127 7),(R Z4029 u60 60),(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1822,(R Z2456 u64 64)⟩,⟨⟨Z633,Z3610,Z633,Z633⟩,⟨(R u26 Z1377 26),(R Z4125 u50 50),(R u26 Z1377 26),(R u26 Z1377 26)⟩,(R u7 Z1974 7),Z2677⟩,⟨⟨Z786,Z3787,Z786,Z786⟩,Z1537,Z2192,Z2839⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3296,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z1001,Z3954,Z1001,Z1001⟩,(R u42 Z1704 42),Z2371⟩,⟨⟨Z506,Z3470,Z506,Z506⟩,⟨Z1170,Z4047,Z1170,Z1170⟩,Z1847,Z2476⟩,⟨⟨(R u70 Z673 70),Z3653,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1418,Z4142,Z1418,Z1418⟩,Z2011,Z2693⟩,⟨⟨Z845,Z3828,Z845,Z845⟩,Z1561,(R u42 Z2225 42),Z2859⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3316,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1039,Z3978,Z1039,Z1039⟩,Z1760,Z2394⟩,⟨⟨Z551,Z3515,Z551,Z551⟩,⟨Z1204,Z4080,Z1204,Z1204⟩,Z1884,(R u122 Z2581 122)⟩,⟨⟨(R u7 Z706 7),Z3713,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨(R (R Z1476 u89 89) u125 125),Z4158,(R (R Z1476 u89 89) u125 125),(R (R Z1476 u89 89) u125 125)⟩,Z2049,(R (R (R Z2751 u113 113) u118 118) u125 125)⟩,⟨⟨Z907,Z3876,Z907,Z907⟩,Z1581,Z2266,Z2905⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3097,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z949,Z3916,Z949,Z949⟩,Z1621,(R (R Z2323 u105 105) u125 125)⟩,⟨⟨(R u65 Z396 65),Z3373,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u70 Z1095 70),Z4015,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1801,Z2422⟩,⟨⟨(R Z602 u5 5),Z3579,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨(R (R Z1346 u25 25) u59 59),Z4103,(R (R Z1346 u25 25) u59 59),(R (R Z1346 u25 25) u59 59)⟩,(R u70 Z1938 70),(R Z2645 u123 123)⟩,⟨⟨Z758,Z3759,Z758,Z758⟩,Z1509,(R u42 Z2135 42),Z2819⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3247,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z979,Z3936,Z979,Z979⟩,(R u1 Z1647 1),(R u42 Z2342 42)⟩,⟨⟨Z478,Z3432,Z478,Z478⟩,⟨(R u71 Z1142 71),Z4034,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1826,(R Z2461 u64 64)⟩,⟨⟨(R u6 Z642 6),Z3616,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨Z1383,(R Z4129 u60 60),Z1383,Z1383⟩,Z1979,Z2681⟩,⟨⟨Z792,Z3795,Z792,Z792⟩,Z1541,(R Z2196 u59 59),Z2844⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3300,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z1009,Z3961,Z1009,Z1009⟩,Z1731,(R Z2381 u106 106)⟩,⟨⟨Z513,Z3479,Z513,Z513⟩,⟨Z1181,Z4067,Z1181,Z1181⟩,Z1851,Z2482⟩,⟨⟨(R u70 Z679 70),Z3661,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨(R Z1422 u90 90),Z4146,(R Z1422 u90 90),(R Z1422 u90 90)⟩,Z2022,(R u54 Z2701 54)⟩,⟨⟨Z872,Z3835,Z872,Z872⟩,Z1565,Z2232,Z2865⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3320,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1048,Z3985,Z1048,Z1048⟩,Z1773,Z2399⟩,⟨⟨Z560,Z3522,Z560,Z560⟩,⟨Z1213,Z4085,Z1213,Z1213⟩,Z1892,Z2594⟩,⟨⟨(R u71 Z721 71),Z3719,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨(R (R Z1480 u89 89) u125 125),(R Z4162 u60 60),(R (R Z1480 u89 89) u125 125),(R (R Z1480 u89 89) u125 125)⟩,Z2060,(R u54 Z2761 54)⟩,⟨⟨Z919,Z3880,Z919,Z919⟩,Z1585,(R Z2270 u106 106),(R Z2909 u118 118)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R u122 (R u121 Z2973 121) 122),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z928,Z3885,Z928,Z928⟩,Z1595,Z2276⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3328,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u6 Z1060 6),Z3996,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1780,Z2410⟩,⟨⟨Z570,Z3563,Z570,Z570⟩,⟨(R (R u26 (R Z1291 u25 25) 26) u58 58),Z4090,(R (R u26 (R Z1291 u25 25) 26) u58 58),(R (R u26 (R Z1291 u25 25) 26) u58 58)⟩,Z1905,(R Z2616 u59 59)⟩,⟨⟨(R u71 Z730 71),Z3729,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨(R u26 Z1487 26),Z4167,(R u26 Z1487 26),(R u26 Z1487 26)⟩,(R u57 (R u42 Z2072 42) 57),(R u54 (R Z2779 u50 50) 54)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R u122 Z3196 122),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z955,Z3924,Z955,Z955⟩,Z1627,(R (R Z2328 u105 105) u125 125)⟩,⟨⟨(R u42 Z425 42),Z3382,(R u42 Z425 42),(R u42 Z425 42)⟩,⟨(R u7 Z1113 7),Z4022,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1806,Z2432⟩,⟨⟨Z616,Z3586,Z616,Z616⟩,⟨(R (R Z1370 u89 89) u123 123),Z4108,(R (R Z1370 u89 89) u123 123),(R (R Z1370 u89 89) u123 123)⟩,(R Z1952 u118 118),Z2657⟩,⟨⟨Z771,Z3765,Z771,Z771⟩,(R Z1529 u90 90),(R (R u42 Z2143 42) u58 58),Z2829⟩⟩,⟨⟨⟨Z162,(R Z3262 u123 123),Z162,Z162⟩,⟨Z988,Z3945,Z988,Z988⟩,(R u65 Z1670 65),Z2353⟩,⟨⟨Z493,Z3439,Z493,Z493⟩,⟨(R u71 Z1152 71),Z4040,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1833,Z2468⟩,⟨⟨(R u6 Z651 6),Z3635,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨(R Z1400 u60 60),Z4134,(R Z1400 u60 60),(R Z1400 u60 60)⟩,(R u71 Z1997 71),Z2686⟩,⟨⟨(R u1 Z808 1),Z3811,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1547,(R (R Z2217 u105 105) u123 123),Z2850⟩⟩,⟨⟨⟨(R u7 Z294 7),Z3309,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨(R Z1025 u5 5),Z3968,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R Z1745 u106 106),Z2386⟩,⟨⟨Z525,Z3500,Z525,Z525⟩,⟨Z1191,Z4072,Z1191,Z1191⟩,Z1869,Z2487⟩,⟨⟨(R u7 Z694 7),Z3689,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨(R (R Z1450 u25 25) u61 61),(R Z4151 u50 50),(R (R Z1450 u25 25) u61 61),(R (R Z1450 u25 25) u61 61)⟩,Z2034,Z2712⟩,⟨⟨(R Z896 u90 90),Z3854,(R Z896 u90 90),(R Z896 u90 90)⟩,Z1571,(R Z2248 u60 60),Z2891⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u122 Z3090 122),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z935,Z3905,Z935,Z935⟩,(R Z1613 u64 64),(R Z2299 u61 61)⟩,⟨⟨Z368,Z3337,Z368,Z368⟩,⟨(R u54 (R u6 Z1073 6) 54),(R Z4001 u50 50),(R u54 (R u6 Z1073 6) 54),(R u54 (R u6 Z1073 6) 54)⟩,Z1789,Z2414⟩,⟨⟨Z578,Z3569,Z578,Z578⟩,⟨(R (R u26 Z1295 26) u58 58),(R Z4095 u50 50),(R (R u26 Z1295 26) u58 58),(R (R u26 Z1295 26) u58 58)⟩,(R u6 Z1918 6),Z2626⟩,⟨⟨Z743,Z3739,Z743,Z743⟩,(R u26 Z1492 26),(R u57 Z2080 57),Z2811⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R (R (R Z3232 u59 59) u61 61) u64 64),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z972,Z3928,Z972,Z972⟩,Z1635,Z2333⟩,⟨⟨(R u42 (R u26 Z437 26) 42),Z3388,(R u42 (R u26 Z437 26) 42),(R u42 (R u26 Z437 26) 42)⟩,⟨(R u7 Z1122 7),Z4026,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1812,Z2440⟩,⟨⟨Z625,Z3595,Z625,Z625⟩,⟨(R (R Z1374 u89 89) u123 123),Z4112,(R (R Z1374 u89 89) u123 123),(R (R Z1374 u89 89) u123 123)⟩,(R u7 Z1968 7),Z2674⟩,⟨⟨Z778,Z3774,Z778,Z778⟩,Z1534,Z2183,Z2836⟩⟩,⟨⟨⟨Z188,Z3293,Z188,Z188⟩,⟨Z998,Z3951,Z998,Z998⟩,Z1693,Z2363⟩,⟨⟨Z501,Z3446,Z501,Z501⟩,⟨Z1158,Z4044,Z1158,Z1158⟩,Z1841,Z2473⟩,⟨⟨(R u70 Z667 70),Z3645,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1409,Z4139,Z1409,Z1409⟩,(R u71 Z2003 71),Z2690⟩,⟨⟨(R u65 Z824 65),Z3824,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1553,(R (R Z2222 u105 105) u123 123),Z2856⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3313,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1034,(R Z3973 u60 60),Z1034,Z1034⟩,Z1751,Z2390⟩,⟨⟨Z533,Z3509,Z533,Z533⟩,⟨Z1198,Z4076,Z1198,Z1198⟩,Z1880,(R u57 Z2505 57)⟩,⟨⟨(R u7 Z701 7),Z3708,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨Z1457,(R Z4155 u60 60),Z1457,Z1457⟩,Z2043,(R (R (R Z2747 u113 113) u118 118) u125 125)⟩,⟨⟨Z902,Z3873,Z902,Z902⟩,Z1576,Z2257,Z2895⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u122 Z3094 122),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z945,Z3912,Z945,Z945⟩,Z1618,Z2306⟩,⟨⟨(R u1 Z383 1),Z3352,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u70 Z1086 70),(R Z4009 u60 60),(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1798,Z2419⟩,⟨⟨Z596,Z3575,Z596,Z596⟩,⟨Z1330,(R Z4099 u60 60),Z1330,Z1330⟩,(R u54 (R u6 Z1924 6) 54),(R (R Z2642 u113 113) u123 123)⟩,⟨⟨Z751,Z3756,Z751,Z751⟩,Z1497,(R u42 Z2124 42),Z2815⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z3237 u59 59) u61 61),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z976,(R Z3933 u60 60),Z976,Z976⟩,Z1639,Z2339⟩,⟨⟨(R (R Z473 u90 90) u106 106),Z3424,(R (R Z473 u90 90) u106 106),(R (R Z473 u90 90) u106 106)⟩,⟨(R u7 Z1129 7),Z4030,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1823,(R Z2458 u64 64)⟩,⟨⟨(R u6 Z635 6),Z3613,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨(R u26 Z1378 26),Z4126,(R u26 Z1378 26),(R u26 Z1378 26)⟩,(R u7 Z1976 7),Z2678⟩,⟨⟨Z787,Z3789,Z787,Z787⟩,Z1538,(R Z2193 u59 59),Z2840⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3297,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z1002,Z3956,Z1002,Z1002⟩,(R Z1716 u50 50),(R Z2376 u106 106)⟩,⟨⟨Z507,Z3471,Z507,Z507⟩,⟨Z1172,Z4063,Z1172,Z1172⟩,Z1848,Z2477⟩,⟨⟨(R u70 Z674 70),Z3654,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1419,Z4143,Z1419,Z1419⟩,Z2016,Z2696⟩,⟨⟨(R u26 Z847 26),Z3829,(R u26 Z847 26),(R u26 Z847 26)⟩,Z1562,(R u42 Z2227 42),(R u54 Z2860 54)⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3317,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1041,Z3979,Z1041,Z1041⟩,Z1763,Z2395⟩,⟨⟨Z552,Z3517,Z552,Z552⟩,⟨Z1207,Z4082,Z1207,Z1207⟩,Z1886,(R u122 Z2582 122)⟩,⟨⟨(R u71 Z714 71),Z3715,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨(R (R Z1477 u89 89) u125 125),(R Z4159 u60 60),(R (R Z1477 u89 89) u125 125),(R (R Z1477 u89 89) u125 125)⟩,Z2051,(R (R Z2752 u113 113) u125 125)⟩,⟨⟨Z911,Z3877,Z911,Z911⟩,Z1582,Z2267,(R Z2906 u118 118)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z3103 u123 123),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z950,Z3919,Z950,Z950⟩,Z1623,(R Z2324 u105 105)⟩,⟨⟨(R u65 Z399 65),Z3375,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u70 Z1097 70),Z4017,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1802,Z2424⟩,⟨⟨Z609,Z3581,Z609,Z609⟩,⟨(R (R Z1348 u25 25) u59 59),Z4104,(R (R Z1348 u25 25) u59 59),(R (R Z1348 u25 25) u59 59)⟩,(R u70 Z1940 70),(R (R Z2646 u113 113) u123 123)⟩,⟨⟨Z760,Z3760,Z760,Z760⟩,Z1510,(R (R u42 Z2138 42) u58 58),Z2820⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z3258 u123 123) u125 125),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z982,Z3938,Z982,Z982⟩,(R u1 Z1650 1),Z2343⟩,⟨⟨Z480,Z3433,Z480,Z480⟩,⟨(R u71 Z1144 71),Z4035,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1827,Z2462⟩,⟨⟨(R u6 Z644 6),Z3619,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨(R u26 Z1386 26),Z4130,(R u26 Z1386 26),(R u26 Z1386 26)⟩,(R u71 Z1988 71),Z2682⟩,⟨⟨(R u1 Z795 1),Z3797,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1543,Z2201,Z2845⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3305,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1013,Z3963,Z1013,Z1013⟩,(R Z1741 u106 106),Z2382⟩,⟨⟨Z516,Z3488,Z516,Z516⟩,⟨Z1184,Z4068,Z1184,Z1184⟩,Z1852,Z2483⟩,⟨⟨Z682,Z3663,Z682,Z682⟩,⟨(R Z1423 u90 90),(R Z4147 u50 50),(R Z1423 u90 90),(R Z1423 u90 90)⟩,Z2023,(R u54 Z2703 54)⟩,⟨⟨Z875,Z3837,Z875,Z875⟩,Z1566,(R u42 Z2234 42),(R u54 Z2871 54)⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z3321,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R Z1051 u69 69),Z3986,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1774,Z2401⟩,⟨⟨Z561,Z3524,Z561,Z561⟩,⟨Z1214,Z4086,Z1214,Z1214⟩,Z1895,Z2595⟩,⟨⟨(R u71 Z723 71),Z3721,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨Z1481,Z4163,Z1481,Z1481⟩,Z2061,(R u54 Z2762 54)⟩,⟨⟨Z921,Z3881,Z921,Z921⟩,Z1586,(R Z2271 u106 106),Z2910⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R u122 (R u121 Z2974 121) 122),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z929,Z3886,Z929,Z929⟩,(R Z1609 u64 64),Z2280⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3331,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u6 Z1063 6),Z3997,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1783,Z2411⟩,⟨⟨Z574,Z3564,Z574,Z574⟩,⟨(R (R u26 (R Z1292 u25 25) 26) u58 58),Z4092,(R (R u26 (R Z1292 u25 25) 26) u58 58),(R (R u26 (R Z1292 u25 25) 26) u58 58)⟩,(R u6 Z1909 6),(R Z2618 u59 59)⟩,⟨⟨(R u71 Z732 71),Z3733,(R u71 Z732 71),(R u71 Z732 71)⟩,(R u26 Z1488 26),(R u57 (R u42 Z2074 42) 57),Z2806⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R (R Z3208 u118 118) u125 125),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z962,(R Z3925 u50 50),Z962,Z962⟩,Z1628,Z2329⟩,⟨⟨(R u42 (R u26 Z431 26) 42),Z3384,(R u42 (R u26 Z431 26) 42),(R u42 (R u26 Z431 26) 42)⟩,⟨(R u7 Z1116 7),Z4023,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1807,Z2433⟩,⟨⟨Z618,Z3589,Z618,Z618⟩,⟨(R (R Z1371 u89 89) u123 123),Z4109,(R (R Z1371 u89 89) u123 123),(R (R Z1371 u89 89) u123 123)⟩,Z1958,Z2666⟩,⟨⟨Z772,Z3767,Z772,Z772⟩,(R Z1530 u90 90),Z2170,Z2833⟩⟩,⟨⟨⟨Z163,(R (R Z3263 u123 123) u125 125),Z163,Z163⟩,⟨Z992,Z3946,Z992,Z992⟩,(R u65 Z1673 65),Z2357⟩,⟨⟨Z495,Z3441,Z495,Z495⟩,⟨(R u71 Z1153 71),(R Z4041 u50 50),(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1834,Z2469⟩,⟨⟨Z656,Z3641,Z656,Z656⟩,⟨Z1406,Z4135,Z1406,Z1406⟩,(R u71 Z1999 71),Z2687⟩,⟨⟨(R u1 Z811 1),Z3816,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1549,(R (R Z2219 u105 105) u123 123),Z2853⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3310,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R Z1027 u5 5),Z3970,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1746,Z2387⟩,⟨⟨Z526,Z3501,Z526,Z526⟩,⟨Z1193,Z4073,Z1193,Z1193⟩,(R Z1874 u5 5),(R u57 Z2499 57)⟩,⟨⟨(R u7 Z695 7),Z3690,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨(R (R Z1451 u25 25) u61 61),(R Z4152 u50 50),(R (R Z1451 u25 25) u61 61),(R (R Z1451 u25 25) u61 61)⟩,Z2035,Z2713⟩,⟨⟨(R Z897 u90 90),Z3861,(R Z897 u90 90),(R Z897 u90 90)⟩,Z1572,Z2254,Z2892⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u122 Z3091 122),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z937,Z3906,Z937,Z937⟩,Z1615,(R Z2300 u61 61)⟩,⟨⟨(R u1 Z370 1),Z3339,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u6 Z1074 6),(R Z4002 u50 50),(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1794,Z2415⟩,⟨⟨Z579,Z3570,Z579,Z579⟩,⟨Z1322,Z4096,Z1322,Z1322⟩,(R u6 Z1920 6),Z2630⟩,⟨⟨Z745,Z3749,Z745,Z745⟩,(R u26 Z1493 26),(R u57 Z2081 57),Z2812⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R (R (R Z3233 u59 59) u61 61) u64 64),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z973,Z3930,Z973,Z973⟩,Z1636,(R u42 Z2335 42)⟩,⟨⟨(R u42 (R u26 Z440 26) 42),Z3390,(R u42 (R u26 Z440 26) 42),(R u42 (R u26 Z440 26) 42)⟩,⟨(R u7 Z1124 7),Z4027,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1814,Z2442⟩,⟨⟨(R Z627 u69 69),Z3596,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1375,Z4123,Z1375,Z1375⟩,(R u7 Z1971 7),Z2675⟩,⟨⟨Z781,Z3784,Z781,Z781⟩,Z1535,Z2185,Z2837⟩⟩,⟨⟨⟨Z189,Z3294,Z189,Z189⟩,⟨Z999,Z3952,Z999,Z999⟩,(R u42 Z1695 42),Z2365⟩,⟨⟨Z503,Z3456,Z503,Z503⟩,⟨Z1163,(R Z4045 u60 60),Z1163,Z1163⟩,Z1844,Z2474⟩,⟨⟨(R u70 Z668 70),Z3651,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨Z1410,(R Z4140 u50 50),Z1410,Z1410⟩,(R u71 Z2004 71),Z2691⟩,⟨⟨(R u65 Z830 65),Z3825,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1555,Z2223,Z2857⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3314,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1035,(R Z3974 u60 60),Z1035,Z1035⟩,Z1752,Z2392⟩,⟨⟨Z548,Z3510,Z548,Z548⟩,⟨Z1200,Z4077,Z1200,Z1200⟩,Z1881,(R u57 Z2506 57)⟩,⟨⟨(R u7 Z703 7),Z3710,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨Z1462,Z4156,Z1462,Z1462⟩,Z2045,(R (R (R Z2748 u113 113) u118 118) u125 125)⟩,⟨⟨Z903,Z3874,Z903,Z903⟩,Z1578,Z2258,Z2902⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3095,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z947,Z3913,Z947,Z947⟩,Z1619,Z2311⟩,⟨⟨(R u1 Z386 1),Z3353,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u70 Z1089 70),(R Z4010 u60 60),(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1799,Z2420⟩,⟨⟨Z599,Z3577,Z599,Z599⟩,⟨(R (R Z1344 u25 25) u59 59),Z4100,(R (R Z1344 u25 25) u59 59),(R (R Z1344 u25 25) u59 59)⟩,(R u54 (R u6 Z1925 6) 54),(R Z2643 u113 113)⟩,⟨⟨Z752,Z3757,Z752,Z752⟩,(R u26 Z1499 26),(R u42 Z2128 42),Z2817⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3245,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z977,(R Z3934 u60 60),Z977,Z977⟩,Z1640,(R u42 Z2340 42)⟩,⟨⟨Z474,Z3425,Z474,Z474⟩,⟨(R u7 Z1130 7),Z4031,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1824,(R Z2459 u64 64)⟩,⟨⟨(R u6 Z638 6),Z3614,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨Z1380,Z4127,Z1380,Z1380⟩,(R u7 Z1977 7),Z2679⟩,⟨⟨Z789,Z3791,Z789,Z789⟩,Z1539,(R Z2194 u59 59),Z2841⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3298,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z1003,Z3959,Z1003,Z1003⟩,Z1722,(R Z2378 u106 106)⟩,⟨⟨Z510,Z3472,Z510,Z510⟩,⟨Z1174,Z4064,Z1174,Z1174⟩,Z1849,Z2479⟩,⟨⟨(R u70 Z676 70),Z3656,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1420,(R Z4144 u60 60),Z1420,Z1420⟩,Z2017,Z2698⟩,⟨⟨(R u26 Z856 26),Z3830,(R u26 Z856 26),(R u26 Z856 26)⟩,Z1563,Z2228,(R u54 Z2862 54)⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3318,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1043,Z3980,Z1043,Z1043⟩,Z1768,Z2396⟩,⟨⟨Z553,Z3519,Z553,Z553⟩,⟨Z1210,(R Z4083 u50 50),Z1210,Z1210⟩,Z1889,Z2583⟩,⟨⟨(R u71 Z717 71),Z3716,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨(R Z1478 u125 125),Z4160,(R Z1478 u125 125),(R Z1478 u125 125)⟩,Z2054,(R u54 Z2755 54)⟩,⟨⟨Z913,Z3878,Z913,Z913⟩,Z1583,Z2268,(R Z2907 u118 118)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3158,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z951,Z3920,Z951,Z951⟩,Z1624,(R (R Z2325 u105 105) u125 125)⟩,⟨⟨(R u65 Z405 65),Z3376,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u70 Z1100 70),Z4018,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1803,Z2425⟩,⟨⟨Z610,Z3582,Z610,Z610⟩,⟨Z1353,Z4105,Z1353,Z1353⟩,(R u70 Z1944 70),Z2647⟩,⟨⟨Z761,Z3761,Z761,Z761⟩,Z1511,(R (R u42 Z2140 42) u58 58),Z2821⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z3259 u123 123) u125 125),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z983,Z3939,Z983,Z983⟩,(R u1 Z1655 1),Z2345⟩,⟨⟨Z481,Z3434,Z481,Z481⟩,⟨(R u71 Z1146 71),Z4036,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1828,Z2463⟩,⟨⟨(R u6 Z647 6),Z3620,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨(R u26 Z1387 26),Z4131,(R u26 Z1387 26),(R u26 Z1387 26)⟩,(R u71 Z1991 71),Z2683⟩,⟨⟨(R u1 Z798 1),Z3803,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1544,Z2203,Z2846⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3306,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1015,Z3964,Z1015,Z1015⟩,Z1742,Z2383⟩,⟨⟨Z519,Z3491,Z519,Z519⟩,⟨Z1186,Z4069,Z1186,Z1186⟩,Z1857,Z2484⟩,⟨⟨Z686,Z3666,Z686,Z686⟩,⟨(R Z1425 u90 90),(R Z4148 u50 50),(R Z1425 u90 90),(R Z1425 u90 90)⟩,Z2025,(R u54 Z2704 54)⟩,⟨⟨Z878,Z3839,Z878,Z878⟩,Z1567,(R u42 Z2236 42),(R u54 Z2872 54)⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z3323,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R Z1053 u69 69),Z3989,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1775,Z2404⟩,⟨⟨Z562,Z3545,Z562,Z562⟩,⟨(R u26 Z1280 26),(R Z4087 u60 60),(R u26 Z1280 26),(R u26 Z1280 26)⟩,(R Z1900 u69 69),Z2606⟩,⟨⟨(R u71 Z726 71),Z3722,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨(R u26 Z1482 26),Z4164,(R u26 Z1482 26),(R u26 Z1482 26)⟩,Z2062,(R u54 Z2767 54)⟩,⟨⟨Z924,Z3882,Z924,Z924⟩,Z1587,(R Z2272 u106 106),(R Z2911 u118 118)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R u122 (R u121 Z2977 121) 122),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z931,Z3903,Z931,Z931⟩,(R Z1610 u64 64),Z2291⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3333,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u54 (R u6 Z1067 6) 54),Z3999,(R u54 (R u6 Z1067 6) 54),(R u54 (R u6 Z1067 6) 54)⟩,Z1784,Z2412⟩,⟨⟨Z576,Z3566,Z576,Z576⟩,⟨(R (R u26 (R Z1293 u25 25) 26) u58 58),Z4093,(R (R u26 (R Z1293 u25 25) 26) u58 58),(R (R u26 (R Z1293 u25 25) 26) u58 58)⟩,(R u6 Z1912 6),(R Z2619 u59 59)⟩,⟨⟨Z735,Z3735,Z735,Z735⟩,Z1490,(R u57 Z2076 57),Z2807⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3211,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z965,(R Z3926 u50 50),Z965,Z965⟩,Z1630,(R u42 Z2330 42)⟩,⟨⟨(R u26 Z433 26),Z3385,(R u26 Z433 26),(R u26 Z433 26)⟩,⟨(R u7 Z1118 7),Z4024,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1810,Z2434⟩,⟨⟨Z619,Z3591,Z619,Z619⟩,⟨(R (R Z1372 u89 89) u123 123),(R Z4110 u60 60),(R (R Z1372 u89 89) u123 123),(R (R Z1372 u89 89) u123 123)⟩,(R u7 Z1965 7),(R (R Z2668 u50 50) u60 60)⟩,⟨⟨Z775,Z3769,Z775,Z775⟩,(R Z1532 u90 90),Z2177,Z2834⟩⟩,⟨⟨⟨Z164,Z3291,Z164,Z164⟩,⟨Z994,Z3949,Z994,Z994⟩,(R u65 Z1679 65),Z2358⟩,⟨⟨Z496,Z3443,Z496,Z496⟩,⟨(R u71 Z1155 71),Z4042,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1837,Z2470⟩,⟨⟨(R u70 Z661 70),Z3642,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1407,(R Z4137 u60 60),Z1407,Z1407⟩,(R u71 Z2000 71),Z2688⟩,⟨⟨(R Z814 u25 25),Z3817,(R Z814 u25 25),(R Z814 u25 25)⟩,Z1550,(R (R Z2220 u105 105) u123 123),Z2854⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3311,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R Z1028 u5 5),Z3971,(R Z1028 u5 5),(R Z1028 u5 5)⟩,Z1748,Z2388⟩,⟨⟨Z527,Z3505,Z527,Z527⟩,⟨Z1194,(R Z4074 u60 60),Z1194,Z1194⟩,(R Z1875 u5 5),(R u57 Z2502 57)⟩,⟨⟨(R u7 Z697 7),Z3696,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨(R (R Z1453 u25 25) u61 61),Z4153,(R (R Z1453 u25 25) u61 61),(R (R Z1453 u25 25) u61 61)⟩,Z2040,(R Z2726 u61 61)⟩,⟨⟨Z898,Z3866,Z898,Z898⟩,Z1573,Z2255,Z2893⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u122 Z3092 122),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z939,Z3909,Z939,Z939⟩,Z1616,(R Z2301 u61 61)⟩,⟨⟨(R u1 Z373 1),Z3341,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u54 (R u6 Z1076 6) 54),Z4003,(R u54 (R u6 Z1076 6) 54),(R u54 (R u6 Z1076 6) 54)⟩,Z1795,Z2416⟩,⟨⟨Z580,Z3572,Z580,Z580⟩,⟨Z1327,Z4097,Z1327,Z1327⟩,(R u54 (R u6 Z1921 6) 54),Z2639⟩,⟨⟨Z746,Z3752,Z746,Z746⟩,(R u26 Z1494 26),(R u57 Z2083 57),Z2813⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R (R Z3234 u59 59) u61 61) u64 64),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z974,Z3931,Z974,Z974⟩,Z1637,(R u42 Z2336 42)⟩,⟨⟨Z448,Z3410,Z448,Z448⟩,⟨(R u7 Z1126 7),Z4028,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1820,Z2448⟩,⟨⟨(R Z628 u69 69),Z3606,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨(R u26 Z1376 26),Z4124,(R u26 Z1376 26),(R u26 Z1376 26)⟩,(R u7 Z1973 7),Z2676⟩,⟨⟨Z784,Z3786,Z784,Z784⟩,Z1536,(R Z2191 u59 59),Z2838⟩⟩,⟨⟨⟨Z190,Z3295,Z190,Z190⟩,⟨Z1000,Z3953,Z1000,Z1000⟩,(R u42 Z1698 42),Z2369⟩,⟨⟨Z504,Z3469,Z504,Z504⟩,⟨Z1168,Z4046,Z1168,Z1168⟩,Z1846,Z2475⟩,⟨⟨(R u70 Z670 70),Z3652,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1411,Z4141,Z1411,Z1411⟩,Z2005,Z2692⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3827,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1560,(R u42 Z2224 42),Z2858⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3315,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1037,Z3976,Z1037,Z1037⟩,Z1754,Z2393⟩,⟨⟨Z550,Z3512,Z550,Z550⟩,⟨Z1202,Z4078,Z1202,Z1202⟩,Z1883,(R Z2511 u50 50)⟩,⟨⟨(R u7 Z704 7),Z3712,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨Z1468,Z4157,Z1468,Z1468⟩,Z2048,(R (R Z2750 u118 118) u125 125)⟩,⟨⟨Z905,Z3875,Z905,Z905⟩,Z1579,Z2259,Z2904⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3096,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z948,Z3914,Z948,Z948⟩,Z1620,Z2317⟩,⟨⟨(R Z391 u25 25),Z3372,(R Z391 u25 25),(R Z391 u25 25)⟩,⟨(R u70 Z1091 70),Z4011,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1800,Z2421⟩,⟨⟨(R Z601 u5 5),Z3578,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R (R Z1345 u25 25) u59 59),Z4101,(R (R Z1345 u25 25) u59 59),(R (R Z1345 u25 25) u59 59)⟩,(R u70 Z1935 70),(R (R Z2644 u113 113) u123 123)⟩,⟨⟨Z755,Z3758,Z755,Z755⟩,(R u26 Z1500 26),(R u42 Z2130 42),Z2818⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3246,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z978,Z3935,Z978,Z978⟩,(R u1 Z1644 1),(R u42 Z2341 42)⟩,⟨⟨Z477,Z3427,Z477,Z477⟩,⟨(R u71 Z1139 71),Z4033,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1825,(R Z2460 u64 64)⟩,⟨⟨(R u6 Z641 6),Z3615,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨Z1381,Z4128,Z1381,Z1381⟩,(R u7 Z1978 7),Z2680⟩,⟨⟨Z790,Z3792,Z790,Z790⟩,Z1540,(R Z2195 u59 59),Z2843⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3299,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z1004,Z3960,Z1004,Z1004⟩,Z1725,(R Z2380 u106 106)⟩,⟨⟨Z512,Z3477,Z512,Z512⟩,⟨Z1176,Z4065,Z1176,Z1176⟩,Z1850,Z2480⟩,⟨⟨(R u70 Z677 70),Z3658,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1421,Z4145,Z1421,Z1421⟩,Z2019,Z2700⟩,⟨⟨(R Z868 u50 50),Z3833,(R Z868 u50 50),(R Z868 u50 50)⟩,Z1564,Z2230,(R u54 Z2863 54)⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3319,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1045,Z3981,Z1045,Z1045⟩,Z1769,Z2398⟩,⟨⟨Z558,Z3521,Z558,Z558⟩,⟨Z1212,Z4084,Z1212,Z1212⟩,Z1890,(R (R Z2590 u113 113) u118 118)⟩,⟨⟨(R u71 Z720 71),Z3718,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨(R (R Z1479 u89 89) u125 125),Z4161,(R (R Z1479 u89 89) u125 125),(R (R Z1479 u89 89) u125 125)⟩,Z2059,(R u54 Z2756 54)⟩,⟨⟨Z916,Z3879,Z916,Z916⟩,Z1584,Z2269,(R Z2908 u118 118)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R u54 Z3178 54),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z952,Z3921,Z952,Z952⟩,Z1625,(R Z2326 u125 125)⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3378,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R Z1105 u118 118),Z4019,(R Z1105 u118 118),(R Z1105 u118 118)⟩,Z1804,Z2427⟩,⟨⟨Z612,Z3583,Z612,Z612⟩,⟨Z1356,(R Z4106 u50 50),Z1356,Z1356⟩,(R u70 Z1946 70),Z2653⟩,⟨⟨Z763,Z3762,Z763,Z763⟩,Z1522,(R (R u42 Z2141 42) u58 58),Z2823⟩⟩,⟨⟨⟨Z141,(R (R Z3260 u123 123) u125 125),Z141,Z141⟩,⟨Z984,Z3943,Z984,Z984⟩,(R u1 Z1656 1),(R u42 Z2346 42)⟩,⟨⟨Z484,Z3436,Z484,Z484⟩,⟨(R u71 Z1148 71),Z4038,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1830,Z2464⟩,⟨⟨(R u6 Z648 6),Z3632,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨(R u26 Z1389 26),Z4132,(R u26 Z1389 26),(R u26 Z1389 26)⟩,(R u71 Z1993 71),Z2684⟩,⟨⟨(R u1 Z802 1),Z3805,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1545,Z2205,Z2847⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3307,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1019,(R Z3965 u50 50),Z1019,Z1019⟩,(R Z1743 u106 106),Z2384⟩,⟨⟨Z521,Z3495,Z521,Z521⟩,⟨Z1187,(R Z4070 u50 50),Z1187,Z1187⟩,Z1860,Z2485⟩,⟨⟨(R u7 Z688 7),Z3670,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨(R Z1427 u90 90),(R Z4149 u50 50),(R Z1427 u90 90),(R Z1427 u90 90)⟩,Z2028,(R u54 Z2706 54)⟩,⟨⟨Z884,Z3840,Z884,Z884⟩,Z1569,(R u42 Z2238 42),(R Z2884 u64 64)⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z3325,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R Z1054 u69 69),Z3991,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1777,Z2406⟩,⟨⟨Z563,Z3546,Z563,Z563⟩,⟨(R u26 Z1281 26),Z4088,(R u26 Z1281 26),(R u26 Z1281 26)⟩,(R Z1901 u69 69),Z2607⟩,⟨⟨(R u71 Z727 71),Z3724,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨Z1485,(R Z4165 u60 60),Z1485,Z1485⟩,(R u57 (R u42 Z2067 42) 57),(R u54 Z2768 54)⟩,⟨⟨Z925,Z3883,Z925,Z925⟩,Z1592,(R Z2273 u106 106),(R u57 Z2926 57)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2314743 ok2314743)
