import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s2438960 : Store4 := (node (node (node (node (node (lf 141841429446674) (lf 103916399648923) (lf 14832853205) (lf 3408183)) (node (lf 101715631349909) (lf 9371810785588751548574) (lf 15369789635) (lf 128653061865496)) (node (lf 125356406571173) (lf 120410282221763) (lf 7584129069) (lf 139650862661696)) (node (lf 12550840499) (lf 990910679573217476) (lf 136904768684216) (lf 12550840499))) (node (node (lf 1812127763) (lf 68723839311925) (lf 9298154428528259072156) (lf 3375445)) (node (lf 10805813403) (lf 869299194036617376) (lf 1044961022799544484) (lf 2031736)) (node (lf 10994736874783114616866) (lf 990906280989769924) (lf 132507192090799) (lf 138552827412566)) (node (lf 103916265447573) (lf 999917878962176198) (lf 16980345020) (lf 103916265447573))) (node (node (lf 46732801187861) (lf 139100905971869) (lf 122610245099727) (lf 3457383)) (node (lf 10671579287) (lf 5704884293) (lf 1071983720075411622) (lf 102266795671606)) (node (lf 11879686309) (lf 1513271052884099148) (lf 9372026984762365821102) (lf 131956831289446)) (node (lf 855785096552530086) (lf 14564384981) (lf 8523817025) (lf 855785096552530086))) (node (node (lf 100615582834835) (lf 106115691405471) (lf 122060556402896) (lf 3219847)) (node (lf 11476967587) (lf 118211393151171) (lf 136355080093924) (lf 125356808634426)) (node (lf 16040583343) (lf 14295916691) (lf 1007699) (lf 16040583343)) (node (lf 136901614297269) (lf 121510733373595) (lf 3178765) (lf 136901614297269)))) (node (node (node (lf 13020446866) (lf 105015911211163) (lf 121510733455565) (lf 3522871)) (node (lf 972878685320454292) (lf 106115691421881) (lf 15504007331) (lf 139648178307096)) (node (lf 100617059360931) (lf 129206509461699) (lf 62129856929895) (lf 126458065109076)) (node (lf 12282388643) (lf 990910679573102740) (lf 8389615675) (lf 12282388643))) (node (node (lf 14161191059) (lf 139101174472891) (lf 69825364451407) (lf 3408215)) (node (lf 10805813397) (lf 13624713411) (lf 61029808365607) (lf 102266661453876)) (node (lf 129205167038635) (lf 14027448523) (lf 140203907735759) (lf 128657491050586)) (node (lf 828761849185206420) (lf 999917328870719638) (lf 8523735135) (lf 828761849185206420))) (node (node (lf 117110136283283) (lf 9298023808194401632412) (lf 140202699579599) (lf 3359091)) (node (lf 14966579351) (lf 125908377182403) (lf 7047274597) (lf 119858981978166)) (node (lf 4228243499) (lf 16174948557) (lf 7584211025) (lf 131957099724906)) (node (lf 1515577) (lf 136903762043033) (lf 8389533761) (lf 1515577))) (node (node (lf 118208171532435) (lf 140200686117047) (lf 122060287901856) (lf 3408255)) (node (lf 8338730055520019054755) (lf 117661570228418) (lf 129207851638955) (lf 136351925076026)) (node (lf 132504104607919) (lf 14698569923) (lf 1666398938913718322) (lf 132504104607919)) (node (lf 106115288703129) (lf 120410684874907) (lf 3211535) (lf 106115288703129)))) (node (node (node (lf 1679517) (lf 855787295844155546) (lf 139103053766813) (lf 3350935)) (node (lf 120407194837147) (lf 106115691323553) (lf 55531981545509) (lf 1572928)) (node (lf 100067236438178) (lf 1053955576194228418) (lf 69826438324327) (lf 138552693194836)) (node (lf 6863008549520194945170) (lf 12617996333166656897046) (lf 8255266907) (lf 6863008549520194945170))) (node (node (lf 12013756563) (lf 139100906021037) (lf 14967070927) (lf 3539287)) (node (lf 14832345237) (lf 14161600707) (lf 131407277777095) (lf 119858847760436)) (node (lf 129205167022243) (lf 13893198023) (lf 131407411994799) (lf 139652607492186)) (node (lf 30239992635415) (lf 48934106603545) (lf 17114710206) (lf 30239992635415))) (node (node (lf 954848893111279762) (lf 35738356244535) (lf 14967087265) (lf 3506547)) (node (lf 106113677910169) (lf 125358554259650) (lf 66528037642341) (lf 131953610063926)) (node (lf 11879702695) (lf 6107603027) (lf 132506789224625) (lf 136355548954736)) (node (lf 35737953558553) (lf 16711884953) (lf 3195139) (lf 35737953558553))) (node (node (lf 963857191877664914) (lf 105015911309471) (lf 7181475939) (lf 100065759117336)) (node (lf 1315106069726666786) (lf 4765294601) (lf 129207784521898) (lf 117660629778496)) (node (lf 1466419) (lf 51133264076821) (lf 15168323762) (lf 1466419)) (node (lf 864792845495992472) (lf 999920078253801626) (lf 3178789) (lf 864792845495992472)))) (node (node (node (lf 1433759) (lf 35738222026805) (lf 16980353229) (lf 3408201)) (node (lf 120409073868947) (lf 7121298999747529801888) (lf 128108474425509) (lf 1867876)) (node (lf 1400875) (lf 14832738507) (lf 110621361578709332567638062) (lf 126458199326806)) (node (lf 11363446580124630417428) (lf 122610110881991) (lf 1024093) (lf 11363446580124630417428))) (node (node (lf 29138736029715) (lf 139101174472885) (lf 17114587351) (lf 3391845)) (node (lf 10805829787) (lf 8338874188302428700867) (lf 1071984270166999238) (lf 131953475846196)) (node (lf 3020251173) (lf 16040714439) (lf 140203773452463) (lf 136354743648356)) (node (lf 11437260579666835849238) (lf 8120901717) (lf 8523849849) (lf 11437260579666835849238))) (node (node (lf 30238650343447) (lf 34638576148511) (lf 14832836817) (lf 3408249)) (node (lf 12953329817) (lf 6912794691) (lf 136904835916005) (lf 105565599039546)) (node (lf 12819226795) (lf 6107586627) (lf 132507124760752) (lf 139654620758136)) (node (lf 66524816023605) (lf 104576584825608357357961242) (lf 3514795) (lf 66524816023605))) (node (node (lf 84628054252200188107210772) (lf 140200551833775) (lf 6913024067) (lf 117657945423896)) (node (lf 125906229502117) (lf 58829979623499) (lf 8389484645) (lf 128655746220096)) (node (lf 3557187603) (lf 12544200349672429617172) (lf 136904835801273) (lf 3557187603)) (node (lf 94905178124558541550665754) (lf 68725718605909) (lf 3473717) (lf 94905178124558541550665754))))) (node (node (node (node (lf 1335443) (lf 103916399583387) (lf 14832853197) (lf 3424567)) (node (lf 119309428007061) (lf 9371810785588751483038) (lf 15369789603) (lf 131951596797976)) (node (lf 1368103) (lf 129206375243971) (lf 8389435469) (lf 117661971955796)) (node (lf 12148170915) (lf 990910679573217428) (lf 8523849851) (lf 12148170915))) (node (node (lf 10134659219) (lf 106115557187765) (lf 1826911) (lf 3391829)) (node (lf 10537361557) (lf 869298094524989600) (lf 125909249589412) (lf 2064508)) (node (lf 102816082665643) (lf 1695823) (lf 140203907735783) (lf 139652339056726)) (node (lf 101716973625493) (lf 999917878962176150) (lf 16980345020) (lf 101716973625493))) (node (node (lf 99516071190675) (lf 7084401006900703232156) (lf 140202699612375) (lf 3506535)) (node (lf 12819095707) (lf 6778691653) (lf 1908841) (lf 105565330604086)) (node (lf 12685025453) (lf 14027448525) (lf 9372026984762097385646) (lf 136354877866086)) (node (lf 855785096552530070) (lf 136903762043093) (lf 8523751489) (lf 855785096552530070))) (node (node (lf 100615985504407) (lf 140200686117051) (lf 999920078052524192) (lf 3416479)) (node (lf 12013838499) (lf 127007486173379) (lf 136355549880550) (lf 126456320278586)) (node (lf 8781505959783715651750) (lf 14698602707) (lf 811091) (lf 8781505959783715651750)) (node (lf 106115288719513) (lf 122610245066955) (lf 3195149) (lf 106115288719513)))) (node (node (node (lf 17716936713) (lf 102816351084699) (lf 139103053766869) (lf 3391803)) (node (lf 1269787) (lf 106115691421873) (lf 15772442819) (lf 1474612)) (node (lf 127005338427555) (lf 129207314800843) (lf 69826572574827) (lf 128657088397396)) (node (lf 12282388627) (lf 1761367) (lf 8523833451) (lf 12282388627))) (node (node (lf 10403111059) (lf 103916399665325) (lf 69825364418639) (lf 3424599)) (node (lf 12684894365) (lf 14161584323) (lf 13208364209916567371846) (lf 105565196386356)) (node (lf 102816082649251) (lf 14027448519) (lf 140203907735727) (lf 131956025983066)) (node (lf 846776247694688404) (lf 1777753) (lf 8523604031) (lf 846776247694688404))) (node (node (lf 117110136316053) (lf 9298010295745849426076) (lf 140202699579551) (lf 3391859)) (node (lf 14966841503) (lf 125908377247941) (lf 66528037642343) (lf 125356540198966)) (node (lf 4228243495) (lf 131955422773452) (lf 132507192074449) (lf 136355146301546)) (node (lf 35737953558581) (lf 16711885013) (lf 8121098305) (lf 35737953558581))) (node (node (lf 118209782145171) (lf 140200686117039) (lf 120960776274080) (lf 3441023)) (node (lf 1351717) (lf 126457663250626) (lf 130857656139978) (lf 138550948364346)) (node (lf 132504104607917) (lf 14698569875) (lf 1859795) (lf 132504104607917)) (node (lf 136902151184565) (lf 999920078253867210) (lf 3244303) (lf 136902151184565)))) (node (node (node (lf 1679533) (lf 846779546229620890) (lf 14832804045) (lf 3547567)) (node (lf 102814874558611) (lf 106115557171377) (lf 7047258149) (lf 1736788)) (node (lf 126455515504802) (lf 5436448837) (lf 61030076833871) (lf 139652204838996)) (node (lf 1482805) (lf 12617969311018801217558) (lf 8255266875) (lf 1482805))) (node (node (lf 14161240211) (lf 139100906021021) (lf 17114587355) (lf 3440987)) (node (lf 14832607389) (lf 15235342531) (lf 131407277777063) (lf 125356405981236)) (node (lf 837765199746654370) (lf 14966972619) (lf 140203773485263) (lf 126459138850916)) (node (lf 11437260579666835947558) (lf 8120901719) (lf 17114579134) (lf 11437260579666835947558))) (node (node (lf 954862087519248530) (lf 69823350956091) (lf 14967054545) (lf 3539315)) (node (lf 10805829785) (lf 1026937276964839618) (lf 7584161893) (lf 136351656640566)) (node (lf 12819243183) (lf 6107619411) (lf 132507124957392) (lf 138554572243056)) (node (lf 66524816023607) (lf 1117012018962530456) (lf 3219847) (lf 66524816023607))) (node (node (lf 963870386017198226) (lf 140200551866551) (lf 6778806339) (lf 102264782405656)) (node (lf 99517413499043) (lf 12101532535098593296452) (lf 1071985919098699946) (lf 119859653066816)) (node (lf 3691421747) (lf 12544200349672429731908) (lf 2039929) (lf 3691421747)) (node (lf 1116994424628740248) (lf 990912328639266970) (lf 3162411) (lf 1116994424628740248)))) (node (node (node (lf 1695903) (lf 68723839311931) (lf 16980353181) (lf 3457353)) (node (lf 837756402579759250) (lf 869299194305118384) (lf 128108474179749) (lf 1884262)) (node (lf 58827831877675) (lf 14027432133) (lf 132507192090855) (lf 128657222615126)) (node (lf 11363464594523139899412) (lf 122609976631495) (lf 2072796) (lf 11363464594523139899412))) (node (node (lf 46730922074131) (lf 139101174472877) (lf 14967038111) (lf 3359079)) (node (lf 10805829783) (lf 1613893) (lf 1071984270166999206) (lf 136351522422836)) (node (lf 11879686315) (lf 16040845519) (lf 9372026984762366017742) (lf 138553766936676)) (node (lf 11437260579116744491030) (lf 5973385241) (lf 8523849841) (lf 11437260579116744491030))) (node (node (lf 47832447000599) (lf 69823216705591) (lf 14832836769) (lf 3449251)) (node (lf 864779649745649816) (lf 6912925767) (lf 136905372803303) (lf 116560715481146)) (node (lf 16040452267) (lf 14430150867) (lf 1085498367650955440) (lf 139654889193596)) (node (lf 66524279119897) (lf 122610379350227) (lf 3547567) (lf 66524279119897))) (node (node (lf 84628054252196339615170568) (lf 140200551833759) (lf 6913024035) (lf 119856968712216)) (node (lf 98967590576290) (lf 58829979607107) (lf 8389484589) (lf 131954281152576)) (node (lf 3959873587) (lf 121510599237829) (lf 16712007896) (lf 3959873587)) (node (lf 94905178115550791936065562) (lf 51133398294557) (lf 3506485) (lf 94905178115550791936065562))))) (node (node (node (node (lf 1597587) (lf 105015911276715) (lf 16980353243) (lf 3473719)) (node (lf 972865490711134356) (lf 9371810785588483047582) (lf 15772475619) (lf 136349643374616)) (node (lf 56628540137507) (lf 129207314784459) (lf 8389435437) (lf 119860995244116)) (node (lf 12148170899) (lf 972894631594852500) (lf 8389615723) (lf 12148170899))) (node (node (lf 10403094675) (lf 106115557187757) (lf 52232909938767) (lf 3490133)) (node (lf 12684861595) (lf 97322144410151951708749891) (lf 127558718357668) (lf 2080894)) (node (lf 129204361732267) (lf 7449731147) (lf 132507192058063) (lf 125358956118106)) (node (lf 846777897163571364) (lf 972895731106496662) (lf 16980345020) (lf 846777897163571364))) (node (node (lf 117108257235091) (lf 9298023808194401697964) (lf 140202699612367) (lf 3342703)) (node (lf 14966579355) (lf 117111747289283) (lf 62129454243941) (lf 116560447045686)) (node (lf 12684992677) (lf 132505178595533) (lf 9372022478413690945710) (lf 138553901154406)) (node (lf 828762948696850582) (lf 16711885015) (lf 8389599345) (lf 828762948696850582))) (node (node (lf 118208171548823) (lf 106115691372719) (lf 122060556402848) (lf 3359103)) (node (lf 11476983971) (lf 127008023044291) (lf 131407411962027) (lf 128655343566906)) (node (lf 106114751783085) (lf 14430134467) (lf 811059) (lf 106114751783085)) (node (lf 136902151184567) (lf 122610245066907) (lf 3326221) (lf 136902151184567)))) (node (node (node (lf 147339658756124) (lf 855787295844221098) (lf 121510733455517) (lf 3440955)) (node (lf 50031738724379) (lf 106115691389105) (lf 15772442787) (lf 1490998)) (node (lf 127005875298467) (lf 129207314768067) (lf 69826572574823) (lf 131955623329876)) (node (lf 12550824099) (lf 52232775720983) (lf 8523833435) (lf 12550824099))) (node (node (lf 12013723795) (lf 103916399665309) (lf 69825364418591) (lf 3473751)) (node (lf 14832378013) (lf 15235326147) (lf 13208364209916567371814) (lf 116560312827956)) (node (lf 129204361715875) (lf 14966989007) (lf 140203773485287) (lf 136354072559706)) (node (lf 846777897163456660) (lf 5973401685) (lf 14093884496544365527102) (lf 846777897163456660))) (node (node (lf 117110136348821) (lf 9298023808193998979228) (lf 14967087321) (lf 3424627)) (node (lf 8191210140627843104918) (lf 116561924366530) (lf 7584161895) (lf 126456051843126)) (node (lf 7449468967) (lf 1728595) (lf 132507192074417) (lf 138554169589866)) (node (lf 31339772813337) (lf 14564368537) (lf 3162371) (lf 31339772813337))) (node (node (lf 118209782210711) (lf 140200686117023) (lf 1859683) (lf 1245208)) (node (lf 55528894275619) (lf 126458200121538) (lf 130857656139946) (lf 139650460008506)) (node (lf 105564995961004) (lf 8043744303020015894674) (lf 1859763) (lf 105564995961004)) (node (lf 136901614280857) (lf 8191345281055680184474) (lf 3326223) (lf 136901614280857)))) (node (node (node (lf 13691617436) (lf 855786745484361882) (lf 16980353237) (lf 3457347)) (node (lf 120409073885339) (lf 106115557171361) (lf 13134550210374361710628) (lf 1753174)) (node (lf 126456052375714) (lf 14027432139) (lf 69826438291535) (lf 119861129461846)) (node (lf 11363464596172608782372) (lf 12617996333166656798742) (lf 8255135803) (lf 11363464596172608782372))) (node (node (lf 7748434236364146507923) (lf 106115557138605) (lf 14967070879) (lf 3342685)) (node (lf 2080595991) (lf 14161633475) (lf 128108608413863) (lf 126455917625396)) (node (lf 1053937981860438178) (lf 16040714443) (lf 140203773485231) (lf 128658162139236)) (node (lf 11437260579666835947542) (lf 5973401625) (lf 140203706269886) (lf 11437260579666835947542))) (node (node (lf 954862087519273109) (lf 35738356211743) (lf 14967054497) (lf 3252619)) (node (lf 12953329823) (lf 125358554316997) (lf 8121032805) (lf 138550679928886)) (node (lf 16040468655) (lf 5839151171) (lf 132507124957360) (lf 139654083887216)) (node (lf 66524279136281) (lf 1794139) (lf 3350935) (lf 66524279136281))) (node (node (lf 963870386419859607) (lf 140200551866543) (lf 6778806307) (lf 105563317338136)) (node (lf 125905692565667) (lf 12101532535097922191368) (lf 7584178277) (lf 125357211287616)) (node (lf 3959857203) (lf 12544200349672429731860) (lf 8121032761) (lf 3959857203)) (node (lf 1531963) (lf 999919527894007962) (lf 3375413) (lf 1531963)))) (node (node (node (lf 1695919) (lf 33539064504349) (lf 139103053717709) (lf 3490121)) (node (lf 981871590655615122) (lf 869299194305118368) (lf 127558718603460) (lf 1917034)) (node (lf 58827831894059) (lf 14832771277) (lf 140203907735787) (lf 131955757547606)) (node (lf 101716973740197) (lf 122609976631447) (lf 2072764) (lf 101716973740197))) (node (node (lf 46731190542357) (lf 139101174472861) (lf 17114587343) (lf 3408231)) (node (lf 12819112095) (lf 5704818755) (lf 1044962122311188646) (lf 138550545711156)) (node (lf 11611234469) (lf 8781650092566125297862) (lf 9372026984762366017710) (lf 139653278580836)) (node (lf 101717107957911) (lf 66526426865689) (lf 8523849793) (lf 101717107957911))) (node (node (lf 47832446984211) (lf 106115691405495) (lf 14832771233) (lf 3473785)) (node (lf 2885984291) (lf 56630687883331) (lf 136905372803301) (lf 117660227125306)) (node (lf 12819226791) (lf 14698586323) (lf 132506722107568) (lf 12819226791)) (node (lf 66524816023577) (lf 122610379350219) (lf 3383707) (lf 66524816023577))) (node (node (lf 101715094462613) (lf 7084410014100092207262) (lf 15504023779) (lf 125354526933016)) (node (lf 125355869642914) (lf 113813212455107) (lf 8389533797) (lf 136352327729216)) (node (lf 3959840803) (lf 119311307415701) (lf 16712007864) (lf 3959840803)) (node (lf 105016045559979) (lf 68725718556749) (lf 3522869) (lf 105016045559979))))) (node (node (node (node (lf 1597603) (lf 105015911276699) (lf 14832853149) (lf 3506487)) (node (lf 972878685320454294) (lf 9371806279240076607646) (lf 15504007363) (lf 138548666662936)) (node (lf 56628540203047) (lf 120410416439491) (lf 1957999) (lf 125358553464916)) (node (lf 12550856883) (lf 990909030104334484) (lf 8389615707) (lf 12550856883))) (node (node (lf 12013707411) (lf 106115557187741) (lf 69825364451415) (lf 3359063)) (node (lf 14832345243) (lf 13356277955) (lf 1892455) (lf 100067638165556)) (node (lf 102815948431523) (lf 7449862223) (lf 132507192058031) (lf 126458467762266)) (node (lf 846777897163571348) (lf 999917878962077846) (lf 2089087) (lf 846777897163571348))) (node (node (lf 117108525670547) (lf 9298023808194401697948) (lf 140202699612319) (lf 3482023)) (node (lf 12819095703) (lf 125907840311491) (lf 66527500755045) (lf 117659958689846)) (node (lf 846773498580123812) (lf 16174948559) (lf 1974385) (lf 139653412798566)) (node (lf 855784546461073558) (lf 14564384921) (lf 8389599297) (lf 855784546461073558))) (node (node (lf 118209782161559) (lf 106115691372703) (lf 122060556337312) (lf 3383707)) (node (lf 12013854883) (lf 127008023109831) (lf 131407411765419) (lf 131953878499386)) (node (lf 132503030849709) (lf 14430134419) (lf 679987) (lf 132503030849709)) (node (lf 136901614297241) (lf 122610245001371) (lf 3162383) (lf 136901614297241)))) (node (node (node (lf 1417373) (lf 855787295844221082) (lf 139103053766861) (lf 3522875)) (node (lf 50031738707987) (lf 106115691389089) (lf 6778806309) (lf 1523770)) (node (lf 127005875364007) (lf 981897982156300482) (lf 62129856897071) (lf 136353669906516)) (node (lf 12550824083) (lf 12617996333166656897094) (lf 8523833403) (lf 12550824083))) (node (node (lf 14161207443) (lf 139100906021045) (lf 14967070935) (lf 3490135)) (node (lf 12684861589) (lf 13624729795) (lf 13208337187768711561254) (lf 117659824472116)) (node (lf 129205167055019) (lf 16040730831) (lf 131407411994831) (lf 138553095848026)) (node (lf 31339772698647) (lf 66526426882133) (lf 17114710238) (lf 31339772698647))) (node (node (lf 810733705035423890) (lf 1564735) (lf 14967087313) (lf 3473779)) (node (lf 1318945) (lf 125358017388738) (lf 8121032807) (lf 128655075131446)) (node (lf 11879702699) (lf 5839167571) (lf 132507191877809) (lf 139653681234026)) (node (lf 66524279136309) (lf 136903762026649) (lf 3187075) (lf 66524279136309))) (node (node (lf 819742003801809042) (lf 105015911309487) (lf 6913040483) (lf 98966247473176)) (node (lf 55528894341157) (lf 126458200178887) (lf 130857655943338) (lf 116561118134336)) (node (lf 131953275027628) (lf 1744981) (lf 1728691) (lf 131953275027628)) (node (lf 136902151184537) (lf 999920078253867162) (lf 3490073) (lf 136902151184537)))) (node (node (node (lf 148439304618014) (lf 1548349) (lf 14832803997) (lf 3490115)) (node (lf 120409073901723) (lf 106115288670369) (lf 128108474425541) (lf 1785946)) (node (lf 126456052433063) (lf 13758980293) (lf 69826438291503) (lf 125358687682646)) (node (lf 11363464596172608782356) (lf 122610110882003) (lf 2072701) (lf 11363464596172608782356))) (node (node (lf 1220629) (lf 106115557138589) (lf 14967038159) (lf 3514795)) (node (lf 6375596055) (lf 15235375299) (lf 131407143526599) (lf 128654940913716)) (node (lf 1053944579064422562) (lf 14966972615) (lf 140203773452495) (lf 131956697071716)) (node (lf 11437233557518980268054) (lf 66526426882073) (lf 140203706269886) (lf 11437233557518980268054))) (node (node (lf 1237015) (lf 69823350956087) (lf 14966988961) (lf 3375481)) (node (lf 12953329821) (lf 1630279) (lf 132506789404901) (lf 139650191573046)) (node (lf 11745452199) (lf 5839151123) (lf 1085498367650955440) (lf 138555109113976)) (node (lf 35737953542169) (lf 104576584825608357357961290) (lf 3416479) (lf 35737953542169))) (node (node (lf 963870386419851410) (lf 140200551866527) (lf 7181492323) (lf 116558433779736)) (node (lf 125906229436579) (lf 12101532535098593296392) (lf 8389533803) (lf 126456722931776)) (node (lf 3557187619) (lf 12544182333624451366932) (lf 1693419987324829752) (lf 3557187619)) (node (lf 94905178124558541550665770) (lf 1810525) (lf 3391797) (lf 94905178124558541550665770)))) (node (node (node (lf 13825851550) (lf 68723570860085) (lf 139103053717661) (lf 3342673)) (node (lf 6241361941) (lf 869299194305052832) (lf 127558718603428) (lf 1966192)) (node (lf 58827831861283) (lf 14832738501) (lf 132507192090831) (lf 136353804124246)) (node (lf 103916265447589) (lf 118211661586583) (lf 16980345020) (lf 103916265447589))) (node (node (lf 46732801155093) (lf 139100905971885) (lf 17114587295) (lf 3424615)) (node (lf 14966595743) (lf 6778560579) (lf 1071984270166769830) (lf 139650057355316)) (node (lf 12684992683) (lf 1712209) (lf 8855513644349823500462) (lf 128658296356966)) (node (lf 105015777091735) (lf 8120901657) (lf 8523817073) (lf 105015777091735))) (node (node (lf 47832447049751) (lf 106115691405487) (lf 14564335777) (lf 3187075)) (node (lf 11208532131) (lf 56630687948871) (lf 131957033582820) (lf 119859250413626)) (node (lf 16040452263) (lf 14295916739) (lf 1007715) (lf 16040452263)) (node (lf 106115288719541) (lf 121510733439131) (lf 3227913) (lf 106115288719541))) (node (node (lf 101715631349911) (lf 9371810785588751548590) (lf 15772459235) (lf 126454038577176)) (node (lf 125356406513826) (lf 120410416455883) (lf 7584129101) (lf 138551351017536)) (node (lf 12282405043) (lf 121510330671253) (lf 16711876792) (lf 12282405043)) (node (lf 105016045559963) (lf 12839492372788972978204) (lf 3359031) (lf 105016045559963))))))
set_option maxRecDepth 524288 in
private def p2438960 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x18563278568854b185415245e58c2e0a92006c5e500191e2e246878a8237164c08d484986d6212245cc1891171018e0f18062906b122441a48eb83d617b244ac317112923a6009824c8f3f0c2c1f543d388ce118406c83d28c97198c325879e91cf0c2c27548e58616121429784ea91c707343b948e191861c3246fc0a105392376091816291b70c5c24e45e786a61c0a00bc5e7002d236621985b290d70b6c435445f88be157246bc4f70e211fee3fd820c91ab04bc10648d381ce039410648d18ada11fc24181350419233e02d8676919b04f410648cb89f21c2a464c1310419231e1b18570918b035404b80cc918713dc38548bd8e1a22f438848c186a61c1245fc15709d922f627e8706917705ec12d81f8917304340e34281818e032c3c7427f8502006413f484b8912212a45bc05b076a0e4a45ac15b0269107e20f841d002922ce20c841b0029090e0088013048522c60d481a5015e0142031c26700c6070a457c64b0ad122b629588ab84ea16c2454c4490efd1f3645185290a56148c00f844b0b6602f406387cc914f16cc136801e914b09ec2d948a3887216ba450c17502e61b0244fc35b07860e0a44ec01f0f0a112c2d9489b818e0ea244cc005000e064244bc3ef07e20ad4188485988de11c439f483b9076216442b45d785b613242b485d70955179e32f85e6912b0aa418848938ad221641c7489182ea0652447c13109e1223629685ae8c13184c304488b88fe1272444c0310135221e0c3857086f30b0c1bc488585b6220e1c784ab110319043164191832215c243fc181100521f624c857081c7038c251487b85ae0e3a3dbc30f09e11df61ad83a08c4b18943db81968c471df431148798006001c1b645eb8bd6005a43bc2db072521260028099109121d61e5857e90e7150c27548718302083a437c04b011121b6284886b88ee12aa434c1730329219e12785b090cb01240d5486389ca0852430c63b0c41175e2eb864a90bf19ac301c65b0c052176335863f8cb618fa42dc62f0c6e181a42cc6290cc6192a2eec34f05b60b0c1c785dd06e5215e02d839090a321440cb485587ee119a429c34f06e5214631385f4909f0dac04d47618ad21d842bb484d821a1302425c10d0979212618883f4908f1444255484582f606d2421c1df0545210602d883f84a206d241ec4db0af920ee2c9817b0ad10bc6205859a80f70e4c178807a907305cc0da47df807e1f7a2f0c1d902ea08640ca45cf8bc200321ecc42308cd0f5e1a7803f06e900062e7800085f30b6c1c7411f807e065a08dc11b023e0f641eb808d011e0bec17c8768848f0aa418b82d2848b091c0078244906f0d741f747d58b3a1f5411e47bd8692157211ec23d0f7920d6293810b097520c641888338832166a418c59b0b3a106c3de481785ce205a417c31f059920b625c882b897a149c0884829878a1c5a413c69f09a61a62412c5270ab5208e34f801f099a14dc34d48218b36167411d8410903f132434d45d38176031c14f44118822174a40ec2690b65206e11c81a68efb1df42bb48198906127a30dc6470c35205e29284b8902b0b2424e481381ee127a408c1450029203e0f6857c901b14742d7462b8cb618aa313c6670c4d202e0f68790901307b4403c3c90afd201616d84aa900711fc2b84801880a16823ffc34d07511ff620a85a48bdb060411181a48bab005c2ea85ec8ff715b427647e786c61f9a3fcc2a705d508be11785a28fef026410a47f5802a0b2c25147f388de12aa3f0c25d0fc11fc622487ef8a6e16ba3f6c15d003d1fae0f5857e8bef198c2fb47e9899e15da3f3c42f074518e633186388fcb08e42d245ef8c6e17ba3f1c3470ab91f860c381c28fbf0d3c1bb47dd82fe07840e147db887216ca3ecc2290b391f5e29185b08fab10742cd47d38b5a19942fa47d1878615fa3e7c1e10afd1f361e2843908d20e8c1d3836506560baa3e5c3c50afd1f261e1857a8f8f098c33045d78bae18f23e2c35b07821f0e21c83a28f8308bc2ce45fd86ba10041f745db8bb617f23dfc5230b5d1ef611d80148f770ddc2ecc5d90c491ee631287b78c6e17ea3dac6630c45199633386648f67110c1d447b1879615ea3d7c1e50af91eb60f2857e8f5713642bd461d8bb218723d4c4150b351e9e16f838f064e12aa3d2c62b0cb619aa3d1c1eb0af91e861e2857a8f3f11dc2b4442586a6109416f838e8f3b195c2bb479b82fe07840e2479989b615ea3cbc2390b391e560ba821f032918ee333863a8f270c7c00a4495858612523c8c3d10afd08de11b823500291e3e1ad83c307451e3619c87888f1704c4279478982c2007a3c3c3f103fe167a3c2c2770f0709d400f4781890615c23bfc5290b5d1df633186588c0b1814320c6470c811dee19a85ae8ef30c642cd47718bc21dc23bbc20f01960fba3bac09907dd1dce02d81b48ac3158416183ad06e517762ee86268ee31404006476f8bae17dc0cb476d890a15c22eec5dd0c41178e07d84a28ba7103c00a45cd801a174c2f140018b9a00023b5c48b061a13c23b4c001001a173432f85e08bff199c2ff47678462168a3b2c30b088a0faa330c1810446083a2f4c105020e174600080170ba219842f447638bd2005a3b0c6490cce195a3afc2ad055213aa3aec75d0e721d0c26287508ebb1d7439984cb0e6d1d7626384d10e81) (ReplayFast.packedGroup 6 0x13f43a046538ca61ae248ec91d0e99168601589f4845308a42d041b782f606da534c1e10af9299e00180f7116121a60e5886894cb06342b84a6381be12f2530c18704e6070252fc0df13c528ee0bf88b11476000c4f14a5d89ba1e8a52dc03f039a065a52cc0e70221295e07080fc8f670d8c3d9484584a2211252ac00301be22c2471c17311c5294e48f87eb009d2946002804e949f1eb4403806e895b11bc256499982fe2662526c187118d292e15782ea94930d4c21382f887fb09a43eb42c187fa0b041b94a4789b215f2522c0570fb91dd61b58774948703dc0d54a4180a206aa51fc30d07d528f62668477143115262a482f2947706a401188b094730acc1754a378132084a442c3b3110928d61a7888494670ab41694a3181320fca517c2ad059d28b630b86010ee528ae1ae857094530224043802300ed012e0258382944f0b1c27583390571289612e8a2301461982511c1df034d25ce3af897293c707144f181c2944300140284a1f8302069450ec22b045a005250dc18d0c77063c004438f8c76189c1c743d787620f5a50cc3b5110928561ad8a14942f120c2514a1587860e02509c36b14230da40044a0f81420272506c59b116608c42ce4a0b8d9e13dc3684a098a7209ac2d84a07934a1bfc2e0875a934b16e42e3870091db0d744d28836805f00bc4764a05815e013a501c6b90d5e133416d88830a121ada500c0b3014e08424ffc317061d27f6165838693f704f409949f981520a7a1c8c4850981033e07e81aa80f30e440678078924b0f4449249b5890a14c44da49f78a5a16c24fac0c100e127c64f8811293e7054415049f182be22fa4f7c353084e0e424f6c3470aa527ae13985b093d314cc2d749e7869e185a4f2c3eb067613aa4f1c15d02250a660f180d905311da642d8392857b0af43b443d9887a16ba067c0cf07b127862c2864a93bf0ec442b49dd85d60e9a4edc4dd0af527661a883f906e9275e097821493ab058414249d3825e09d410a425582e6072c12a805f0369274632b86270cba186c16d82f905e6108c19f8460939f164423b864c80f70d3c1d8803f133a065c2fa85fb0c4e17bc03d4625807e0ec431283d686f30eec1bc49cd83e215fa4e5c111098127261ae8386938f0b0c4ce49bd86a226f24e2c28f08c9270e0f7879093830b6c45b49bf84da10fc2d949bd807e1ee24ddc26d0b6526e6111820c936f098c46c49b5825e13b24d9c43d0efd26c61e287ea935f19344d6c62f116d26ae16d886c90a30d3c1d8803f10a2215a4d4c2630b65269e23b8882934b0ccc1f949a3818609f24d0c0bd0b6525de1e0897685bf0e4c44084ae85bb0b7416f85d0848308fc12080148f2716742cd823f04821e4a319c2310c65267e30485688ac70d3c1d88562933b0d3c1d8803f0c4a0dda3b7c76f0c01266e107813f042906562b28194927702fc06d4475890a24ea0bbc47502ee185a4ccc1e103811ee610f83f9032e1ee41ba45ed83d217b24cbc0c100dd265624384890011052e0da814b036d05e601c8179032d264e28d84ba93230e9419b87f8931f0f2c3d6498d884e1c5a4c5c16b0ab1262627b874a930f1764326411f83ae047a4c2c34f0d25260e15382ce93030d74200838292ff13d438d497d88260b3a4bdc7af0da925e620a897786b60e0a10ec4050b35066e0ba821d0335158e01f8376871f12ac2b1838e92b306244ac4975855225ce18b82ce92e313f439e496f88fa138a4b6c4fd0cf925ae1a7838e92b7256c1f549698946259e30884f092cb0dac0c5857092c706244b0c48d0ae1257e0c4878092bb031401a495b818a0fca4acc1090381255e0518025009d2556051838692a713743d7419b8082066a499c363079224ca4a8c6410c29253e16684a2929b0d3c391494b8e02094436b4949879224924a3c2e7003d25161b9846d0576128a4a1c4710e35201e0f78806928311fc251493f88fa135c24f493d8666225249dc51b097124e626c849c926f00fc336493589ea1a7a499c06707450d661ac861692630aec24e4633883e166a08dc60d0c66046c0fb492f8222037c24f492d89ba127a495c1ef0b0124a619f85070aa5249e1e7892583ce15fa491c17100ae070a047c08f0ed1247e1e7891e924305d430b491f83de15fa48ec4f50ea51d8e0f3857c864b0c943b1491b8c2e19a248cc3f70b35076634881d90d15245e34581cf0d1924562c7858d0dbd244e0bd81b2824b049427749118892243e225801e921b016c1ca490b8d1a075433649098d9e13e4365490782b6057c074410b82161302482c73909f21d2a481c13109d9240619984ea91ff16242c286e491fb13dc34148fb8b0e161439448f984a6096c36148f7818a026a47ac74f09f21cf2457c8af0e9213e439b48f3891a060c2b848f18b12160c37648ef86be122c2b848ed819201c2457c4f709fa1cd2333c67b00b61b22331c38501620e0232fc18506c215c232dc5870b121b7a32ac16f027613b2329c4fd0d651946008809a8c230384308464f87ba13aa324c1a9034e051407e4647861a0ae2308c13d01f517761d685dc801b184400645df8caa177a2f9c65f0be518de32d86488c2f198c457460b8cc6182a309c6670c2d183e309860e8bcb18dc2f2462f8c6e18ba152c647054915a632985688c9b19442b446498c9a15a230bc6490ad1)) (q (ReplayFast.packedGroup 6 0x26a1f6c4b516ba1e041f6835d003600744af828687db006c25a878106ba001c00182cf00220c5c04d83ec96bb2d743c04b7f8d6a1abc4d586b681cf130407385708f03001c3c082ff0599235e38588d70e192df627b875696f71c341a7871c96f31c2c23b870896ef0d8c1d04b7589ee0d3c38d4b73846e077c0d24b718dba0d3c36d4781803612d40038003059a004404d878096df026c00882cc96db11141f8478188620fc21f6c43107d912d60c684b506ba1e0425a8007059e0c5c1ae8b66934b1cd438b873305b6211a476c4f90d39231e2c1858b0e990a3614685588f0f1cd42888732896b23b400384b509ba0b4225ac43111da2dac25a8007059a0c5c26b849b0906063400e878707e20824074811704ba22064d28880896b111429488c709692dae00382d096d323d43ad4b6788620faa5b2c4890ae1269e38e87550e821d245b18511134d289e3a987210e9a1d14513868691fb23f43404b6385b61d025acc11701d1216642c873508ee1cca572c7550b7a1bea2c2c5830b0a1d3a476c18d11da120c515843115c926264c4875095cb23b4463849b09062b940c68007059a12d418b888f07e214ec10484b301d1231e241818d118d23b65b288ed03fe2d641858b6296b32d9447681ff0b462d625b2c247111e166c4574b638b4622ba5b0c7070e1613d4386497f92fe1c725adc68109ea19f2572c44516b61e1e3c382ff15c92d6e5ad849b09061114139818d003a1fbc08b80e904121dec1f84b5f8ea61bfc2e58756896b126c241818d000e0b3418b831b07e20cf410482ed096a03a25adcb5b16bb11141ae877b07d52d6e1238b59911e22ba5abc35d05a122be457891c96ab0c6c1664b538bd206ca5a8c0c70182085203bc0c1005601da30ec74507f21c9a179c2db069e0bcc30e864c940f07242bb8a07077a07a43444a3f86d228fa5a7c31b063e11aa53fc47714fd2d3613282a096970d74476889507e526964d286fd0b7a1d625a4c85306e60d4438a4b478a5a16da5a2c18500112d0e27a86d096831b4427e86d4811f02340474b3f89f21b5259ec9090da92cee21c87be95e32bc438d4b398dca13dc3734b378312002259ac067078e0e9c3ed85af04f61e32599c52b0b612cc627b8744965f09ec00f4b2d870a198c0274b2b8e222ca64658706964f13dc35e4ae38e3a2b8c38b47b9807e1b643dc86fe964b0b940044b2384ba083a590c34b08d52c7e2e28754963b114c2ac4b1b889a166a58cc33b01961e2258bc26704ca007a58ac5310a5e007a589c979082a06842d24b1189f21cca587c5230b6902ae05580da961b171c3a24b0b81620142584c4fd0e892c1e4588051001e03f2582c32b05d106a607b81a895ef2bdc38d4b0381f2128a580c4c7039e15da449c34f11252216288847711092bfe45685b10a52007a57ec3ef07d60254182801495f70dac0044af987861df249dc46b1276118236fc5930b221b7a57bc4f70e392bd60f5887495e704642764af189f21c5a577ca9d0a5614a4576c9bf003d04b6096801e953b16bc2d880cb087a2a72575c5390b612ba627b871a95cf089c112801495cb168c119c23304620052571c4fd0e412b862b584ec883f166c2ce8231083d2b7e27c871a95bb15ac29b85b7066e130256dc25d03812b6616d889295af1a64263869a95ab1034204801495a70ecc43b4ad1814a0272567c48109060022566c2410b392b2e2228ac9888e007a563c5b114e2071a436c46508d20c741a5460590da18140da4ac588721f6c2d782770f1a0e841d3836700dd2b0e27b873e95830cd41b183f50f660fac55fc0a715012af62e285c70df52aee011806e9573057c08847c3878a1f0a55bc413082e005255ac40907e51cc655a875b0b0e1cc255ac5830b1a1cba559c7530b061d52099c4f109d6056c0994ab18b36167411f88b2955f13ac277848d02b204ca556c6e70b2a1caa440ca070ead0e5616d83b5135622041ca495d8ada15ac064895c955714e42db4a8181822a02554c4d709752a9e09484ec8aaf054c2ab4a8d951a1ae2552c5110d6d2a3654686b2954709ec13c801e9543036423445f389ee1ada2e7c5f30b9d2a7e1368a9d84d6007a54dc16b05452a6621b843b003d2a5e06380348377096c0bd81ba952b0d2c2304a9388ae1562548c3c507412a3e30b86690b592a3627e86bc8b330b0c1d6834f05f216643144a8b8d7216ec35f45a985860eb41a7846f05b613242cc86290c7a0be42d484aa8b331ed42cc837295131aa40bd86a6950f0c64188483f839620fa542c0c704f92a0e37384fd0dc12a06015809a94e716cc53985ae94ff25444364a7d815e093253dc21501ca044a53cc15909d929de13c860694eb11244f446078a6a16c22f7c1610a7d01e60b9834f00b600fc1d881cd0ee6180430387b50bde18bc1ba83f700f11dbe3b7877294e7031c3c64a7182be007a537c06d074529b638b8721147b13e427e871b0a3a1c7248ec91d0e751ee61a887b885fb122c17e485182e6214229ec0a3002914ee29d801d0a791ee60ba87b8910b133c4424a278a1228f217ec2fd144d26f60ba89bc90a30734428490186762402423c477108d26ae26689aa8217122408548bb8b1e22ea447c48d111d0e46296839092f30f044bc4a4b8662292a4fdc0e113f5265e015899694d71cfc27b874093eb) (q (ReplayFast.packedGroup 6 0x188e31188528ef71dec44a4b5f96be2af655e87510b921bf25e1cabd0dfe172c3a94bc18e22086c3774a8395061baa5ddc21f04361aaa5d8c03500110fb618f82d512ea0b3c1ae840d07ea00141f64ba3803a0a1a5aec18508022d725cbc46d098221623cfc79f07e92e5600d80c3112a0fd25b7c24103212d760c28aaf863e0b524b9c0bd08d11e7e05383ed8186026a0c2c1850f3e0fb424b8a7912e62e5c5c9835d106e081c401497392e6032c0c283ed092e29e45c949738f3e06145cc8972946328740d543ed8f3e0fb40c2897516322aba1f6cba10f3e06141f6824716ba06b44b98a31155e2c7619d801e955f13ac277856b04120fca518c1610ebe00224b9c3eb07e215ac10484f08f3f25cc51882c907da2e5c0c2849714f22e4c53c879f001128c60c28973092e29e451889018196240400f4a31830a25cc24b83ed147e28c23cfc36b0f3e007a518cb99163a0b324b9c3ed030a2abc5d0897307da06145578b97172525ce0c2816112e628c2557c24716ba28c400f8a1307d6240419d8a3300262aba58ec013026528c60b08125155d24761038570871f007c2188864830b0fb448e849b030a0e3c5dd8b930eea2844432c77517810e3e00e815902a6284c44a81ad07e600240ff8095058e2e8a0d6c36b146106162cd8b95177624745b781ad0596061426e898f050e00741a583cb16d506165b78b1f123a06b4165835d05922dbc5ca8bbb09360fb426184d717860a1c0b0815300122ec42118185085e2c742ac838308ae00dc02286a103e60a8c10b838f0d49061611b818510c92ec65dd8bb1050d2f0e5ca8bbb04ca2e4c48e81ad06ba2f0a0d6cb6f123a06b45bac4dd140d28ae5ba8b7a940f1a94442c69f0b761a8a0d6cb6f17922eec143815302c224741f682bb145606b458f842311fe130c26b842f0ab20cfc14685a30e1e1c7c1d68bcc8b4716e4442874c851b2f1c5e741ad87da24745b78a2b1796138c2118b6f17762f24143801d112a0fb45098161172a247424d82bb0986168c0d6828d08a610bc3508a070e9a1d6c442c7110e421d141a78884940f16e438987470e462f1c1a789d1140d06b60d684b507e528ae5098a2a979b1c3c374874b0e861c7c5e686ba979f1bb43a787130d7e1d1c3918bcd82ea11dc1794bc9972a2f245dd826517252f261f68a1317912f2e26b8b1e978f2f1c3894b99862e0aa41664b1f963e1d6c5cc8756979324745e1c3ed1457125c5154bc197520faa5b7c91d07da2dbc1ae891d092e0fb45e04b6f9776125c5e0836906d62ea42198b6e972b166c5ca4ba3828e00525cacba3123a2f0c26e8ae5972a2b945c285c90e012f1e1d68722978b1d3c3aa87230e8e0b6c1a784770a12220a5e1c8811747247424b83ed17460d745e0c43314552e8e2198ba2973b1c2c38186c50e1219dc5ce870c977f13dc37d4bbd8de21bdc4d586fa9777006c44a8b5c977305d410c81f897470fb45d18a1307de0fac0618895176f007413e4ba3923a125c1f6827b14560da41b58ba916df2dbc1f84a2b8ae20fbc1f580311751247648e8ba307da2d2c04c820700120ab45154bb38a2216b25d4c2a900112e8e2cd8ba3115d2a9655286b4974724745cb8ba917460a1c0b08bb302a62c745db438f8b721bac3a686d50d7a1c843a2817b039e14441d982db071e065a42fc74d0daa1af439087450d0e1444471885f0b592ede1ae8b4b096a0e0a5d1cbb7123a2e5c1328b9317452ede5d48bb5976a1a8a1c7c38f0be92ed647686f50b7a1cf25d9c91d17630d7400e8baf912a0faa5d6c2a705d124162dc890497571d342888744975310cc5d14ba78d961cd43998717173a19f25d2c6b90b921aaa5d1c91d17430d744ba83ea973703fc0a34b67869e220a48ec91d048e2d74168836916ce007a449c2db11252e4e218801e923b166c48e458b9726163c2c586e497271bb42c9874e923b24744574b1f963e1d642dd8750896b009425a4b8f8c1e15a25c0c5c90ddd23fe47f86eb0b261d325b5c57f051e11aa4afc73d0e261d1c2cc8722923b05840a9891d0ab1194616882d5000a194248ec31b05a9168e0a98161046e0c6c2ac42498022004c12443ed87da2dac5cb801f12be24745c085a2923b120c24d8b8e8b47257c1f68b6b172e007c13a8b4b03fe168c12f815302c2001c5c9891c972b1d6c3a985c30dfd2e4e2ac831b059d257e1f68b6b172e007c0ac816106ba2e4c241849b09da2e5444a8b4b07d6257c05285a307962e6a5cfc74d0e8a1c843a98687173a1b525cdc7ed003e056424180e902c2001c1cc810b084606242768153086610bc1e684530ab22e7c5cd8b1f8b722c7a5cfc7510e861d2c369871f0d0a2e7602d839497371d6c5ccc5bf0ea50e661cc82e8972f032c061883697272e045c94b9586ba000c1c184b516952e4e00c8b6b000e000c167801101362d2a5c8c15302c215625c0c48d14f12dae1f6800717022dac241849b171e007c04b80cb07e2225418282cc971f06340ae8b8d825603a25c5c277003d24765b4891d170b16ec57245858b0a2e125c0c3ed17012e26478858f0dd529e60b08a78970f1d6c5c1cb830e792e16463875a970713f43aa4b81800e0b4416684830936004418b895f92be2d7606580c307e1257e001801f0fda026c0ac83f30ade03a23c0c6eb0dc213e437244b58146) (ReplayFast.packedGroup 6 0x16ae0d6800887a72fbc0a983d311ca26d42d5818d0262007c04b82148b570f4c242831b17de16ac004476786362fbc3b38afc8b57063c2b843d386362fbc1e98975035a00241f2c48914c90f4e18d8bef092e0f4c1f28b4a89c7049c07443e5813215c40c6800887a70c6c26b8b9907d60ef6219859b163d0c6e1ae82d106ba0dac5f78b99185e166c2b583bd06ba126c4a7831b06c60f4c1768b9909ba15bc1a68bef0096054c15d84c315f6138c29d8ae5181e2fc400f8c31025608541f2846708c203641d585ab10c32f4443087de8b572a2c35285bb144e1c3438e86830da216ac03c45ed8e8216ec3a344e389ba126c2b7856b0b6616c422289070a7d12ce0b98a7e87a7136416843bd96ae0dac00483bd06d600245f7849b06ba2d545cc83630b362db42b7856b02a6138c46c8c3307a622021dec59b06ba2e6426b849b17de054c4478b1f0ade15ac1de84b311a62b745c644b38ade15ac564821501d20f9425985b68a7b27442bb437f82620852025cbef02a6060429e804b063e0dfc56a8a1d119a28c21c7c1810ae108be5d38736809714f411783cb130201340a9835d00962fbc1658975059e24744ad8013063610c41c780fd11d624ea1c7c181003e04ac106822312750b2e0c08245892e15c2117c53d06ba0e3c5f7837d05962474167831b12ea256c11785ed08662c7c219824491631bd427c86f88bdb14f45f7838f06fa1384165c49b059628c21c7c53d06ba0e0c0248bef02a60e3c2f68975123a256c0048431186917b61ae838309c20e3e026835d03020b2c50e8015041a21c40918127012e0e3a29ec82f14820b4424d8bef02a614f40d681810bda15e41e888b08bdb054c5f7853d035a0b441668011093617b411788d9110130ce2188c329483290416843bd812e111c1de4c358302122400f812b042a0f942b84c33803e2e3448381510ab130c600f81091719309e1f2821496db025c21a83f094832fbc0a9849b148213746134ac9840604ac1de8b6d1591309e475822f11b22b925c6cb8d003d29065f781530a7a08bc24d82cd0022309c0d688810bdb060411185ed148130be447800894572dec51588c2985b13ac5fe8542984f0b3418d8ba98866118229ec181062e091c50e849b041a21c451880990a7a049c5d44bef984e30b41e58981180a2fbc1ae8975151130b61688c05980a0bc4602882f0b352f165e28712980b309c26e8c05140d21ce5fe89e510e530ae1a78af6944f289c5ce85bb0e3a0eb44d341ed835606940f6805098531ed44294c27968a3092423c2d7108d062e0c58008984b166c6028c238d4230863528c1f8b721a8a60ec5510541012e1e6804a983711dc60cc34f182f0eb456c4c15866e0baa015c02b0011252e4a586ec982703041d4494d929a1c4a608c457053d303e21a83f10172119a4f2c30b13c930360b281468497050c1254c0b8e32215c33f4c03803e300c00443bd8b6e2fec1f841fb8d061b445b188b68293052438f870f07621a120a4c3bd0e060edc33b412183f607e40a481209813054c2d94c078a3a16d246fc0a511bd30160a988d8980715bc08481c693f302bc4fc4c018df609443684bff803e042c0044b438d962d0c3674b4196821b2a5fec4eb02b613c23efc7210e221af43ef8686966f062c59b4bfb866a22525fcc6d904ae1b025fbc3a517eb008c0044bcd891a04b42764047808e0022544c3eb179a0fca450c8a115112fae0e080090212007a5efc25b0d892f3606284b4920b24143ab485d90ba16b2122c8811726149c1224b918e2e2b7c3904b5d8dd6096c36a491d92ea0b3c18f83ea84a71bac12986fe8a1714ac122c1690ab1061612886f482a7061418f824517222f341b482a9055a2fac5ca8b5d093613745ef8bdd02a6007c218891c846308c4286850b0e7d08c63a085110e91054e12f815304622b925f9c1eb034d2fc6218833c97df0c7c20082d281ff060407f4bed89ba0b3a5c8c245030a10445e6824506d22fac5ca82ad05522e445ef8b1e82a705640a9814697bf0da45f4891c97232d7424d8245179a0da45f58b95054e0aa40c2831f080e00545ef836907ea08240ff81470aa22e42205c40b115d2fae15682a906d213c453c875f04122c761fa80cb16392fa613a8445003d2f9e09484f0923b24741fa4be58e261c8c1de86229723051c5c8854d067a007a5cac0cb1729250e4a1871681ff063407f4be38ada12345d84a31830228c25f0ca7902522f6e27684f10616150a480c0c7003d1046208880184622002122c18516ba125c1228a79179a24043cf4bd787ba13ac19d8542968b1004417479f86d21e7a42fc57111e62d123cfc005061a1e7a122cb5d0936061418f824f17ae108c0658bdb0b162f8426e84d9085e10c42038451080a113400f801502b2054c0a38be3048a099414486a50d3e28a42dd885e97c71f3c11b827e97c32f6c5eb8185080a2c7c0658bdf8862113c5c8801e97bb101c00a4bdb88662f5a5ecc711069e1c825ebc185179a00141b482a90f3d1ba64928a3a8d771c3c38f83ad0e1e1ba43a5871f0e861aec1a7885308ee05d44c34ba380362e8a5e6c18508022f325eac4f70dc92f4e36e805b0ce52dfe5bf86b897a31d34390874513561d4a302c05b0c092f3e0b085ae979b20bc0c24bc9851e11a25b9c17f16e50ef61de83af0cf1)))) (q (q (ReplayFast.packedGroup 6 0x7a1f3c18f146d0f7e1b4830d057213ac19c8c2c867f0da41f783eb012a0c0400a42e181321dd44cd82c68103128c308808101f50b4e1a78ad2859729e446a42c788062f7214cca4b0751094e12f8252851b14444414247860e007a0f9c8710426056409a41918b7a1d32093c36307ea0264093812300120b840f14081828a0842025c0770102012c18f840105a5054e26c88ae810302040a985b30321078e1b4801f012e0fd20c8c04b080a1d640c88bcb00ef1d6403b8191955e012a09bc52b0b6901de025840502a62364025831f01021d6403b8c0506d20aa409b83e7000a054c1fa80a70136005400d80b915ca21b42bc829d02860a8209bc04b080a04da0a3c8f9129504de0408c09163e01dc60282a906d202041fa80050096029c04d80b90eb20c7c00a82a7000e126c24b8153098604dc3af876b0a9a04fc14f8880826f0fd4053809b0172006400d831f002a0fdc15d858b026e15140f9888102d615641508147067e072411b828d0d7606440f181490aee19643da85b90fbd07ce18f80a7002a2a041d384591316220203bc08102a616cc03b40858ade0f7c4cd407783e6126c24b87590102012c18f82bb0532253c5cc800506d20a9c44383f5014e025c00a8be703da1014053800500a614ec548807715ca091c00f833d08b21174042869f058e16ec35241ed943a06040f642c78e2221841d687208533012c2028b1f03e702040a984dd0b661d64040804b063e2e64166836907ea029c00a82cb10021d64025831f17320204166836907ea029c24b801507ee054c15d84c3110205ac57381f30536293414c81c902920b1c35085b90e22188c39045a38b7a1be20f9c16b15ce0a7c14d80d903e5159e094876a863728c40c0813d06350f762378804855b05ac57381468103012c18f80810eb20ab4169c4d905a90ab60a988d900960c7c040875907ce054c1ee8a33055a0b4a1eec08100960c7c3ac83e702a6125c24d894f055b001c1ee8405089a101c218845111622b9400a8c2d0a760ab21f3c4dd05a90f6e09f84f087a72b9c10842ad82ca1eb414f8115027e058a040c04b080a0f9c217843300960c7c203801508a2020445884350eb2159c1568007000a0f6c1fb81530576130c0b385a307a622043b382a1046e07240c881e3120a0b1a1e9c04b063e0204458844f080e00540b385590a4e10d41e945a38102159c219842f0846168a3acc4010095159e04082ad00960f745fe88b0858f2f943ac4081968a012e02583690552166c04083ea84030f2c232408182a623642b3808100960aa41568203184a054c45788b1003a0aa41b48005058e0d2c57283f311ee0804050857908d522c62188893886a007a42ecbbd0df1159e02582a906d20fcc04a895b01020ab4101815311b210c400f856715c919460c0822303d619422b3c567115d1946106814f0535159e24d82c7048f2b9c123801484a705a414f420191be23da07fc20101fe051a040c59b00960aa415684350862007c5fe8153184a10bc26e842306d2159c040865107e5020646c858509b613741b4800509860f2c1c1808108d615444498b6911621d343a2872104a6144442e886a81030da400283830afe02a4529808101b5224e4fc8a528acf012c15482ad086a10c400f8bfd085e054c61288d909b61374211836909860fcc04a88dd08aa24ec2b3889312be1d6a449c85911261d34388874511ca1c82449c5bd0dea1bbc37885990ded159e22b8585084605a406c85590a0e216435188930ace23b449e4a19875a0eec33c493d8e2e1ccc50c867c9127224c4768707077619f2449c85911da1c1c38b88930e6524ee002838314a62ed2458c5bd11612376154836907e6025421a8431003e10bc46c84db09ba0ab446e857116d2080435187670b7a1bd437786f10b521bda46ec4db055a001c1e582c5110e11ac00a81150aa2152c46e4905983e24122d1c4c30592135c35285a30e961d0c387871f08ee239628884e0919b03ac5b94185830a1b823b3c431053e05a400f44e185b60eb45b343d389c210cc24d82c7002a22045c98ae7048d0ef610085708637287410642d181fe0832123c123181909161a782f884070da44ad89e5035b2ff400f404b82a62fbc18d82030b36012c3ba83eb11ca16cc0d68865112a25d40c68b65024e007424d83d2835b2fbc18b8bed02a62b9400482251191012e5f7831b0b36091c49e81ad001206340258245115d09365e38bc480972fbc18d82030096166c123893d035a00240c683f3012a256c0a984dd17da0b440098767041a0ef4126476782562e4a1e9c49707a518ce367871b10a21a021e9c88716b10ef648f804f07960e0a123c15317de23342d5897502a62fbc466831b0c76200a101c31b17de054c1e98203048e0ef457e8767044a2d7a1f3c433163d091e2d288d9163d080e1e9831b17de054c1f3820315fa1d9c1128c071101080e0a98bef07a60f9c46682030b560c5c123863315ce10cc440420382a62fbc18d83d307ce125c2cd84330406220418b8ae687cf23241f3877500110f9e46485ab11920f9c31d820e919b223c1f3837e91930634464420387e6080c278437f831a0dfa1e9c8cd07a61382466c497127623324e8c32d0676156249dcbef06362992472c3eb07de0c5c04a801491a71b3c12b86f8919b0c6c5f78865127a) (ReplayFast.packedGroup 6 0x2dee54f8ba496ef1a8c2d785070d3e299c47f85f317aa130c0ba88cb91961a541ef869c94cf16cc2d78a5394ee09ec52b410980ee0794084495987a203640f7886d003628a21efc47715a5062e2dd86b8821311fc25183df0212184427884ed0616150c13289590316070219ec2ed06790086128802085330d8c14c49718b7625c243ec7530e761c84006850d8ea614343ad416382ca058a42fc71d0e1a189434147918b6616bc18385ee85ff06bc42982fe89330d7420083cb07010bfe5b181af152e01dc16f879110be23642d785ef065e0c1c17f8a5303d608dc00a84991605217e5b181af152e01dc23f87e70b5e14cc177864710be128c1b58bca8f2306bc54b81e102fe1e4451d8a67142621f25b1c6a305be2d5e3528ac18b761a7a539c1eb0f13060c53342998b662b042d7829914ea1e22280ca73074105060a08143035500361a782c3075a0f7431e850109fe00325a2c4fd154b1b9c38e8b7b16c61a0c3688589116e2e843144a9785be137a52fc5b30c3e16ba52bc533003d0b7e16f869a896b16f437b42df85be203435286a3035e12d40d784dd0d3206bc3f389e78d2a26be2d48692934b05ec4d749858c5e1932491c1ef01b20f4404384691452031c60e48f5875a0ed433b48cd81b20f440438a29018e0a72465c9850d29214e1ae84010796012c1c042df85be232a006c7b5001a214a465c1af09ba295c5da47878b7a1bd21f6c00500dd0b7e52b81af09ba130c3f383ed096a2e4416f8b10896b0d7420085fd0796080425a838285bf216447f88cb03ca1e1c375875b0e9a1c445d5886b069e0eb416d863d05be218402b87dd0d791e1e0f2885905b61e1c402863d0c8618bc594834f075a185c49183928f0f23b43c342df85be0e4c0818629038205c430b449597be1b6a1f6c4c3035e137452b87e707da1254466400d801a0dda466c8cd17211f9e1e283630fce0e845258abe919b2c5c4658b1087db137420083ed1689232e42c88ff0d4a232c40288cd0c7a1bac38889e70da92336402863d0d260d3c2d486170d9605ec37048cb8a221a7224ac1af09ba12545c883c506c61f9c5bb8331157d18e639185110e3512560d784dd1622295c17f81af09ba2e8c4c788590986232c375875b0e9a1c4439d8bab10d60d3c31e88610c721af4466849491970bfc0d78ba3131e137426188cb0716079442c873d0e0e1cd437089a505b60d3c1d6863d0c862784430862f02e21acc1c98b7300ae1e6e52f879a9197263c47a88ca94db2a9435f47878f0e1cf247ac5a911e9213e38585110e250bfe00d801108060bfc4274a5780962d5c0d785af152e295c26e850710b223fc2618a6d16222fbc3478c0f82f62cf2588c73f16221d125f7c98515a718543208804835f08740d7461f8a662a7a0d7c61f035e2b4c4f48bdb96be2a7c46c4ad3835e203430f41af843a06bc30f8bef181d06be351869b0d3a1a3c30f86a1181e295c54b88ff09861a54346847702f61a4c1a783af0c2a184c4f086410cae18a40d78576813f2f6c2da400d813e00320d7c2db035e2b4a607c6a10d3e17143514c0d8e9217143a64a278a7e289a604c7410b8a1d12602c1af0aed2fbe03b8b578b5e152c5ab4ac1958216ba55fc3eb157e0fd25f2c0f509452f7619a8310976f1c6c3b98680860f006c5db409b80360014183809b07e92b0656085ef0fb50ae619c83350572002229fc01b003214fa5edc40116892b0619c8ac0893315b424c81a4979703dc0044bc58b6605845974bbd8a6622ba5d3c7370b921bd24f3c17b13cd2e865bd8aff0da12e4e37587110e421b541a7817b0c252e36295826b0b692db613c85b296cf0fbc2338b598172007a5abc4010bfa272423384b5817212d25aac0bd04f92d2e18c83f485ef162417b4b45906e272406184b4946f28dc41b41af835e12ba1f6c3ed17412c8e13d8279163f125c00f4b098b26241257fc17b0c2d2bee38883af0e412b761398afe959b09cc2d941b1895e06c43094ac98e120f743814aaf80360074294827d0b692a5e1b184431466125c2d9852b0532007a52bc49714ad07e60bd81f8952709e42d84a578b5e16cc2958b2e8533110c06380c305320fd2529c433080e035c2334a4190e2002251bc4b51391080e245830d040528ce22185ae944f09b422385b48c8f0da432344f589ea1a024afc12907cd248604c800890c3163c4904635861a0022207c59b081e2b321ffc86100110036006863507fd073e0e7883892b71d04584873289c70634271493d831a084a49dc159041d24160ba861291f305d431248f78c420f5a472c1690a422a4a079c02301e6278a427c3eb109e0fc246ec2ff06410496290812491ab2b9c12f829e90032b9c40047df86921f7a441c305111d0b860c782e1152e007a438c48d1205218644788c9060a2b9a41fc18f05c12006107820d012a20023efc04b0fbd191e2458646900304a400a47df860a100c190476b827a295a3b3c0b90eb3028406d43bf87720efc33b46bb94d61d120eec1dd0cd9188e37185110dc9187e10e8c22816b0c14099402182f62ee441f80b5004217a21a0c01b086a225a189c061001104264f8831302122f6a17ac5d50c3e0bd2189c0e513e10bde10f817503ed0bd617a82f706260d022a6c5b90d41126e0c38b22892f11143bf44118822166a138c27104de)) (q (ReplayFast.packedGroup 6 0x238408e817500a6018426e808718321c5a043c599135d01862c4821f02ea064c0308c190e4619e438b895311961b1c31c825b0fa6296a030c1751251014e06c81ef07a228a4044808700c2007c029816904ca27e208ec7030e261c442dd870d134a1c1c4a984dd119624ac08e48e191c223f439189238de216f439048fd869e23f43ad88610c52091247ec34f02ea162460b48f98dea047c33e48e18dde1c4c2de87108c671d3410f86328c0f09ac30348cf84d62cca453c9190c49208e10c8175023e19b21bac07b0d410106020837487bb13241ee46a78916208a116c22d0d4d2156296848513ee1fc42d7844b10a921de459859a90bf14b42d78485087a16c4065885594f2007a269c1b500be01745a9400d89a6003208dc5910235213e1198b6e85c30264170484d924624aa0f9c18103e5039e24480e690832a7c5e1465184be1942156c01305590c6e009831a904715ac5f14819831230c2122c3ad0489204e29a8a408f3f1e7c51f47e781962fa23c8c48910991dbe21c8b348ec70d7455a46a782fe28920a3c1f5028d1a262418be48ce7169c5c24399866e0e620d4c18303510e7605c8a0e805f0e74017461f855227fa302cc0b0d99128638186ef0cee0bfc362407b843a01ea215c197161217d21d8c8cf0e0501ee0d787a100f50b7e266869e832303dc40c407b835e06443d1807a82f30c7c24e407b832206bc3d7819100f61a8c34a83b105be10ac0bc86ed092b16ec3734179951606bc49584951142087c0bc847f125624c434444958e2610b62dd870c88570ec459c82df076206bc495811d0d4a062c0d7892b1142087c0bcc5bb0da205e4341411d823a1c4a16fc3b1035e24ac46c89bb0b5e15f4135828f0392208c30f85070d1e093c45085ef0d160cbc42a821f10be10ac312867f0d0211dc16f442b8c0a1c221d8c1af11961a540d7892b114210ac37186db16e21b0437283b10ce510ae0d7892b0ec61284450811d08561ad4366867f043e05e612d8178885706bc4958763094204741a788a108561a9c35b866f076327841d8805b0c5221da215c68d043e06bc495825b0cda05e601f81cd0edd047647888a10e121ab436284950e16213c33b821f11c6073430086030bee182c4f0866b02f21e5417b83550b5a037408e842b085a1742250c8f109421bb23b1c8d9092e2a7a344c7130d7e1b5c453868885e7225424e41918d4601ec0c882f30be71a442de86a489431d1c3a7847712a10bce0d788d90b5e29a40b084a105e609f20c8c1910be62b923acc0eb10d117ce03d81af0afa0644250857b11b216bc0b0827b07a207243ac85f30e3a007c2998ae88eb31b9c5338bd48be709ec2d78a53177617bc197833511c223f42eb83f70d3e23e42f945d788ce1d641f844a1835e23642d781610f2211fc24e849f173212820c8c07b035e175c3f387631196204c4208691032216f437641918322271a465c47f093a127c5cc896683230d3c5dd88f111962c8c0ba811f0bea184c23b81910e9d1f9e0d787e690832bc437b4813952e1bc23f3c57d0af60f440f845d7835e23642bd857d092e0f4455181f08b6f11fc24e849f173203e407b8132896b2ff4250c9fb09e10dae18385b685e716cc0d7857d0b5e14a440682f30ad60dac1b4881300110bce0618b9507de0fd418c8311090215c40ce84a080f71f9c03d873b0e221d1437581af07aa1c841a784b50bae1d6c5c484c910fa0bcc0bd897a8baf1cec23785af14be1e8c40e850711fe22842eb44b580f61c4439086eb035e12d43ad8b8915ca1c8439d874505e605ec0ba86d514d21af225ac07b0e8a1cec38886eb035e0f542d785070af60eac264800d0ea6203424b88ff178a279a03dc7e700f606bc25a88410e661ebc38b82db0e6e1334383834f0dc21624365817b12e229fc52f8734908301ec42089f492570f4449548a782f6087c0e6899c908312d40d787af08de12d403d81af108216040f78aa512e223642d7826b17920cbc453484188de0f445a244b580f62e9c03d84fd0d3d0bfe0bd81d1108101ee0d782ff03921a4c25a81e503d607bc3d088a1130e1b8436587170d6619f402d821f00f5261e450869b0d1e24a634a858905e70eb417944b5835e1e84347869b0d320bfc25a81e103ce1a4c0e4898712521aac591c5bd0d7d261e59188d8896b1a3c4c384b50e8e20345884af18b7a1d1a4c3c699130e28f254bc5bd0e4528f60d7857a930f11bc2c48693035e0f444c386f1147a16f44a84a3d947a16ba4c3c3ab0b120f444c389e7901a303c17949c78b7a1c4a4d7c9e70e450bce23782f2934b1c0c4d78712930f1a642c4846f13ce25464a687230d121b5c16d89a485e70d3c4a882f2925305d45dd89290de2271c33a492988de05d42c488cb007e065c2fa86130b7a2532465c5bd0d11164e594834f15e10bce23782c309920f7449482f281470094051805086f319d401f837885ff15f40d7c21d035d0b7e0ba834f0c4a1a042c98ad28533261c1b941af835e1d1416f874116c623642d78161158614cc00f89bb0b921bda0d7c1af00ee126435182df152e2d8c14c82ff16ee22842d7850709862dec47f88ca8c0b19dc362870b05b618125bdc1af053201dc34f88d90b5e14cc5bd847f02c2093c453827d017a128c436861107a213c4182834b17021a5434680790cd9) (q (ReplayFast.packedGroup 6 0xa5c2be4231810a062c118824d050e22c441f8073118a007c16ac3471316012c163846701ae237400a4287909a10d416a424d830e079449287e10382168453d423192561ebc458883f00e623144f6801e845f168410a422988b215ea0ccc1510aa9062e506850c82cb16f4348412380361cf42a2411d858e0cfa08ac34908b20d0205ac7750256048c19f8008810b15cc042806100f60dd4218843502c6047405a805d10422a0a05ac57300c20dd40b181eb00f610d4218842310420b543c482df0d2602d45cf8af7022a0d3c1d685bb134d02d623f80b502ca29e423f829b02aa053c2764165850e150c32a829a816b11fc11b82350169058e0c586a8810b021421884350f0e058c2288403058e007c0b288d482c7021421884350f0e07b4177842307aa08a40b1801f117a2d0412f86510fa62e0c2c18ae3069e08c41e989df0c521ed42fb86530ac605cc01f8851039a0aec30b8199042e1244117812f0c8e23241f380088463137c49541638f0e08a40428431086a07b4211824d116219442c2816305aa2e74615823085ab07bc06c840e849b11fc042824d07c60c342b884830c75093623f8431185907ce0f788cc83db1eb412e81e508aa0a8428a8151003d06a626f857a822b1d1c3aa84cd0499021620882d5115e0b543c38411022a100c042825d12b206a40f5878903e506a60d48162810b0454163840708061e1c20882d5107e02140f6881302c625640d4ca2b05f904563c382d508220454130825d04be25640d4834d142629cc17e41a98eea120c1f58247001104563ba878705aa14ec20882ed0352120c2cc8114835325641a6856f14260ca405182fd03d606a217ec58502c608c63528a0b14d608c416f82fd16fe19bc357864305b626b217ec1730b761c741ef874882c71b5435e817305f904563ba84830ae20fbc1f58865022a060404b809504160d0c00a800902c6091a1a1c0130bc50bf62c287450eb61d4c3a68bab08ee0d0a176c775030e079440982ed0a2a1f841b4800901ca2d4216ac78705fa0ffc20182c715ce257c3a78be10ad6123416a474f858e257c464808505a90ffe3c38775147e0ffc130825f0e9e007a1ffc775147e0ffa3efc17314b50f4e4b6868285fb1e1c1e9885706160bf43ef856f100221ce130825f003d215e51f8775185d0f4e17e847f058e04a45f08be707c20f4a0f6c0f903d920e61638afc85ab0024245830d147e100c16a84eb0c8e0ae4177474f861630ba1a1c7210e220d3c2668ad286530fc410a8b990e9d0bb61b482ed0eea0ca404a83e9142220e45f88343002a0b3434448398ade2fac60181e70b410ca62b7877507e20854509812b01ca007c0e38515065201c403f84669027120c2cc88868fbf28fc3ba848300111f4e3a2873b099221f43a2478788222b923a7c0e1142d1cf63918097107e0dfc00447238032006c13246d784ea16ca33cc2cd0939120e2418a648c7324ec109416d8aba154c0aa816c8c6706344b045b786c60e841d18a4b0b6d0b7e16f869a8c570fd454383ee8397072c34545ed839620e22e8c2a7093916de4cb83f488830d8c1d08a4b07d50b2e0a282ca80cf0f241b1893300ce29342208a390749168e1858a1307e50bf64418a1305f91666240800883e7060450e8a1f034e03e405181f285fb11fc1828bfd185a21cc5eb82fd07ea0264617455f8946012c24f4517933604d228ac187038112a626e888a88f7111c13b85b2848b09140c7809913a5099618681e2848b14d4097881309160c3427941c7830e29ec0e341bb80f610c40f5843309ba16042db845508a606ec0b482a102c2156a0ddc54504c9017603d8435086204744108433084601744ad882103762b8c5a0817b117a12542d18c18837720845c3405d904201ec21a843103d6017400f805f1621017603d84350862047402e8692823b07ac3d6817f162e070422a89f3003d017603d8431104207ac21a805d0e421c5c00f8adf00bf05a429088e5054608dc3ef855480bb01ec4108433092a108c1a7811d048a18a4318862b0c1219ac2af817b04b6185c2d6847908f612a428a85170376017c02e85d08abf1b542cc86ca823b1cf45e386d708de0472207c3d11451062e1ba807b08661afc2c7840f10421af40c583750d5a1abc35a807b0846254c31c88a118361ada207c07b06ea108c35986ad0d5e1ad441085990d790dd61ba840f00f610cc286c5f30d4512562c4858f0eb50dd603d84330d7e0dd410e86bc86eb16f4355426589ba154a08ec17b15b1042642b885b05fd022613c8b3280c30dd40c9843300c2022437186ed08de11dc37086e5043a1bac31c8494811310cc21884350846022441081090e8a087c2f6801f0e321c24211819300a605a433f88510d9a07944a9826510b2239415041099042157c0c9846f08ee047435286330b462b04390874d0a1a0914315866b0b5a2d7408487ae8b4711bc2d146338326014c34c895309ba232c31945a38e7616ec39b4089843a10cc04487470dee16f43a240898866064c237847715ca19e404484dd1196168c3a646798e7a1d3c31cc4dd119502263c3873a80c31a6c030868e810f1b642de86ea80c308740ba83750866108c0c988e1023a0184390875b069e163c60b4061832610d421884330846238408e81750b12018460c87230b761c72030c5890326) (ReplayFast.packedGroup 6 0x12145a382e10f3e0ba41c880e702ba272a013c15f03120a9c1ae876d0a5a121422284470c9e042c1c38a89004e18d20c4c2a706ba1db43198245031e0ae40048acb04c9057e03382a703da0d740c4847d09b215c416a849d05920bb41708bad02be12f400c8a5885db1114223815e85ab0d74153847d0ae213641f2818f05a9062603382a703da0bb414384db0a4615ec0f985af0b62111c13e815d031206ea176c2a7050e125c291847b1156007a170c53706d50a4623e8938831312fc243839880cf0d74153818910ea079c0f0806708fa2594148800880cf0a9c1ae849905c2019c222844705a2007a033c975123a019c55185b285c325d41ae82a70312221c2438a2f081216aa16ac81500110b4613c8aea831306245b242b986ba1114299830b11ce0fd42458920854f236415382b90fce16bc299878485730f2c2198a3c855b25d427742a7854e11141ae85af066a10041f542a786ba100424c8433175d0a46164849d0af22cb2143c2f1115d07ce22287ee83db10041e5843311b2271443a418b888e26ea0afc2e9022d03ee24f849d01f6004c166410f85fe1a1a053cb070c91026e29884f280cf0fd41f580a70135017602e847b00cd042e003801f05d214e4085408584ea2baa03cc2751555019e02e8053086623643f7878280bb014c02f8079090e1224242805d012e032c0af405d80ba014c03384db00f2121c02f842f086222c41748527021e12fa02ec05300ce136c02f805d031622c202ec05300be019c26d8115086202140f6801f00ba053c41241ed80a6265403c406780f2019c02941e3850a048a0afc0190012063c091407980a6017c03c84db03c6058c0c5889280f3017c21a805f00f2014c218815e80f3078c3ec805302a6017c0298163003e06ec03c81ed0ade309a0f6c05307ca014c02f81630376007c03c805d023a045c0f18009055e07b414f84550af507b60f18ae708060ef41f941e380a6017c3c3843509b6058c00f818d8a4e059e08e855482c70cdc19d84b8824f055c0ad84c08247145c10a411d82aa054425d411588a615ea03cc15702b612ea02fc05300be01e4242856b022a02644ca407980a6017c033c48508fa01e202fc05300be019c08ac4db0a4a27b2033c05300be10440338153022a014c02f8067082201ec06f849f115d0456029805f00ce04540918052822b014c02f8a13003a01ec443811080cf14bc473405f80a6017c26d8067023a001c0c68835003e025c31583630afa15ec1e8811505d212f442580e50426085414480bd03e2119c2018a1c823b014c02f84db00ce284c04c8009023a058c0b381e3055e049a0b3c4db02ce08a4412412780a6017c26d8a13097212f42938571030e2962033c4db0a3611d45538839023a0d8c174405f80a6019c02f81238822054a033c12300a60d8c033800700be0ba4093412383e6019e208805300be054c02f80531426049c04c8009054e127403c405f80a6017c001800707ca0d8c1748067003e14c45ff406780a6017c208806704c22b92033c73d0245017e509805300ce0d2c0af8839001e0e3c00c872300be002417080bd00aa0f442344099813207b43ba424d802223a2118c4f50d0507ce0c68b6500a507b65a588488377045c3f6878d0975062e0b485270aa9058e1f583ef012e045c157800882bf26d400f4127897a12e40af8540824721c4298801e822f12f453884b881eb0cd419884b880f712ec19c84bc80ef0fc446d889680a7014c219807b11b209dc13a8b1f00a610cc03d841100ee16bc46c8bbd0f0901de029843300f6236413b89a90b5e01dc1e88785066a0cbc2eb82c701ea0da4509882f0d1103d61fa8099040e2b3c2b840778866236413982750b5e15ec03b81170f0a0cbc23082c7024615ac50980f509c5048e19a848307ea026456782b881ff0cac23440678026100c57e405380a610bc1e28067100e1eb42db406780a610bc03d841115ca10bc1b183c507462a442bd857f0882292c26e82c707ea049c03385b700fe11a41a38551147203fc2b84067885e0d8c5488a4b07ea0f14526806714721d9c1a3846881af2f242bf40b587a61a1a042c9d50aae0a1203cc411115d01860b9891a80bf10d439e405d831e1fda029c573010a014c030807b06ea058c2118431086a07ac0dd805d0dba1b8c36d86ed003e1b841d684c908de017c3118a3480a702140c58053030223ac11181eb034e01e412e8a5d03e6028c3b5821280f3088c330829d01b2028a029c18b010a2834029824f04c2097412f80b50d460a1c00f88b10d260d1c03c851f05aa01c203cc24d0b0a1a9406b8a6d03da1c6c36780790d0102d626e82ef003d01c61a384310ab605ac14882c708cd014e0428a0d0316048c00e801900a608c435180710d2602d428385210b0a035c126c81f0d31035e42c88ed01ad02d6042818b024608c405a41ed8a221a6a06bc717069e1c5c39986b306521b2a05ac1690ab20d2457388d501ae115c22e8015016a0ab2038c1e503da1f8441f8070846305a426e87bd11aa117c2bd4123810a28340c582310a0e0bf412686a31162048c00f851f0b0a0bb4261869d067e1a4a156c2d105590cfe42c890909f21c5c39986b3069e0ca60b98ad285db0214118818b1162048c00f834705d90bf626e88cb0a8a0bbe1a3843105db1f8c0b582c708ce))))) (q (q (q (ReplayFast.packedGroup 6 0x11d453487a3167a2da4407857d0392021c045882d0ad611b407a80f7097e044400e8151104a0454315810f824e057c38140f78a4a149c595815f003e10d431540f58b161a440bd85690c1203d44914087967a051c0dc8103097a11b45b4805f8b16017c3008923010e128445d817b069e2e3a07ac5bd021d017e30588bb0f01014626d84750afa07242bd83cb14d21e8440780690f46000c0c1848900e612e425e85230a4a29c408180f7049610d402f827f00a206ac10b824901ea03340458265028f252c0a38bf8837316140dc86010c1607e43c0426596d22cf40dc86010c1622ec04340cd886a0fc422d80cc8373244c5e981b880a3028c02880a90199092e26d857b0796000c0c187a106da2d92123c5ad084e248a120c7250e5e13e4394423f8cce1c52115c9d906ee0b0c39d41a1835628c411581a081ef03dc0d5823f048206861a4816c81ef068402880b10b4901a603480f7127d08862928552824f057c460406980d211f426d8a690ba2049a034c47d09b601a45348127160a0ba408e811100f5047608e8824824f11f4415812680d3136c23e8009102e0884034801f14e2059a034c36700d1088626d847d00120d9c25d84bd0a4e251c034c069043b10ec1e283a283e7266c53e820e83a7074c55d41af8786062c0d781d587860d6c4c8878e835f0f0c1ad81af03a7006c06487f915f106be55d806f0706001420e82ce83170d6c1c28b2d004600143c78c150749062627f877081eb03d4188415f86a20d3c38a4153865e0cec234413383ae08841fc862481f314cc29682ea80ef11fc25180f901ee04cc027c319002900c637883af0ddd009e03b8031086616bc013805303e62f140274077806210cc013805303e601e40c5801e80e31b0c37a867502f604f2027c03111b210cc013805300f201744d181f310be08743df8153115e11f4027807707ea100c1b48678806301c421989e900e2057c219803115d9057e0388433043a20345af407180e21a82040c597181901c60e98433010207cc0d7815f031214a403885b4831309140ea415f8102091c0ea408182be10cc0c487db0102007a0c4c1d502be062400f89bf046b171c37c41898d2a074c219826502be08d40c481d5004e165c47f85af0496141c1a783af15da024436c86c308ee05ec30b863d0cb21fa42ba886a84cb08d413241898312007a132c15f086607542d7852315da2efa125c01f137e1bba123c497157908d62e381d5843a1a8a0e9c21d02be11ec00f8497086626a45af415f8866074c3a581d502be1d420eac21d16f9074e2198b6d00f207b4013823503a6165c2e285c703aa091c5c686f90db21b0c37786f108ee05ec1d7834f13c218a431e8659099e0b6c60282d2848f074c122c5c50d3d07563a08b8d0121074e2198079046a2db40f6802703aa09141238b8d043a23fc36a8afb0e9a1bfc23b81d3099e2e4c3ce4247843a1d4a122c21d0e89075611a843316da01e40f6801d004e151c2e5821d181a1bfc604884111fe1b5457d8477099616d45c981550cae15dc0e481d505420364343423588661b5a0f6cbcf0fb5063e23886f48313111c452415f8a5616ba09ec6f10df21dcc238899e826f1c0c36d86c507621da4250412788fa135c25c408186c6031c06180810f65041e287810681cb03940884117827a04d2083c1070959042e23e8aa881c7136423e8116813f11c441d409b88e22c22041cbad093902061fa8331055e18aa033c74d08e21cea018c26b0a6a16d2013c433006220341788031004e0d74200876517b5012e37083dd0db900c6219803100ce02041ae840107d617f45c689b7035e012a040c4330802019c1ae83eb0062289c4db808280cf0d74219840107d617f4178802716be019c0408349068e0c4444a809f0a56091c06185b281232c3437b404b813614a45fd8b5916ce28dc1a4854f012209b400a829f046a012a04dc35d08020fac04f85b500e22252041c77b146d02062fe809706ba10041f5806706920d1c188824704ea04da033c5fd08022ea423383cd0ecd012e178835d07de16d42948b59146e27241c0809112ae020c14e824b054100c6033803108862232018c10b08fa019c221835d013614dc29c80810062012c027849d157e0dec1d1403188fa0d742b883eb07de2fec0718031146e2c94609408188fa0d742b88483031e020204dca3300cf019c4468067088a2b2c296848501360c3417488bf0721026e242809b02b227da033c10b08fa0d742b8804b0866019c03c804f07d60fd42068889093a006c1648bad166e296425e404f88fa03d4179404b8802042c025835d08fa15c4219806707d60fbc0188a3713920e0404880e300120c0400a83cd1606013a085c4330f7e0a1a03cc5390b5d019e03384850a5a091456588e717162d1a033c0670a4616bc03387e70fad019e1ae806700f2042c23e84830ae2063c2d78537010300241ae85710302120c164801f04ee025c040410b8816019c03c835d07de025c073c5af013314dc00f4067888e1114042801e805b044425f4027854e0d7401384430f1e2be417382e500ce0264296876d168e00b400482811799026655f83110c5600445404067854e110c57c82e505ce0d741f2818901320022013c2a703da0d74033815f090a14b40c480e7088a111c013801f175a049c27640e78a5a) (ReplayFast.packedGroup 6 0xa6c06a8b17068e1f943fe855911662c2c0ce80f282ab099c0ee8691121606640e4826901be1a7c2e286a30472055414d40df82fe09a40e0827f048e16d4587852914e2044c06a80df05422dcc51d854f0826119a13fcb8d0506115c28542678332099c34885c715621a8a133c19904ce1a942dc85bf0d4609fc34f4267833215d40e482810d1a099c34f85c50f2e1a8a133c0d9050e0a34136801f068e14a42ac828b04cd0a3606c8287048e009c34b8ab10d46161c14e82a1180e16d458782230d3a141c2a7869b0d1e11dc550817b028e0f1c34a428782d209ac150426781b20a7411dc26b04da26cc00f41db8d3a13e434c41998d16076c33681d901b2245c0e482810d4a16e42df86a30d3e0a0c133801f068e066411d88b3050e119a11dc23b15350a1e1a3833b131622cc2d2828b13a106660e4891703b21a2c0ed866d05021a9406c85b903321a8a133c0d904ce06664198198850705a45a6428181b209a4150815584d220744df85b1087a055400f427f81b207a411c82a304df05ac45987e484930b0c33b407380e612e208fc3c504de047a07bc0f7049101de3e0859b0b3a1e4c0598076848f10f4123426f8fb60f1421c827b0afe16bc0df82658f1a0e9a125c47f1259092623f859d0b3602cc00a814500be253a07bc59b0ef20c7c07b4247887e007a03dc07b010612f205fc54b08d602fc23041238036048a120c181042508f60bd899f122508ae2b584ed066a13c2114c36706ca0022110c26f13ad087600d801d0505021e043872a84371fc42d98aeb121d00f633d86710cfe00f434041f98e561b443a08749007b05cc4e7403b86a20eec4ec8373058200f401d82bc83db04c449e41e388f20d620dec417070506e61df868507761c3a0d1c0cb113506861fc8b48833f0f443cc419d8a4e149400f4199847a0a720c7c485132505be238846f0d02217c33f413b827605ba0b3c6dd02f61b1a0aec4390b6900d601a86f480d301a423041518b1e165438080270de5051e1a98ad2828326fc303813d803e10f44f4411f941a1f6c21c81ed10620c1c5aa886c823b109c14640d3823e1f7c361405590461a4a025c59b083222cc202859d028604fc09e85210a3e007c0a3804b02822ac409b86bf0b36101435884150d5a106420d859d1166050c09f813d0a361ad428f852107ee15742bc84dd0d66015434a84270bb9015600f8831153211a4069876701760154353811d0f6d051e2028415069a043c1e2843b043a050405d84688097283402581750d1d012e2cd8419080a16744598143027e04f428f8521003e146c2838137042e10541fb81c9141a20c40a0855d098615e40a384dd09e20c3c0028007056a213c2b881e7037a1a9410e89150c2e15a4309863d0bb6188434d804b02a223e438341519592208c1bc41478b361064202859d1166050c09f813d0a3e146c29081410aba130c00f8507042e10541fb856b091a11fc2458a39028e00dc5fb81970bf217d42fd86410c26176434a86990ac22b220a3c48b091a0024418895d08d2034c3b380bb0d4d05062a58228827b13bc2768559056e0d1c18741378b3622cc2ce813f080a14744d9859b09da13bc20c848b061d049e18385b1067616ca091c01d050904761b283a2822b10e40f640fd8b22192a07bc47f12d103d613185b0819b1ed44a28616814f0bc4029408b81661082043c4fd0e5d01ce55c84bc80e311842348069815a036a033c41512f228142d2405f8166122c251831f05520f6c00a402381be192401180a6806b11c437c402d9562136c534802d000e121c01a851b00e100d626d8a69005a001c243805f00d200d45b4405f89b6148c25d811102ba047408a85b480a32534013810e806b01a426d857b079629a43d08b3d006a164c5ec403589b615ec1e587a314d200b40038487105a0b5c033805d101e0eac3d0813700d21a8c2d3814704fe231c17182af000a01cc2be81c900e2149c028801f019a022c02f80350d1d019e03484db101e1e84534857b079600b40038487105a0b5c3d18b3d00ce141c038c4bb02ce0442033c3ab021e1a8c2d388c700ce01c441486f50e4a021c12b81a080e301c43148923010f22dc4b584270cf501c616187b516920fe412040678dde095c0dc405180ce014436584710d9d01462b280710b7a0142038c8d304ae063a028c675027a1bd201ac21b00e100b626d87a1006a00b4028848914c5014626d806914d21e8c3d0857b006a00b402885230a0e15f40d1819d033e1dac23a81c907960eac40780fd105a004c0a0846d0ad62f742ae8ab1022a11642c283eb01ee048c04381b901ea1a3a091c213041a030c4ea40f7849e08340a34051897212fc2448126806b0ba45828220805b136c2bd83cb075629a43d0880f00d21e8c23a8051105a15ac2b68ab101ee0174087802d0b0a054428385270332048c0f1824f018e002401a80370372090411586210cca091c5b441b98d8a1c0c38983b10e0a27bc0d0c7a5048d066605181a082a312fc093c199022100b626d8523115a00b207bc4db14d22ac43d180f70a4616bc2d884bf087e057413e40f789b629a4028882d08da11d42be81c90af60f2c3d0880f00d21e8c0438781178203d60a3858b00e2086c36a875b0e420d3c07a40718de20d3c038408780d2136c23a878100d2136c3d0857b0796)) (q (ReplayFast.packedGroup 6 0x2204ec361001100960128008800b001404e4003800602720ebc69707f21a4a0e5c5cb0ded06fe2e5870c83771c342e586ee833f286c401419d8de60d4437740fb81f60aac24e416d85f2181209eca7704f604f20aac14304ee09d409e41438b6616c429a8246825b197c477800882570ed408441258c3a1c2208fc49511e21baa080c37f16321e2a07cc7530b0e2acc013872a81ef298413985b30b6210fc21e8a7081d3098c14e40bb819606ea037c06f004e16142c582f100b901be037808a80f316cc3f780791715022e47d82650e9901be506826680cb2834450402f805e201c037806500db008434f406580da01bc34f84a7005e0f242868365136610e408a82eb003e01941d3406f811601bc35285c30d21022e0368547094e00bc1e483650afe022c21c85b30b5e03a42f78153067202ea074c43914ea03e443680bb80fe0e9a045c54715c901be010811e80db00bc34d819f02a900be0a1836306ce0d94114856f069a0f1401787a10f5a15fc0e4806d0042136c26e87310d4a1a8c03782eb0116108c21d801f01ee228405d80eb0202004c187812510b215a42ed868f0f2a1a2a05dc8a1003e0d8c114856f069a15ac483812d0526216433486370d1e1834346825b047a16b40818a6d01d2046417b408b80421e841e2835b06c60d9c1d38a4f0176119423483490aa2022c2e9406f86ce006c21b834700de0e9c2348339052e1562036c02f10620f14017816d0afe1e843d6814306ce0d9409584d900da0e6c21b801f17fe14c4457406d86ce01bc1d3806d096204b4457416d8036035421d886c82570d8c0e4835b06ce0d942b7806f02da0e9c175832b179211a414a839d041e04aa0b6c36306b60d9c114856f086e007c07b812b8d261a9435185bb0e561a0c35c86e7077626f207bc12b04be0854568820c805f1e840e58437087600bc1e2814306b60d8c1b38365015603dc01086a5139a300c138819c81ef05b426f80f7037d05b60e58437087600bc1cd836706ca08a45ff8b19117205b20e5c3c5001e27320dfc14315c901b600d81ca801f0f140a1800f0f4201b40eb827105ce06fa036c4db04520f1445c839f00da1e44034c0ad02a60cbc03441d789b60f1410e81b3815a036e05e886c815719b434581d70d21003e1e2836503660e9c03680ab015a00840a1835b078a15fc2bd836503660e9c03680ab015a137435281c906c608a42b580db001e040440c819d847216f435140db81b611942348349084102b6436819d01b502ae1e28143015a118423283470156167c57240ad878a15ec0a1835b06c602b406d8469068e0c7426f80f7084102b620d80ad08d20d1c57242398dde19d41dd825683670bac195801b00e1050e1b28143036608e41e28439022a16bc1468aa3067206fa146c439158a2a1418389dc837f0e9c0df857e84cb16443974239847216ca12bc6ef0cea1aac3dc86f2847308e40a18397139904b6114812d15c108e61b383650b66112c224802f1805086e2998535003d06ce0d9821a83970b9c03783a683671fc4551814302db07c43e5414386ce26fc3ed83c508722a74527826481ef15ac1ad83650b36167420c88b3028a253a03bc07701ed029e3d4869280cf108c406405582ea1932025c697084e1a92010c7a90d2620c40108a0d00aa2ac402540558042022402a85b30efe2cba02ac0210112091a025c7cd00ce029c0a184db098605b411c88a1084616bc406850710b2099c34a8ad30d350086558816d0d32029c0a184db0d361a5c033802100962524352858d058611bc345866d077600fc1bb86210c262834145404b814e1a5c3528a0d0286136c010806702da1a5421389250d360eb41b782f90c5217dc14686b30dc2015437a4021814e08e434b80210d4a109c34a40218286136c34d869102da029c34b82390d321a3434581cb08de0b0c03381730d4a163421482570ad21934304860f141a0f140d9868f0afe0084025869d05b20bec2f24067814e019c0d742af878a1eb2151c72706a21c220d7c69700d70d443494067835e249c0a184db05460f0c3e7818b03aa01ac03342a787961f3a151c0a7054d06be1a680a70faa06bc15182a785361a52151c3cf02da20242bf823908461e3c3be807d07060e1420e8982835f050c26d816d014e0a6c34a81af07862c4c2bf429b86a61a5a149c85904ce185a11cc16d0d32050c26d869b0d220a6c345846f0d1a0a4c3e686a502e6029c0a184c304ae17b402b86970b1a0f14506857f0d1e012c34e851104722a3c335834d0c7e211c1d2429b8d220a4c34686030cd611bc3e680a70d2e1a9412b858d0b5a144434e83c5009615fa149c7a90286136c0b686930d321a6c34a828d92321772053c14309b6029a04fc353013d0a1e4d9828701122cba145c68f02ea1a2a143cb330503091c2d9427f8b62032c2d7426f84da0a7a133c6df0dca1654394423984b62eca0eec719084e1c9a0d2c98d0e49050e2cd859d016615ec20c8015028611642ae416d89ba06942be859b0b3a02cc0a18293002a0c740b641a589ba15742bd84590b3506764368011015a2a520aac69f078a1eac0ce86a30b760554352419d8d3e067435285c310621a420cec3c50f56055634c8855126a1a72079c26703ba1a440cc890b0392055435285b90b7e1a8c34f826f02fe08e40d2881b1086) (q (ReplayFast.packedGroup 6 0xee13980f7159a16c43ed81e7087e091c21e815b045d00ce15c82830a521e12011c85f03b5002e01d8ab10046002c42f803b005a22ba011c00b007600cc01183c5148e136423e81e103d601cc18380828077002c011803b04f209ec12380e6807700ec01988a10016217c011824f0b4e0f141e58051016e11b403b868d114201bc05540778016217c03785a7078a0f2c02883d10756009c33d86770cfa092403b82990d060fe40108686816f00ec005885f00de00cc3478023049e169c1e283cb00a20f4405b852309b620f425d81c902060494338867d02de08f2092c68d0046002c01d80331142217c037824f0b4e0f141e58051015502de01d80331142002c42f806f0046093c2d383c50796014434f80770d1a02ae05581cd0d1502ae34a869d145a11c434c40778016217c1e88b5a8077002c01183c507a2291c0f8847d09b209ac099400d88de0b0c3dd805480170f1434a8023001609e4123800d0b5e141c010813d00de00cc2d383c50796014455882df007600f403b403b804e0f2c019868f001604f4037802304f2091c00685af0a0e008455882df007609a41e880ab0cfe1bdc35a81750432229a03bc28b15a500ee384870516f21ab40ba8146801b008c005827904f6007c123813d04d200cc1e283cb07a21dfc34785a700a2009c46b86a3001a1aec03b85c90e561a0c01d874880ef19d4379803b0df1003631e885d0b921a7a005c3c507960f4400586290d1a169c028866d13821a6a005c00b078a00cc34780230b4e0f2c02883d1001a1b1433886cd016e1b3c23f814114f21b0c123880d0da2172403b86d4816f009c36480fd0076228455886d4801b1a6c019868f0b4e0f141e58051001a05ec0378617007b11dc34e400d85b60f142d383cb00a20f4400688b70cd9003601983d102821a3c31886090cda0bfc348400b878a00cc34785a7079601441e8802700161ccc365867d05b605ec45b86290c620a4c30482ff02821bd2005c3c500660f2c1e883ab004e0034010803d00161ed405b86c50d921b5416181a0816f0eac1e283cb07a200cc347800d007a002c23785a700a2009c0bd81d103f20a4a005c0210a8e169c02886190c5218f40b68423101a075c0b6846f05b613241c9814d0f4e02dc2f582f50bbe2cfc16d88b7001500f6010868f0b4e014401387270e121b340928595058605ec14c803d10b218a40fcc80d084605b2006c00d0d3500f638487b516920fdc2cd8124801b009c1e283d10796169c02880330d1e00f41d584c908de07ec0b6842303f205ec11f86170cb616542d787050a0e003211fc0330d1e009c1d583c507960f442d38051007a13240fd816d084618f41ee85070b5d07e636282c305b608fc30c863d03f108fe16187b509fa2d2448c86d483f711bc1e583ab0c5a186c32081d10d8a0b0c16d81f98a920f720e8c6310c1218a4019868f0b4e0f141e5805107a2009c0bd8617052616540a0867b05fe1bca01ecaad0e821b4401e846f02f626120bec03f0cfd00ce0198a0d0d4500ce011827704ea007c12385af0a52055413980790b4e0f141e5805107a200cc321862f007a2ba401e82b7158500f60fd871c8067008c13b8275003e091c2d785290d3e0f140aa8ae900f20f14011826304ee09d400f82470b5e14a40aa885d07960f442d38051049e09cc28384f70e7e1a040eb86cf099a18c40e888050c1215945db4023878a0f2c1e883ab004e050c15e802300f216c415c85b30a0e14fc2118247087a11340ad822f173a00f43e08181173e085410680a5000a000c019857108da0b7c2708a6a807b169c02885b3084605b43168641007a166c5e8403d8b4e01440b686290f6a18bc5ce802714d605f40fc803d07ae0fe411f83950e5108be0c3822f158d038e099801d0032038a099c92f00f5008e099802302860b4627b869c856f13dc0ebc68113821b3a099c0230a8e1a3c15e81430b4e0f141e580510756009c0428133056e2f443a6872f0c7a190c07e82db0c5e05d40bd83930d7a291436a417d8d6e11dc5014133810a0adc3a240e38106038a011c68f004604cc04287408267050c3a48477057a0f4434180270e560f2c38685a7078a01441d5813301fa00ec0ba875315621ae2099c4a70c5218f417c84230b6a141c16f880480770fe401d402382861a7401187d70d35008e15e814300de0f141e583d1094e11dc01182d080771ed407e817d09f600ea011c0210d1e0af41e885a7078a0f2c02883ab004e04cc01086a30d2619b40eb8023161223da011c68b0afa28ec4cc817f0fba13740114133839207840f282570d161a8c14586970d2604cc33642d188ee169c02882d10c9a18bc34682d3938219b2168c68f058305ec34642bd878a1a5215cc8ad05010ade58d85b2810b2bac140407980f20214123429d887629ba0a6c4af029a12aa14bc24715990a361a983b30ec10a0e45682470b5d09be06c828284cf076c35140f58a4603d2060c2670182000a133c02b0182001206ac0d504dd09961e5879884bf23cc0044239896a157a114c2d1048e1fbc59785b28443099c013858a827b04f453b828080e70644039421d809215c207dc04901f505b61c5816c823b11dc08e4107898a041a04ec187044101261af809c80130124004409381260022022c0450011010e0218008806700cc00440298052) (ReplayFast.packedGroup 6 0xe623787168047009c0008175004600e429180730e8602ec4f080270e5a14a41a8870f0f8a019c3ed4073807214a4295801f0a46008c013800102ea171c06e806704da1bdc04189e10f8a01ca06ec0390a560a02039c07306a61bc205dc0bb0e59020e37b819d13c101ce39685c70de500e601180010b1205d40fa88a301062a7401380730b8e1bcc378835313c2185c37b84710fae00e437a4073804e1cb438f835313c2185c3a184710fae1ce401cc5af024e032c3f6810a8047009c000821f02ea008c047851d114600e4396871f0dfa0d4c04180010c1616240ba86d30c2e094423680728073147445185890c16009c2e386f30de20d4c30b846d007213b2047c2350e95008e01181db006f147454e4023800217dc10f8193004603ac44880dd032606643a54023847616cc49f85a70bee162410f8175087210f4123852b0a1605a4227845308ae0a842aa81c90986065c01b808f09460e242368022811f009c000860b0b12087c0ba82bb0c3e023c3a587290e361cfc1a983b30a79037623f851d0c2213b205dc71f0e860d4c4f0408f89de00e608c886703ed00be0b180ba8047014430b4001805e2b042de8691004609941e585f7043e05d44c7891f01c6065c01b89810bee087c0ba80e3032e1e5430585890d1a19b434d86971176096c01c81e305ee04e406e808f000217c428180f081c71a340e6866c80d7136423e87af0f42038a011c1650046014c07f84fd0bee01ac2be84db0d3d03fe0b2802300a617dc0358a470d3101ae0e481ef0241008e2de80ff00d6067437986ef0046040c084847d0de901ae2fb89c300d60724090c21f02ea065c49b869280d703fc34b8a470d3213f441e870d00d6040a07fc69701fe16f42fb817502421bbc3838709085a13744a986c512561e8433b810f039a03f43ca870b01d6092a090c3510b762184236869f02130d441fc8699043e17dc3da84dd093a127c15d80eb06e622441d581c90b0103fe07f87090e4e0a8c081c4f90a06141430585f70b12087c0ba886102ee11cc247808f0242066c2e740ff8b1205d423781af0c2d03de2008097086a20da077c0450709001e003848d013d021e0d28427010d03b6398805d023d039e50d857081b70b240cf407d80fa075206bc045070502de0618002815b0604481812c813f13b42788335061d0236138820c80ff25ac614862880ef1e8c339407186a607340b98a2c80df01bc31c83ef07e60ccc00f406f812e1dda034cb5f0047165c011403d85b60ed4486403b86b60f1454883a508762aec1f682cf070900be00586a48047002c572400f815e0842005c00b0046276c2bf800f101600f401787c300fe00ea01ec03d00de008c00789250016276c34f880b0af61eac34a806900e21a6c45084c30b4e142423b80770f52027a03bc05115a501c60118a0d00d2002c4ed869f0f562cc40118a0d00d2002c4ed800f0d3e202c593802300d21a540078925001600f403789db0d3e15ec26180270d2e1a3416d8353096501a634e803d8046003c492800b0afe07bc4ed8155028611fc0938a79011900ee21c83a101fe21b2007c00f0076050400580230afe1eac4ed85af0b6617bc14781528077002c011800f0f5a050441887ab13b6108c21c8b9f05a21a7a007c0230016276c0078155028604f423f830714f2091c0d9400f8046002c3d589db007a10e401d800f016e14fc034400f8872008c005857f13b60784007829d152202b419580708077002c01d8ac4807b00f403b409f89ee1a8a01ec03d00de008c005857f13b6009c34f86950d2e1a7433689ab05b60d4c321862f116e1a340f0803b0516002c2bd84c30106141c0a3403d807a01de00580230f561a6a011c023001601dc29185390a6e0214046c247003e006e00d80da80ef008c005857b00ee16cc0b0808d0a52152c4b9801e811b002c0d44077801615ec01182470a56137a033c1611201015621c852b0a52152c00f89a108d1008e4518023001601543e7868c80470154005857f039215ec3e7880b0fd602ac3478699004e01dc033885f005a02dc21180230de619d437886f9076a027a011c6990156002c02a87eb101615ec2bf8027039201dc033885f005a25fc02a880b00460234055868f00161f3c3f586990af615fc01381c900ee019c01680b708462ac40958686811b009c08787a90e420d4c3974023801602ac02a87eb10161a642bd857f004e072403b802300cf1a3c0bd802709be1c9c38c86f70cfe0d4c17f83b50c020424033829280ef1a3c0bd84a708de137c348802104a21a8c32d86970cda1a541a98a2c80ab01dc02a869a80e72bcc17b4055801615ec041807701561a3c34c8027011a270c26f802100e6050c0ae806f0d162cf45c8846f0536015431782d2811b023434540b78b6a0c1c0d9408d8d32002c2bf81c90af6020c05b80770156009c26f81f10042035c0468439101a099a06bc02701561a5c005857f069a0d441a9869508721f0c1d08aaf00fa1fe41c28692811b11bc26f80210d46196c261868f0d2a18dc30a86170c26183432086010bea0b6c56985030d2e1e54346814d01da03bc348825104aa2ee4046808f0b9a0afc19282a4816f02ac04188a0815716c42d78275048d020e1ec827f1526007a03bc69910be002c34e8799126901ce135826d003e091c005834701ad)))) (q (q (ReplayFast.packedGroup 6 0x94014c3cb0271003e00388710052003c47780250429003e0158029000e21c4024856d0302286c27982a907020f3c5288957001d00ae0148007009e21c43fd84ed143a08cc573856d091600940f94029805600a4027c31909dd00a6003802b140200a457387fa805721c4024838701b60ab2014c871009200a4073875f00e500a60038015063621c402e848b08fe0112003c05d0056001c0058122800f00ac02e80070412081c47780290092248401280c3013a13bc187861f06320e1a015c007040e00a410e846d11de24840248803012600ac012820903fe017434687d510e6098c5f98061140e0ab409584ef009e0e1a030c7d50e621a9434b824f0a0e2c6428f878f010e2b8c54685ad06a60182014c007040e23bc1048633091a0d7404f80b6800f01ac0148633091a04c40238007111e21c453c822b062a2c6400f80bd0175011e09880e88053107c35180290181011602483cb139a018c4be80ee80530114014828910e9011643988ef09160c2410284f080530174346826300d61f541308873009200a450d819f01ce084c2368485025213a427280451762247c0718074808b1cc434b824f008e2fd4022801500e20cb455b832106fa2daa038c78f01122a3405a807115c502261a2833c80530604477808904462fcc0f6802904bd0226035805d011215ac024812503da28740568b19013a02f4074888f062a02ee1e5846281130604477805d0c660e3c43f825f1762031c044809d09de04a40fe80ce813b086c4ea408989d2090450e8319062e0e1a035c05d004e0d7407b863301120a14035815904822874182876281130d7443985a30616102456a83f515ce04a458c82130ada239a035c35d0c66017420083f3061a018c1e589cc80c701241e780d680bb01b402e898f0181017603586a300161a942de805d01120434081806b0d46003437781e501761f8404e8313091627c402e8089021a040c03586a3001a1bbc0f287e1013a0c4c0c3848b0ae20ad403180fa813b01ac351800d0dde07943f080bb00ba0224086810300161a942d0809d022620f4216410d80d61a8c005810e811301ac351800d021a09cc08d870d0fae022208dc00d1185043603586a3021a043e352800d0b7a0abc377410d8d4a01ac351800d0e16017434b810f0e0616f42dd86ef0e1a1ebc3d684c309b60eac08e8708820721e44b140fb962a13aa076c17f038a29544f140e58cae17fc32c8173039e185c02b87fe81a30344467891081a326ec06840c591920dfc06280a5000502360c3808d0286085206cc50b08ae094a025c04b0aed02661a38349003e08dc5c6826b02d23042040c0a3093501fe54e8a09137e026203dc0d9079a21ba03bc049024101ae2cb806c807f0034036402d8b2218dc08d400d801a076c00586a50b2e00b41e289db110900b600586a50b7a1a44006800b0d4a0dbc03580530d2e00b44ed8a5d12a60eac1e8869502be109c0b686290f6a276401f807702fa1ad201fc6b7007e1a0203bc0fd02061a32016c00b16ad003600586a50b2e003403b802d14ba2212016c077101601ec50c800d00161a942de802d06de055434b83f90b2e19cc49186f70952109c16d82bb00fd01ee03b800d00161a941e289b113b619ca03bc00d00161a942dd807709ba1a7a03bc00d06de232a016c36f001a055400586a50b7a165c26c8a470f5607241d583d1078a00b4035825709b211fc0f8807b030e200c08680fa805b002c352802d00ed003600586a50b2e0034040802d1109020634c80c10f46137c1b780530d2e0fe44d8815f00161fac1d581eb10161a941618b490c42189c04085a90d29020634b800b0d4a1c640ee89ef02da015c099817f0f35003600586a50b7a00344e18690801b1a2c00586a50b2e2214072836f00a61a5c34d83f90b7a03b434c866d058611bc1b780530d2e0d4401f83bb001a1a4414c868f02e205cc040868c81cb20f400586a50b2e2214060851b090a136c0f2818f01ca13b2060c00b0be502060f2825d0102070c0e0822701820dfc04e811282af22b4454889c80d3165c034408981122b320aac05308fa017411c8b99052101b60aa800b0d4a170c03686a282ab1a4441886a282a7214c3d8414f8c820532072c15701c9053616b87f2828f060c5214143814a030209dc6590cae078c2ff84d2827315ac1c140ab81561cc2099c1e1005a0a9c374412b802605ac0948007173502060f287e104ba020424d4017802e0622064ca150256227a044c27301122b7406480c5038d04b60c089b8823b0b6c08e412b83a6075201dc31f130600ea092c18102620872090c00907050466251896f0949042648b86a08097195c313865d0c8206c41c9403980721c6201ec69500961a2c33688e310b600f2081c1730d15021e0438ae281ff135434c40e9911e0c6400340e3956e25da04fc011013d034645480e28087009c0f4822303021f1c13180e911be034400280030086069a078c14f027503a611180e881c72e3400f40df8d1e196c2ca872e81bb0ecc1dc87028177061c56d408383be037c40e826f048d020646f80c080e70f2c1c2402382fe288a000c0230d4a00042a640238002165c0118b5f0002008c039875109ee000403981410e9501ce0418073153a26fc52b4073804601cc0404083804601cc2cb8607181901ce01184f70d3d) (q (ReplayFast.packedGroup 6 0x2ac43d481d9002e0a1c1148029003615dc01cc09f0061006e0388ab10d16005c09e8a0d0d1e05d41148859050e088402287a90cb2185c1a88b60802f005c1d5801b00e2283401c84390fb60454093804181122a1403e403980e6005a01ac9b300e100c601881bb075e172c38e401780362ac403881d9008a169c3d48017003e00a42bb86590cba190450688a1011e00e43ed88a3013a141c01a8617069a0d440d18707029a1c2201ac09b08de00d43a04039805215dc32c86570c4e17fc028808b0cae189c32c8617007200d43658733030a109409d403588de072a00bc01b156201c434581d9008a1ea442c807908721f6c451824f0a0e005c450822100820d4401a404190b21b143838709098e2c0432e814f0125005e03880790fb6093c451843900362164558868b03b201143d481570f0a00a419183390aee196432e86570f6a19042ff809306a2010404686170b221d2436787350e7e06d4083801700ae01641d383c70d01024e38586c50b22039203cc01b10b22ac403881d90b4e1ea40288a0d1142088401ac6170cb22b5c2bb401b80e2021403c80350756024c08a8b3b003609f2049c03501260ebc34a409380e21ea43778073167606fa039c7a901b900d6038885f00f208843478ab11142021434581d9008a029c1a88073022a2cec13e8827003615dc1e386590bee185c01a821901a608c447c407380e20114053835110be01e4110868f15622284042830703b201cc29187bf04fe108c3f680ff0aee196432b86170c4e250c43d8b9680e701141a8868b03b2024c37c86f50df611c426880730f39024e0ec809b0d1601141a885cb0442025c04986590bea15dc24985e0813f01c43d4876f00b9026e37a85cb0e6d025e3a486d108e22bfa007c327001d02562cd859d016611fc27684eb027e1de400a404186a20fec0204071812a009a02fc4f100e2051402f40958d4a1704348408b8dce1c743a086d10116165421281e309a5024e373809b0e9102461ad83c108720222047c5950d1d02360b98b428117300437340898a020e8a043c6d500321baa03ec3a705620baa03dc0b309ae24fc0bc881080c705a40ad85588027167443b8145002611f403182cd0556226203bc3f706e501d60ba842a80e70544482400387aa000a002c3d5000901c61ea830e8037032c00d406f83d201ea036c523021500c6018804a80d703cc01340678332009a000c0010211018e000811880c30004047405d800206e2029c00116bd013e00081488097000437e404780021d2a01fc0010da500f600087568077000438f403780021c3a015c0010e8500a6000875c804f00043504021800202443a1401f80021a8401b81370d22171c351401d87660b6c0254019852e006400e8273030e009c4f58ac702b60232008c00113110036006808b004e1612006c001001a1a5c2c3873100221d5c28e80f90436172c4df86fe8023003405580de801f14642ea8644801b009c08f800f00222484098848d09da003c013811f0022248450d8097012a003444783e9091a220c4f28015003e0b2c4834011801e0034101400f804e047c0078567001e0da418682c707e5003e013811f1436003c10981ed0252284c163806e801f0004013811f001e220457383050f16100c2d5400f8002009c08f8a1b001e0c2c273821510e62202007c027023e003c1fa888f1425003e013811f1436003c08082c70b55003e094899b02c213c42b58b1c801b009c08f83e1001e248424584eb004e047c007892109160f8404b81ad004e047c007892109160f8404a83390019003e1f08027111e047a006c647063e2f9c00a400b8ad6019c1d482b3096e0baa003c17b133e2112000c04f005201b4000800d00161a9421680010042003c3514001800e0994000400780162d5c03640018002054c0294001807a0044036800b0d4a0f1402780070d1e1f4448f87c9131e00ac0e4818b0d1a2284209803b0592075412d8bed00ae06d42dd860100021ae201ec03f009e001c347800b0d4a011c356803d0d69011e00586a500da00fc34b804f000e1a3c00086290d2a0d4c21380470e12247c4c7867f076a05b2023c69700161a9434a80070d1e01b40008629009e292402389c311e9011e00586a5000e1a3c027803d923e263c346825b00790116013869680570f0c1ad8383142a01f4064400780da001c0ed806d00221ec42cb800b16e900a6036800d15ea1a4a012c0e1022d0046036800f801a1a4a003c06d001a1a4c003800f00920dfc1ae88c9014a000c05c8047018a0802007c00f000e017431980110056286c0cf80e7004a13941068029156e089418d8044805318cc0158011004a00a4073402b8022001c477848b041613c4154802b14022552015c01111de082c24584f1055206041e5806307090046003800f00c223bc008806b00e60b14015801480d7001c0078061002223bc0c0806394a2247c027c0c100d90046003800f0022018c05780b101520844097804f06fa01ac00f8b21017e1ec2035c33b065e118a031c3cb0379018650d886301cd00ae2b68a1b05522f9a007c00f0056286c2b6887102520124275875f06060054027c3cb0cc500ae0038871009223bc10e88030056083c03083cb00ee0e04517841f049a013c5a74061801e04a455b404f852a15fa015c00f02522adc438821d11de) (ReplayFast.packedGroup 5 0x1c02381670582002c360400f82f60edc02d85770cb2197432b803f0c8217fc313835706aa1dcc0db814b04b204142f482dd09562434289800e800300040288021000200ec00881410002012a010c01b0002091200ec2630fb500060338001004d006623e801789ae0062000c017000100662918018802f005c291801d08fa135c00cc085005e16ba000c02b002e1a2c00f8045000200d401e802900b200da005c4cf0015000600b8033003200ac00b8057003e011445085c70002018402c86f0803300ac00b80570d16007c02280190b8e000403086f10db2133c23b8175004100ae00b84390f7e005c3458041003e00f4022803708ee017c01c83510056014a020c01708721efc00b815700ae1a2c022804100be01742e386ef0db226f433a405f8122005a020c01702ae015c21c876f078e2abc3ed81150081016623b84cf0041015e577801680ab133c34d4053899e0ee42bb401d8062009a005c00b00390086005828c8003000401040518002014a025c001140d011e0058612807f002c30b403d80021d3201dc001007900e60008710806f00043a2403580021c82018c01b005b00b41224029800205d4014402d8026007c0ed801a8057002c000874d0cb2195c30b8b09005305cc043401b80021a8a00bc02700270004610400d8b721a92005c0010019001e1a885e6800320c4013801700e200042ce859b00360eac3d488b3006a051406e84390fb6228c0058055093d0006013800100361ea401c4001802e2ac403880450b3a2834121802d006200fc0258a0d0d1e0944009802b00e21ea401b8ab10002006c3458045008e11dc01480068063283400b8ab100e201142ce8243005a2834009807100361ea401880298fb6228c09385ee80272ac400980168037009c348802900360a1c038401b8d1a00a401d80a70036005c038859b07ee167410b801f15621a2c0ec804500a219642bb84c30d3a0d442c88477053215a415d85db0eb21292028c03b014e01c40228351002e166c1fb859d042e2ac434585f710d203ac506808f019900ee5588064803701c40228351002e00a42ce859b07ee007c00d8ab10d1607643d4873f0d9a16440b988b3028a033432c85770986127c2528481105d00a600d8ab100e21a2c0ec8017008a1ea401d86ef0dee1bec1a88a0d0b3a132c04786d9042e15dc0ba86590c2e03f43da85f7032a1be407580288077172c34f402d88fe02542cd88770a6604fc02f40299282166c15d80768037005c23e859d003601ec2cd401b80e2005c5068ab10452004e3d48012802f005c01340078432164401f817306a200ec0038075071a0dc4016401780e2))) (q (ReplayFast.packedGroup 4 0x74003804f0b6a15dc21186570c4e05b434a40058022004a001c0310016004c131803f003e03c401d8017008a035414f80a100060014024800900722adc4fe8014803f002c0098263007e00ec00b8031001e008400f8029014600f40158039116a009406c85b48053004c00f800b04c600fc01d8045006200a405080b9000600140208063026a002401c4029802e008414f825302d62344012802b005e1fd2000c1c9001e00dc0058021002e00a4485803514422fd400040238016005c0078081004500462e2801f0d3d003e007801100a10006076800080830264000403f825a0002011c023000100f60a3800080771f1c00040098012000201cc31b000100de3c48000806b08b4000402f809a0002015c1ab000100a60d3800080430604000401784460002008c00b006601c4007c01b0002002c021800c801701ac00d800b001e11f40088071002e01a2008c00b002201fc02540118002002c00784d70322003426b847d00da0ff40c68110801f076c005800f10be012a007c01f0019002e00d82450036002c2e386908017015434d80010026007c2a380450b4e004404180210d3a11dc005866d0d1a003c34a402181a2004a008c0010026007c03780d101ba1a742bb84770022195a005c6c10dba0d4c00540118002004c041804501a2) (q (ReplayFast.packedGroup 1 0x602a8003000201fc009400180360004001c051001600cc00940018016004c0228031001e005c01d8263007e000c0008023014600f401c8005116a) (ReplayFast.packedGroup 0 0x13801b048a00b4000801900e2000400580f50019))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2438960 : (runProg 6 (evenMask 217) (s2438960,get4 s2438960 0) p2438960).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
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
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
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
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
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
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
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
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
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
  intro h20 h54 h58 h59 h64 h84 h100 h112 h122 h123 h125
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u48 := (R u112 Z2435 112)
  have u118 := (R u54 Z2753 54)
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3905 u20 20) u84 84)
  have u66 := (R (R Z3906 u20 20) u84 84)
  have u3 := (R (R Z3945 u20 20) u84 84)
  have u67 := (R (R Z3946 u20 20) u84 84)
  have u8 := (R (R Z3981 u20 20) u84 84)
  have u72 := (R (R Z3982 u20 20) u84 84)
  have u36 := (R (R (R Z4036 u20 20) u84 84) u100 100)
  have u68 := (R (R (R (R (R Z190 u66 66) u67 67) u72 72) u84 84) u100 100)
  have good : Claims4 f s2438960 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z1460,(R u112 Z2356 112),Z3574⟩,⟨Z565,Z1583,(R u121 Z2522 121),Z4027⟩,⟨(R (R Z897 u66 66) u84 84),Z1883,(R u54 Z2766 54),Z4101⟩,⟨(R u121 Z1249 121),(R Z2164 u122 122),(R (R Z3104 u122 122) u128 128),(R u121 Z1249 121)⟩⟩,⟨⟨(R u1 Z379 1),Z1494,Z2380,Z3707⟩,⟨(R u70 Z661 70),(R Z1638 u128 128),(R Z2591 u122 122),(R (R Z4045 u20 20) u84 84)⟩,⟨(R Z1027 u5 5),(R Z1952 u118 118),Z2836,Z4130⟩,⟨Z1307,(R Z2217 u123 123),(R (R (R Z3208 u118 118) u125 125) u128 128),Z1307⟩⟩,⟨⟨Z440,Z1526,Z2419,Z3789⟩,⟨(R u71 Z723 71),(R u36 Z1704 36),(R Z2646 u123 123),Z4063⟩,⟨(R u70 Z1095 70),(R (R Z2035 u8 8) u48 48),Z2856,Z4154⟩,⟨(R Z1370 u123 123),(R u112 Z2250 112),(R u64 Z3271 64),(R Z1370 u123 123)⟩⟩,⟨⟨Z503,Z1563,(R (R u112 Z2482 112) u128 128),Z3868⟩,⟨(R u65 Z824 65),Z1783,(R (R Z2697 u84 84) u100 100),Z4083⟩,⟨(R u71 Z1156 71),(R u121 Z2100 121),(R u57 Z2924 57),(R u71 Z1156 71)⟩,⟨Z1405,Z2311,Z3372,Z1405⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z1468,Z2360,Z3579⟩,⟨(R Z579 u68 68),Z1614,(R u121 Z2529 121),Z4031⟩,⟨Z935,Z1890,Z2807,Z4117⟩,⟨(R u121 Z1257 121),(R Z2169 u122 122),(R u57 Z3112 57),(R u121 Z1257 121)⟩⟩,⟨⟨(R u65 Z403 65),Z1511,Z2396,Z3718⟩,⟨(R u70 Z670 70),(R u65 Z1673 65),Z2607,Z4049⟩,⟨Z1039,(R u71 Z1988 71),Z2840,Z4135⟩,⟨(R Z1319 u122 122),(R Z2222 u123 123),(R u64 Z3219 64),(R Z1319 u122 122)⟩⟩,⟨⟨Z457,Z1531,Z2425,Z3833⟩,⟨(R u71 Z730 71),Z1727,(R u36 Z2650 36),Z4068⟩,⟨(R u7 Z1124 7),(R u112 Z2051 112),(R u54 Z2862 54),Z4158⟩,⟨Z1375,Z2259,(R u64 Z3279 64),Z1375⟩⟩,⟨⟨Z513,Z1567,(R (R u112 Z2486 112) u128 128),Z3882⟩,⟨Z840,(R (R Z1794 u67 67) u100 100),Z2745,Z4087⟩,⟨Z1198,(R u121 Z2107 121),(R (R (R u57 Z2929 57) u58 58) u59 59),Z1198⟩,⟨Z1413,Z2320,Z3384,Z1413⟩⟩⟩,⟨⟨⟨(R u70 Z278 70),(R Z1478 u125 125),Z2365,Z3613⟩,⟨Z610,Z1621,Z2551,(R (R Z4035 u20 20) u84 84)⟩,⟨(R (R Z945 u67 67) u84 84),(R Z1901 u69 69),Z2817,Z4121⟩,⟨Z1263,(R Z2193 u59 59),(R u57 Z3122 57),Z1263⟩⟩,⟨⟨(R u65 Z411 65),Z1516,(R u112 Z2410 112),Z3724⟩,⟨(R u70 Z677 70),(R u65 Z1681 65),Z2626,Z4054⟩,⟨Z1048,(R u71 Z1997 71),Z2845,Z4139⟩,⟨Z1336,Z2227,(R (R (R Z3259 u123 123) u125 125) u128 128),Z1336⟩⟩,⟨⟨(R Z469 u66 66),Z1535,(R u112 Z2465 112),Z3840⟩,⟨Z771,(R (R Z1743 u66 66) u100 100),Z2658,Z4073⟩,⟨(R u71 Z1142 71),(R u57 Z2070 57),Z2904,Z4162⟩,⟨Z1381,(R u112 Z2268 112),Z3319,Z1381⟩⟩,⟨⟨(R Z522 u67 67),Z1572,(R u57 Z2493 57),Z4017⟩,⟨(R (R Z868 u2 2) u20 20),(R u36 Z1803 36),(R (R Z2751 u118 118) u125 125),Z4092⟩,⟨Z1216,Z2130,(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125),Z1216⟩,⟨(R Z1422 u84 84),(R Z2326 u125 125),Z3488,(R Z1422 u84 84)⟩⟩⟩,⟨⟨⟨(R u71 Z311 71),Z1482,(R u112 Z2369 112),Z3653⟩,⟨Z625,Z1634,Z2571,(R (R Z4041 u20 20) u84 84)⟩,⟨Z1004,(R u70 Z1940 70),Z2830,Z4126⟩,⟨(R Z1293 u58 58),Z2201,(R u64 (R u54 Z3172 54) 64),(R Z1293 u58 58)⟩⟩,⟨⟨Z424,Z1520,(R u112 Z2414 112),Z3776⟩,⟨(R u71 Z714 71),Z1687,(R Z2641 u123 123),Z4059⟩,⟨(R u6 Z1063 6),(R u71 Z2003 71),Z2850,Z4150⟩,⟨(R Z1347 u59 59),(R u36 Z2237 36),(R u64 Z3265 64),(R Z1347 u59 59)⟩⟩,⟨⟨Z480,Z1546,(R u112 Z2472 112),Z3859⟩,⟨(R u112 Z784 112),(R u36 Z1749 36),Z2675,Z4077⟩,⟨(R u71 Z1150 71),(R u57 Z2081 57),(R (R Z2909 u118 118) u128 128),Z4166⟩,⟨Z1388,Z2299,Z3337,Z1388⟩⟩,⟨⟨Z550,Z1578,(R u57 Z2502 57),Z4022⟩,⟨Z889,Z1860,(R u54 Z2758 54),Z4097⟩,⟨(R u57 Z1226 57),(R Z2143 u58 58),Z3098,(R u57 Z1226 57)⟩,⟨Z1451,Z2335,Z3568,Z1451⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z1462,(R u112 Z2357 112),Z3575⟩,⟨Z569,Z1584,(R u121 Z2523 121),Z4028⟩,⟨Z898,Z1884,(R u54 Z2770 54),Z4113⟩,⟨(R u121 Z1251 121),(R Z2166 u122 122),(R u57 Z3106 57),(R u121 Z1251 121)⟩⟩,⟨⟨(R u65 Z396 65),Z1508,Z2382,Z3708⟩,⟨(R u70 Z664 70),(R Z1639 u128 128),(R (R Z2592 u118 118) u122 122),(R (R Z4046 u20 20) u84 84)⟩,⟨Z1032,Z1958,Z2837,Z4131⟩,⟨Z1309,(R Z2219 u123 123),(R (R (R Z3209 u118 118) u122 122) u125 125),Z1309⟩⟩,⟨⟨Z450,Z1528,Z2420,Z3791⟩,⟨(R u71 Z726 71),(R u36 Z1707 36),Z2647,Z4064⟩,⟨(R u70 Z1097 70),(R u112 Z2039 112),Z2857,Z4155⟩,⟨(R Z1371 u123 123),Z2252,(R u64 Z3273 64),(R Z1371 u123 123)⟩⟩,⟨⟨Z506,Z1564,(R u112 Z2483 112),Z3875⟩,⟨(R u65 Z826 65),Z1784,(R (R Z2698 u84 84) u100 100),Z4084⟩,⟨Z1158,(R u121 Z2102 121),(R u57 Z2926 57),Z1158⟩,⟨Z1407,Z2313,Z3373,Z1407⟩⟩⟩,⟨⟨⟨(R (R (R (R Z162 u2 2) u3 3) u8 8) u20 20),Z1471,Z2361,Z3591⟩,⟨Z580,Z1615,(R u121 Z2531 121),(R (R Z4032 u20 20) u84 84)⟩,⟨Z937,Z1892,Z2808,Z4118⟩,⟨(R u121 Z1258 121),Z2170,(R u57 Z3116 57),(R u121 Z1258 121)⟩⟩,⟨⟨(R u65 Z405 65),Z1512,Z2399,Z3719⟩,⟨(R u70 Z673 70),(R u65 Z1675 65),(R Z2615 u59 59),Z4050⟩,⟨Z1041,(R u71 Z1991 71),Z2841,Z4136⟩,⟨(R Z1320 u122 122),Z2223,(R u64 Z3221 64),(R Z1320 u122 122)⟩⟩,⟨⟨Z463,Z1532,Z2427,Z3835⟩,⟨(R u71 Z732 71),Z1736,Z2652,Z4070⟩,⟨(R u7 Z1127 7),(R (R Z2060 u72 72) u100 100),Z2891,Z4159⟩,⟨Z1376,(R u112 Z2261 112),(R u64 Z3282 64),Z1376⟩⟩,⟨⟨Z516,Z1569,(R (R u112 Z2487 112) u128 128),Z3883⟩,⟨Z845,(R (R Z1795 u67 67) u100 100),(R (R Z2747 u118 118) u125 125),Z4088⟩,⟨Z1204,(R u121 Z2109 121),(R u121 Z2942 121),Z1204⟩,⟨Z1414,(R Z2323 u125 125),Z3385,Z1414⟩⟩⟩,⟨⟨⟨(R u70 Z279 70),(R Z1479 u125 125),(R u112 Z2366 112),Z3620⟩,⟨Z612,Z1624,(R u54 Z2554 54),(R (R Z4037 u20 20) u84 84)⟩,⟨(R (R Z947 u67 67) u84 84),(R u6 Z1918 6),Z2818,Z4122⟩,⟨Z1269,(R Z2194 u59 59),(R u57 Z3123 57),Z1269⟩⟩,⟨⟨(R u65 Z412 65),Z1517,(R u112 Z2411 112),Z3737⟩,⟨(R u70 Z679 70),(R u65 Z1682 65),Z2627,Z4056⟩,⟨(R Z1051 u69 69),(R u71 Z1999 71),Z2846,Z4147⟩,⟨(R Z1344 u59 59),(R u36 Z2231 36),(R (R (R Z3260 u123 123) u125 125) u128 128),(R Z1344 u59 59)⟩⟩,⟨⟨(R Z472 u66 66),Z1538,(R u112 Z2466 112),Z3841⟩,⟨(R u112 Z772 112),(R Z1744 u66 66),(R u36 Z2659 36),Z4074⟩,⟨(R u71 Z1144 71),(R u57 Z2076 57),(R (R Z2906 u118 118) u128 128),Z4163⟩,⟨Z1382,(R Z2273 u100 100),Z3320,Z1382⟩⟩,⟨⟨(R Z524 u67 67),Z1573,(R u57 Z2496 57),Z4018⟩,⟨Z876,(R u36 Z1820 36),(R Z2752 u125 125),Z4093⟩,⟨(R u57 Z1220 57),(R Z2138 u58 58),Z3052,(R u57 Z1220 57)⟩,⟨(R Z1425 u84 84),(R Z2327 u125 125),Z3517,(R Z1425 u84 84)⟩⟩⟩,⟨⟨⟨(R u71 Z312 71),Z1485,(R u112 Z2371 112),Z3656⟩,⟨(R Z627 u69 69),(R Z1635 u128 128),Z2583,(R (R Z4042 u20 20) u84 84)⟩,⟨Z1013,(R u70 Z1944 70),Z2833,Z4127⟩,⟨(R Z1294 u58 58),Z2207,(R (R (R (R Z3205 u118 118) u122 122) u125 125) u128 128),(R Z1294 u58 58)⟩⟩,⟨⟨Z425,Z1522,(R u112 Z2415 112),Z3784⟩,⟨(R u71 Z717 71),Z1693,(R Z2642 u123 123),Z4060⟩,⟨(R u70 Z1086 70),(R u71 Z2004 71),Z2853,Z4151⟩,⟨(R Z1348 u59 59),(R u36 Z2238 36),(R u64 Z3266 64),(R Z1348 u59 59)⟩⟩,⟨⟨Z484,Z1547,(R u112 Z2474 112),Z3861⟩,⟨(R Z786 u72 72),(R u36 Z1754 36),Z2678,Z4079⟩,⟨(R u71 Z1152 71),(R u121 Z2093 121),(R Z2910 u128 128),Z4167⟩,⟨Z1391,Z2303,Z3339,Z1391⟩⟩,⟨⟨Z551,Z1579,(R u57 Z2503 57),Z4023⟩,⟨(R (R Z892 u66 66) u84 84),Z1869,(R u54 Z2762 54),Z4098⟩,⟨(R u57 Z1229 57),Z2154,(R (R (R Z3099 u122 122) u123 123) u128 128),(R u57 Z1229 57)⟩,⟨Z1453,Z2336,Z3569,Z1453⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z1465,(R u112 Z2358 112),Z3577⟩,⟨(R Z575 u68 68),Z1585,(R u121 Z2525 121),Z4029⟩,⟨Z913,Z1886,(R u54 Z2771 54),Z4114⟩,⟨(R u121 Z1252 121),(R Z2167 u122 122),(R u57 Z3110 57),(R u121 Z1252 121)⟩⟩,⟨⟨(R u65 Z399 65),Z1509,Z2393,Z3713⟩,⟨(R u70 Z667 70),Z1661,(R (R Z2593 u118 118) u122 122),(R (R Z4047 u20 20) u84 84)⟩,⟨Z1034,(R u7 Z1974 7),Z2838,Z4133⟩,⟨(R Z1317 u122 122),(R Z2220 u123 123),(R (R (R Z3210 u118 118) u122 122) u128 128),(R Z1317 u122 122)⟩⟩,⟨⟨Z451,Z1529,Z2422,Z3825⟩,⟨(R u71 Z727 71),Z1724,Z2648,Z4066⟩,⟨(R u70 Z1100 70),Z2040,Z2858,Z4156⟩,⟨(R Z1372 u123 123),(R u112 Z2255 112),(R u64 Z3275 64),(R Z1372 u123 123)⟩⟩,⟨⟨Z507,Z1565,(R (R u112 Z2484 112) u128 128),Z3880⟩,⟨(R u65 Z830 65),Z1786,Z2739,Z4085⟩,⟨Z1191,(R u121 Z2104 121),(R u57 Z2927 57),Z1191⟩,⟨Z1408,Z2315,Z3380,Z1408⟩⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R Z1476 u125 125),Z2362,Z3593⟩,⟨Z590,Z1618,(R u121 Z2532 121),(R (R Z4033 u20 20) u84 84)⟩,⟨Z939,Z1895,Z2811,Z4119⟩,⟨(R u121 Z1260 121),Z2177,(R u57 Z3117 57),(R u121 Z1260 121)⟩⟩,⟨⟨(R u65 Z408 65),Z1513,Z2401,Z3721⟩,⟨(R u70 Z674 70),(R u65 Z1676 65),(R Z2616 u59 59),Z4052⟩,⟨Z1043,(R u71 Z1993 71),Z2843,Z4137⟩,⟨(R Z1321 u122 122),(R u36 Z2225 36),(R Z3237 u59 59),(R Z1321 u122 122)⟩⟩,⟨⟨Z466,Z1533,(R u112 Z2462 112),Z3837⟩,⟨Z735,(R (R Z1741 u66 66) u100 100),(R u36 Z2653 36),Z4071⟩,⟨(R u7 Z1129 7),Z2064,Z2892,Z4160⟩,⟨Z1378,(R u112 Z2262 112),Z3317,Z1378⟩⟩,⟨⟨Z519,Z1570,Z2488,(R (R Z4015 u20 20) u84 84)⟩,⟨Z854,(R (R Z1796 u67 67) u100 100),(R (R Z2748 u118 118) u125 125),Z4089⟩,⟨(R (R Z1210 u72 72) u84 84),Z2112,(R u121 Z2943 121),(R (R Z1210 u72 72) u84 84)⟩,⟨Z1417,Z2324,Z3390,Z1417⟩⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R Z1480 u125 125),(R u112 Z2367 112),Z3627⟩,⟨Z616,Z1625,(R Z2565 u58 58),(R (R Z4038 u20 20) u84 84)⟩,⟨(R (R Z948 u67 67) u84 84),(R u70 Z1935 70),Z2823,Z4123⟩,⟨(R Z1291 u58 58),(R Z2195 u59 59),(R u57 Z3124 57),(R Z1291 u58 58)⟩⟩,⟨⟨Z417,Z1518,(R u112 Z2412 112),Z3749⟩,⟨(R u7 Z697 7),(R u65 Z1684 65),Z2630,Z4057⟩,⟨(R Z1053 u69 69),(R u71 Z2000 71),Z2847,Z4148⟩,⟨(R Z1345 u59 59),(R u36 Z2232 36),(R (R Z3262 u123 123) u128 128),(R Z1345 u59 59)⟩⟩,⟨⟨(R Z473 u66 66),Z1540,(R u112 Z2468 112),Z3854⟩,⟨(R u112 Z775 112),(R (R Z1745 u66 66) u100 100),(R u36 Z2661 36),Z4075⟩,⟨(R u71 Z1146 71),(R u57 Z2078 57),(R (R Z2907 u118 118) u128 128),Z4164⟩,⟨Z1385,Z2276,Z3328,Z1385⟩⟩,⟨⟨(R Z525 u67 67),Z1575,(R u57 Z2497 57),Z4019⟩,⟨Z878,(R u36 Z1823 36),(R u54 Z2754 54),Z4095⟩,⟨(R u57 Z1223 57),(R Z2140 u58 58),(R u64 Z3070 64),(R u57 Z1223 57)⟩,⟨Z1428,(R Z2328 u125 125),Z3563,Z1428⟩⟩⟩,⟨⟨⟨(R u71 Z313 71),Z1487,Z2372,Z3658⟩,⟨(R Z628 u69 69),(R Z1636 u128 128),(R (R Z2588 u118 118) u122 122),(R (R Z4043 u20 20) u84 84)⟩,⟨Z1019,(R u70 Z1946 70),Z2834,Z4128⟩,⟨Z1297,Z2209,(R (R (R (R Z3206 u118 118) u122 122) u125 125) u128 128),Z1297⟩⟩,⟨⟨Z434,Z1523,(R u112 Z2416 112),Z3786⟩,⟨(R u71 Z720 71),(R u36 Z1695 36),(R Z2644 u123 123),Z4061⟩,⟨(R u70 Z1089 70),Z2005,Z2854,Z4152⟩,⟨Z1351,Z2239,(R u64 Z3268 64),Z1351⟩⟩,⟨⟨Z490,Z1561,(R u112 Z2476 112),Z3862⟩,⟨(R u1 Z798 1),Z1760,Z2684,Z4080⟩,⟨(R u71 Z1153 71),(R u121 Z2096 121),(R (R Z2911 u118 118) u128 128),(R u71 Z1153 71)⟩,⟨Z1394,Z2304,Z3341,Z1394⟩⟩,⟨⟨Z556,Z1581,(R u121 Z2516 121),Z4025⟩,⟨(R (R Z894 u66 66) u84 84),Z1879,(R u54 Z2764 54),Z4099⟩,⟨(R u57 Z1234 57),Z2158,(R (R (R Z3100 u122 122) u123 123) u128 128),(R u57 Z1234 57)⟩,⟨Z1456,Z2346,Z3570,Z1456⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z1466,(R u112 Z2359 112),Z3578⟩,⟨(R Z578 u68 68),Z1586,(R u121 Z2528 121),Z4030⟩,⟨Z916,Z1889,Z2806,Z4116⟩,⟨(R u121 Z1255 121),(R Z2168 u122 122),(R u57 Z3111 57),(R u121 Z1255 121)⟩⟩,⟨⟨(R u65 Z402 65),Z1510,Z2394,Z3716⟩,⟨(R u70 Z668 70),(R u65 Z1670 65),Z2594,Z4048⟩,⟨Z1035,(R u7 Z1978 7),Z2839,Z4134⟩,⟨(R Z1318 u122 122),(R Z2221 u123 123),Z3211,(R Z1318 u122 122)⟩⟩,⟨⟨Z454,Z1530,Z2424,Z3830⟩,⟨(R u71 Z729 71),Z1725,Z2649,Z4067⟩,⟨(R Z1105 u118 118),(R u112 Z2045 112),Z2859,Z4157⟩,⟨(R Z1374 u123 123),(R u112 Z2256 112),(R u64 Z3277 64),(R Z1374 u123 123)⟩⟩,⟨⟨Z510,Z1566,(R (R u112 Z2485 112) u128 128),Z3881⟩,⟨(R u65 Z832 65),Z1789,Z2742,Z4086⟩,⟨Z1193,(R u121 Z2106 121),(R u57 Z2928 57),Z1193⟩,⟨Z1411,Z2317,Z3382,Z1411⟩⟩⟩,⟨⟨⟨(R u70 Z277 70),(R Z1477 u125 125),Z2363,Z3596⟩,⟨Z599,Z1619,(R u54 Z2548 54),(R (R Z4034 u20 20) u84 84)⟩,⟨Z942,(R Z1900 u69 69),Z2813,Z4120⟩,⟨(R u121 Z1261 121),(R Z2191 u59 59),(R u57 Z3118 57),(R u121 Z1261 121)⟩⟩,⟨⟨(R u65 Z409 65),Z1514,(R u112 Z2409 112),Z3722⟩,⟨(R u70 Z676 70),(R u65 Z1679 65),(R Z2618 u59 59),Z4053⟩,⟨Z1045,(R u71 Z1994 71),Z2844,Z4138⟩,⟨Z1330,Z2226,(R (R (R Z3258 u123 123) u125 125) u128 128),Z1330⟩⟩,⟨⟨(R Z468 u66 66),Z1534,(R u112 Z2463 112),Z3839⟩,⟨Z739,(R (R Z1742 u66 66) u100 100),(R u36 Z2655 36),Z4072⟩,⟨(R u71 Z1139 71),(R u57 Z2067 57),Z2895,Z4161⟩,⟨Z1379,Z2265,Z3318,Z1379⟩⟩,⟨⟨(R Z521 u67 67),Z1571,(R u57 Z2490 57),Z4016⟩,⟨Z863,(R (R Z1797 u67 67) u100 100),(R (R Z2750 u118 118) u125 125),Z4091⟩,⟨(R (R Z1212 u72 72) u84 84),Z2117,(R u121 Z2944 121),(R (R Z1212 u72 72) u84 84)⟩,⟨Z1420,(R Z2325 u125 125),Z3437,Z1420⟩⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z1481,(R u112 Z2368 112),Z3629⟩,⟨Z622,Z1630,Z2570,(R (R Z4039 u20 20) u84 84)⟩,⟨(R (R Z949 u67 67) u84 84),(R u70 Z1938 70),Z2824,Z4125⟩,⟨(R Z1292 u58 58),Z2197,Z3158,(R Z1292 u58 58)⟩⟩,⟨⟨Z421,Z1519,(R u112 Z2413 112),Z3763⟩,⟨(R u7 Z704 7),(R u65 Z1685 65),Z2632,Z4058⟩,⟨(R Z1056 u69 69),(R u71 Z2002 71),Z2849,Z4149⟩,⟨(R Z1346 u59 59),Z2233,(R (R Z3263 u123 123) u125 125),(R Z1346 u59 59)⟩⟩,⟨⟨Z474,Z1541,(R u112 Z2470 112),Z3858⟩,⟨(R u112 Z781 112),Z1746,Z2674,Z4076⟩,⟨(R u71 Z1148 71),(R u57 Z2080 57),(R Z2908 u118 118),Z4165⟩,⟨Z1387,Z2297,Z3331,Z1387⟩⟩,⟨⟨(R Z526 u67 67),Z1576,(R u57 Z2499 57),Z4021⟩,⟨Z880,(R u36 Z1824 36),(R u54 Z2755 54),Z4096⟩,⟨(R u57 Z1225 57),(R Z2141 u58 58),(R (R Z3076 u58 58) u59 59),(R u57 Z1225 57)⟩,⟨Z1450,Z2329,Z3564,Z1450⟩⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z1488,Z2374,Z3696⟩,⟨(R u6 Z651 6),(R Z1637 u128 128),(R (R Z2589 u118 118) u122 122),(R (R Z4044 u20 20) u84 84)⟩,⟨Z1022,(R u70 Z1949 70),Z2835,Z4129⟩,⟨Z1306,Z2211,(R (R (R Z3207 u122 122) u125 125) u128 128),Z1306⟩⟩,⟨⟨Z437,Z1525,(R u112 Z2418 112),Z3787⟩,⟨(R u71 Z721 71),(R u36 Z1696 36),(R Z2645 u123 123),Z4062⟩,⟨(R u70 Z1091 70),Z2011,Z2855,Z4153⟩,⟨Z1354,(R u36 Z2243 36),(R u64 Z3269 64),Z1354⟩⟩,⟨⟨Z493,Z1562,(R u112 Z2479 112),Z3866⟩,⟨(R u65 Z821 65),Z1763,(R (R Z2696 u84 84) u100 100),Z4081⟩,⟨(R u71 Z1155 71),(R u121 Z2098 121),(R u57 Z2923 57),(R u71 Z1155 71)⟩,⟨Z1402,Z2309,Z3353,Z1402⟩⟩,⟨⟨Z559,Z1582,(R u121 Z2519 121),Z4026⟩,⟨(R (R Z895 u66 66) u84 84),Z1880,(R u54 Z2765 54),Z4100⟩,⟨(R u121 Z1246 121),Z2161,(R (R (R Z3101 u122 122) u123 123) u128 128),(R u121 Z1246 121)⟩,⟨Z1457,(R Z2353 u48 48),Z3572,Z1457⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2438960 ok2438960)
