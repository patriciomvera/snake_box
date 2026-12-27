import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1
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
private def s2170212 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3359103) (lf 286739) (lf 286739)) (lf 10994520702001000833058) (lf 129207314784459) (lf 62129722662957)) (node (node (lf 927837191354318982) (lf 15436144742) (lf 927837191354318982) (lf 927837191354318982)) (lf 12550840499) (lf 22817710100) (lf 141303419314353)) (node (node (lf 119307817394325) (lf 126455112319016) (lf 119307817394325) (lf 119307817394325)) (lf 106115557138605) (lf 69825498701903) (lf 17249018081)) (node (node (lf 1306066984232058915) (lf 128657222615126) (lf 1306066984232058915) (lf 1306066984232058915)) (lf 117111478853827) (lf 196819494158374) (lf 3162439))) (node (node (node (lf 1122437) (lf 12885991488) (lf 1122437) (lf 1122437)) (lf 7315267629) (lf 14027432133) (lf 15906676909)) (node (node (lf 14161191059) (lf 12483436602) (lf 14161191059) (lf 14161191059)) (lf 103366241058964) (lf 9076798002144061571270) (lf 16712130775)) (node (node (lf 120409073901723) (lf 136351522422836) (lf 120409073901723) (lf 120409073901723)) (lf 106115691405487) (lf 140202699579599) (lf 3449251)) (node (node (lf 55528894308389) (lf 139653010145376) (lf 55528894308389) (lf 55528894308389)) (lf 56630687948871) (lf 9076870068535266164902) (lf 3490133))) (node (node (node (lf 7379382255801213173892) (lf 16107044869) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 3154468903) (lf 13893198023) (lf 140203907735787)) (node (node (lf 117108257235091) (lf 15436226662) (lf 117108257235091) (lf 117108257235091)) (lf 8120705077) (lf 119311307448473) (lf 1040491)) (node (node (lf 1548445) (lf 117660629778496) (lf 1548445) (lf 1548445)) (lf 106115691323553) (lf 17248821465) (lf 3260687)) (node (lf 8412526040113556504708) (lf 8486466157489704943750) (lf 136904835899561) (lf 3424613))) (node (node (node (lf 1679517) (lf 12483354682) (lf 1679517) (lf 1679517)) (lf 62125695672361) (lf 123709085556937) (lf 8855513644349823500462)) (node (node (lf 87421443301523) (lf 14630977560) (lf 87421443301523) (lf 87421443301523)) (lf 102816351084699) (lf 122610245066907) (lf 141304358756543)) (node (node (lf 1318945) (lf 131954818023496) (lf 1318945) (lf 1318945)) (lf 13624713411) (lf 195720318328868) (lf 3178801)) (node (lf 1384489) (lf 128107132035269) (lf 131407411962027) (lf 3441009)))) (node (node (node (node (lf 1597573) (lf 3506559) (lf 1597573) (lf 1597573)) (lf 129204227498147) (lf 129207314768067) (lf 132507057873069)) (node (node (lf 401425) (lf 16107233392) (lf 401425) (lf 401425)) (lf 12550824083) (lf 14564368581) (lf 9445818464107209818288)) (node (node (lf 7969714099905612644488) (lf 139649252048936) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 12953559197) (lf 123710025195727) (lf 141303956250849)) (node (node (lf 15235063971) (lf 15034171488) (lf 15235063971) (lf 15235063971)) (lf 125908377215173) (lf 131407277777095) (lf 3424585))) (node (node (node (lf 73735) (lf 14228168788) (lf 73735) (lf 73735)) (lf 12684992683) (lf 15906480325) (lf 69826572574827)) (node (node (lf 14161240211) (lf 13422960712) (lf 14161240211) (lf 14161240211)) (lf 532533) (lf 9076798002144061472918) (lf 1144050661371723990)) (node (node (lf 981886983952629915) (lf 116560715481146) (lf 981886983952629915) (lf 981886983952629915)) (lf 140200686117023) (lf 9371954918371161194654) (lf 3383707)) (node (node (lf 99517145063587) (lf 136354743648356) (lf 99517145063587) (lf 99517145063587)) (lf 118210990497987) (lf 128108608659657) (lf 3424599))) (node (node (node (lf 630801) (lf 17046683653) (lf 630801) (lf 630801)) (lf 11879702695) (lf 16040714439) (lf 132507192058031)) (node (node (lf 117108525703317) (lf 16107315312) (lf 117108525703317) (lf 117108525703317)) (lf 4362412057) (lf 136904298930329) (lf 2105581)) (node (node (lf 86441664369572614550798358) (lf 126456722931776) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 141300197728417) (lf 15772459235) (lf 3195157)) (node (lf 6912548903) (lf 12101424440460528091144) (lf 132506789159081) (lf 3408231))) (node (node (node (lf 385041) (lf 13422878792) (lf 385041) (lf 385041)) (lf 97318524526761) (lf 8855446076609772716176) (lf 1974385)) (node (node (lf 711652314142883974) (lf 131951596797976) (lf 711652314142883974) (lf 711652314142883974)) (lf 846779546229620890) (lf 1794253) (lf 1153061708850118846)) (node (node (lf 53330676293661) (lf 14631469140) (lf 53330676293661) (lf 53330676293661)) (lf 14161600707) (lf 128108474425541) (lf 3391797)) (node (lf 128104984289447) (lf 119311039013001) (lf 1071986469458690218) (lf 3252619)))) (node (node (node (node (lf 1335443) (lf 1187973) (lf 1335443) (lf 1335443)) (lf 129205167055019) (lf 5436448843) (lf 15906726093)) (node (node (lf 1450129) (lf 17046757502) (lf 1450129) (lf 1450129)) (lf 103915996995749) (lf 1761367) (lf 2023635)) (node (node (lf 972865490711117960) (lf 116560312827956) (lf 972865490711117960) (lf 972865490711117960)) (lf 1564735) (lf 140202833862871) (lf 3162371)) (node (node (lf 12013887651) (lf 16107913328) (lf 12013887651) (lf 12013887651)) (lf 8412670172896167501956) (lf 127008828350631) (lf 3195211))) (node (node (node (lf 1122439) (lf 1785989) (lf 1122439) (lf 1122439)) (lf 15906250925) (lf 5302214727) (lf 69826572574799)) (node (node (lf 46731190509587) (lf 14362484822) (lf 46731190509587) (lf 46731190509587)) (lf 532521) (lf 123709622509769) (lf 136905775456473)) (node (node (lf 10805813403) (lf 125356808634426) (lf 10805813403) (lf 10805813403)) (lf 1144019871287591070) (lf 1843297) (lf 3195149)) (node (node (lf 125906229436579) (lf 136354877866086) (lf 125906229436579) (lf 125906229436579)) (lf 127008023060679) (lf 132506789404841) (lf 3318163))) (node (node (node (lf 9887797121271134814212) (lf 1187975) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 12819226795) (lf 62128917192783) (lf 131407411994831)) (node (node (lf 7822122132367603810436) (lf 17046839422) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 1531963) (lf 9150593986187843240088) (lf 17181802684)) (node (node (lf 14966595743) (lf 139650862661696) (lf 14966595743) (lf 14966595743)) (lf 1153027620231151776) (lf 15504007363) (lf 3178789)) (node (lf 96218610196643) (lf 119310502125765) (lf 8855486620552901755048) (lf 3539303))) (node (node (node (lf 1433745) (lf 14362402902) (lf 1433745) (lf 1433745)) (lf 132503030849705) (lf 14295916691) (lf 1657386792527724592)) (node (node (lf 1253401) (lf 102265856147496) (lf 1253401) (lf 1253401)) (lf 106115557187757) (lf 1843357) (lf 17249067257)) (node (node (lf 106113677893785) (lf 128657088397396) (lf 106113677893785) (lf 106113677893785)) (lf 8338874188302428700867) (lf 1062977070778040516) (lf 3309885)) (node (lf 128104447385737) (lf 8560226109437932765320) (lf 1071985919098699946) (lf 3449251)))) (node (node (node (node (lf 73733) (lf 12080685108) (lf 73733) (lf 73733)) (lf 1053944579064430763) (lf 14027432139) (lf 132507057823917)) (node (node (lf 1234000593027235859) (lf 11275477032) (lf 1234000593027235859) (lf 1234000593027235859)) (lf 103366241173668) (lf 122610110881991) (lf 1728691)) (node (node (lf 120407194837147) (lf 125356405981236) (lf 120407194837147) (lf 120407194837147)) (lf 69823350956079) (lf 140202699612375) (lf 3227907)) (node (node (lf 55528088969251) (lf 126458870415456) (lf 55528088969251) (lf 55528088969251)) (lf 47834058006599) (lf 9076870068535266394310) (lf 3375445))) (node (node (node (lf 40134926082057) (lf 15435874309) (lf 40134926082057) (lf 40134926082057)) (lf 8707709976289488486564) (lf 14027448523) (lf 69826438291535)) (node (node (lf 46732801187861) (lf 15033573472) (lf 46732801187861) (lf 46732801187861)) (lf 991273) (lf 136903762043033) (lf 140754200477912)) (node (node (lf 10805813397) (lf 136351925076026) (lf 10805813397) (lf 10805813397)) (lf 35738221944865) (lf 193520556703776) (lf 3326221)) (node (node (lf 125906229502117) (lf 139653681234026) (lf 125906229502117) (lf 125906229502117)) (lf 127008023109831) (lf 136905372803301) (lf 3490145))) (node (node (node (lf 1286277) (lf 11275395112) (lf 1286277) (lf 1286277)) (lf 16040583343) (lf 62128917192777) (lf 140203773452495)) (node (node (lf 5838675991) (lf 105563317338136) (lf 5838675991) (lf 5838675991)) (lf 103916399648939) (lf 14967070875) (lf 141304358953199)) (node (node (lf 12819095703) (lf 123158724870216) (lf 12819095703) (lf 12819095703)) (lf 1597507) (lf 8634112179769926238370) (lf 3326245)) (node (lf 783718705347707014) (lf 128107668906183) (lf 13355938164705535279146) (lf 3285391))) (node (node (node (lf 1695879) (lf 15033491552) (lf 1695879) (lf 1695879)) (lf 7084346957107568115856) (lf 14698569923) (lf 141303419347177)) (node (node (lf 119307280507029) (lf 117659019165736) (lf 119307280507029) (lf 119307280507029)) (lf 103916399665309) (lf 1826911) (lf 141304358969569)) (node (node (lf 8265006124671624741008) (lf 14631485526) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 55531042086981) (lf 1062977070777794724) (lf 3195205)) (node (lf 1044928033423917192) (lf 1486230763086635074) (lf 62129722712109) (lf 3187075))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3383707) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 102816082665643) (lf 120410416439491) (lf 132507057873125)) (node (node (lf 1187857) (lf 15704342535) (lf 1187857) (lf 1187857)) (lf 12148170915) (lf 186922681532436) (lf 9445818464107210014928)) (node (node (lf 119307280490633) (lf 128654135607336) (lf 119307280490633) (lf 119307280490633)) (lf 106115557138589) (lf 69825498701855) (lf 17249018049)) (node (node (lf 11208532131) (lf 131955757547606) (lf 11208532131) (lf 11208532131)) (lf 125907571876035) (lf 1612349146650951718) (lf 3227975))) (node (node (node (lf 1220741) (lf 13422362629) (lf 1220741) (lf 1220741)) (lf 7315234853) (lf 1712333) (lf 8855504637150434525356)) (node (node (lf 10403111059) (lf 12885426193) (lf 10403111059) (lf 10403111059)) (lf 516135) (lf 8191327264458147414166) (lf 17114783975)) (node (node (lf 120409073868947) (lf 139650057355316) (lf 120409073868947) (lf 120409073868947)) (lf 106115691405471) (lf 140202699579551) (lf 3482023)) (node (node (lf 55528894341157) (lf 126459138850916) (lf 55528894341157) (lf 55528894341157)) (lf 98530627489893313900199942) (lf 9076870067985174806694) (lf 3539285))) (node (node (node (lf 7379454313395251101828) (lf 16107217008) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 4228243499) (lf 14966972619) (lf 132507192090831)) (node (node (lf 99516339626131) (lf 15704342545) (lf 99516339626131) (lf 99516339626131)) (lf 3557105689) (lf 136903762026649) (lf 1040443)) (node (node (lf 2214846487) (lf 14631305280) (lf 2214846487) (lf 2214846487)) (lf 141300197744817) (lf 15101272225) (lf 3293455)) (node (lf 1368103) (lf 1646665) (lf 128108474212521) (lf 3457381))) (node (node (node (lf 1679533) (lf 12885426183) (lf 1679533) (lf 1679533)) (lf 62126769446957) (lf 132505178579145) (lf 9372026984762365821102)) (node (node (lf 118207768879251) (lf 125354526933016) (lf 118207768879251) (lf 118207768879251)) (lf 855787295844221098) (lf 999919527894007962) (lf 140204310257855)) (node (node (lf 53328528793629) (lf 136352864600136) (lf 53328528793629) (lf 53328528793629)) (lf 14161584323) (lf 195719848296484) (lf 3211569)) (node (lf 26940786663461) (lf 128107668906181) (lf 131407411765419) (lf 3457393)))) (node (node (node (node (lf 1204359) (lf 1106053) (lf 1204359) (lf 1204359)) (lf 129205167038635) (lf 981897982156300482) (lf 15906726117)) (node (node (lf 663569) (lf 16643981319) (lf 663569) (lf 663569)) (lf 837768498751226002) (lf 14564368533) (lf 9445818464106941382832)) (node (node (lf 972865490711134356) (lf 102266661453876) (lf 972865490711134356) (lf 972865490711134356)) (lf 12685058221) (lf 140202833862875) (lf 141303956250817)) (node (node (lf 11476983971) (lf 15302606948) (lf 11476983971) (lf 11476983971)) (lf 7822338331541218279556) (lf 131407277777063) (lf 3457353))) (node (node (node (lf 188423) (lf 14362001413) (lf 188423) (lf 188423)) (lf 15906218155) (lf 1941709) (lf 62129856929871)) (node (node (lf 7748434236364146507923) (lf 14227767313) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 434217) (lf 9076798001593970114710) (lf 2039929)) (node (node (lf 1286173) (lf 117660227125306) (lf 1286173) (lf 1286173)) (lf 140200551866543) (lf 9371954918371161129118) (lf 3178761)) (node (node (lf 125905424130211) (lf 139653278580836) (lf 125905424130211) (lf 125905424130211)) (lf 127007083520195) (lf 128108608659625) (lf 3473751))) (node (node (node (lf 368645) (lf 17046741118) (lf 368645) (lf 368645)) (lf 12819243183) (lf 16040845519) (lf 140203907735759)) (node (node (lf 117110136316053) (lf 16643981329) (lf 117110136316053) (lf 117110136316053)) (lf 8120705065) (lf 136903761928345) (lf 17248919741)) (node (node (lf 10805829787) (lf 128655746220096) (lf 10805829787) (lf 10805829787)) (lf 141300197630113) (lf 15369789635) (lf 3490079)) (node (lf 56628003266595) (lf 1477220814650114056) (lf 136904835670185) (lf 3424615))) (node (node (node (lf 647185) (lf 14227767303) (lf 647185) (lf 647185)) (lf 106114751783085) (lf 14430150867) (lf 1657386792662171728)) (node (node (lf 963853893275631750) (lf 136349643374616) (lf 963853893275631750) (lf 963853893275631750)) (lf 855786745484361882) (lf 1794205) (lf 1153061708849987774)) (node (node (lf 53330676293657) (lf 123159530176596) (lf 53330676293657) (lf 53330676293657)) (lf 15235342531) (lf 128108474425509) (lf 3522869)) (node (lf 128104447402121) (lf 128107668906121) (lf 8781713157805590528170) (lf 3375481)))) (node (node (node (node (lf 1597587) (lf 10201636888) (lf 1597587) (lf 1597587)) (lf 129205167022243) (lf 5167996997) (lf 15906726061)) (node (node (lf 1712273) (lf 10200743953) (lf 1712273) (lf 1712273)) (lf 103915996995733) (lf 188022797295686) (lf 2023603)) (node (node (lf 1269787) (lf 117659824472116) (lf 1269787) (lf 1269787)) (lf 4362592315) (lf 140202833862863) (lf 3187075)) (node (node (lf 15235113123) (lf 16644784248) (lf 15235113123) (lf 15235113123)) (lf 1630279) (lf 135805726941351) (lf 3342667))) (node (node (node (lf 1237127) (lf 15033475168) (lf 1237127) (lf 1237127)) (lf 12684992677) (lf 6375989323) (lf 69826572574767)) (node (node (lf 46732801122323) (lf 1785873) (lf 46732801122323) (lf 46732801122323)) (lf 532505) (lf 136904298930391) (lf 141303956185305)) (node (node (lf 10537361557) (lf 126456320278586) (lf 10537361557) (lf 10537361557)) (lf 1144019321196232862) (lf 193520556818512) (lf 3244301)) (node (node (lf 99517413531813) (lf 139653412798566) (lf 99517413531813) (lf 99517413531813)) (lf 118211393151171) (lf 136904835915977) (lf 3375457))) (node (node (node (lf 1286289) (lf 10200743943) (lf 1286289) (lf 1286289)) (lf 16040452267) (lf 53331750395977) (lf 131407411994799)) (node (node (lf 7822230220957683957892) (lf 92369177608216) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 11584834534455803985946) (lf 9150593986187708924056) (lf 2089087)) (node (node (lf 10671579287) (lf 116561655005256) (lf 10671579287) (lf 10671579287)) (lf 9445602264933595480224) (lf 15504007331) (lf 3195173)) (node (lf 127004935774371) (lf 128106595147973) (lf 9150666052579047833768) (lf 3359083))) (node (node (node (lf 1695889) (lf 1785863) (lf 1695889) (lf 1695889)) (lf 106114751766697) (lf 14698602707) (lf 132507192107241)) (node (node (lf 18143619768341) (lf 105564391079976) (lf 18143619768341) (lf 18143619768341)) (lf 106115557187741) (lf 1745101) (lf 17249067249)) (node (node (lf 123708011454617) (lf 131955623329876) (lf 123708011454617) (lf 123708011454617)) (lf 1613893) (lf 1062977070778040484) (lf 3350935)) (node (lf 792726454291169416) (lf 8560262138234951729288) (lf 1941613) (lf 3473785)))) (node (node (node (node (lf 172037) (lf 12482723845) (lf 172037) (lf 172037)) (lf 1053944579064422562) (lf 13758980293) (lf 16175177933)) (node (node (lf 10134659219) (lf 12080021521) (lf 10134659219) (lf 10134659219)) (lf 103366241173652) (lf 135804250415255) (lf 135255098540210)) (node (node (lf 120409073885339) (lf 126455917625396) (lf 120409073885339) (lf 120409073885339)) (lf 69823350956063) (lf 122610245099679) (lf 3326211)) (node (node (lf 55528357404707) (lf 128657893703776) (lf 55528357404707) (lf 55528357404707)) (lf 56630151028807) (lf 9076870068535266394278) (lf 3391829))) (node (node (node (lf 79790579942186610048679940) (lf 15436128358) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 1433647) (lf 14027448519) (lf 69826438291503)) (node (node (lf 83417800140907063963435012) (lf 15301640209) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 991257) (lf 136904298930389) (lf 136905708339416)) (node (node (lf 1319069) (lf 139650460008506) (lf 1319069) (lf 1319069)) (lf 4362477601) (lf 15101321433) (lf 3162383)) (node (node (lf 6641602578041397330052) (lf 136355548954736) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 7896134315035445444742) (lf 132506789388489) (lf 3514795))) (node (node (node (lf 1417349) (lf 12080021511) (lf 1417349) (lf 1417349)) (lf 8781505959783715651750) (lf 101553310987325458780586000) (lf 140203773452463)) (node (node (lf 47830836371475) (lf 109961363914776) (lf 47830836371475) (lf 47830836371475)) (lf 105015911276715) (lf 14698569931) (lf 141304358953183)) (node (node (lf 14966579351) (lf 125357748158536) (lf 14966579351) (lf 14966579351)) (lf 4765294659) (lf 1876069) (lf 3162411)) (node (lf 1035920284480454790) (lf 119310502125705) (lf 131407546245323) (lf 3309935))) (node (node (node (lf 1433759) (lf 15301640199) (lf 1433759) (lf 1433759)) (lf 8855234388183685070992) (lf 14698569875) (lf 132507057856689)) (node (node (lf 119307817394327) (lf 14631108648) (lf 119307817394327) (lf 119307817394327)) (lf 12685107381) (lf 53332690001999) (lf 141304358969537)) (node (node (lf 8265006124671490523280) (lf 123159664394326) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 97926090784102505085681668) (lf 1892455) (lf 3227973)) (node (lf 1044931881915957384) (lf 113813212455107) (lf 59930565189709) (lf 3219847))))) (node (node (node (node (node (lf 1204357) (lf 3441023) (lf 1204357) (lf 1204357)) (lf 129204361732267) (lf 129206509461699) (lf 16175177963)) (node (node (lf 139273) (lf 15704580202) (lf 139273) (lf 139273)) (lf 12148170899) (lf 186922681532436) (lf 9445818464107210014896)) (node (node (lf 119307817394313) (lf 131952670539816) (lf 119307817394313) (lf 119307817394313)) (lf 12953559221) (lf 69825364418591) (lf 17248952513)) (node (node (lf 11476967587) (lf 136353804124246) (lf 11476967587) (lf 11476967587)) (lf 125908377182403) (lf 131407277777123) (lf 3375433))) (node (node (node (lf 1351813) (lf 13422862408) (lf 1351813) (lf 1351813)) (lf 11879686315) (lf 15906513101) (lf 1957999)) (node (node (lf 12013723795) (lf 12886089792) (lf 12013723795) (lf 12013723795)) (lf 516119) (lf 9076798002144061571222) (lf 17114783959)) (node (node (lf 837756402579759250) (lf 105565599039546) (lf 837756402579759250) (lf 837756402579759250)) (lf 140200686117051) (lf 9371954918371161194702) (lf 3514795)) (node (node (lf 88253503491431971867082756) (lf 128658162139236) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 98531217785703672605851654) (lf 132506789404901) (lf 3359063))) (node (node (node (lf 237585) (lf 16643981317) (lf 237585) (lf 237585)) (lf 4228243495) (lf 16040714443) (lf 132507192090799)) (node (node (lf 117110136283283) (lf 15704662122) (lf 117110136283283) (lf 117110136283283)) (lf 8120606761) (lf 136904298930377) (lf 876603)) (node (node (lf 4228112411) (lf 123158187999296) (lf 4228112411) (lf 4228112411)) (lf 141300197744801) (lf 9445746397715736690848) (lf 3326223)) (node (lf 56627600613411) (lf 44535120453701) (lf 136905372803273) (lf 3506533))) (node (node (node (lf 918828892453732484) (lf 12886007872) (lf 918828892453732484) (lf 918828892453732484)) (lf 62126769446953) (lf 8265082710607389065360) (lf 9372026984762097385646)) (node (node (lf 118208171548823) (lf 126454038577176) (lf 118208171548823) (lf 118208171548823)) (lf 855787295844221082) (lf 1843419) (lf 140203773386943)) (node (node (lf 53330676293663) (lf 139651399532616) (lf 53330676293663) (lf 53330676293663)) (lf 15235326147) (lf 1603340847750348836) (lf 3244337)) (node (lf 97318121824421) (lf 128106595131529) (lf 129207851638955) (lf 3482023)))) (node (node (node (node (lf 1335431) (lf 1187845) (lf 1335431) (lf 1335431)) (lf 102816082649251) (lf 1053955576194228418) (lf 130307900350669)) (node (node (lf 1187977) (lf 16644104312) (lf 1187977) (lf 1187977)) (lf 1482805) (lf 14295802005) (lf 9445818463007429755056)) (node (node (lf 972861642219094152) (lf 105565196386356) (lf 972861642219094152) (lf 972861642219094152)) (lf 12685058205) (lf 123710025195679) (lf 141303956119745)) (node (node (lf 12013854883) (lf 15436824678) (lf 12013854883) (lf 12013854883)) (lf 8412634141899923931268) (lf 128108608413863) (lf 3490121))) (node (node (node (lf 319495) (lf 14362386518) (lf 319495) (lf 319495)) (lf 11879686309) (lf 1695823) (lf 69826572574823)) (node (node (lf 1220629) (lf 14228267092) (lf 1220629) (lf 1220629)) (lf 434201) (lf 136903762043093) (lf 3080313)) (node (node (lf 2214830101) (lf 14631256122) (lf 2214830101) (lf 2214830101)) (lf 140200551866527) (lf 9371954918370892693662) (lf 3227913)) (node (node (lf 99517413499043) (lf 128658296356966) (lf 99517413499043) (lf 99517413499043)) (lf 118211393167559) (lf 136905372803303) (lf 3490135))) (node (node (node (lf 368669) (lf 1187847) (lf 368669) (lf 368669)) (lf 16040468655) (lf 8781650092566125297862) (lf 140203907735727)) (node (node (lf 117110136348821) (lf 16644186232) (lf 117110136348821) (lf 117110136348821)) (lf 8120705049) (lf 9150593986187843240136) (lf 2105533)) (node (node (lf 10805829783) (lf 131954281152576) (lf 10805829783) (lf 10805829783)) (lf 869299194305052832) (lf 15369789603) (lf 3277089)) (node (lf 6912532515) (lf 1477224663142154248) (lf 9150666052579048063176) (lf 3457383))) (node (node (node (lf 9961593105864873607174) (lf 14228185172) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 132503030849709) (lf 14698586323) (lf 1657386792662171696)) (node (node (lf 963857191877664902) (lf 139648178307096) (lf 963857191877664902) (lf 963857191877664902)) (lf 11658630518499585654812) (lf 1843413) (lf 1153061708313116862)) (node (node (lf 87045020344130017658339344) (lf 125358553464916) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 14161633475) (lf 130307766132933) (lf 3359031)) (node (lf 97318121808009) (lf 8560262142083443769540) (lf 1071986469458493610) (lf 3408249)))) (node (node (node (node (lf 1597603) (lf 11275378728) (lf 1597603) (lf 1597603)) (lf 837765199746654370) (lf 5436448837) (lf 16175177957)) (node (node (lf 1204243) (lf 10201735192) (lf 1204243) (lf 1204243)) (lf 99517816152213) (lf 188022797295638) (lf 1859795)) (node (node (lf 17044376608787) (lf 14631206964) (lf 17044376608787) (lf 17044376608787)) (lf 4362592287) (lf 140202833862815) (lf 3195139)) (node (node (lf 8338730055520019054755) (lf 17047437438) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 47833655337027) (lf 131407143297191) (lf 3178833))) (node (node (node (lf 1368199) (lf 15301640197) (lf 1368199) (lf 1368199)) (lf 15906218149) (lf 7449731143) (lf 69826438324327)) (node (node (lf 46731190542357) (lf 1786001) (lf 46731190542357) (lf 46731190542357)) (lf 991297) (lf 136903762043081) (lf 1153058410315186392)) (node (node (lf 12684861595) (lf 128655343566906) (lf 12684861595) (lf 12684861595)) (lf 1581121) (lf 193520556818464) (lf 3260685)) (node (node (lf 125905692598437) (lf 131957099724906) (lf 125905692598437) (lf 125905692598437)) (lf 127007486173379) (lf 136904835915945) (lf 3408225))) (node (node (node (lf 1417361) (lf 10201653272) (lf 1417361) (lf 1417361)) (lf 12819226791) (lf 62127843418185) (lf 140203773485263)) (node (node (lf 7822230220957885309060) (lf 98966247473176) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 105016045559987) (lf 14967070931) (lf 8523604031)) (node (node (lf 12819095707) (lf 117661166649416) (lf 12819095707) (lf 12819095707)) (lf 1153027620231053472) (lf 15772442819) (lf 3227941)) (node (lf 127005338443943) (lf 119311039013063) (lf 9150666052578913616040) (lf 3391851))) (node (node (node (lf 1302663) (lf 1785991) (lf 1302663) (lf 1302663)) (lf 132503030833321) (lf 14430134467) (lf 141303419363561)) (node (node (lf 88520954929301) (lf 109962437656616) (lf 88520954929301) (lf 88520954929301)) (lf 12953559227) (lf 1745053) (lf 17249067201)) (node (node (lf 8264866511433774596240) (lf 136353669906516) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 55531042021443) (lf 1044961022799544484) (lf 3547567)) (node (lf 1044931881915957412) (lf 8560262142083443769480) (lf 62129722712165) (lf 3506553)))) (node (node (node (node (lf 303109) (lf 12483338298) (lf 303109) (lf 303109)) (lf 1417261) (lf 1679563) (lf 16175177901)) (node (node (lf 10403094675) (lf 12080783412) (lf 10403094675) (lf 10403094675)) (lf 99517749035156) (lf 118211661586583) (lf 17114800375)) (node (node (lf 102815008776339) (lf 128654940913716) (lf 102815008776339) (lf 102815008776339)) (lf 8523341883) (lf 140202699612367) (lf 3350935)) (node (node (lf 55528894275619) (lf 131956428636256) (lf 55528894275619) (lf 55528894275619)) (lf 56630687899719) (lf 8781695141208057757862) (lf 3424597))) (node (node (node (lf 110512261243017) (lf 15704342533) (lf 110512261243017) (lf 110512261243017)) (lf 3288719399) (lf 14966989007) (lf 110621361574202983892762670)) (node (node (lf 86321931657363) (lf 15302008932) (lf 86321931657363) (lf 86321931657363)) (lf 4362510377) (lf 123709622493337) (lf 1153058410315186392)) (node (node (lf 12684861589) (lf 109964048269376) (lf 12684861589) (lf 12684861589)) (lf 106115691421873) (lf 17248821471) (lf 3211535)) (node (node (lf 8412490009117514285188) (lf 139654083887216) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 8486430125394151096454) (lf 132506789388457) (lf 3375461))) (node (node (node (lf 1679493) (lf 12080701492) (lf 1679493) (lf 1679493)) (lf 1450033) (lf 101553901283135817486237712) (lf 9372026984762366017742)) (node (node (lf 5838659603) (lf 116558433779736) (lf 5838659603) (lf 5838659603)) (lf 105015911276699) (lf 14698569883) (lf 141304358953151)) (node (node (lf 14966841503) (lf 126457259802696) (lf 14966841503) (lf 14966841503)) (lf 5033730115) (lf 59930162274341) (lf 3195179)) (node (lf 1035923583082487942) (lf 128106595147913) (lf 130307900334283) (lf 3375473))) (node (node (node (lf 1695903) (lf 15301927012) (lf 1695903) (lf 1695903)) (lf 8855301943827497320592) (lf 1744981) (lf 141303419347153)) (node (node (lf 119307280507017) (lf 123156577386536) (lf 119307280507017) (lf 119307280507017)) (lf 12685107373) (lf 69825498701911) (lf 141304358772929)) (node (node (lf 2617548835) (lf 125358687682646) (lf 2617548835) (lf 2617548835)) (lf 97926681079912863791333380) (lf 196819964190790) (lf 3293509)) (node (lf 1044931881915941000) (lf 120410416455883) (lf 59930565189677) (lf 3309947))))) (node (node (node (node (node (lf 1335429) (lf 3473791) (lf 1335429) (lf 1335429)) (lf 102815948431523) (lf 129207314800843) (lf 132507057873101)) (node (node (lf 270353) (lf 16107044871) (lf 270353) (lf 270353)) (lf 12550824099) (lf 14295916693) (lf 8892402629997261095088)) (node (node (lf 720660063086346376) (lf 136350717116456) (lf 720660063086346376) (lf 720660063086346376)) (lf 12953559213) (lf 123710025195735) (lf 17248821441)) (node (node (lf 12013838499) (lf 139652339056726) (lf 12013838499) (lf 12013838499)) (lf 125907840344261) (lf 128108608643271) (lf 3408201))) (node (node (node (lf 1613957) (lf 14227767301) (lf 1613957) (lf 1613957)) (lf 11611234469) (lf 1679557) (lf 62129856929895)) (node (node (lf 12013756563) (lf 13422362641) (lf 12013756563) (lf 12013756563)) (lf 170428463366166) (lf 9076770979996205891734) (lf 16577781975)) (node (node (lf 981871590655615122) (lf 109963645616186) (lf 981871590655615122) (lf 981871590655615122)) (lf 140200686117039) (lf 8265145767599913156766) (lf 3547567)) (node (node (lf 95119098552483) (lf 131956697071716) (lf 95119098552483) (lf 95119098552483)) (lf 113812943986883) (lf 136904835916005) (lf 3408215))) (node (node (node (lf 368657) (lf 16644087928) (lf 368657) (lf 368657)) (lf 11879702699) (lf 14966972615) (lf 140203907735783)) (node (node (lf 99516339658901) (lf 16107044881) (lf 99516339658901) (lf 99516339658901)) (lf 8120606745) (lf 123709622395033) (lf 207816154234938)) (node (node (lf 4228112407) (lf 125357211287616) (lf 4228112407) (lf 4228112407)) (lf 141300197728433) (lf 15504023779) (lf 3522835)) (node (lf 56628003282983) (lf 1477224663142154308) (lf 136905372803241) (lf 3359079))) (node (node (node (lf 253969) (lf 13422362631) (lf 253969) (lf 253969)) (lf 91880723694654925561987088) (lf 8855446076609906966672) (lf 9372022478413690945710)) (node (node (lf 118208171532435) (lf 128653061865496) (lf 118208171532435) (lf 118208171532435)) (lf 855787295844155546) (lf 1794261) (lf 1153061708850118878)) (node (node (lf 53328528777241) (lf 117661971955796) (lf 53328528777241) (lf 53328528777241)) (lf 13624729795) (lf 130307766132963) (lf 3309873)) (node (lf 128104447402149) (lf 128107668971721) (lf 1071986469458690250) (lf 3506545)))) (node (node (node (node (lf 1597575) (lf 1089553) (lf 1597575) (lf 1597575)) (lf 129204361715875) (lf 1053962173398221003) (lf 130307900350637)) (node (node (lf 1319057) (lf 17046683655) (lf 1319057) (lf 1319057)) (lf 1387141674136010772) (lf 972894631594852500) (lf 2023651)) (node (node (lf 972865490711134344) (lf 109963242962996) (lf 972865490711134344) (lf 972865490711134344)) (lf 7084401006900703232156) (lf 123710025162959) (lf 9482770504547611443392)) (node (node (lf 15235080355) (lf 15705260138) (lf 15235080355) (lf 15235080355)) (lf 8412670172895966150788) (lf 131407143526599) (lf 3162443))) (node (node (node (lf 581639) (lf 1785861) (lf 581639) (lf 581639)) (lf 12685025453) (lf 5436465223) (lf 62129856897071)) (node (node (lf 46730922074131) (lf 14362001425) (lf 46730922074131) (lf 46730922074131)) (lf 991285) (lf 119311441764505) (lf 141303956300009)) (node (node (lf 4093911069) (lf 123157785346106) (lf 4093911069) (lf 4093911069)) (lf 864796144299262110) (lf 9371950412022486253726) (lf 3178765)) (node (node (lf 125905692565667) (lf 131956831289446) (lf 125905692565667) (lf 125905692565667)) (lf 127007486189767) (lf 132506789404873) (lf 3539287))) (node (node (node (lf 630829) (lf 1105937) (lf 630829) (lf 630829)) (lf 11745452199) (lf 1712209) (lf 140203773485287)) (node (node (lf 6641530511650192507012) (lf 17046683665) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 8120508441) (lf 8265118743802991411352) (lf 1941693)) (node (node (lf 12819112095) (lf 136352327729216) (lf 12819112095) (lf 12819112095)) (lf 1153027620231151792) (lf 15772475619) (lf 3522851)) (node (lf 6912598055) (lf 1477224663142137864) (lf 9150666052579048063144) (lf 3506535))) (node (node (node (lf 1302673) (lf 14362001415) (lf 1302673) (lf 1302673)) (lf 106114751783081) (lf 14295916739) (lf 1657386792661942320)) (node (node (lf 963857191810515078) (lf 98967321215016) (lf 963857191810515078) (lf 963857191810515078)) (lf 106115557187765) (lf 1843405) (lf 1148553160883421374)) (node (node (lf 106113677910169) (lf 126458065109076) (lf 106113677910169) (lf 106113677910169)) (lf 15235375299) (lf 128108474179749) (lf 3391803)) (node (lf 128104984289445) (lf 7969930299079227113608) (lf 1062978719843958954) (lf 3424633)))) (node (node (node (node (lf 873787397950718084) (lf 12080021509) (lf 873787397950718084) (lf 873787397950718084)) (lf 1053937981860438178) (lf 7315497029) (lf 132507057823949)) (node (node (lf 1543675923) (lf 11274616849) (lf 1543675923) (lf 1543675923)) (lf 103915996881045) (lf 188022327394326) (lf 1859763)) (node (node (lf 32437539397651) (lf 123157382692916) (lf 32437539397651) (lf 32437539397651)) (lf 8523358271) (lf 122610245099727) (lf 3219847)) (node (node (lf 1351717) (lf 125359358771296) (lf 1351717) (lf 1351717)) (lf 56629748359235) (lf 135805189808295) (lf 3342673))) (node (node (node (lf 1630343) (lf 15301910628) (lf 1630343) (lf 1630343)) (lf 15906349229) (lf 7449862223) (lf 61030076833839)) (node (node (lf 46732801155093) (lf 15033171985) (lf 46732801155093) (lf 46732801155093)) (lf 335897) (lf 119311441666201) (lf 140754200477928)) (node (node (lf 1286299) (lf 131953878499386) (lf 1286299) (lf 1286299)) (lf 35738356162593) (lf 1585320401457250336) (lf 3293453)) (node (node (lf 125906229469349) (lf 136355146301546) (lf 125906229469349) (lf 125906229469349)) (lf 127008023044291) (lf 128108608430249) (lf 3440993))) (node (node (node (lf 1679505) (lf 11274616839) (lf 1679505) (lf 1679505)) (lf 16040452263) (lf 62128917192781) (lf 140203773485231)) (node (node (lf 1237015) (lf 102264782405656) (lf 1237015) (lf 1237015)) (lf 105016045559979) (lf 14967070923) (lf 1720444884026638398)) (node (node (lf 14966579355) (lf 14631370824) (lf 14966579355) (lf 14966579355)) (lf 1153027620096835744) (lf 15772442787) (lf 3309861)) (node (lf 127005338427555) (lf 128107132035271) (lf 1925227) (lf 3506539))) (node (node (node (lf 1433735) (lf 15033171975) (lf 1433735) (lf 1433735)) (lf 132504104607913) (lf 14430134419) (lf 132507192074417)) (node (node (lf 84122774184073) (lf 116559507521576) (lf 84122774184073) (lf 84122774184073)) (lf 103916399665325) (lf 1008926177527169180) (lf 141304358969585)) (node (node (lf 8265006124671624773776) (lf 139652204838996) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 55531042054213) (lf 1062975421309026468) (lf 3178821)) (node (lf 8560081976655523119240) (lf 8560262142083443753096) (lf 62129722712141) (lf 3539321)))) (node (node (node (node (lf 565253) (lf 12885426181) (lf 565253) (lf 565253)) (lf 3288703013) (lf 15906480331) (lf 15906676941)) (node (node (lf 12013707411) (lf 12482723857) (lf 12013707411) (lf 12013707411)) (lf 846776247694688404) (lf 122609976533143) (lf 16712130791)) (node (node (lf 120407194820755) (lf 131953475846196) (lf 120407194820755) (lf 120407194820755)) (lf 8523341855) (lf 140202699612319) (lf 3416479)) (node (node (lf 55528357437477) (lf 136354475212896) (lf 55528357437477) (lf 55528357437477)) (lf 56630687883331) (lf 9076843046387410583718) (lf 3473749))) (node (node (node (lf 6198790635083801870468) (lf 15704563818) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 4228259887) (lf 16040730831) (lf 132507192090855)) (node (node (lf 99516071190675) (lf 15435874321) (lf 99516071190675) (lf 99516071190675)) (lf 4362510361) (lf 136903762026697) (lf 140754200363224)) (node (node (lf 1286293) (lf 116561118134336) (lf 1286293) (lf 1286293)) (lf 141300197744829) (lf 15101272273) (lf 3244303)) (node (node (lf 8412526037914533249156) (lf 139654620758136) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 8486466157489772093574) (lf 136904835899593) (lf 3391845))) (node (node (node (lf 1417373) (lf 12482723847) (lf 1417373) (lf 1417373)) (lf 62126769446959) (lf 114912858317001) (lf 9372026984762366017710)) (node (node (lf 5838725143) (lf 117657945423896) (lf 5838725143) (lf 5838725143)) (lf 105015911211163) (lf 14698504347) (lf 141304358887615)) (node (node (lf 8191210140627843104918) (lf 128656283091016) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 13356277955) (lf 195720318328900) (lf 3309867)) (node (lf 1035923583015338118) (lf 119311039013061) (lf 131407411962059) (lf 3408241))) (node (node (node (lf 1695919) (lf 15435874311) (lf 1695919) (lf 1695919)) (lf 8855301943827497287824) (lf 22817710148) (lf 141303419314385)) (node (node (lf 88520954912905) (lf 125355600674856) (lf 88520954912905) (lf 88520954912905)) (lf 12685107357) (lf 53332690001951) (lf 17249018097)) (node (node (lf 2886000675) (lf 126458199326806) (lf 2886000675) (lf 2886000675)) (lf 112713432342723) (lf 196819964190758) (lf 3342661)) (node (lf 1400875) (lf 129206375243971) (lf 62129722662989) (lf 3416479))))))
set_option maxRecDepth 524288 in
private def p2170212 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2c4e1f888a896230ddc2af8b0794ca11fa538c47314e10db634d836d09b62c1a3c7c7f90f1d2c3e1b0841b071d2c363828b0b09e60c22585c6d109ea2a123d0c0a501d10c2618487a09613109421085708c9319240eb859a960f10742054b058dce1bac1948a2a960710ac580c4f100c92bfe213838a95fb109c1c74afb8c921a2a57cc033006e12ac4384af795e22bd63108a0c95e72bc430e8a0c95e31b441838a0c95df11cc27184ab014613ac0924aed82e6043a575c30505352ba61d7859895cf04ec5424ae5870615d2571ca270d592b8613981fc95bf06a456ec1d103f12b6e241879b15b31c7c3f686ac94c71e2c531848295af201453eca7d0d592b563f2878a95a7297c3f64ad184660192567c6d1053604fc4ee4acd8a9e166252aca550af92b2e39487a509252b263208a28949b29342494ac78fe21ea2562c8030f492b0e22c879d151e14ca560ca410f792afe1ce857c957b152434d474585020bbc14c471d80da1c743a24abb8f8e200c3c24ab98d2e17a255bc12309c52ad6551883495272a4c2424ab38f362ac63ff87b4955f0d7c1de4aad82460baa555c61700c92aa63018686954f299c51e4aa58a021b5a551c01f003a158a550c3890ae12a1630d8a8494ab29543e74a9f8c5a15f254ec62d0afd2a6e32c86e695330ec42cc4a9794ba1eca535c6e914d61baa54ac25501012a4e3ce8a918a722a3e39087b6951b16b435a4a8b872615f23b4c7ff0ed12a263c38a878ffe1efa542c61d00c92a0e3508a36950329043d94a7f8b8a1ad253ec7210fdd29ee2e586ba94f305741984a7785020b9253ac2fb05c929ce00f801b090529c628b840709c529be31080648a8b16d435b443b895a1ae21ebc6a109661be42888545094a12a423a843b0d6a0f5c1de4a6d8a3612aa3b5c27706ad1c9e393876a94d7148c32680808f430c1c03247258e4a1e82534c7030d71299e2418a658f86298e3f2879e94c31e1c52fc7ff0f352976401880094b715f452cca410fd5295e28c84aa94ab0f2c3c6c7250f19294e30586d094a312fc35a4a4f8742124c21b857c949b1ea43f8880494970ec42cf4a498e7e1e0e3f48782948f191c3454a45860a0d5a521c3050da1290640187c6947f109c0324a3d86ee158a51dc69d0df228e626486b8946f11ac25684a4946b15d42b98429071528ae2248a2a9467196c22480809463084c2f84a2f83a616d42cf4a2d8d3e1a6a515c259010128a634e86f70dcd27de2a9801688b7152c22d49d3841a0baa22dc54d002d10464fb899b0d8226844c488b910f220cc27484eb00ca0bf4208869308b6285451489d30dd528a650584d9142f080c1734a15865a0cac04049d393ee266c20886c113420a0448b86f50fa70aa44a2445b88220a2443c8833050e005c34c86970d2627dc4cd898909ce25ac36089a10a3a100c27182dd0dde1bac2248a1706e20dcc23f441193ee266c4c484e9117220cc275806505fa139c4b586c1134221e445b8a1513a60b8c17281ff0456080c10384dd0242048c26c801701020d6421686d10de21bcc4cf899d14521bbc34d86250a96265c35685f50fd61fb43f787290e3e1c843e987bf0fc217642af866b08220fe41bb845a945326744cf896b0d1e1a8c4cc86ad0c4e1fac3f687290e3e1f1c3cd857d08fe0e4c1b9837093a727dc4cd898909d222e441984eb00ca0bf436089a1064a274c4a24a1d8c961bcc37349d3931213a445c883309d6019436089a1143a274a513c7bf0ffe1fb24e9c6d1046a0aa44e94a2581be03745104a238fca1f32510c1cd039e27464e88002943f172c35b4a1593ee266c4c484e9117220cc275806505fa1b044d0887909ae137c17482e50456080c192832d142a251404084450dce287637882b5133d286e0558a19815a120250bc79b0e3e1fb435686f1133d285634986d10dba0b92509c7230f8528461bb847e940b28143d24a0f8da21b6434d49f793ee082c4c488b91066283627484eb00c9282e28f851d01012826351854f0d35281e23f8a058e521e62500c5770ae217040dd49eb8006068c4f549fb88f611e400b49f7917220cc4fb89fb0d2e0ba44c482ff05fa13a403249fb93ee22e443c88331312280420489fb05d2280e1438289002d27ee17f89fa940317bc4fcc4eb13b927de45c883313ee04d44fd89dd13f127fe2f485f1046e107c03249f793ee20cc43c89ff050e005c4c488b91066046c4ee89f093ff20cc43c89ef11720b8c0aa89ff0bd217c420f8a01002e262408d840700ca020411a825503292806204898893ff055445c887910660964040844513f2262408d89dc93fb1a7437886ea93f722e4419898905fa100403249f990f220cc2f785550aae005c4fbc123131127d632b865501011cf639e873180a21c5e38b873093e7189c2bf47118e22000a4f8c555081217ba4f7c5550aae005a4f6c00313d7014438887f90e5d27a6401876c93cf1a7437886e68f2b1e5439d49e58f4a278e39489e18fd61ab222dc45b0f1e1e563fc879493bf1f1c2be49dd8c26184403249db85020bbc17249d9876212824ebc3a713ab100c1b849d38532245a4e8c06d0e2a1fec39e49cf8e7a01b24e6c36506c2179a4e5c47508ee005a4e4c1d30b3d271e4e189c505720ad40db88f2938b0a644e1c2af056a24324e0c023013a04cc092806f00c9) (ReplayFast.packedGroup 6 0x22c445c808f011a01bc428805310222824008828301a622740778107112a12f42674a098de21adc34b88b110a220445c188bd0d622e2c32788c1140a22a41ec84cb07c60dc444a8a09002d2e2e34b807100aa1ba42f882db04292e0e45885a70b7e16e446088a911922da61ce8b6188b2124c3d287290f6614ca58ac0551022061c0dd4a09850a227425ecb6916490db65be869b0a7614bc27c8091011e2d8437a8a0906da152446284bd06a90db646086f5115a22c429784f90122023c45e8a0511522e2c1b688cd0d620d541ab86e50d9e0b5a1b6c53b0dea14bc048808f0d56134458a835506ae1b9419286cf06d92c5645e808f011a2c54523810700de21440774a478022004c2ac4a098dea1a6c5048547118a291c2c286e9097b0c9425e4a47918a1bd402b8055148e188c36882f509792d8634d88b1114a2e0c46686f116c228242a388bd0d621ada5b0c8ad116222e4039885111822e442a583c1172a22a41ce84930f561c8c3e686b70b822d842c04b958126023426585bf112a0fc40b5837308fe2e4e3cd871f0f6a14d25c8c8c1115a22c445e8a051152132c5c58895171f172c1648898940b0e741bb8493140a11fa5c5c093011a2e2c5c6c36b06ca0fc25c5c093011a01cc428805710220f041c783f0970722b445886ab09a21ab4047808d0fd61fb4394871f0f4a1e6c24a848101ae2d26056810693ef2144408855113ed14ee29d852f8a5e23345c18a8f9692023c046810e8a7b2a3c3f7452f80e601bc297853d0de214b2297c6b900e601bc34e852d09ca14ba5c4c1a10ac52e1e06c816b092a1e9439487b30a692e1605b8b6909012e0e037885101da023c046806f10a22e06077809b02212dfe56287ea96fb135445a40a980de014c054812696d32df43cc4b3d8e521e9424a436d80e601c402a836d16790b5e039807100aa1a7437486e70da22cf416b836d842a06440c9836d0bcd2cf603980570bda17a426b836f08152cce04980910c8218143444aa7918a07dc3588b3d0ac21ef439487c716e21a74553855b01260244046805710221bdc523868b118218942be8393073a22a425f84cb07e222b444a838f06c602dc1b2889d16661a6a59ec5f516d2232258bc2650cd91ac64628b4103ee231435885610bea23242e288a9147a2cf2358c7bd0e521ac42e285ad11522de446046b18f861c8c3cf86b11172131425d88a9142222b2358c531167a1f0c391879f0d621acc58a88c50ab601cc038805700aa014c408847d08fe13dc1bb88a90b66172c5928661113a1b9c599829d09aa06f40c4869a954f07dc4628aa7097e22b458b85c5119217d45bf4b1796e21bc455384bf115a07dc4628b1716ff15843e187230f3e1202553c8a903ee2a9c59e4b7d8e521e945bdc0d909292de61ce86f70d3a1e943e384930afa13e431286e696d31bfc58b4b1583ee02b45b48895091622b458a84cb11522a9e1bb8aa695c72b8c51e4b15919a122c05688ad162a1ab25bbc71f0f3612025bacabf11812dce571856096d303c45b488c500e201540298811091603540688011050a027410b82e909792dc65a088c496df10342714b6d8be61b425b5c6f30da1295e3528a5696d303c4462805310221b1445082fb091603525b0c1c911312d3631a857c83ef23140cb81f70e3e1f2456c88cd16c222640d08b4d11392d9e17d829e96cb0244047807100de1adc1aa869d06652d8e0e4857e96c3024404681f303fa070c2e385b5119227cc4604b5f88b219aa5aec4590ce12b6656c81f696b70c4418e835305ea22825acc283050a005a2fdc5fb16af0de42af4b5586ee12125a9c5ad16a31bfc35b4b4f815a0a7258bc093012217cc2fa8b1683ef07dc44c81a1113a065c4628b4d96660a6417d84bc96670a0425ec6c5114107de0cb8091011a07dc46084bd119a16d40fe455d896a12b44548377115912f60fb88c1097a23143df855d16962ccc4644b4b8bea157a2aec5b10abe17d446444bd83ee157425e47158ff61c525a3c4590a6515762ae88c10f7e065c048808d03fa16dc4548b21115a12bc5a444bd897a23040cb8091011a2cfc45886ad0fd61ca43d2876d0d56065c048808f011a2d1c06b80d9112a0abc0fe8107113a16dc06584cc8e7b1cf40364b47916222e424a84f909fa23443518091011a07cc0fe858b0dde0c4415344bd8aba23043df8b470b6e22a459088ad097a2d2615d8894968f065c048808d03f92d161c980d9092d2cce5238b4083ef231459988c90bea189c0fb4b4395760f1a0fbc7bf032e157c0fb8b43119907de1b9857b03ee22a41bb88ad095a12ec45888b9073a1164598c66b0fba277e40189de83ef024c048808d00e601c442884b50b9607dc59883f09687024404686ad0fd61ca43e3857f167f070c0f94b33918a2cfc5994b418d82234259fc6c10de6234259ec8ad1677139c45a4b3988fe22b259bc0b709052cce0cb8b33166a23324f1c9e30f8d2cd6048808f056a0abc4528a4511392cce048808d0b8e07f2598c1df002a0f02597c1c30afd2cb627288b4948f024c04886f3148d2cae2fa8b209653146445a472f8e5e0142593c1a114792c962658895164702dc2404b2186ee157a58fcae30abd1c4e533855e8e231c4c3884b1d8a0e22d258dc39d09252c6635680b7162b2c543fa4b178d1a232258ac7250901)) (q (ReplayFast.packedGroup 6 0x1e6c3e688050d8223143b686d70a0614042be857f08fe12041ad80ad144202bc58ac10711291db645a8311063a0c5c45088a516b60bd43648bde88b722d45ee866908e60914038806f00e6015c3b686ad0fda1ffc3df8b151706231436088d108b6004c5d3840d065e2bbc37a8b750b1e198222dc81110a2116a5c1cb1517ba22d43b686ad0fe61f943e6869708e60914038806f102221444f78b8306660cc409182f509c617941744b838aae2144038854f03be23042aa88b508e60914048808d00e62e0c2558393077a16041ec8be69707204442889ef0d2e22d4122807100de028c5eb84e3065e177c2f286e70d9a0ba258acbdd116a1db435687f30fca1f343f687ff0f7e19a4239824500de1e2c46886ef015218945de88bd15b2153c2ef88c115162bba3c5c6971022214436186c1114223144f7812309c61794175476d916a11cc3c5869b048a22d45ee86ad0fda1fac3ff88030f7e1db45d28b148153091405486ea962b11cc25580d7014a01bc5c18015012202344508aef0516102456c88bd162a0a9c15c81c3113206dc0f94b83902221445c18016962b0c745d5831311a21bd4452478b916a139445c88ad08e60914408885100e6015c1c98b99076e0ec41c588a908b21ab43f9869b0fca280c3c583c706ee22f45f18beb09c6103430585710aee16ac58a4beb80de014c5f4c0a702492e661c988b509ca22e44568bdd08e60914037805311821ab43f987e50f161f3434d8be900260d9c1d484e31152049422c83c706ee22f45cc860b17452fa6460839310a201cc1de83d9012202342c081c317cf07240fd889888b72b6422d4be58c9e2dd25f1c81110a22d6434d4be18f421a6a5efc5e709be0b925eec8b509ce22b435687ed0ffe1e6c047808d0576225450c811097b703a43d08bd981460b925ebc6f516692f5622c816b0a712f4e4f7869a97631bcc3238bb097a3124c2be8bcf94461eaa5e6c3bd002600541b58bcb85161a6a297c093012201c403987210a5e1a32546c69f15192d6e048808f16b52f263378bc78fca1f8a5e2c459078d2f0e501821497831bc45dfc69d0d712ef603880730a92151c3304ad38d5a2b4c23f4b299652124a5ddc6a509412ee6142869a976f185404980910dfe16e43464bb588d612825d9c547036e16ac2ba4b758d4a1b9a0fbc69d0dce18945ba86470c9e232446281f717512916048808f14892b6656c88c48e7f1cfc0364a5b94b61ab25d8c6a30dcd2ebe30a8b6a975b2a5c29a4a9182d62a425d5c091011e0c44189835511491ee63dd87b8974f004c0918b6e88b7116c45e472987de22a2054c6f101511c7e1b9855e81531bcc46686cd01260234039807110a2015446480a90d1e1a4c35286a305c622c446088b5174e231410b8627002a06141e086c909ce22b435687eb0fda1ca438f87c70f361efc55f847f11520dcc2bb83ef117a2b6656c8ba98bea15825d3c0a90d9a1a4c172868f0db222d426f8ba18d92179a4fbc581144a125a054c6cd048a01c4037805500a61bbc5d382e305ca27dc09380a900222e8434d49f789ba048c4fb869a974f23345d2c28114112e8e34c840913e20b8427149f780e601c4428881113ee27bc3304ba18bc2085a391c7ab0e461f342c04b29958a1eca122cb29048a01cc03784e709da149a21dc6a108752e7640187dc96532ca4122807300de139c276852a9733231458ec6270af90b5e37886710cde17cc312862705ae231250dc1a10ac10a4e1b983ee848b015c0298293048a144428c84f6848b0a4c45684f900ae014c4688b1d117213dc23984d709b209144648b7117321814049809114361a243128b9d114a2e7c40087290f7a1fac35688cd0b8a171c2dc86d11152226445e830506ee2e2444e4b9f8122023c5ad86d6973b024404986050d1218945ce872910022e525cec7b30fd61ab446686a10a6a05ac44a8b9b89721ae250dcb990c0a214440886750dfe1c142f388cd114a1a5c4f786ad059a1fb444a871f01c61e6c50d4b998c0a024c04887210c4a1a3437f8705119a229456b8b95862e1b5a390c09301221a2c3648686848b015c0298b1d09ee136426b829308e622e44688669115a13e403980710d82231412288cd0e4222a45a387b50e3e1e6c23f837306ee22f430585490ae2179c2d386648e43234436188a10d8223144568b95118218b43904b978126023402b881107de0fd41b98b7d0b7e1f1c45e838f0e5227343de8a498be6157a390cb95118212d43508093011a1c841f783f506e62df418fc31f08fd1c8642888110726127c1d48a030d3627bc05580ad090215f418fca410f310916356853d11521b0c45086c1118a124442680830fd61fb43f787290e3e1c843e388010f361edc23f853306e611445cb88c10c5a1b5c2bf857d048a0c7c1ad83a3149201b25cbc85110221a9c2a783b106e2280c34d453d968e14f43564b95812602341d885b3096a0fd25c8c4b50d752df62e58b6311312c7658e82928db7201429dc7f10f9514be3028666852701cc03782930a7614b2149c2930d3a1b6c37188cd0122023c1aa84bd856a22921b6c12d0a690a4e03780730a76149c26b852f16fa13e4428836d097a23342688b91050a03bc048808f011a0ad408388a505261bd41ab4b91913a0abc4664b8b839a15fa5c1c28314130abc44e44bd915a) (ReplayFast.packedGroup 6 0x2b412284fd11a201541f7810907260292122c0ad011e0234297849480ab22d402b88cd048a01c402a881110a21a8c5d888c915b2153c32786e70d92179c26d87208107015c46689e500ae233404184bc8a5f035c0834083916a139c02b80530922139446688b901061344456808f011a14bc46884fd0d5a12543f680d70ffe1e6c5a484808a5f2f5c46640a988fe29942b14083917a020c45640a581ae125a041c84d010620343568ad30fe61fac1b983750fca200c31f87cd0f4a293c4fb40578a5e232405288c1015222f402b8053116a139c45684e5117201c40398bc111a2199427e862d140a2f4445483930d822e5c462445b979e124a054c0570a5e014c45a84e5117202944608491012602344288073015222a41ce845b11a21e2c27e8b2888b7015c5e040f39702043a02bc52f1192014c45a84e7115a139445c80a51182091402b86f10d3a1bac07988a5148a0c9444e82ad112a132c4548b6508b20e7416b88bd0b820aac44c42d786ee0f1c0fbca6108fd03ce02b86f1116a1a7405288c10a5e232427288b909ce22b40fb87c90f961ffc3f8879b05ae22f423f837701e507de29788c9116a139445c80570de21a7412280a51182014c22d879d0f3e1fc43f282d70f8622f40fb80f39152132c079889488b714bc46488b500ae1bc412280a51182116c02984e7115a024c046857d08fe0e4c1ce837311522df41f842d78fc21a7437886b70b7e1704454889908b2099416b40f3971e1ada02bc24500a6029445a84e51172139c456852f0aba2324038881100e6015c468866509fa270436487030d662294503880510021ac43f8880306e627341c5879d0f521ecc24284cb092a14d40798894940f0294460852f119218b445a84e51172014c4fdc4fd1729270605288c10a5e2324468862d116a139445c805309fa139c45689c1114a29145cf889d100a20043f888030f3a1ecc592878b1151270602980a5118222d427388ad11a214bc27288b909fa23243168b95011e023440288010fe2200c3ce87a90f66120424a8535015a03cc06b8b148abb01c403988c50cc2279c5a0452f80a62edc37f88bd0a5e2ccc553855c8a5f22d427388ad176e22f437f805309ca22e405288c111a214bc27e85c5140a22a22aec8c5116a139c4568bb7117a014c05288c10d3a15742e288a906ee281c5bc48a18d3a1bdc35a472984ca19c231fc093011a0e4c1ce872888b7189431688d10d3a1b9a054c5bf07ee0fd41c183c0814b02a434f8245138202a445a854f08b61a64408885113f6136c26e863f014a2282358c093011a201440087f110061ea43d98493168e0e4c589463f842617bc36782e888b722d4273845b165a22e454480a90a9e1a7c02982450d3618fc20484e317d62e8c36486b68c7f22f4456854f0d3e1244408885100e6015c1c786b1113a2aa445483bb06ee166423f863f0c9e1e6c558878a9553024c04683f707e2132c5928393112a1e6406c88030f4a125a358c81110a22d6222dc0a915122aa459688b90a9e22d434f805300e20154408885109ce182c45685710ae60dcc23f87990f36200c3ff87a50f6a1ac432788d10f1613f4454849307060e4c361859f1142060c501845a8d63153c2cd86b10e412aa604980910c7e2aa2548c7f10f392a262d988a90b4e22f42d680a90d3e014c45a824509ca139c45c88ad06ee11fc3cd87ff0f6a1e2c4e0c6f10c9e1b9a3c5c8c911a21db627e8b46815322d446280a90b4e16b42d988bd119222a42fa84e7162222b2054c0a9118a1a7c2ae46b1830627ea2aec55d0d69161e3f887c081532314054855d8de22d02054c0530d3e02a435b445b93f61a6a054c5a70d6222f2029c8b5048a01bc42888b108e6116c46686a100a612e405484ab17c222c4122845b119a22d405480530b0e091445a88b108e6116c46686a1015212ac34b8053096a22a425c889509ce22b4408885113de152404d88bd0aba2c1c51e8197053a0ab444e458788e61a8425584b900de214403980570ed902a6458845b119a014c25a88a9116a139445c86a110a201cc1c980a906d60ef42c3854f0a8e232446288bd08b215742fa83c70f132a242af40a988b6233445a88b10d4211cc122807110222144039869b0f12138c5f582dd05c2280c05483b716e217c44f886050cc91e2612288b5116211cc22d88cd0d421a6c1c98053096a22a425c889509ca22e4048808f00e201bc02a881110a201cc02b8367081a0ef450185871142232422c878b0e421b3c364860b17ca22f4199855d06a60f1c4528a910f111e2e25a885100e60d9c1de8057081a193c052c6c311a1014e22d88cd11621a8402986f10d71014e4688245116a22c422d88cd08e61a8425084a509ce023c046807100de0154029881110a2015c5348331014a1e2c34d40a5814a1e8408880d305020a0c4e0801706ce138a5c1c6a10d712d6e37d86b88bcb17942714b358fe21e2222dc8b108b6232459a870509791c8634d85e70bd210240c88bc28b0f22d4239824500e20154408885100e6015c1db85870d36280c5f584e3081a181431f85e9032208522c3c5870b1e1c823b6c0e90937004c0518b6e88b722d42738bdd0cd222d4426808f011a020c038880d00e622b427288b908b61a3c34986a709361a94460866511a21ab431687ed0fe61fbc3ff87e50fe2))) (q (q (ReplayFast.packedGroup 6 0x25ac27e84b195521ab21a4c967069225bc2db8bab105221b44b3834912de0ec42db89cb0d4e22b45b8850f094e12ac25b84b1171e09bc5804b8f869e0d54179815102e9143e4b38b71115a21b41a4896f0b6e1a9c1d888290a1e09bc5ee8b8e959b18943148acc8a1f0ec42db89cb0d4e0d3c1aa8b9d05de0bcc178814d01d205d400884b1038212840fa850f03aa02025b8c82910da259c1a4896f076216dc4e586a716e209bc5ed8b0109552b36566897093971a9c34a89c913952f6e5b8826f12ce0d244b786a70b6e0ec45ed8975179a2f7643688ad105212dc01e80e507ea0fcc0408421087a0e3c23a84a096e3259c1a4896f0b6e0ec443688ad10522e745b886a7115a0bd438387c70d2e1a642cf84ab03aa2c025b8c829115a21b44b3834912de2e7417a8b7106992f6e35385b717212e7635385b7076212dc01e81fd03f60fd40c181d51396129c25080e5087a02021a4c967173a0d225eccb9912212f5e360897097a725cc13b8bcf85ea0d3a599cb3305c92d0635085cb096a1af21a4c34916822f3a3cac45d0f2a01b25e7c975179b0aec46e4bc3941a25a2580c86d115a2c04040851b12d12ef610982e289471a4425147c785ca2ccc1a645eb8752129a1a4c5eb12ce12dc01e810f02de0d243e3477b85020b8a1a4c829096e00f4086810f02720d245de897502de22b415789110502276c05f82e3024e1d141138a0c8ecb18b41e181e10fda1fcc59f87ff0fca17fc30087bf0fc61f3454e8a9f0386073c1c981f3032e158c1b9835b06f60fbc3bd844f0fd219bc3b28266977b1a8453d4bb7813a0b922f5c967173a17aa5d5ca6b12222e7c5cc4b9d94d624445ce8ba5855a23725cfc6a117212e7653589110b8612dc5cb8b99855e25d25cbc6a10d7529ae0db87448bd721b42f58a6b171f0bd41a88b59029a03a2535c5eb12ce03943e3c03d096e21b4456882905ea0d3c1a8826f04e605c40408065075a117c1f7837f15f917ae53585eb0f8d2e06382897296e305341a48bda8f8f25dc17a87c716b30a245ec47c790da03a40a98b8105cd17ae4b68a6b12ee15ec4b3886d105212dc01e80e316b225cc13b85c903fa07ec0cb81c30306005c0ef83a9049e095c1f983f506e62c3c1b2867d0ac617ac3de8971100618d43e3857e96b3259c071803d01ca25b45a0897514d625dc456882916e21a4c17a82e305ca2d642fa8971026e082c506812696b318b45ac4b81915a20a4360897112d22df61058a0c96e329ac4bb8967168225d40718b7096f30ea42504b7190da20a4360897112d227bc239869b05022d96157891094d7259c35286f514d61baa5acc6ad167f1fb43f987ff0fca1efc3f187cd0ac219b42bf8197167d2d2628c86ee967f097459f4b4588e61a6a5a0c967167b1a8457c4b33829604c40ba4b29807a05cc263810e964b19b40cb825d03e52c562e086b6962719ac583cb9d0f8d2c0628b896895f3172c5c84ad985de0bcc0694ac1880a0dc2558c6e90dd6112c0ad8080955713f424a4aa9967a1faa4ffc3870ae104d617582e3026a27fa553c249049e0d3417989fe952b01b4297872a94d714644b446198c322aaa4fac625062221b4456882913ea25dc36b896913f221b44568829141a1394105896b13e213f4501896705d21a84239812317a527d619689f494cb099c036852f0ec11e063fc878094b3018402f8622946f13d42798064946b13bc5804a1594b216024f2c29d053204f4068479d946a19ce01385748c7f1094232421993ca21d43508a650f161bdc53586a114ca1bdc4fb878b043219341258b750a221e742e389e511f6086419386f70d420ac415b86b9097223621e2c3c50a6508663c586a114ca2a5437b89f70102148c19481590c7e11d41de84a9097208643398a150b722aa250ac6f70d421ada339c6a10f510f5e0d5857284331a8437b87a90d4229943c580810a462a540ac86f713ee18fc23a83bd095212e451b814f07ae0ca450a8219127e237416488f684331a843c586f713ee2a544f28a650102148c3738ac903ba1a6434a8ab10ce62dac0a084f700ba018c4e58219154e0652558c6f70d6d2a9e0cb80a906ee257c52ac6c5124d18fe37b86a10a461b9c3128159146e0ca43c58a65142a279454a89f70c7e129425584b907262abc1de836b0d362a9c5b582910f861adc2e38a551553251c47182c911fd29564c688fb15522ac452a82c9127d2ac6164893c94ab0ddc01c8a5495530ac446c4aa78ce61ada4f2c6a114ca1e2c37b84910a3211cc37586e715922be4326808102aa056427184ab09d2279254ac6a114ca1e2c37b864717622a342d686e90a4612642d08a89806a2a5253fc64d06561ba2532c521143929861bb8956940f008c013848e93ef1a8425a8a7e93cb0d9c20649c190ea02023e1c5b90af11ea62e386b68f3b1a14345861b08c91e6e15588fa8f171244029473b8d8a2602390c88d01011ac634e86a5130918fe5e684aa8abb263c362892c8a5f1fe439d44bd873a020a122c361081902964c984bf12ad020e2be8ac10abd015645e808300ae233445a84e500a6139c4568491012602343568ad300aa1fac1b98377112a134440188a907de1e945a240559182014c45a84e7115a015c27288b9119a024c047808d0d5a2b4c3f687eb06e60ddc3ff880311521efc3cd87a50902) (ReplayFast.packedGroup 6 0x25c42a785a283d70e4c1dc871f12cd03ce075832512ee18a44b8854f0a6221b44568321064602040f58ad712ce133427e80f316f6237256bc62912e218944b48a71080e2aa616f85f094cb25d41d785b7159a2b5c36b86c109fa25c44b3854f0ca22a621f5c0eb064a25dc43688ad06420c8c04083eb12da1f3645688290d8225c44b485490c16101c5be85ee87d71c144b7870312ea03ac192897710da22b41908323010210b4188833503c222ac435897307d6254c3e687ef8e0e25aa3e6c62d08b21ab43f987ef0fca1fc43f187cd100a19bc3358a9d0dae08840e787658a0629921f5c96f01d60c944bb89730c5a1c0c4ba834310da22b4190832301020c44383896b07d62aa43f888050d821b5c3b2897109f213f44b4896708e612dc1d68a710956028c0744aa98f962a740e182bb155207ea3b2c6d709f213f44b48967075a11cc25043eb8e0e25ac4b780eb064a25dc316870312ea21b445683210646020418888290eca0fac3568b3f0fde25a42f985f50fe225c44028a0d080e1b5c10584fd0bde259c4f7812314e11d96381897516ca25bc381897501d60d0c1928977066a22ac413874503e21d943564ae7807a044254cc6a715312b660da85728fab1ffc3ea45458d3e151255cc69d0dd1182657386d08c0f181c30480648ce32774368452f84160b8a08ec4590a7103ae075896b115a20a4297811d179d14be1398a3481d704740758bd283d314bc03640eb957225d407589530d5a1fcc3f287e3023a11640f4866f04ba2f3a0f4cab912ea03ac4a986ad0fe61f943f184590fde1fc43db853103d2047445688290c4a18b4314896f12e2153c56c825d04e619c42f985e705ea0d4409d841d141a13da56ccad906a92a9e115821683d307a44bb4a03965219aa0f4cab912ea07a45b249db884e15da1a4c44f0a6d07a655c8975023a03ac4a9886d115a20a4177828114d6276c1a7835112da052c12e827704de05844b9808103d225ac0b9851300821bac34786a3165217345ee41e988b21ab43f987ef0fca1fc43f187b70cde14dc31284f90dd904765c087070dea25dc55c897501d6254c08e8967069225aa08ec6f512ee07a455c897501d6254c17a870712d6116435687f30fde1f943f887e30f6e2e6443688ad10521894316862912de25c4353854f0b3214e42cd83b9076e05845e68aa70102280c08e41e9957225d407589530dea25dc17a870712d6116435687f30fde1f943f887e30f6e07a45ccc66f04ba0d3456cc1610a7107a655c897501d6254c17a81e912ce0d2627e853c83d318b44b7862912e2153c3128ab912ea03ac4a986ad0fde1fc43db87f30fca1f8c22c886d115a20a4353853902c20d3412e826f03d219c42d185f307720edc1a4808114062b6208ec11d05c91cde02887b10e6d2cce53e87e095b30b94109811d823a005a55cc829115a1c0c17a86d1069e0d44118842b02760192505c6a117351efe4b488ad10522bca38ac71500051df63d8877c8e2f099c02887170ec50d2655c82e281d70d245358911174a0d24535891101d62ac45cc471f89fa124a1a4c71f11ba0d2450547798ff61de21a4c71f06921a4c07588ad0b961afc26282f516660d4238fc3490d261a3c4b680eb007a2ac44ba8ad904ba09dc137897316522e743568bdd0fda1fcc3ff87e50f7e1f8c338844f0ac2065c0fc85970e3e0fc25eec96f10da22b441486ad167e1fb431286270ffe25c43df81350ac2084c0cb81df03f12e760758ab115b225d40f78b8f8e8a2d92594c5f316030bd43684ad981d62ac44ba834f05de2d92558c5cb0a1f132c35f4349869223742878a0b857625d2287c0eb143d0d264b680eb069220a4580825d04ee09bc4b986bd12ea2ac459486ad0fe61f943f1850f12de16dc5058977173a1b041a88bb712e20bbc179854f01a60a24050869a94171ba4312864f0cda17d44b8450f92ea1ab43f987e50f9a22ac413886b141625dc54e8a9f07420e7c512850e941721b44568a0b0dd52ac607586bd007a0d2443688ad1052035c55889770a1e131c0b9811115b20d4235ec5cb09961af2580c0eb069e0bbc4888b991397172c5c747c7813a04cc06940eb8f8e0d2c1a4870301d6272c5db8b0097b706140e04bb7807a041a4e5c9cb0d261f1c1a382e305ca09cc13783490e061244348868f10da22b4414809d0266034c03287450352085c5db837f07fe0dc41d586f50d511f1e4e58bdb0d2622b438382f50f8d2f6e1a4870312ea03ac35687ef0fe21edc594896b0dea25dc27e896b05ea0d340b08534979b06340c582e29603237406c8b009397272c1398bc3915a20a45e14bb794062edc00b4bab807a132c0874a0b941625a2554c03d11b9272e17a89cb069a1c0c4ba8aa903f61bd44bb8b8103861ab43f987e50f9a2a744b781d5179a2e7643688ad02de02041d786c112e2153c328859893970d242e589750d5a1fcc3f287cd0b9225cc2db896f1156209c43586f512ee2a7c54e83a1073e28944e54aa9807a2f32075c349092221b45ce834716b203bc0a980eb0d260b92075cb9d068e21b41a4849116b203bc0a989db122203ac5548b8f17312e76436834909222e7256cc09b15b12e7617a834d16b205340774b8f89961aea5b8c64f0ddd2c064e58b0095532aa4580c6f512ed2aa62e580d70692272e383850f92ea)) (q (ReplayFast.packedGroup 6 0x15d42b8823503752f86132866e97bf26d422c895e97bb0e745e84bdb8a8e169c34f859897a7151c2b84ba78d3e2e9a5e7c4c30d712f0e22c83cc974f16cc35a4ba58116021c29b4b9d89ea13cc5cdc9dd06121b424e0c8b51381000e1be80030efd2e6634e86ea971f1b0c4ca4b81883a109c1b8471b8e361d325bec37908fd2cfe59f82cb058223ba59fc8f3058a2432594c2b9055e23ba587c6c312592c164ca898909fa25e2580c2050bd92bfe21e844707e92bf6519836b094d04d6109813495e7115c228873c95af0334181829a91a70aec15c88d2959f055c0934acd82a205d2557c1d70b45181e10986070bd12aa630385e694eb01fc2218a658be2204410a4a45888e110c1b84a33806e00cc2534673804a19ca518c525089614ac03d815b0cca16242534a2f80f614b2515c02500460a72294c55705061a6a292c52900fa1492512c07900ea14b2510c6750cf2179a448c46f0aaa1a6a446c38107dd22260ad80ee910b15442cc488185061a6c0c4829890fb0a6c15082830379010e046804290f30ac415988d290eb0014003828a90e30364470486d827e123a430c011050a2182434c02500460a82432c037006a168a407c185101d2186062885d853a0a6c11981bc90b312fc42ac5b30d7521462048370909f16fc35d48118bce08ac2f8480f844e06ea00bc843002d202e416884e8fff20a43ff47fd90421ff23fdc8330ff51fe642387f88fd3212c3f447d9907e1f623ddc8250f751ec640c87b08f5b204c3d6479190761e423bac8370ee91dce40a87728edf20743b7475d90621d7222ec69f08b9020640880808eb720443ad4759901e1d62018c02100611f9601287e4872f091c1cb40438042010a01fc021007d0106010804080770214014803a8103202c040400f801e0202006c00d0101002e0058080802f222400b484f90e2005a3ffc86d002d1ff643280168ff721e400b47f9911a005a3f4c891002d1f6644280168f7721a400b47b190ba005a3d6c855002d1e4644080168eeb21f400b477390b2005a3b7c861002d1d7643a80168eb7214400b4759909e005a03bc077002d01d603a8016806f00dc00b4035806a005a018c031002d01e603c8016806700cc00b40518ee60142001c77300051d563b9875880db1ec403647358fb21cd238dc7d90e351c663f487188ea71fa43aa472d8fd21cb23a7c7fb0f211d2e3fd875c8e931fec3a947478ff61d223a1c7f90eb51d063ff876e83031dd40c040998eea02620a4c7bb02911ce63dd87ac8d8f1ff436341818e9e06020a4c74b029102663a3809880db1d0c03647358e8201b2028c73900a11cce39980508e371cd402840038e36000a38cc7190005280e2ab8a3093f300ac5124609805a2882047c08f0c11126e23d849a93eb11ec5d349ef806e2c12401c70515e520063138abe8fe30a0453a46498aa619223f7c037146505b6043816c84cf022413341a5803a06921d1c02f07450e9601783a486fb007c1be437b803e0dea22ec553145d00ee00c803a8177022c22e401b803602ea3f2c22717b51f8e3818b00872f02441cb47dd8e06291231fc0930c7d1f3601b8aae8f97009c57f47c7804e2bf23d0c0330f410f0601b83c0877700dc1dd43bf806e0efa1dec0370779010e018804288d3024c234446581261192233c09308cd033e01180ce81a3008c06840d38046034a13dc09104f509e6048827884ff024413f4179811e05e201fc031007d05ee047817a808300c40204175811e05d23e0c037145503a601980e881db00cc07641dd806a07720ecc03503b103be01980ee8717009c1c540d58046035213ec09104f905de047817683b700d40ed41df806a077a1c7c027071d0e36013838c8723009c1c841c1804a07020dec025037906fe01281be837700940dd47bf80461f1a122c41b04891ece0138b0e8f4b170435d4543835206cc10b4397844a09f20f5c03d021d03ae075897516ca1d140d98bc281e7117c1f740eb915a20a407582770e16150a075c0eb072e25aa075c9730e0603ac1928977062203cc34f896f0c5a1a844b384fd0dae200440187b3115a20a43d28911168e254c5588ba481e703cc075832512ee21b445683210646020445688290d8225c44b4854f0ca207aa3d2c2f514d61e94368874514b210ac0d980648f4b0a0456741eb880e27e42f340f383d603cc3df454385ea18241ab43eb8d0a10fc346439789ca25a20f5c96f12e607ac4ba80eb064a25dc31680f305ea0e5c4b68b290da20fac3f887c10ac2065c5c743eb915a20a43f0866d0d8209744b88357027627721cbc0eb064a25dc43688ad06420c8c3e6808083d703cc0f58a1f12a507ae07980eb115a20a40f5896b05ea2c0435c8a350a8608c41ab41eb96520c944bb862d10da22b41908323010210b418888ab104e21ac414845903d61fc43e58a9d153e0e741cb89670cd61f7440188010dae1b041f5850312e227bc04a8a2087d70c944bb886d115a0c8419180810d8225c44b482f5080e29c44fa8aa883d71f8450140f38e0a1fbc381897512e603ac1f5832512ee21b44568321064602041888a6512a6116435687eb10061e940f587e301e62b323f1c6ad0fe61f943f1866b0d8225a42f989710e3f101c2a786510bcd03ce075886d115a0c841918081064a25dc1f5870303d60d14312862901e6) (ReplayFast.packedGroup 6 0x2076362881c93df1bd44f746318c622a925c9cb190f612dde25b84a490d30b6410a40598012001c00280590ff20ad415787fd103231bc4344a3b842217a2514cc690dd5281e63c87fe82af05740ab82e690eb144c50e483b82b2041a2edc4b30e1a1ae202cc059103221a41408a3b00bb31cc42540598bb6017438187011076204c25c805900460084088810d01ca05da42ac1f903fa092413e483b80ba1c0c15f882080bb1a4c02e86b6906f09940e48c510afd01762ed84910012001c002883b106e17043b985b9002e169c3c88697004a01745038c370c1620fc313882917fa02dc0e4857f16ee1f2241dc83b104a176c5038829092221545fe80b706ee299c2af85f318de1b4242ac8210bb61a4c15f8bff0d7120ee2ed8693096a1ae2416c6e90a46148419380808bb7311c2ed467389ca1d722edc82d0d261a6402c8027004600840048007000a20cc51485db0d72123c38186cd1052208443487b11726204c088810d029a05da2edc82d0bb6212c4198005000e0024514869710ea20a46418017190220ec42a8825168e1edc548867318fe301441b46738d2e19cc508883690ab28a43498009000e001442a85b30f5a1adc38186cd104221a45c987b0990320cc0048007000a005c4148a2916d21eec26587ad190231ca641c82914521a4c34b86ff0d6e31fc2e28837180a20925c9c16b17262c8a640c009000e00141408b850f6130160048007000a28141bb883b08fe16b452f8c05002d31fe004805d004a156c61b85bf1086209263ec377034202a263dca05106d21d60028007001231e22edc82d10ea001400380090bb622243788833145231e4003800500120a043d8869300b2008c010805d105213dc5c2851d0a3e13644098081020e0cac0bb86e905ea094c1734c7989ce1d7243ac005000e00242ed887518d3147c3ae48758bb61bc43498c690dd2112c293805b10e931a62ed805b02ba31e4293887590ea28ec6344c798012001c002851d0eb92b262d983ba8bb71bc434b805b004e017401289e71592176c327864714761b4431185a70ae9176e5648009000e00142ed875c95931a4c37886eb18f220840048007000a0a0415487b094531a4c34c8009000e001427c84fd10961d7437889e70dd62b2412c85db065a0b74040844509c5176e34986f10dd631e44f3825914521a641978a3b00fa055436886610bb6138a63cc32510ea28ec4344a298dee28a2564c6930d32002402e84f909fa212c37386eb0c9e196432d8c7894531a4c34c800900ba28a456486eb0c9a192c63cc40d010231de0aa84e28347308c0d1819d017231d61bc837513d931ce361881c908700240038005106e210c2d38bdd0f2131ae3288a64947731bc34980590012001c0028a3b18d61eb2638c155065d31be0038005060a0bd41454a078d3212b45034c6b90ea21a418282b3104128ee37886b9004600840028a3b18d612e4444810718db05440bb4c6b93ce1bac12c832f02b2053c0834c6990d2015c506460f83461582306c60f0c1a0192633c0cb05351c8e391849695772aec1e649d1873e0e844e84c6586160c340324a3f8da20c2c1868a3e95a31b442b9814115a1318e52f847e98c30d7c1e04c5f826e0ba2120c2e504520baa0bfc24102fe080262eca7705d209445534c5b836e15ca62ccb1718af2a1c3ef4c55882224ba629c8b9001a002c3fd49eb833a27aa628cb070cd9313e0a980e8989b15442a987d89897170c01e83f294cb1a5c5324c27801a003c0194831894e111c3e6408b89ca22d44184085811602146134831906228d2624c3d306be0e32623c4e5106131161b3844107752ea60d08ba894df13c462240898116022230fc61f14dd311633883071469310e017802b092d1e5e028879697db0de42ff8bec98830b1415e894e9817302c6104c0d8c0219b20e2c1c50afd302e3618909181a31043818c0a8e5b1cb43994c35986a0f1a620c6c312120b144df49db8a92276c620441788ae105c3354c418a9215dc2b986750b7627341c54c3f8d8a26e21cac395092530f60b485349877139c4ca4c398996213a61bc5730aee16fc1c54089811219ba579c08b15e530d65628784972f12e45cb4c338d3e215626588549863116433749d9896a276242cc69f10b11d361c983708e3715dc2fbc80f0bdd05b605c8480828714d4299814302da115c38d445588aa17dc335403980720f2a39ac16d0e6a1d32617c4590cd619bc1108266978700bc0148bc310cd227644e800b001e00343d84c2d88d6123a615c00d0ee530a600687f8812f025c24a4c27879e229a612c0b3051d308e0598480886b10d42494c0d981a30863618922983f1a7c2d14c1d923e18b448d4c1b923a18a448f4af595ea1b4260cc3770795305e1bb8ad2982b1b0c4d04c13933a18a44cd4c118a9215ca607c18b042930365c786c30d8a26e448488d110962e6c605c2bd12a130261b98ad29803132c6004c0783d21cbc1bc8484980b1ed45a34ba7896a2e9a601c62d1291210e41b860b0c2a20fc3148842980316fc35a4bff8972204a5fec82d1416204a5fdc4cb174d2fe62ab82090bd12fde273897697eb003c005803497e71524307857697e300e41e74bef8bfe115c3354bed834215925cdc4e909d62e6a5f5cb4711e92f9e25686a10d692f9645f887f0e79114e229853297c7)))) (q (q (q (ReplayFast.packedGroup 6 0x290440088c50aee338602a860b1179282666f86ab0786174c02a88bd036e282266fc055117a16f465748a580aa185445e47dd8fba229266ec0130249336e02a88bd0b82024404681b703f933660db829899af1a8c34d418d83b2063434d4cd58b4e1a7c35d4cd3830a06f2545ca8b07dd2a5654a803a99a302b41504a5788e6295a667c4c101962b9a666c6f5065d332e0be85608efb1df43b34cc989fa2dea663c6010e5d33161b383bc990311dc34d40558ab6015259cc09f0d352b2e140869a94fb19942f44a2784be320245ac39d109b2b2c3c2480d8662062c175443788f21a6a21ac43708691dde2fa8b728eb70dac1de466786d60f02049c09300a9159e3568a270ac5024e02985470a9601cc24883c10a92159c33388c900ae233446088c50126023435687ed0fe6297c511880111520fc41b983891671199e049809100e201cc30a86870d1a1bcc333456780ae23342a388c10a92231404980910ace1ab43f98a230eb623242dd88a900a60e742be8b4d0c4a234437986888eb7015c4668547118229f435687f314461fb452f87e10a9a152c3ad80950a9223142ad884d101a189c2be8053116a1394400839f09ce22e445488ad08fe170c20b837d11321ddc661c1c50e21330609182e88f2f077c0f940bb825a1e5c05d4a7d80ae29f44664cbf86ca0e3a65ec26508b219bc3f0853b16c532ee22c83770cd6315c2af4cb986ca0e3265bca870f4d32d619882e299672f340ec4cb18b5632be15c8898951f32bc06b8a8e8b431a3c2d04caf80e201bc03986ad0fd62b1455589c109ca22e2656c10f0222026c0774c6187ea31841fb4cab87820dac1b385e68ef70bec3bd484b8d46212a654c13f0f96329e00980d0994b084c2f74c9f853a0a6409e8c9e99470a0414c82f985ee0be40324ca18506153414e82990ae615d409e8429193f08dc0324c9d84220b8c12c85e899371a4c17282eb028208a40324c99885605040324c978502319a64ac131024d324e17e86d0992307542cd4c8f86521baa646c6f50cb60c9c37445db8d42176a645c70504ee1a322b2c01f003a1592559c0b9187a2acc2404895912a0034007800b0f59322622b8a28990f189c48e4c8591de0ac44864c8387c61f2a640c2630e7928fe1ad8492800b001451f4c65800a3192613c005184d187e002861e8c1b00143064671800a19c25cec00517392b460028ad095eb001457a4b9b800a2e6a578c00515e12fd60028bf48c0f00143034135800a04d203bc00500ed28960028a24955300145544075800a01d2019c005006501e60028078806b001401a4a33800a28ca01bc005006d2196002886495fb001457e408f800a023a51bc005146d18660028618946b001451a49e5800a2792585c00516152c0e0028b02950b00145424b0d800a2c3257bc00515ed0c260028308900700144014a0d800a2832500c00514010196002806493bb00144ee46c780da1b1a63fc141026e0b9a0d1c1a3090131ee4f1880098e7189c5ee4c51873a2d0c58e4c47883e1032616c41b081521a61148868980b08bc13e4bff843608e2583c13f09ee123424583ee94cf089c10a4a2b94ce1bd43f48a2b14ce1c0c3fc8745000a1d6c3ae8a0d03662ae615c877294cf001455c8b07060a01dc3ad86d114ce08c4215827b00ca188c09f8bfd836e0a8255cc005060a1d6c5fe86710fb22ffc3688ab90fd20c94362876e97ff0c141a74bfd89d61d725bfc13b02e92c9e09b8126960f00143ad88030eb92ae6533850494df153c35185a294cf00143ad8613141a1d724f6c00513d928ae361876e8a0b1b043ec431b8a0a0c6c36b4a2989fa14ca4f5c37906ea27aa4f6c70714dd06660cf819913d9210e05b88429097193c37448478de61ba2421c37714ce2c9a419c3bd09550d261a483ee905b1bcc37548298e061ada412c44b0bcd208632a851d0ddd2056125827c90271bbc33a86ea8e5b2c1c337467394be2842002c005145105361328c3080bb02cc04c405b895e30b2013c72d0075009612c83308047084419582ea8043053407740098b6a1aea002c00505522082003ca5f164500160048007000a19cc02e8005000e002401188470e0600943a287b100b6212c0138021055a1eb2013c8330e06001c0028009004a1d143d88027055a2ff2013c2f50e06001c0028009004a1d143d888151026130c2658829004e209240ac009000e001440a8a0690331a3c35a481589fa2e1202cc70b0b8a1afa011c05d00b2008c01282af10320bbc14f43f983b2168a1aec7050da10d065bf8496804f13f40138009000e001401286d106821adc347869f0aea31ec3c8434189fa30144214021804600840028a0b022204340b780ee80bb016c02e408186ba0fe202dc05b0dea2ffc4238ab91456001402d882d11122ffc4238007001231443d882ad1026020437a8c47102a15140108025064e077c1a081f2905b1bd4352882c9457016c0048007000a279c5154c6f8d221b9a634c3a10af9207606f849480b7016c0048007000a2074515cbff0ff128a640c8059145520fe37a86ea903b0ca40048007000a1a7437d8a288103008c010810680b7016c12986571039016e02d80070102195410b881d907e016440e832505ea0b8a628c05900460094182829e97ff01641578bfe988f01641558bff94562062552c2ef05c5) (ReplayFast.packedGroup 6 0xdc26a3c065060212a2607c1a9181d351621383009a871a5c14e4d418a8e16642d185ab03b134fe2a385ab03561e7269ecd390196109c51b8c651a7706cc150402782d205ac0134d398196016a69bc5470b56166a69ac7b307e131665d485f518b1211e3268846819f123c43680ce9a6709bc0f94d31876e00da697c7830e6534b6005800f0fd11d4e3a987329a5710244f24d29801600da693c00f001600344054d25827e0342691c1fb03f208b413e4d218aa615440194c7f850a0a0c3f442478e060d3c215823100ca04dc63f82e5048e0a1c13d8605042d347e1a7835104e604ec0324d1d8bda179c0c982148d030ca4374434186821ab2254c0c70535128e25184a88cf31a0433c823886030c0c18080649a371adc35c84cb0ba1346635084ad176914be17e852e9a2f0aec15a88d89a2b1b442798c649a270c1434982990da2344611a8d0f8856188a686c69f0b6620a2685c703173934260d48298841f083c0064d078d3206b4682c30b053d340e2d1859b0b520eea680c65b0dd133fe1748155024d0bce17982f100c90bfe17f82fd00c933f617f861e99f70bf451b4ce3923a1b044914c9985be338a029c0531931326e0298c9a9947014c6514ca180a632824f7c05313dd27b602989ec800b014c0024c6580a6319230fc0530c3d1836029860c8ce3014c3384b9d80a62e72568c05315a12bd60298af49737014c5cd4af180a62bc2303c0530c0d04d60298134801b014c006400b80a6002a007c053001d186602986189617014c5854b0380a62c0a542c05315092c360298b0c95ef014c57b430980a60c22401c05310051fbe02987ee807f014c01f404180a601023e0c0530f810196029806493bb014c4ee4b2785d20b8c0aa8b2699f3014c038800b001e003401b859c99ef18142f64cf58d3211bc238829d035200ca679c05318ca1b4411a829e9853014c0078c288e43014c28e851f0e4128de0298a36993f014c0db8c5b0aea10a464f43898d1e1a441c442f980a60be2678c237046a0a82677c0c710f933b602985b307e20fb4265803e99d7014c4ee85e899d3128425584b701d128360298a0c99cf014c17e8a0c9857014c0078c2a99cb111466fc47309c6295c61ac1371675303634986970b3e2214554c25703b1298661a8496946b004c008838f00c6070236dc6d70db615fa0c8c1910502337a0c8c19119c224b24f2c5ef0bce094c10a48c584c6303240ac2b311ad1af6029800d0016003c3b7419199c22984182894303220ad44c942978bce33942f6419180a633841688b8f14c20c2c0a086cf060a250c632841d146a262451b869d155226440c886eb10961ba427c844b131a195c4e0852312f22da41588957056623ec35e88e083231a744a182d1102a0a5c2f785e704a606444628ce31182004415888fb03e60a7435c810313c90a5e029869d05a21a5434b85570aaa153c3ae8ce30bda096432a800b02b205540ef80ab05620a5c05f88fb0d6e07cc2e580409553014c3208aa90bda1ba4672c55719c7094410a4a6180a6338433884f512d21b4409f8a531316184c2f98b8f19c6264c34e82a110fa1adc0cb85cb14c202a2671cb73032e0a82670c05309d213ac632867099bf014c17d867119b704fc14d4b5b80a61c0c5cd438980a60e242b8857510da10ac11a806480131a7c00447158f9e1ce427e8b1a822f1a745ad40b188820d9c20540998e621c5405881170131292e2db8a4a998b196c3774b3b82a62cea658c11b05d107360e481cd034932be01e84d0994b192c373426d84da1a22643c329064e2272627c0e700e93136548847e854f0c741534c279816242a607c1d303f1020e1bb8082897b0ddc25e4c09883a10325fac931034223c25f2c159065d2f16271813702492cee051812496672574596c37717892c4e029800b184d2bf648f8c8712352ba621c841908cd05e60bb8179027200f40864aaf8a422a5e32a86e6951f195c3744a89873a0ddc22c8c35163529d612c866094df0f044f5c3f307ea10841c749e1849607ea32fc03d03f9197612b807180a601c22fec5fd0c1d168634789e08b3b16842ce41998cba01fc32f4143974a050a00ec01d0331276e00e89ea93a300bc4e846038c06276a39ac0870e69299e41c8be49413112c53a49e18d2a2bf2468c553155d23362ab8ca49193193c53748c5849e303a434c441198906460c888689183061453348bd8146313a45cc54f189922a6029800d0016003c3c8489980a60034005800f0ff91f76574809180a6002c007800d10c901ce0298a8880e300345fa405380a62782037c7030a89014e039807100de014c046c2af1139015627d849280a71f744668caf00a622a402a88bd012202340db85c303f91f763ee8cdb05622262456c0ad05350f1e1ce83c713be1e1202bc2870d35014e02b80531199229654b8a2880a72cec4568c0900a5024e599866a80a7014c02b80928f171bc458a4093965a22e40498055117a1e2c2b888a51192116446288c107862cec59688a5119223342f98491012613343568a8f0fe61fac4688bc7158a1a8c33586250b320e4c24984f90d921b9a462c78b00aa22f459688b9012615c42f988a519c2232446284590c4e2c4c400478b8f16278602b88cc91630a5434d478b80aa22f4658878b1162015445e80931182337c4648a0913c2)) (q (ReplayFast.packedGroup 6 0x11e41b0835f06ca37546bc85670ade0e0c50684e505fa2bd470a800f1c2e11a470c8de10e1e0d0c11c82d505be1a6c27185170d5216ac5948d5e9c33383c36f844c9c2f11b414e84791baa35e42b3856f141a0bf470a880316d60cc270ac251049608e22b3c29d08da375427385669bab0d941b084790bde361c4e682df09c605746ea45678ace0dcc709cdcf1c2625b44b98b4b12e1384e6e78dd115a626dc5a589ba9c231a9c2504e0f865614740074e0d89c60b7434d4e07855e24622b3c4e708da0d941b0829d141a159c6e4c20b0bdd159e14e8a0d084e0e442e48d9108da0d7c1b0847906e635e440182fd1b920cc4128824b0472065c2b38de3920e35be158894e8acf159c6b74dd9889a003a6e4c32b065a003c28e864b089911b6273846c9af305746ec41bf850e06fa466c5191af112261408dc888db122414e87c70f9615a41e983e10b5216ec23684e511992af66c3820b0bd217bc2038664919b1f1c1b98abd0d3211ec26e84db09aa378c6c388cd0bce37b603c86649bc706642268a0d05fa2bd4174870f04a2081c1918dcd18512af66f18d8719062af420385ef05be138a55ecd870cca17a416d8abd0d52128c6f3c1591625378e6af8ad31ab137862138ca28dc7283417e8af488db1f1c3e585bb0b8616a41f2856f0ad2122414e846d0dc60cac192827f141a339c10582389b9b2b4c3ff42d585b60b5411c46e386560c9413f832d0f8e0dcc371847b09ba03bc6e68d81141a378c17e8239040e1fe26e6c699084e0dcc17c8df705d201941038de70ff11b8e195832504fe283417e823915ea0b6c36e869a88db14646f6429d884e37342b4856f0dc6361c6f08e0d0912381c2e085bf186e010c236848d066605640a7829d0212302c48582ad11ad383600a8dcb141205740074e079bc21b8c6e685691b0e381c23684db0f96179c2d485bb1bae1992703cde10dc637342b48d871c0e05741994c8389ae179c2258664891312246414e079bc21b8c6e685691b0e139c703429d9c021a4c14e4e078ad20dcc3e58c8307a616a42e1833302b2128c6fa86a91c0137863718dcd0ad215bc2138e071b963784705c4e7186d382615588f09c0f135c37285e69c0b1ffc56987f89c070a64150828501a137863718dcb09ce37826e5c4791b9537863718dcd0ad215bc21387cb19060f942e18e031b0e37941978be5029e043c6f04e039c06381434c84db1bee179c2f780650dbe08a45294e058d3614a41428ab90ff1380e36e8ce09c031a6c294828500e9372e00984091b9537b63e58c8307a635e257bc70315ed1b8e3718c3e9bb70574353851700e6003c12c85a28dc737346f680150026376c26a85690dc21b8c34d8005051537fe28b800c9bfb1ab44df4dfb8d260a0c1428a329bb737b400984791bb537e648388eb058624826fbc13f02820a7a6ebc07d1bad360e6c1891e9bdb139c6e6856f0ad21f2c2d485c30b7637b26facdbd181637ce56989289be324a46f7c6c312ed37b62138c3706e6379c6f5c9391bd31b144db4de78d5a2b4c3f9897112e625bc47b8a231b45379637a8af69bc72b4c46e82cd127d3756225800e9b9b37546e684d71b8e057427384270f8e32fc00a8a09001d37362738dcc9bc32cfc43c894e9bbf0c0414d4ddd89462cec2714dd589ce37526edc3611b97372c2714dd980fa055412284e29bab109c3d987c7197e004c23c8dcb1baa138a6ebc07f0665375661f8479002a004c37086e30da2374e6328bca9ba325b456989a89b9f1f1450987250fe61ab423f89749b9b1ecc3e380131b9611e42714dcb826e05540924dc985f20a7a6e3c25916020a5a6e2c5050fd1370e4df8923058e23b201cc95f120626b44c0803911cd370625584a1097222f26dfc6630121306e60d89228837106c1b0838a9b7b24e46ddc6c3137d36e64ce89991336368c47e4db78d8624aa01cc39d007136d64958b7b11ad36ce4a0893d129220044a64db1981624ea6d7c6c1129536b603f832e9b5709141b0807897eb2fd44854da992621b0c4d54da786be0eea6d2c3e1084211926bac95f1aea26b21fcc5b50d3e0fe26d1c1c913e536864e182a9129d367e357869a9b3b11e423d8078987f30fc6cdc6c30d8224d261fcc3f127536664d589b9169626f26cbc9bf1b2b0abc4914d85813a36126c9c47908f601da6c8c3e108420e422b3c56703b9363e195832d0019363636089b49b1724fc6c4c2b111ed361e12c82510bd13616099812498a311646284d839236244c48e8801121d3606086810f0272034a6bfc2bf124135f64a4891b057e23926bdc94d123e0afc4744d7988e62eea6bbc3e307a612826bacb1b13012d364d2897d1346256c1ce8b4c9ae724740d089029ae31b044db4d6f8ace26aa36dc1c90db535b64cc84fd12fd35ae4de898309fa26726b4c553145931ce63989869acf1b044d64d658e2a20026b1c9af073a2582639c965137a26e463989b283bb1b044d2419583ba06526b0c2730471357e4db8d5d8d8226fa6adc6a90d3535665eb89769aaf25f44c18b4b130135564e1892095371a8c54d43df87be10841c54d538d4e129a658c2f91961354612a833082a7054c05180ee9a9f04443d280428eb71a542a384a7094a111c3ad4d2d801a34b26a6c2770b6207ea6a5c30b0c3a1b425b3c28116cd35261bf83f10832) (ReplayFast.packedGroup 6 0x1bbc14082e10c4a08e412e8d6508223a244ba896308fe11645e4879e9d131ab456987f3179239ce4b5845912a535964e189ba84d719fc2b7856909ce00e4213826b0b8216fc61b841b08f20d7c271813700ca37242728e7d05fa2bd43578dc11aca3942738c281053109ae33f856f0ad2139c01c8427053a283427584e505fa2bd4387826b1ce60f4c1f0838305b206647388dcd87060dcc4fa8dcc9ce7106c1c584691b9211e41af819909c61134090800e9ce3113426d84df1b4937366e681211d0601d26e6cc29001a373233fc56f09ce00e421385bb08360e2c23c835f09c604dc090806505fa2bd433f86751bb219e2736c4890502089c73842d99b92082c26f84071d06090416c82e69bb3080c6ec4e47806e00cc2514da589c63a0c12082891b552ef62d385b3072120962dc85c50721135611485ee807300e426c84d709aa109c14e8825177a1a8428c85170a36139c72383e307a616fc2d984a7197e36945894e4789ce2ef428d85170a3200e441284d909ae109c14e8391071615a42d3800f1b4b39546d28a0c9c730bcc1734bbd807213542138bbd0d3a283437886d105fa391c009801506ca374a641c8f712e225b449f8c5912212ef6412803909b2109c14e8373141a13942738bbd145e00541b28e6d0722172c2d98c831ce6086c73e827f1c72319411c81971d123942745c2b112113a260ee80a91b1538e671c8db09cfb1c0c5784e738fe21f8c6b9ce5d03ba362c3608d73015139b641280390b4e13e42df84e5141a2ef41b28a2f190631cc6b2c6c11cd92ef626c829d1ca63a0c12082891449209601c84270b721714273839084db23d4158893c8073209401c8519053a13645068e7d177900e62738039104a0dcc709803909ca28342738825177a0d941af84f9053a0dcc2b7838304da147428f800f1aca1a8c32d8d010b461b341278e729acb31444cf8985136226ec5b4896298a32b4c4b9897112a625ac4b38c5112dd09b65de838309ce00e4412835f002a109c14e8373187e139450684d909f2326c17e8a1715ea39fc3878d4118e6174c0758ad3133e26dc4c289b1137635944b14039904a09b414e84d9141a2ef401c8e7d9d02369661f8a1785fa285a01cc26d09ca13ac50684e7104a2ef426c8427053a00e2136c4e5141a2ef428e851f0de63694007864d04d900e601c83910b9230fc17e8a7710062cfc6e1c9070556248201cc01309f20dcc1c185bd0b4a200c2668c6d187e010c17e8a7701a604446e186c1007138163548bca904b2ef41b2801509ae109c14e89f1104a388c73e800f0a3e05442738e0513ca08a41128a211caa3a1c1c885b706e637d474280049d0f294c742c34d0e1d288651086d09c0b082c5064bbd89b21354213829d06e6394c64d846d141a139c5de8e8305123812741c287040e0baa740c5170a36003a73fc44b0cc539f6284850d001d36ce6d9894a9cf7257c481891d12e2210c473426b85e609ac0324e7986020a62680c6a31a0139de2fa8629197539d648881a111ed39be73786789ce7092411c4e7185f20b8a737c1bf05c509ae101826a83b7003c0ed825a83cf080c0f38238969b25f44ad89ab169a1c544cb4e6d935a26e44af8981133618d4735c715157d2ef62b4869a94ff1a7437b8a7e807300e44c04a7d850e2ef216cc28905b201dc53e48b5850e22d2734c3171295399e09082ea9ccb0a2434d4e63936e247416289029cc3111c22585a29cbf1a4c1438e589cbb242415589229cb71b0448e41e783ce096a72cc07700f201d46df48b584260baa01cc95f135a22d401c4e5785020bbc6334e558bce388c3324e539be211b271ccc0b1c72387c49888f1121624943148c58945f01fc5174df189ce37c42df87ca9ca32424727c2b112a139365b188ee9c97252c724c2b11205391e6f886f109ce1b4421387c7141a08cc2b48c369c8b257c6d188f48bc7135c3778de10cae178c13f82389be339146de84e706e637c2722c46d09ce1f2c2e1856f06e637946f18de5141a139c72186ad167e0c2c15080ad0fda297c2428d889c872b4c49f4df195a637c2720c6c3125d38fe22383bc9c7b26fc71dc2b9121138e636189349c6f1e343f34a6d88e629b25f4c6c3125104c60988be89c6b0814135c26b0471209620388249c6724bc27e892a9c63248c16089509807300c4a64e2f8d8634b2716c9371c571b144da48e592fe2dec4724ba58d8a266a110c66f044219aa5a1c963133e26c44c289bb08b20e745a18582916f2e9445b47538ea60692432c09111a22192714c09b0065389e36288e69c4b366c6cb4e238bce094c2f74e218d8624c270fc6c3126d387636189329603195c5804e1b80f6199270cc657040a17a2706c11f00e92dc63518b709c1706cc14c4de1888a0912107c557041e17a26eac557041217ba430c92712562c6c49945678d8624e2010c11110c2008408642df8016049214ec29d05be159c23c836106ca37546bc8e0b0ade37845068e0d1c2f1f8c19846358c6a18b431489ac9c1f26bc4b08abf130518d64d786351369383617e8e149c17139c14e85671baa11e46bc836506c20b7c21383910b9611e46f08a0d0fc60bf419886d11c2a06fc6cf4de188f2383c34e8e0c956f2adc03c4567884e0b7c23685690ade382a236c42709ce0e3a0dfc281037d0b7e14e842708da))) (q (q (ReplayFast.packedGroup 6 0x29240894b63844e334a165c6c11206200c165894a82d305a429c4433886602020ddcb6317e232fc2a4860b037615dc1168ab91b6132962748c6496c732942b38bf1197e182c2a4857715722fc465f860b0a9215dc652822d0c16152440785e90c4a1ab43f98c0b144624cc5b188f09ae726d44cd8bdf0cd5357e6c182c11b653306361890a997f30fc652c1bb09d6187a628c4ab07b21292620c2af121d0b3e16282cf11a92fc62b6811297130bc411582e28ceb147465241db85ba100c27141bb800a06ec2a48577045a1b8c0ed8b4305b328342a48abd05b1076e2a485bd0cea203c2f441bb971206ec0ed89bf141a139417e8af50e1e29ac6ca41db9c7a06ee6b881bb0a9a152c5c4863503b6139450684e705fa2bd438780eb0d5a1fcc3f58a2314ba2fc418886c10dae230c41e89ad13361f64280850315a615f42bf809506b618225f8c69705ca048c2a6854b0a09076e0dd856b1712139450682fd15ea1c3c3a28b28837700142bb8ab9037600142bb822d171206642e9880f09ca283411981af15ea0a7438781db0ff106ee002857703762ae60da8a0c837700142bb8b890ba62fc42bb822d101e06640dd823315ea0a74272870f1572076e40781bb04660a7423c89d703b60c8c190800e9713357c5c4856b0d2e310417d82989883200c2de8b3e985315dc1168b3e971300142bb822d100616f45c48bff920e31044904bf1835e28325c4c5bd000a15dc1168803167d0a761448cc0845b06e450641db837608b4407829d0242076a5a1c47914c310241b885e70892395251dc2570cc915be14081230add28861d4837093af275c03c429d901e0a740dd4a0f801630a24fec645147520ce43484aa904b003c58988328e83101c32185e68cff100c00745638ac626fa2b7c4e3083a0be42b4ca7705d2094410b456392120b3c476429d84660b9a002c427022600142738bbc84ff38dc5f840398cc60fe2002c11300720a741b9800516e21a8c40984e71c26001401c829d02261a8c37586f50d9a139c5068b710dde378432c8813198a15bc2d485ab0f9609fc00a8bff07a711e4007812109c5001608984e7084e158c1c885b70b5e13941e98e5309d611e401c836109c6004c092814b141a0a741b98e131bea27c40028c65044a3a122b1c4e709ca044c1e98e5306be13ac23c803906c2138c0098125029601ec03e8015141a109c14e83730ade16942d58df5000a31943878e790d26350433189f1044a3a1a1e9c4e7141a044c213837307a61ecc65f83911b9216bc70943d3941a0bf427281130ade16942d58af50e1e1d14169cb291b85086e4b289a1186226f20ffc5870f6d044e01c829d043627f410d803909ce109c089838f08f220943d984e309d6004c65f82d303fd0c4e0ee89aa85a7139c213811307220e3c23c821b1cfa172c3d98a0d197e0dcc17e8dc90da2367c1408d728437139c08987b3084e0e3c23c803909c62834275801500260e441f28cbf06e6086c189812500f60b4c2e78e1313e20894113879686b3248419cc2bf11d50b4e1c883730de6172400282d286270bf46e48b6b1c25086e27381130f66109c1c784790072138c2758013197e0dcc10d812500fa0c4c72a8e128627139c08987b3084e0e3c10d8a0d197e30fc4f882291441086e27381130f66109c1c784790072138c5068d91197e312414e82fd1b92048410d85cf03321134007826903cd086e27381130f66109c1c784790072138c0908a0d05fa0e446c88c49053a172410d86d085a7373c1698dd115a639d42b142d3920e26a45c48920843719d46ec8e6e822700e414e811313fa086a135c6a10955086e213803909ce09ac6f8847906c2044c41280130ad2138c09b81ff824a01f433f411384d637c41c1835f06c211e41ac801309ce00e414e837309d6139427181131676049403e807b0296086c66f8de507a6283c37786250cc23a344f881ff05a6211446589b112c626144cf8b43073a11645b48a6109f627e2169cdf31c861ab43f687f50e821ee418982d31d122b4c19c896b1ce614e2507c21b141a09ac6f884790ad21a4c62889cd13e208a45074c5184361a4c1358df107060a7401c84e709d613941b0847909c62cec009812502960d7c66f8de507a601ec03e856f06e6198437686cd0532314433cc94f0c070aa449043d38706133400985bd0de6010c00280d302122ca46fc421b84d637c400984eb06c211e401c84e3024a01f42b4867f09ce09ac6f883d30ade00541b08a0d002613ac23c803909c6049403d86a90436180c4f882290da1086e2b785690436109c7028dd30cf200121e9c4270ad215bc1358df106c20e0c00984eb08f200e4271812500fa052c59d84e506be139c2558ddd0d26134c1e980d30bc616f433fce55187d178e021810687a7319414c42e191f22d8c4bf426b80720a7413589fd04d619fc2b78569053a28346f282fd05c2170c1e9852f1b921a4c2f143d3853a28345e480391b4a137c1e94bc98d32137412043d384d60b841c1867f09ce00e414e84e302460f4c34982870dde01e41f0c0770cc10f4e1f083d3141a0bf42b48039084e0a7450782e3089a080c6e642e1941a0bf41358de509ca19fc2b7856909ce00e4213829d06e6106c1c5846908f20d7c271812117921a4c1704e8d93762b4c4b94bc985fa283c6ec82e285c3) (ReplayFast.packedGroup 6 0x17344d484e5132e269c2b3833501e220d427384e9141a25b4184821d0c2609cc0d386ad000a1fb43f587f514be2b143dc814312fa11cc5108775107238822b3c70f0d8624c41a4ce93085d001e0038d711d260d221bcc56113b6157a1a4c007000a0b2c0dd85cf06f2139416580070e1e10bc2b340079a720d2400384e7141a184c4ef4007800e0d2469c84e713bf396c4208b1917ad210636088e6800f0d2469c81bb0596173c27384e9141a1ab43f68a5f000e0c244ef88410d86242c59188d69083082c4f88840800f139435687ed09ce1c3c2178e851982001c15f893e94332ba4233843f0bcd210613981a701d620e45c987ac9073082c14e442f89d20bfc3684349869210bc6b84795941a1b24139834e8f23093c0c581de885f0d247458e93085d18e64fc8a9c885f06ec16585cf000a0de6361893905ea28341398df11c0a1554530434983760b2c2e785cd1d160de46b384e5133226bc19a80f1069212dc356897f0fda1fac3fa8a5f158a1ee431c434989ca266401e842f1ada25fc35687ed0fd61fd45438ac50f72044c24a80d70926043c1c98161069118e641c84e7141a25bc10e8142885f3a4c239803d000a288427384e9141a25bc18482730d5a069c3f6879114be038c50c810c86f310bc1bc862d03760b2c2e785cd1d16139401e8d390c721ab43f687f30fd62a1c5e38a23158a2a8c0448a9d153e070c42085f5133626045558c690ecb0e7c4fc463989ca00f425b86390c5a0cd40f084e9141a087435687ed0fe61fd45438bc714461ee40448581153a2a2c22784670cde14cc216823d0ec918e61578916885f0de40dd82cb0b9e173474584e5007a34e431c84c1096e10bc35687eb0fe6288c54e81c30fda2a1c55187f50f722b143ca48418c5a2c945b94795866a03c4506821d0c2609cc0d381f30fca27c4420879513bf03ac5f4479594be050c3ca484190160a746db414389fa2aac2408535025a050a3cac7fb053a390231cc37903760b2c2e785cd1d16139401e8d3909d2283430982730d5a1fb43f98a8714462a7454581c315d2119c0f9843f0fca17b21bcc1bb0596173c2e68e8b1a720de46c6442f89d20c221bcc841118e13941bc842f096e1ab46b589830fe61fac25889df073e0e8451189f90afd10be1bc84e5133a00f4217861113ba05c4088810f0266035c35687ed0fe61fac5438a23158a044c2be8aab0726260c1f78a7108cd10be00284e9141a09cc35687f3144615fc2be81c3072607cc1f787e515d2119c21f85ec86f313944ce8841118e0f0c1bc84c1096e25cc6b5842e86f318ec31c862509ca267401e8887118e0f0c2738a0d12e6184c5fc86ad000a1fb43f587f514be2b143dc837901ae2aac4c184731442038c00b4379821a043c0568161090a14d429c83790a061e52745ce8b1d1e35c274ac94b05822472747c2cb1a723a2c6c684e71cb60b0443188a3103e24fc4a586ad0eee1fb46318a5f03453a2e7458e8f19ce159a749c4eb13b93a46119822f03e52a2e316811315153a2e0dd82cb0b9a173c5068e8b1d1e0bf4117803d03e6387c70e81c313c62a72747c2cb09ca1c3c27586709d1b184c1cb826919d617bc22286649d170b2c272870f141a13ac11986709a7306ec16585cd0b9e34e4744cdfb007a380e1828a0d036609cc3a082990506077c12a824f069e1b2411c4d4583760b2c2e785cd1a8a37ee18284e7141a13ac6f9c1b31c05351601e8ce1060a283436481b304e637ca69cc4e505961c3c67081bb0b9e13a450681b3194630fa699c4b71a7234cc1c08dfa9a6734e46a28c6683a307446994e878fca07ca5bcc69316f237ea742c6c311ad0b2e40182ca93fb06f40c4818513f90b2e16581bb09ce26fc4bb895113563a1460b89649d0b17247454e79850e0ba273ac25105c9394e10182e298a7003c6294741836607ca165c741059635c2523ca471cc90b2e0dd82cb0b921d0427386ad03ba1fb452f8a490d8228444b84a498d82257a3a0ca490e8239d42b3474185961d04524c2cb037629247298e211ceb1814738ca0d09ae13646f04e538b92181450684e709ae136435687ed14be394c6f0c2fd0416372434b82e894930b2c0dd8a4909ce17246f04741941a159c13a86050e820bf47024a4994923882737c95509fa25626f0c6ad0fda297c6f08e538d86390e4938a11125137863028741141a0bf413a820b034e378414e87fe9c6f073c2bf4e0584160a740d387f89bf30bdc0d98e709beb01e42064cd1832e3342695c0150aaa34aa6f9c1a71c6a1e5a0d3c1a7041208e2658c17306ad27f665884010bdd1d062aa84090e8227f41e94cb1850232c40324df18d2a136c6e44de184720a740cb81a715c61eea6eec1b304710b2e40182cb1bc5376628d8211001504d62ab8287026931a631c8c68944315542048a209ba3242c16288f0885f1ab43fa87b90fe6288c3f68a5f15a614cc20a842f0175373e60589309857002c615442f8c7210bc2be40bb941a120429a8533043a02ea6e1c9f10ffd0b2e16582b91b86373636188f09b871814506820b05fa27c414e87730aae0a1c3a08c9d05d204846154c558d863152428c55510a1360e0e3863b0afd334e10580648b0300bc0168580997f0ac44a34a498c0a283410582fd13e20a743ba8557050e29f43a089fd05d20554006411386e6)) (q (ReplayFast.packedGroup 6 0x1a946348b488147001c6558c99034609d433c80070b9a028c2e741a384ea08a40d18bf1060e1a545b683e1141a06be31081af0aed2db61838695000e068c5f88c6f16da30a650686c9037215da5b6c007060e31bc0d18de517e211ec23c8695141a1b242bb81af1b3a364c03a8cf6860f09d45b6822903462fc41838c77141a13a43108b2903720c2c2bb86970a960a7c4ef8d8509c52db600382750452068c5f8830718ee379450684e90c4206d42bb86970a96277c2718d851a0a270a4efc445081917763628e4a8ba72534285c2b11209126e4cd816b11cd0c1e0d18bf1141a1884183830b037215ac2bb4307800e09d411481a3060e2ca450686211bca2fc42e181b50aee1a3c37386cd0ad61ab43f98a231abd0c1e0038d390d4a2d246f284e909d60c1c2e98c6909350c1e5ba86cd141a37940da85dc834709d42e685cf0452001c18381a30d32142a1f0c47b08f236741f0450b941a270c0d9830b05310c1e13a85cd0b9e08a4003850b03471bd42738a0d1c260c1c74486ad0fda297c6148b6d0d5a1fb452f8a870d8a247400f89a51186220c4b881a30ac1142e13a82290a1631dc2e785cd09ce2834709837313860c2c0d98d17053200f434b869313be198432e824d03e535be4988777126d142e13a8229000e142c6b88d6e9aef25fc31389829ae31bd468986e69adf142c13a85cf141a0c2c0d984e704521ab43f68a5f054202b46b78481125135be3628d67856a252a2eeca0d0d4a2dd45a48d390d921772285c22904ea139c3568e130fda297c61482af1a89126e3528c510a1612dc24d80e89a8b1b1448e4d398d4a0b2c5a44c29803e24c442f8937113e24a449a890b03461dda114c2750452173c0038de50a92182c5f88c2899ef22741608898845308a45f88a2195162832114c0071956001c51086570caa33dc23d84790d321a5450684db0c2617bc6ea88c1045201d43fe82990582227267bc0071442139c50686131386338418586d90d5a1fb452f80070cae14a40ef81b304ea173468b8299054200f414280ad03e612041cb8dc299cb38042ef8c22997f0ad44924a21800e2884655c6f5173528865108c998d2a283426d88109443001c13a85cd1386028e0518ce1000e283436486cd036600145fc8a2100fa32ac18a807519270a1414c4a218366177437786930531177670a832e814733843528d77144231445a4852917ca00cc14280a3168a138c2ee8a0d0d9a06cc70a4c8f889211141b8807898ef01f403d866098d301f46d646fd8dfa323a611c4e31baa38325b7c44919c92dae1d48ce89677028c5fb849a951706d45f948cd875a23324efc8810d360a144eb456b8d2e15ac14c48498a922122409c4071021026604c89ce8d130e843b2410f829e05640874099813218045b9821f0cd916f60d482a08a1731444668b3b07522dba16fc273069909d616f82750b7a241c0038de51add0b7e13a800705be1bcc37142df84ea16ec00382df0a3a147c28c850b0c2a1bcc5b58a0d09d208bc23286ad0d121fcc5118a8a85bf09d42dd8bf1000e185427286f30c8237945b589df141a13a4275822f046611942bb86890d1e1a542a5864d10260b7c2068c7697ef10742714bcb8a92361c424c5e9118215da13ac007109209d23b0ca0d0c3a324a13ac275000e24e45e58bf70e42211c6f486050ec12fde3208de8979709d4003893917961c843728de917af094426b8cf69797001c6f586418de6190430287610dcd2e4e3528b48964b0034007877484eb001c13a8849941a187417e8b6a8ea314643a8884896332c644ad4851875a1e065238ce884eb21442e4878104ea28346a58e630d8a37423a8c4730d4a1d446288675102619346f3486190c235d258cc9a3163625f2430c6c510c12a2e312864d11520034005800f1a4e2afc3dd485189ce1ab43f68a5f04ea2142530c96f12ce2afc4a949df80fa01fc325832f0dd90dbe009801506de2f2a16fc2df001e2dba339c931124e19cc494485190a21b144d289711422257a428ce431261212623985190d4a1d4433a88130c9a2094165c51902b2055416584e2906732fc47f42cb8d4a314441942758c0a09d209ac32b026a01da13ac2cb0b92001c320878109ca1d8433a8a0d09d209d423286888ec31d8450647818de6001a2f2c6950246179414e42cb90060b2c59f476180be19043478ceb04522daa3abc693053512a634984a88ea314645ba45678652147c376431588f22142165c0070de633820ddc00b0ffd05260718032822b1b8464c84e2800f0b2c00381bb1366173c0f08115066a05245fb89bd1372189c4d585f5137e223c42486ad0fda1fcc3bb8a8714be2f1c511823d1b3219b44f98375043e099c0be87610ec61c443a48c23034908f65118bc70c5e15fc11e866c829305240038d9682c727c43f441499a8a045600384e5134206ec4d982cb137e17341e185cf03c2254438785671c6226f44dc8627135617d44df888f1092233c14684e712ee1ab43f687f30fea1ddc5438bc7144636642fd866d0cd62c744f9837504be098c228817d034a1d443ab87810e2207a439b83a3022a058c18a84ff01be05222b3cce11c61050e05989da800f06ec00381dd000e06ec16585cf135213940a186ad0fda297c2b388e31232139c591896c8acf33846fd870e8287001c0dd82cb0b9e) (q (ReplayFast.packedGroup 6 0xfa637f84e508ca143c37f86050da228346b884e508ca08bc1198803102a302c34686bf07d207f21efc6ff15ea185474b854b141a08cc11787c307be1a32232c4e909d6283454286d1045e0fae34683eb08c93a7e74e8c3e902b20544924e9d820a1a7437886b68387070c4894e9b927e244474cc2bf11b93a5e274861515a13a46362894a904b1a845ba8b990cea19344124e8f994206dc0fe81f904de077a745ce41134132860d88ca09d13132c5734e8591be0acc46a4e6b8d86261a706c5710ae6106c0da81ab13c9373e20d8d7d9c4623042f74cc198d21bba642c1870ae5309e26486be977303640e4872291bf0aa4440c2ad11b1209634e8473096a20940aa81591102138a424c09d02660342165c95111da0afc49142c393421b044cd42198856108c346410589ce028e05181050b7221243788af51bca2fc4506823317e62ee20e1c941057e237a082c4e5184e028c42489e70c4a08642e585c7059604140e182c317830aa44a442c385862f045f2c2a9128d2f065888e0d055224f4721894096230aa449f42c3930625844b9831f134d070e48d891f12222464489890f1c86245a082c0a30432171c42485cb05961bc44f386250d3a39f45cd85f30d72133c50686cf04e608d41ab810503e6070c16186739266174636289ac858715fc3e486730d8a26944b88b1112bd086661380a3043217445f28bc1190a132c43c88f3058623625e0c0a317822122611cc230d2a17ba652c905123e0af44a64c7792fa244c4a088f918b22602628c9190bea24725f2c2190ba2212405186f117321a7473e84eb06522834367823113bf1ae41ab84cb02e9086661380a31092279c3788b9904b21a742e282190c82200c02184e909d60cbc5f2814f02aa277c623c0d30d72041c26749df802611ec4ef84e2984f212405186f11ae233846138e031771309e05188490de235c46708de7177128862748a0d18ca08d4368484989ca028c5108af70b8216fc39686a10ff21acc5308e628e5b2bdc2dc85c10b7e21246828dcf1b6218b4605872c909316e45f88a610d5e30fc30588488ad7298461486cd0ad529866528af49443139463b80a314421a8461385cb0b8e1fe450686b3097201046238d7b1b6e35f46608be914c23902623ca0d09d239f41848273046a1e540f983571bae053c0394c27944211cc05186a118ee309c62884b508aa12841b38441188e398e6058dc2988f39f43818b9b188d309e0518a210d4231dc3fc84b9184d392e49189651212210c4764a21814628842e585c718de36b67258d04944331dc0518a210b8a373c61f8b5b1b5928865108c6e9b6f251c48c82bf11c53306491896512ee25444d088ed186b0ddc22c80b702d62a4a530c04114c2243c46d82bf127929863168377197617cc3688e9103862a743e48a5f090a330405b8e84878f18b45308e0d186a0ddc22c83c71b6d396e3818b9b187d38364ac831f12f529864a9896712d61c545304dcf981624ca613cdcf1816309c49488f1124e210c46b4a2189ca31dc5108dce9be7248c4b28c7d121102a61bb80a8944336c4605892b1252249c510892e98ef028c2728e0d18ee172c6f98c6f169b396c5a64c7798ee31ba70dc6c31365383670680a2969b386c5a64e039ae239f43818dfb1c06344c50686b9020633c272dce0d19c21c04725cda91c37386c4c3896512ee2684721c39d05af116416b4e1b8c5a1b0c49589271cd624ba706cd711c1a24da6f9c0a30b961a843fc84e909d6283425c8c651be538366b88d989c0b25944bb8cbb134137c6316893d128239ac4a24c77814635c42e88c771bce13946d686a108e6314425a845509420d9c220840d89d210326f3cd711cfa1c0c27583051a26283468d8d5f846a33c46af829898ef028c6b88c7719c22d6c3808dad9b5a370e47882b1124936b618e86db91fa0ac44a2431d863a0ac43618908863b25444a088f318060c7427e86da9b331b0c4de4d718dfe352e6a58a0c9abf027c06842cb88e6028c34e82ca9a730ddc4b04d059c3e26f2408c25503bd1e5e3f28205024b0e5c3cb40a789c62044053812519ef01f470d488190d209aa0c7c28311021a6c0c78e9097731a745cc86e718d229d25a1c6350c4e26e2396c92b125e23c44938925073a072422c82650e5a160a55dcabb0af921262a48577168606e40d889e5080e21246c98bb900ed2126332884885971fe43598b990db22dd41658aaf04b22092672c37712c931de2e8847301461a8425a84a107522de462885291c52217218fc377063e2afa592c00b164931be70e89b28043032c2618020986b1b0c4934b6d91f2250415e89129693060c01a47f988e61fe42524a2189fa28123fcc4a110d2115236cc6a516ea1b643754567943a283a0d1cc770acd028e0d180a31bd51b665b78a7488ab30d427143cd836a08e2110c4591362189c4658845130a2afc1ce87cf0a761e343dc87e1079a115411080270a71028e0518bf10346001c6f2894f1442136e15889068147068c6f580a31956001a051c1a31bd6068c051847908f61fe41eeca0d09b6184c6ea40a38346028c13a85cd0b9e2d2467086c9000e338400286550db2195c2948a0f141a06cc67281df062a27c41ee839703e52d260d186788147068c49c80a31bd11d56362893887c312040a1c0b902850c1e3aa81a48453) (ReplayFast.packedGroup 6 0x243c544891891ef23dc6b88c2091ef029c34e851d0a3e35c444e81c30c9a2f5c6a248a1837624446f7869d1ae21bc44b98ce114c225c44b686270bea228449f86b7106e172c47b48a192ce254c739839d114106ee0dd8939157223fa566c6f50d8a2e6c4db48ff837630b239dc2ad11d905ce0b984c919591a2e4d5860b137106ee27281ba8c7f182c31d88c10bd115a6345863f0d0906ee2b481bb1266386c28e851f11521a745e086fb064e1ba432b867286a71b1449941bb8ad206ec72d851f0a3a200c27c88ff0e7624ac49b892f0d7a0d4c57b81171262132c544892686a70d4c27581748e77200c28e851f11fe1bec34e84f9159a2cc469383270dd2195c39d4b3195ee045c26583bf1a7e2cc46294d3f822e132c34e8b5b0df60c9c374862517a20e742ee4b318016003c0068a0515121dd2547c327151d2b3628f851d09f213ac5668353112a349a1a9ce7d0df61a7419386e9049a014c1a94895970a225247fc6fb0d3a24a412f83270dd2195c0b14059899601621f4c69d064e070a12fc00b001e23fa0e1c6f70c9a1ba20ddc1bb055224920ddc56907d206ec27c828d0386302c5988aff1cd62cc407886c3134226f44b2825f151226ac3968dac95ff132c01e85cb15fe14b40ad815117552cc614686c30595070e2b483e9037613e40e18b31055225025b6c6270f852cc634e82a9128a25343788b3118022da449e4b318d3a251c544893d09961ae2502c00b001e00343dd43bf877e269a2eec6c512bd0efe5028960838715a41f481bb09f20a340e182a9170a23620ddc9731bde1a7437881bb162a362a0ddcd3f0de214744b3896d0bba39cc4a983bf073a22840dd897091ff00343ff41bb8a3e147427484eb09ae28341c889dd1602375418a81ba9143189c40cc5f51661177649f8ab11b110fa62b484f90bba24ac49483df126220641f48a05124d206634e8d4f1c110fa62e283e88bbb0a342ee8c0b0b8e0fa61f48c3e8bbb0f7c2b4869d051a36844508d4f16da13e440c869d0a3a147c47f88990c9a211c5eb85dc91ff36dc15e88fe9b6f281415e88f49b431bdc34e8da1099e1ae26d0c69d0dee171435b48199b4237ba1efc6ff0b720f7c40c8e969b431a7449f8d4f1af70af447b4d4f8dfe1ea2450c5c50996228269fc28d1d35109621284669a6709cc0da865e8ad3029c49c8ab90ad133be5be860f02da1cc2307c6010c1d18de3178e368ad30a3431b4195850e0652043c2890ad100660438018848f091c3f14303860633ba695c6131bc133161db8cc4968719a45a14aaf8d4a2aba682c4ef061106566b4819498730bfc6e94c2393e2308a232c4e508c91e5602987948ad31a5c72f4027850215a200cc019004d1b3e61c8d4e848f1b3c1234cf380c633ca677c05f19dd31761408c5c985330a453049d79b3a275a66fc0631cd933162a88dda99531a846e04c95802a34fa606c0151819324e28c8cde96f31a645bc4c8d88d634ca09ac65702691bf628a86fc8e8309cc3a04b438af62d0a63fc2831a111d6e347875a986b1a8c6624a4b8d4e292a303c5570c0d10ce19a8e84835f15340d74413882610ca616c28d1b410206209808098231234654414b8d463232098c14b02612e7e0a58c94846f0d846164053846e014a55cc6c5136e1b0c65589be915b1cc439789cf03961c4240ec4ff1039105e20b837c8c77182c6084637814e19e2287c4ff02ca14d20e5c62f039615fa1bcc9bb1196222c4d485f506f10c6618c863b0dad0f1e31b8e3682c71b144b840a7820a3a742878e9f16b613940b186a108e60f1c6708db10a522e7c3fc84b9141a1b3436480a7186a31fc55c8929124a235c49389310ede05ac1bb8459050a22b255cc6c3157131fe36d87fb0366324a456c8ad152530d62878e1f15733a7c1e381050a1e13940b186a11b622e7c3fc84b91d3a2d6c4bb8951134226f44d5896506ee1164476816b19c21b343648a93014e02b463f829a878f04142878e9f09ca058c3508b5b173e1fe46d684b91b6e35ec1e38929125e249446b890b186a249a053c4730aaa10246958b4509d6029a1e3c6c31d3a041474f84e502c62e7c5ad86a10ff212e416541638a1e3a7c74e8163157204146d68d051c3a0f1c7104dad8a92182c2b88dcf0ae52ae674f850f1d3a04146d68ce11572132c35d8a0d0d9a1b2434786930eae0a6405f8227035a27c42f480771bd936b674e8e9f16b6143c0828ab90f2e398a55cc1631d3e2d6c75241639d3a3a7c2878105157236c475081051d3e2ae46708e9d1b5a132c35d8a0d0d9a1b24349829b053202fc11381ad02c536c62a4860b045a15ca6d6ce9d11da3a7c5ad8c738566254255cce9d1d3e2d6c28781051b620b2c3cb8ab90a92182c7064ab99d3a143c0828e9f16b636c416587971b5a26ca3cbc4cb0d761a3c3cb860b157215ca3cbc4cb0d761a3c01e8ab116b613a42758a0d0d9a1b2474681a714321e5c1fb87b30bdd2aee4d18a9592de26644d789ad0f86257212fc9871366223c46789b912a226844de89650c4e0e74400845918e62aec29d84fb09fe1f8410d826504be2a52664c91719922352752c6c310291d963b2857e9d4325dc75089bc9d4725144a587c312793a864d5898713662684721896491d3269c48f88e912c2210c4824e4b9c9626aa3e1c5f51975143e74e81051d3e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x15ce35580a305f2017225ec6350dad0be617d828105f20a621cac05d1ae201741ca86f119c10e5635580a300ba0e542aa8557066d120e5b181bd04660a7219bc28105f6283441c852f00ee0cda1cac2ed0d56028c02e839507bf084c14082fb0ef631fc174811b13ba0a6455e89fc872b1aac051805d06330a0417d831905310cde03a833086330a0417c81bd046a2af429742f983662832176c6ab014608fc02e42d98c2e27fa147c5c1193d090e14082f919460a6c0dc80c700c908fe14082fb045a0a6206bc5490c1608b405cc577000a15ca02ec6ab0146017405c80d7130e017435580a307be07140e3c6c1130107162a4860b0dc61b34506820b1b922af40bfc4df05cd035e06b8bc1123505e651f83a481af1aac051805d01ae18941ef80b902fe26f431a85490c1605e20bfc0b907be18942ad86270c5a2d0c345854902f305e42f385e90836082c1098a0081af017435580a301ae05fa08ac5f11b3a04520bfc94507be02e44a886c109fa252c0bc8bdd127905e63058549017216fc2b8838305b1035e06b81c4828f090410b40d780ba1aac05180b90552035c40289fb1245035e02e86ab01462b1c0a38945121a02e44a884fd15562c6c249839301ae0aac47940d7927a16fc06b80d911b20f7c0bc414780ba051c0bf82a9124619a429d8e4d158e245c27e8b1b121e16fc24983931556035c6648179807a132c5d58c4b07ea05e41c3807d08cd07163558411014506061cf857c828f0174154814682ff1aac05180b900b9051e1ef891e828b147c19686ea825f060c0ef40b98de21b8a02ec76102fe017444d885b102e246c4898917121a246448f8923183a13f45e880b90f6e30f418c40b9873e0e8440b889b066d01765f28b110ec205fc35580a305a20aa44a4894112a2251440f88631146253460184fd072a23cc0d081c50f6e1f844028c890dae08fc300805d017205b429a87a3025e0a3a02ec1a109fa2f441cf83a10e621cdc397877105da01744e78d83038e090c3e487d103021da4612871080bb051c0a28aab0f561ebc511805d198508fe50d866b0cda1ef43e2823f04c22b143928aab02da051c57941c589fa2f441cf83a10b0e2a44563853b0c1e2fb4677816d1556360c0e28733139e036c38c4395855225243b0894d02fe25446f886c1129612f4440416782ce14d2147c727051d0cde563853b0c722aaa0b4c459197617fc19b87b70fc219bc05985030a0205a451340b3900a1f843db80b30a6d0cde1bb8c4c81671b5c19b866e80770ddc2c38a91166a2b1c59b8483079e0e54059803b0e561c440ce8a3c8e470e745964713950e297c67744bd8b961e5a0bfc17f085f251c154891882ff1aac05186f1085e3a4c2f9869d0ec205fc57e891b12262444486891f097a20dc47744bd92362bf425e8a1f121d05fe35580a30de210bc74985f30ec205fc1548949128225344a5871311e62ea43de8a410e591c4e4a4894d1296189c25e893d0de21a7450f4413805e00ac016872282ff1bc44b7893f12e625c4313817f19061f843358e7315623a620bfc53b12ce25c4400862712a6320c55888de826b114431389cf15e61d2c3a780b9156605b438984130f321764520817f13e5008e09a82890246008a1bdc40907a504d632b8211026a155420485f086372afc2be8bef073e0dea18ccbd107421edc3f0880519120c6418d81e9118a1cba3b0c6ab014610de37f8760863b155421b40a3863a24e46dd80a3063a2b3449c456b860a143e510829881470c7449c80a31b75135e0db8ca1089d06ee305822d1b622fc42bb40a3863a06ec49080a309ae2fc42b544d7927236c46f442218442258a227c1fd03f209240ef40a3863a06ec490897512721d944cf898513521b144db8191089e13e4051894f09b626ec4a789b111ee02b415988eb09ae00f44b1839d06ee298c59644d7941a1b340d9829903fa07e4141826903bd113e18e89a9130a06ec49089390eca267c36289b70322253c1588907089e1c8422bc4d7141a1b24580444f92ea26c4051894f056623ac4dd8a8912c6222c465884511ee00f405684810f32297c5208ac50f6a12542498a4f187a143c29980dd07260e7c2278457115a0fc430083730e2523de6708a0d113b1b3469d47658de6352a18ec1bb063a1d943c5caf716b6380c6f3476592163084053890b0d3a147428f86fb190e227437486571a89174615988e6863b06ec18e89331c3624cc48d86f119c2174218ec1bb063a242c495892f124a227c40d80a709f235c449b878b127618b418b86d7100a2b1c29d8aab09260e843b2478b9ae224dc49280a709f21e2c47888f712621bc453048f78de2338449a8627114317d441b478b8d3a24bc3c5869d126e24ac49489311512249c1dfc6f1143d0c760dd88a1077e0c7460a472d9b4623ca18ec72d0376228447b83bf06391cb60dd88a111ee0efc61088f9014e28bc39681b71942077c0fa8c0504fa0a64118869718b523e60dd80a7114223dc1df8c211b322d3457f86c30bbb31cc47643bf91ee029c27c869d0de20efc489897b1282260c6708a61130225f43138b6d0bea255441b8a1f11f10efe1df891719c22e921dfc8ff19c229841df8d1b10f23a421dfc6b70b960efc5b485dc8f4f1e9c3e48b31892a2ae64fc89f291ff243448f82b111de0acc46a8ab1162a) (ReplayFast.packedGroup 6 0x2d6c57b82471416291c1918321010612d40e38dff05c9020e02e80b30e06282c13f8247064611cc3508af716b6291c074832101060e4c25585171d0200342828d2c810702cc5ad8d590166200c73e85f315ee2d6c1cb863503ba2aec0418a4884ff02cc13f805c88cb1c2c3d443df83be07ea13fc7031cfa0bd45058a0d0f2a09cc1ef40b3816635c402e827f01661bfc4fb84650b8e398a02bc54d00ad0c5673a82e884ff10dc05942798d1a1a0c1268278847f13ac54241c7946603a42f541c588e632a427140d188e612842528869038d02ce0598e51016603443618dc282d30ac447840b380ba1a8457c80b28227170426b40b381a230fc0688e8b01a205a408980a703c213e405985dc82d317046d6411381a2029c27c805d0d4212e45cb87a5022630fa092c997133a2564595899a8227078423981250a5205a44bb89a1137a25944d58b470f6e161c59a8113165a0e4c253831501c61fa20b4ce410167066470e8be91c3e1b0c316892712620ddc22c8b95016632ec4048b350bfe18043dc8169079d04962f28c55024a06663618924824b2fa470e8e1f0d8604920b4c0190a6d0496316881b10be227c49381691261044660484e281a3071402e86a108e608fc5238111097212d41cb8635157603446c583130db60cdc1588199120a2db447a40d180ba12d425c80d109f212f440487b9024906664da895f11ce240c5ef837704fe0532092c63503ba11a4360899b09362f7c29b40d180ba12d425c84730d42291c27484eb141a066417f80d1072604921cbc39712ed066631a81dd08d22a542be8a81033111a649f8ea312990666360899b09362f7c29c4125897212d402086a1195212ac074807b02b20b9c7418cdf0fca04920c9c44d09d211a2088c1c5047e0174350847302220b9427c851b01d2129c1c9850b0626066431a84bd100a201c29d8bc70afa25240c989ac8a17142c4bb8a7b072d142e31a84bd100a14ec35d85cb0afa2aea172c473094a0b9445e80e909c601f460441e7990625ca0c4c3f306ca27aa088c1c51ab2071411f8111062606240ccc9b312a226f448489b9168622820c4c1891b5d064e4d789010bea2c5a0c4c6c11c91044617c81c5047e01745cb85cb072e1a8435c819908e6044434b818906d612847408a0d09b21b3410182e883131a5c2ac81890326079c28b851b001a283426c86cd0d9238541204337929a3a8c4a342d598a2247a0f3c473094212941de80e50d9a01fc65a411180ba2e5c2e586a10d7211cc34d82871466079c27c851b1d0204442f98336822313ac50684d901a605dc50b826905aa07c40884397936626ac4d089bd12ca2db44dc43378c6a12f44038bc70d8235ca0f3c473050e28cc25084a506ce0ecc0728b1309d2283461c86c909c609a416e81e6847f08fc19b854d0a96071402e84b51b8a13a42758a0d0f960bfc30f8af5053a1acc1138578847f0cdc11f81c500ba150c1cb850b0bcb248c15489508a1721e46d743978d42152c239854d1466048c1cb85170a36002c071875b0a16300206ac13d01a9150e02e86a1038a0cdc2a584730a9a28cc09183970a2e146c00585c10d6a142e50686cd04060a7225ec4bd0d8239a21cbc4730942129459d844109c50cde02e84730d421a6c1448287047e071419b8543096a17941cb8e8109f2283426c8a170622142a2f2c4b50d4211cc2748c3915ea1acc5f18dab0716138c1af8ca88a870cdc02e84730d421a6c1448287047e0714519854309f23a0450684d9142e0c44427850b9cba12f440288090a761ee46dc8daf0a162d1c722895c8a871a842398a3309421294172836701ca138c27587bf02ee1b3a19bc5c1063b13ac506861f15b10b9623984a1094a0d9c0e3c8bd09c5071602e86a108e607141408529063a0cda0e2c05d038a071c1a4869705ca048c3668a7105d237642f242e58aae155417241c786921a84239869b038e0e5e144828705cb1dcc15887fc838b01742a1834900ba071435084730c2e1a5c2aa8557072e12d451981230d9a0a742f282e50422146c198439780ba071430b80410aae155434b84730c72048c366829d0bca0b943f283970a3635440f946398d4228cc01a80770d66348a30bc6a108e61a6c14383e50d6612d4020844f0fca070402f86131b923a346758407147607ea2a1c4b90d4211cc35c86bb0b960f945a2831d0aae28cc0718123094e29c41de43e588e60a1c1448a33038f1b247388ba2832b05fc6e4405d8d56028c02e82ed032a261c02e8b5b038d0f7e1ab832316fd0c662a18b62832b017440181950f1601720cac05d0d56028c0ca82ed864a1bec17a84e90587347c123419586320b0c02e86ab014639f4506823106320bb41ef8ea10e0639f4506823105ea08ac14e823509d60d3c1ab8323064203bc5bf89df1a5a132c558868f0d221afc6c0819507ca275a1efc70305ea0d3c1ab831102c213f45d6861686332d6c02e42ed95ee017635580a300ba143c1768987038e017435580a31ae2035c1ef83190aaa0cda1efc0d71ae2155c1ef42ed80ba35c435580a300ba0bb4287c28105f61bc428742ed85da1aac051805d05020bec2b9ca0d072b06b414c42ed872a0bb435580a300ba0a0417d857305322d8c3bd83111ab21b6c42e80ad09021e6452e8a410c2e26cc4de89b91b46242230bc4fd0979)) (q (ReplayFast.packedGroup 6 0x9a403d850d0a3605740ca866302120fe42da85a70b660e4c1e9872b12ed0426012818d04d2146c28684690d3e09ac03a807b09f2198c084859b07260eac0ec831d07a6261c4d089bd16c225921e9c6c1130221340f3c1e712e10cde249898284d311a434f869b04d600941348337072e0d2429686b307c90cde23480250d3e09ac72c8dbf09ca14b4662831389b2285c50642eb88522ef2134c69f09ca09a2106c69f001a0834175803904b216cc1dd88d085bb093c1298c1e84d314b469881c4828f051c1754249849a09242cd418d804a11a434f807f1cc2111c22585990b6a063403f807d0d323674270880c804b139421b802483b7048c134403b8b2a1a1a012c02503b61a5423485530aa201e409184e3083a153c03f807d00760bfc14e8aa71c2d0b6e20386511405076e0ed828708d21a7c34d82d789ba081e14384e9141a0bfc10382e883b700ec01284690d3e3674135869b03b601e2134cbf713e9062e23c847b048100e60e280730f82166a012c469007216cc01285470e4d00e623480250a8e153c2a9855109d21f1c23389f5006200dc1f8868a804b00ec234869f04d6009400a82871ad22d141ee817b007216cc1dd8865183e04840c58ce705d100e601d8469004a0a1c6b483dd02f61a7c2cd80730646048401c417b84b2198a01cc469007600941438d6907ba062c17482fb04d21792012c69f04d6009423c8d931cb201d45ad8330804b1a7c135817b0d360b7427184eb004a39641b3803904b2095460f402585b62d6c32e8ceb00ea0092135c47b1cc905ee34f824108f21a6c16e84eb09c619741b38108807710dc01d415f82f6057a120c035006e167a01dc46901ae00ea0f3c99b136a1c644d241bf876a27520c9c2811459035e0378246810f003c00681c6807711a401d847301ae1a7c27482ff010e0ee4708826b096a2d641208192810f13a4239869f010e153c4fa8240810f283427484730d3e06545a289f5050e021c0df8d311b4a079c08442418aa2154c0e341bf8d3e1a6c1438d31195100ee234803b037e1a5c2a8855300f2048c1208a0c837f11a401d869f00fe01f40df85b30fba1944282871109d62834385817717921a6c271815305022eac16582698d822474101c2a9129506fe01d80d7032711a40ca807f00fa1a7c2748a0d07222f2434d82870512021c64783b50cfe064a084c59f0b32095c331403b81ae11a401d81090aa2154c2a784e908da119c4fa868b006e33b2084c03b08d21a7c506819517921a6c04381090b660eac6064109832a11a434f8a0d17921a6c043828709d613a44fa80d700760bfc26b80d300860e440df81e70b1a16241b383d309c601ec101815302ee096c11886d10d66042439641e7941a2f240ca837109be285c01c41bf832a11a434f8a0d17921a6c04380d7007606fc27482ff09ae09a460683d30726080c16b859b0c4a09340f382390be60c4c19b42d78406092411c85f308221cec16b897312ee18a44b8473b9826268216bcc1b05ae24144d38c7d12c10b5e16b86290e5737cc4d542d792be0b5c4d241f783ee2cb2208c3131b5e2542189c4110626260c39589bc862731dc3958e050625075e2cd81d70316399c67c47338d3e307c432818b1ccd1cb6396850b0e6625cc31489768e67392c31488e88e5b079c28586c11c9500ee06b84690b6a00ec39685510aa6153c274846d08ce27d401b803107e11cb601d84690b6a1a7c5068bc90d36065404383ab04d2167c0ea83d2832b13a417f8a0d09d6277410581948e5713f4395403b81ae11a401d87278a9e1a2c27489f48d17154c2a888b90fd2005c3fd87ff0eea39dc3dd403b88d216d406b869f09d613a4506839117921a6c143828905021a2c32e803b04d328341b384df0b32285c331403b88d216d40f0869f07a60dc40ea82690726166c0fa8625032e00ec19b893e80771cb439383130076259c4b589771ce622944fd403b807602a44ac403b8e6600ec48e47338d82381201dc981107a00ea396c983133a35ac4de872b949a27ea393c2a905a900ee44189b912be2f7c27e89fb0076201238ccb2d12bd19764ee8ba2838b167c32e859881af11a434f85470b4e035c23980570d360a240e38d310b3e16640e28c0d03aa1114204866281af11a42d385470d3e035c282807f0d9e1c2a388c44508821662385c4e905fe32ca282c59b0892167a0bfc50519fa15c206bc4690b4e151c38586cf0e22035c0bf47118b4e151c34f8a0d05ca2f241c180870d3505fe1a4860b0c761b34407817f0bdd1c2e38584690b4e151c34f84e9141a2f2434d82e507170e2c6d38c0c8e1711a42d386cf8a8e0c72345c3bb006a167a341c4e302460b742ac869a8c731c242e38c2681ab035418a46178a96153403b45eb8a8601da2acc54b0a9a01e22a1c289155914162ba8be3101e14120d5cd2303be06ac5e68c0503f9142e73d89a48a0b0a1c17144d785020b8c5b1829889371cec491446989ca017209cc13906ad107e2a4820b0c1a17ba1cbc70106910dee1728571083e0192172c575046a15c2053c07b00fa0dea02ec05d0d42020c28c80a70dee1d4441286b4814f01740418519014e146435086f113ce0d24375814514ea1f0422281c48107020c61f8b5b016509fe41a887b11761cf20e3c037006612aa041c27f0166017435084730e06) (ReplayFast.packedGroup 6 0x676195828109c21fc409185ea8103067433c40518c4e2f441cf83a1119621143d34001937626a42fa89b10c4e232c4228a870faa0de42fe85fb0002014439b87930ebe0804040419d833a2534160891e833b1464393819d03ff0cdc4c0419d8e4e07fc273816309f21ab43f687f30fd61fd452f8a23158a1ee45398493116e359c27c8ac5092a06741a9416382c624a2244c19d12910d7e4a682a9123d067634489f282871ddc0ce86ad0fda2a1c2fa85650bf617f45a582d10fd62b143ea8a5f1886124c24a814302da276c39780db0e861e3c60382010c5602020ffc7271bd61c9c0ff851906bd120e362893686bf13e432d8e950d5a1fac5628b3f0b6e07542ce839309260cde362892a859f16dc24441ff89ce146427c872703fe028c35687eb158a21820ffc4e70a3213e40ff85470a3a1464351851f06be364c27384eb09d231b434d83370b560b3c5ff438b857a241a19bc547058a0e2c5f142cf89ce146428f84cd09f216ac35680430fea1ee46568ca5059e120a0ffc1ff0d5a384c3f687eb0fea2a1c56287b9024a22dc2998bdf0bb20cdc26c872a866f25841e2833689b317d426c472b8d5a1fb4543872d0a7a1cac487472d92c22c844d3472b8d5a1fcc56a87ed14be13645e183e116e51766739897283ff258c4db89bb133e26a44ba8b4703fe2caa040c5d90102157a393c32b0625138634c84e113a6364a38cc99912b22c6c4bd4125824a25aa385c07b00fe1a8c5b8854f00711b9633a84e28b5f16bc13a46bd985a3552345c2af05762352343c285053519fe0da81f485cb16a42a382e48ceb11041b3811088630cac72940818862020232ec00d0c8f1af436287d8882b1054299462987560dc22e7c5cf007e0fc22f5ccd70aa2154c03b45e58b6e07d20e6c62713e619b410f81cc8b3706e45f94585823e138a2b6cabf12f5143e37a8b9c8a1b25744cc853d135d05960b28a268a13032c15045078652024226ec5510aa601d224ccb3f136e26a4483894f18b22482002c56d00090b16351865b03aa166c24c859c812717d404941bf8aa206fc00740d58d46154406a426582de0d320d0c26503421f845ae8963058a243a26cc9a912b614f44cb41a18b0e158459481a1124110362068454891307542ce42f78502122417b822705d1135e32c8cc0893315441dd428b851632b2241cbeb11f9111e28e851f001d00c6005800f00610a2e09d81768233152408c811f0c1a32141454437802600541458890882331a4197807313c10fe6060848e87cb12fc53d436f865e1b940aa84e306de04421eec51d15350f4e2df8a50876b0e745dc43978df6147c1948b9885db194c64842eb877607120ebc69f13b1064e38883670389051e23482eb00090426234869f004a0424378814482130094234869f021216b437b8a7f0cea191c67c410982120bb40124109804a11a434f81090a3214740a385b306be075c0c9435f802a00341dd865b11a1064e012810908d2051c2d985b50b4e14742728193001e314c038825f11322c945028c2b002e00dc22c88c90fb205ce2fa8b2b18ae1ca20a3c02502121474234869f02e6051c0ebc00b03270cac0c5c6f11a0105ce2a98287001a363c32d81d6828f0094084851d08d21a7c0a385470482062c0e28193001e1fbc1af859b03aa2f8a0a3c0250212147427284690d3e051c378817307230cac6804173801e314c12f8cf9164a281400b82410c4a1f0c45c4147804a042428e851909f211a434f81471a4e003c12f8241006e00c40c484cb0a1e22543d841478cb601dc1d5888482130094234826b072204240b98147001905ce23485b30b4e00940b9858513cd05ce272839108d20094135869f02e6003c629809104be2c9450280170c4a193c3e187d8872311a4012826b028e002a135c32b18690426084800d02e711a401281478cb2279a084c4e5004a11a434f81090aa2151c45c80170ff600dc01a80310ffe01dc03c8b250b3a18943e187bb0f8e0fc421184668213090406a8039186a003a06ac659076a1662012c469004a04242a885530a9e0354090815d0419035621b80d481af1a7c5c840d581aa051c2348109004a05cc2d9826b0a2e0e44005832101ad0e462a3868a84d711a406a81470212153c2a98551004a28bc5128e7d05ea2a9c14e4173828e11a4076c69f105103560a384690212151c2a986970d2a009427c85070a121c342a2826b0b66010c0b980ed0722048c241800b01561d1406a43918a8e154c2a888b9002e202c3ff87bb0eea1eb45bd8cb71655051e23483910b6604242a384e50d16048c2a785530d2e051c6738314872311a4012869f04d60e44223852d09321aea1c8c4690212153c2a985510d2e00941c8807f00f2048c0a3c331028d09ae23481090a9e154c2a880250a0e142413583bb07230e44039817b0b390e461c88cf90b3a01dc1278542872339fc12985ea84d711a434f84c504d31c0435a4109886e0422106c07b00ea0a240a34207884e0e42084c025040e11a40ae80d70211081e0848b5b02120094234869f01ae0c8426c8dbf1cfe081c22383f90319042621b8108831b111c225859882130094234869f031a09ac0848015050e35a45a284e1041a01ec0ae88b50cc6075c5648732821311a434f826b004a042423c84731cb20e5c512410988d2063401284f90326))) (q (q (ReplayFast.packedGroup 6 0x4b44a389451146218c40f8925129e253435687ed0fe61fac52f8bc7158a2df40b983930776124c27f84fb00da273c3ed86c50c7a252c2a7870b0bd233ac2db85f3025623cc33682610e6105ce4648e9081bf004c2a880df0b4504b600d82b5186a09ac49c86a30cb6094437386c5136e153c36485e881bf11e41b38bc481bb052c273820112e900762a38d028037139c28e851f0036111c038800b001a00dc00e84690212232432340978b4e151c0e240038d5a14f43f687f30fd61fd45698a5f14462b143dc8a3f082a120424a849316f6025c29a80df074204b439a80db0396000a06dc0dd07420e7c06f86090d5a1fcc51187ed14be2df40cd862f0afd007600d851f0a3a111c005800d0e420ad444c8a2b0119006e00d8cab02e6007427384f90036008c28c80a30d5a1fd43dc87eb158a1fb411d819d005e096c4a28941129212545bd80df0742036c52f890d02da1cd429a425b89ce146400d802303870ad4051419d89ce13e428c801b0046028c35687eb158a124c0c5c2b5128105ce00d80230a32139c00e82010145036e22b8ce0803b006c2a78657003a09442758cea803b006c22b884a8037006c28c84e7003a05cc06d80a282e714640b989810036036c19b41738036200c00d80db1c5a006c00e84f9047602ec6f286ad0fd62b1424a87f50f7222dc2498c430fda297c53987f3144605cc4cd89ad134a293c5be819b06da12020b9c01b003a036c0b2cac50d8a24cc1cf848281b70c9c18940bb866a139c4b5897112e625bc6f280818c4e25b435685f50eee1fb43f98a87178e288c5a5866d13e60c6c10f81e30efa099a00ec14b00371474273801b0c9a0074234869d03861bdc2d6825504962a342ce856907aa2bea00ec01d0a32139c39380a300361d944e1401d8036147c28e86a3003a16942a38039108d007600d87650d46006c00e85af010202ec06d8e910d8a247415e890281b7374449c40bb8d46192413881d50bca19343f281c104b608d43708684803b146400d851d003a02ec27380db02ca05cc362850a82e7010c28c84e7099a147c1454165927224c44938bf515c5036e49f8d7b122102ee35180818656211a00ec5b10589006e00d808109ce042471684e7003611a405d894b003a30cc2e8401d8a32139c234851d003a392205dc01b09ce11a428c851d021202ec27c80db18661b14497892512562e1c46b40db803a29540cf86c5125e24c4478845902e502ee273801b0212058a040c4e708d21a7428f851d0b4e151c01c818a803b16d4162401b803a006c27385190e4e028a00dc519003a020427384f90176006c4bf882b115e21bc4b3897b1302260c6bb89410d5a1fcc3fa8bc714461ee458e80db12aa25fc35687f50f721fcc511898110de20ac2ad82e1171606dc2e1816506e610541ad85750006025430b416595b602b45b3833681b730f422c845318620e6c06d401b810202ec2ad801d051a139c11d84f902ca25c435688831186266c4a5801b1359059605d855b003a020414684e7047613e40b28973118e221c4ce894d135e1ab400dc7f30fd61fd45118ac50f72293c24a8493163630f41cf86ad0fea1ee43f58ac516f6037c06e89cf0e8e1de400d8adb082a0df20b2c519003a0b3c27c86ad0fd62b143fa87b9116e1fb452f8a730fe6288c5e380bb010208ec0b286ad0fd62b1424984950fda297c53987f3144606741e186ad0fea1ee43f58ac50fe62f1c14689991292239461e837508a218ac5f0866f120209740db85c30cbd0dd635687eb158a125406e80df16f6310c24989cf0e7e1d1c3c1801b074a28fc56d41659886124c24a8db30e32037c0ce8c3d12ba114c1cc81650bf2299a167c01d09ce13e44b7862714b60e841cf86ad1156209c3f987eb14462b1459840bb8a32007427384f90d5a1fb43f987f5150e2f1c51187b9116e02ec4bf882b12ce25ec4c089831aee25044be8d5716da30f458e809317de17d41ba84510cda0e8c1318d2e8177139c27c801d0d5a1fd43dc88b70fd62b143f98a230fda297c040828d04760c1c5398493092a310c05d89b51336252c4d689a5187a293c5be819b873e037c06e88ad13a218040cd8b728177007427385190d5a1fac56284f901020a3418387ed14be29cc16783c30fea1ee445b87f314462a1c270899d135e269c52785fb0175138600e84e70d5a1fac56284f901020a34183849509261fb452f8a730fea1ee445b87f3144613844d1819d949e0672270c01d09ce1ab43f58ac509f202041468307092a1fb452f8a730fea1ee445b87f314462a1c5a583750e4e1b14241c933149e2ae2183c6ad0fe6288c5e387ed150e25ac4b8893f12e625bc4b685f50eee2d2c31389f306362c5c3368ccb0efe098c18342cf8d5a1fd43dc88b70fd62b143f98a230fda2a1c58c850d1aea2a8c2498495149e358c0cec39f1571007600e8081033a37aa00ecd67010206742418081033a146419b8081033a00740cfc6c512490076040819d06f21ab43f58ac509f21a8c24983930fea1ee445b851f0a3a00742a381c5000a30a20b2c45907322d7406dc1650a6d007635687eb158a1254249839318861fb452f8a730fea1ee43f98bc7150e196c26c8c3d0d8a08ec4988d6f0bea2cac5a585fb124e0dd416788f1003a1ca40cf80db15e51366362892e86f3139c100c2b5127d) (ReplayFast.packedGroup 6 0xa0417d8acb1b3a06c414c4023802e0cb4000816500362ec406a80231375035600d8bb1002e0cb409680d51bc605dc15a894682ef270c6b382fb05021ddc0cb89c481ab1a8c000801b09ce16dc67c87dd01aa0ebc0cd869501ba2ada096c017065a006c5d8800109ce04b4312865900160072095c699050e04ac03c412d803604b414081770002005c1968cf901aa06740d080790aa60b5c66b41a1802211ec09181d909c619d42ce419d80360354351819b1b3a01e42b784e90366328a0cdc55303a614120bbc4e7099a005c196801b176200042ea812d05020bec0bb82e906320a620bfc37715b505de140811b02ee0a640f8829b195a2122096c4e700362ec45ec812d1c2505b609580790aa6335a095c4e7040e06fa00bc0171792283200bc6a300361bbc32c81db002e05b402b85a90a8e2b2c0958241070605fa0b6c0170d46006c377865903b618945d884e70002059409084dd09c61fc408886750d36066c0b68d6483370374606416d8b6e12620b2c659141e04d615a8898802f1a8c00d86ef0cb2076c31286eb1762000409a80570a8e005c090820d09c628341b086c90d9a15dc11382e6802f151c507889918a6003c50282eb002e1ab422c85ab0fe630ac5e38be0826b006c0ed800109ce007409087f11c2604d44b98d39134d04d67098051025b270c049c96306ee26a2028c97512e239cc049896c803b097c629800f001a281459287d90f86005a000c01b09ce0004234865b13cd0006000801d0d62006c0288327107d0146000801d130a05b432b8b9300a215243058d8680a3000400e898502da195c5c982510496006c5ba812d129e01444dd847309ce1ac44cf807b0336067409a8aef09422ba420087b3096e23ac2e786c9057e05944904135833a006c028801d133e00044c286b1137604b44a7816d0336041423984e7026a129422a8ae90f660fdc1588907007a067e15988ea826b0674096801b003a267c000898500a226ec4a7816d0336041432b8b930496095409a84da833b00744d4801b133e00044c286b100a226ec096894f02da066c08284e70cae2e4c6e58b7500f601fc3fc83bd09a6295c07e80e301f200cc208820f120e17cc30986cb10fa06820cdc9a909ce195c5c9825512ea153c4648d8707260ec42f9896306ee1e24596416d803a04b46f5413180262daa096c01d00360984490812d1859008e15a894c803b006c00e8051004632ac32b81311726092c1288b750d92371c20082b5057223cc4e1816598ca3774506413587b607ea098c01b00a2008c00080df9956062a06ec7b315d2052c65783ec81b7243c596891880a32ec406e4023803a008c00d80510db21bd46b3801d0046014400d86d90dea02ee3628cbe80a3008c3528473003a01ec03f801b09ce30d432d825501be10340888a57094a36141c983b109a602ec71681630d5a1fcc56a805103cd02ee2a38d370d3604c42f140518d5a1fb454386c5124e2cac4984023803a00040ff401d8036098409689c28003006c00e80dd0002008c0288de5033a3a444924051803a008c00d80dd000201444a68937195638aa028c4e70922007405d80230146006c06e86ad0fe62b54082800100f601fc06d8657195625244a289470e4624f44e18051057223cc09a8d1681b7006c06d816512960c9c37a8d130dd5059624884e701461ab43f58ac518861fb452f8a730fe6288c5e3823b09b20d4c527862718f62c744f98089030205f411f81650929036e24884e70146006c06d8143855e247206dc6ad0fd62b1462187f3178e1fb452f819f064e1bd4376862515e2022436285f3121624c46b783e1163d008e00d801d01ba000405d823b004609840968949128a228c431881f129e25344a580db0d5a189c63d855b0fe61fac5e38a23158a293c58e8181091208fc24a412d86561bd417a86eb0d2604b206dc6ad0fda1fcc3f58a8714be288c5628a731886050c527819b1186269448e825b02da125406d849283371ab43f68a5f14e61fcc511862713e6381c0bec6ad0fe62f1c04487ed14be2a1c3bb85f50bf605f433681e3043e099c38b876302da1d240d241438d5a1fac5628c430fda297c5398a87117e26b44d1891b0336050a06ec64d04ea03720cec5490c1638645064135807a1042028c4e70dde05cc3498ae90f66102420083c118ca052c1f684d102060a6a000c01d0002124427381c2800302ec00e823b0036008c0e5899f137626dc130892100020674129832b0a86185c1308023092201441c5892080a326dc0f0812b044100064d889bb0c4e232c445884505a226a42fa800109fe13ec4e787130fbe2fbc335866d04c6289c09a816d0e4a1f5a000c9b11376189c1688bd100020142130c28105f604b2000ca5f02da000211fc4ff0e3a1dfc20b8ad2833b1b8c195819c83970cac0e582530ef608fa12dc8c3133626d44d2891d09fe33bc4e7423f866a270a0cdc8bf135a268c2fd819a83970cac00d86ed033b1bbc34986cd0259066e4d689991346246c27f84fb0bfa05b439e40dd8de60374125823f0d0905ce37686ef0d1e2e820a5cae91a6904b62188a0c8257170c18e40bb89ce25d400e823b025624fc6558803017504ae2738975066a080206ec64d0de61bb200ec491047601ec03f801b0da615ec3518c3504d6196c5d8814b04aa094406e80df003a)) (q (ReplayFast.packedGroup 6 0x253c048819e814f066c4a7832d024203943f88358810f26ec01189b709ce25d404389b102ca2db41d68962810f11cc1dc83b7141e0484088405180a2379404380030036029c5b78228814f01446f2808700061a9400d84730146128405384b71a2d029e001801b08e61a9404380510146295c0008057012a379405380e30ab22b2c4e140a38d4a11cc22484410d062e4a04ac6a5077219646a04051810e000c352801b000201445388821012a32ac63840518146021c00186a50036287403e800100a22dbc36c8ccd17250146051808700fa000c35284730036014442880a78d4a139c26980d080a3021c0018051096e2332028c01b0336021c00186a5143a028c27384730d5a1fb43f98a8714be2b545118051014e295c25080f9055e355417d82810535029e27386a500362874092839303ce04b458e811480a325c44b789730c4e0142051c00300361a9404383dd0dea000426b8d17012311cc35283b90942295c03e80e3096e04ac0b6408780061a9400d84730002021c0538159065202440518dcb023e295c0b983bc814f006c00080030122028c08f810508e61a9404384e70dd632ac36480a70a9218ec0dd8dad0ae22d140978383030e071c08c84eb01ce057a096c9af1666268a053c0910036000c23986a51956000404380a70122006c0018cab000211cc3528087025a05ce0978d16826b11cc70085290bbe16140e3412f81ca2dda096c11f01221ab427380031726189400d864107261fcc511812d15aa32ac35286eb0002028c0828473010e21a41de8015141a1b240ef8c23118208940fa85d304da1b6c5968832825b15f44b7411f803600040018091014611cc352808716e2153c6e583291c02270a08ac9611422269a048c01b0006000423986a5010e024406ec47302b205543728a56812300040018b9300361a9441686610dd61bd40488473010e0374206811114ae047c2c78d3113860a0c5a240df925e24d449b89310f86249a06ec00100062e4c00d86a5105a198437586f508e6021c1db80a794da039468b40878016021a051c6a508e62834309820b05fa0a744f880a314fa071a048c00308e6000400d81db0122028e352832d1b1e003c0e34091803600040018b930d4a20b43308091024211cc271867514da03940cd8d1681232c4c3f78a5680ab0b9426940038036000c04880990006024400d84e700aa028c000854f014e2dc45078dcb0c9e1a8c0ca867881ab04b44d440a78d462dc4327850680ab006c001809100aa026632a8cab080e31a40b9405580aa037c00140558006029c32780551bca15240dd89c280ab000c655800300361904053864f012204d406a86250d5a1fb452f8a730fd62b143f98a23178e1fdc08a881d197e0ad4451894d1292251c02a8b8b030215fc0e789f916fa0262053c0910006000400d80a71b96062c0ce8105078203742a4863e81bb139c001801b0c821ab43f98ad501220414655800118e204bc08a82b5129a25244a38723127a0ae406e88f2833b000c00d80a719560004048832f1b96153c3518cab1386065664c8e008317000c09accab06f104be64c84e2825b182c5e580050c7d029e0488003003632ac377868f00021bb434980a6822b0ad44a240a789d61b3467588c113890246001800100360244011c095141e029c1968115004502460018001003602540488d27065a04ba04ac12d0caa0254373412f825a20843778d27014e045609088b5032a01d42f085428123000c08a86550c4a006c000809105a2175c36986ad01aa1fcc3f58a23158a04bc196818b115104be00d812d0002024416885d70da61bac09a812f0317314c005800f001a015440e87590afe073c3634135915204be0538121116a01d450686cd107104560018115025b1a4c1a48a0d0dba14ba08ac01b0046000c000819b0dce04d404ac407141a1b2410585ec81231a8c5b8864f0a9e0cb43738091080e0b6c4098114811304bc32f4017855e247a001c01b025a066c00188031c59000e00d812d033607fc2738001002e006c0968de50dea19a40d1819b01461ab43f98a23031610b43f58ac515aa1fb452f8a87020a0cd43398581011225c441e88c313362694391881d12be0ae448180950d262bc42f98a0d047a000c2408235169e096a04ac19b118620f46f286f509ce27bc37380dd0c4a06042bf8609012a0abc5e2891d0d3215aa044c6ad0fe6288c2c084d90112020635687f314460f1c040419b8dea0c9417a86eb0da21a4c5c48a0c8317349c454825f18a60034005800f0b0202243ec41778d3605dc271417d844e085a0a2c1450acd04b600b84e7025a028c4a78c2d0562248417c890682ef048c2ac41658cc2008c507412d825a270c15a8765129904b60968d6680ab0e8402a412d802e139c09683370402035426c835301131ab43f98bc70c4e02243f58ac51446293c0c089f318f61fb452f8a73103a073c4fc89cf092a1d2411f85f50eee1c4c0e6412d8316270c17d8281138e270c1468669002e139c18386ad0fda1fcc52f8a2314e60ad44a489470c4e27cc0e7817c8047048419686ef0d222fdc64d40178002006c35180170dea1bac54d83250652008a05dc02f0056125c4374017802e37ac00b80bb1acd0356017802b068221ba011c00b001e197200bc6a30002005c19680230dc6151c36f80910d7a) (ReplayFast.packedGroup 6 0xccc1d682ef05020ba4105821300ca00cc1bf80f2826b03940718475006606a40e88745066504c61938b13075a14840988aaf16f211d419f8d09006504c62908bba825f031c095c17115cd047e6c88371083210e420740ef81ba11d41d480e501c2037c2e5812d006e00f4347869706ca04c41f7843d162601cc19387410a5611846a340dd806e037466780cb19ea05bc24780ef084e047a06ec037007a04ac65680ef01ea0372096c001000d04ae06f85cb02a6038401b803d00fa05640b7815b15ce02b406380f900c604ac33383c106ce10ac00a812d0fe20c14240835114be1bd43f689e51b3637f2096c0eb020a25a2040c96712ea25bc4b9808112d504ae0ac80f901ce38a408cc37f08460fba088cadb1325039e0d48283060a0a6206fc0e1006e00f406f807d01ca05bc7478ccf01ce005453740e7806e037c0b78ae7018e0394070803d00fa318422781b30846019206fc0370232044406f8b13075a04aa06fc0370222039c070803d04de197c0fd81a901be038c1d4849d093e071a08cc0e1006e00f406580bf018e03d40968e2902320fcc1d480ee825b00540d48ca115ba003407783ad13d50466714837f06020194139811881c300dc01e85b7181e03ec0708b13075e04441fa83f3019602fc714843f0706062454c80ee81c316dc01e8c0f006e03840ac816f00ea2b9c1d580c707ea0fcc21080f986020b7c032403781f201f4182803681f303e425b812b81ba03ba07dc1d504de07ea01bc0f9006e16dc073803d181e03ec1508115162603840ac80751a420d341d581e50b3d049622f83f0806f00dc07c84b701f60c1437a835106521a1c077403781f200dc18282a0806f03e425b812d02560c04575828501de056413281ef006e0492096c69715d504ae0d4812b006612dc07c803d060a2bac34c80ef02b209940f780371a9104ae07c80dc824b12dc0a981a9036606dc26580f901f61304263803d0602045408c8277029604941f88373071e004c077807d02b219941a88e130fe21b2468e4125896e131c233807d01de047e1428dde82330f7c08ac07f00f609bc0fd80730699044601e8ae707ea0fcc0b8842101ef0c0469d8064806f00f401b80e3075a0ea4072803315be2c4a01bc03d006e07ec32f818301bf077c03f807b01bd00de13b826f01ee0d1c1a582a117fa16f4744819715d61a641428281111200dc1b383a708aa199453280231316357407ec7771c5903de01e8aeb050a0a0c22780ef052205640b7835081cf1a4c57540df8782004c07740dd850a2baa06cc0e102de2eda06ac5470b5215c2068c5bf097e0e2200cc79f14be2b543da83cf003214e2053c3050e061b4204cc995137a0cd44848977135600744b2853101660264051c79f08fe25da04cc71f0a9e1a7c5e38ad5029a2cb431283930bd2179c60f8c9905ba10247008070812f0024234409381260b2a04ac69f16a5024e3818af709ce11a44bb8d0d0a8a392a048c4e70049021e084899480af11a4496405589ce24b2028c0f7094500c60008c3e8047366c4dc401d92ee33944d5401b8b56316a002c6a30cb61b9a000c4e50001000e0b783548003139c001846900361bc44f38b990c9e007400280dd000100162d3854715ea13a40298ad08003007400284e7000611a400d86f115362ec4000869908f211ec03a845d09d200c4236846719da008a018ca0d061615ca011c4e7000611a400d86f117320074000847b08f201d4002845d0086053c0ac869d09d6311a000c01b00061bc45cc801d02aa0e5c00284e708d2279c327862515362ec434e8109000235e41b784e3141a2884574830b0da217cc0118a1f19d9008e0b180df054202b4240879f178e1b146b9401d800a139c00184690036279c32786250de22a6c5d8869d021200040058071001a00c404b801d0b66052c2cf869517890016273800308d2006c4f3864f0de22a6c5cc869d0fde162406e81550d6a1b9423c83bb07a200141728a0c800b139c001810907261a7400d89ef0de22e6423489e70c9e1fbc06e81550dca2a6c23c83bb17f618945d880051c4e1b14159894a800b24ac49a8937124a24c446b85f501b2125c3d58a1f178e2c5c4784003800a006c011809900460014028899f0006000400d8a0f0d4a015452b8c9301ca056420488eb172632ac09a8d7f129d015602a8105141e139c352847313de253c02b8db11b5a2484097833880af1a944f7894f072601544d88a0f0c8226ec273897508e626a402b86250afa1f3c3c68b2d12c604bc1d488eb026a35fa02bc6a513de253c32080550562241c0828a0f08e62e4c5ba81591b96129450686c9077a2fe41ed81df1a45015650786411376139c4ba8b710c9e153c0ac80d514ae156c1c983b1012607dc4b1402380a226dc3aa800580a2267c00186a508e6000400d8023033626dc4a780911376021c02b80550146025452b89b10c4e00141fe840305fe37d4714829d0246085c17b8602800b11cc3528057012a26c405184a114ae01f44dd894f09c61a0c0bb8123117a2e4c34b8ce901fa323c4b18005035632f44834055800611cc35280570036000402880910046139c50781db02ca048469884e314ae1284506824501ca0152048c6f30289021e01189b71352139c4ba86a508e626ec0438a57014e02444d88b6d0f02258a048ca0f0336)))) (q (q (q (ReplayFast.packedGroup 6 0x356182861506b9034e02981410aaa15dc213836109aa019204fc8b30002233a04dc0011285020e5638b7a810306644a8407f90e225e2038c4ad0d4201c435d4013895a004c03f4071887602042e085cb0b6a020c69e8a370de21c0438184ad08d61a8403884a70942038c07284f9013e026c31a84bd100e2f1c06a835f01b2034c21740d98fa6245a069c0d316bd035648782a91279034e16a85f50405026e4de89a11356259404d89b2813f139c02f89dd159e14ac2218d2b013d026e22c89b9168617d433587e10fce161c29d87b90abe0f142be407180c61bc438084ad08d61a841c98869189201c427386c90136034c06789bd134226ac4b289b3137211645a1881881a737546e4836b1465033e360898e817b0c5c4a1409b89ce1bc404d899481430dac6cf409f88d610dc6ea8a32810716d421d85cb0e021bc404084ad08d61a84041807f09ce28dc36686c91bf2382c34b809f1506129c51888690bce30fa04fc083146e16d425685cb00fe10ec3668e0b0d2e06cc23586a10082063c6fc886d0e061bc404087a100f6077c0f98e8d013e2104476409f98e6026e3618054810716d42e585c10027004c04140899c160192041c4ad08d61a844188a828027004c03e815b0f9a3462009c0e9002613cc1c640818b8e1bfc5f3407f88d61a8424780cf0136004c5418e3f094d01c6261847107f100ee2ff8cc6806b11a44ca40338ac219b4665821f03c61d4a011c0531a29000e01e80fb00461304263800280470fd408783ab1a51000e011803d01f6001c019803500e205bc00182730cbe08cc1ab4003807a03ec0038033006a01c4194832300462ac4001854f1c49000e0038033007a03ec01a80710646085419480231562000c01d85970b26052c2f88e248077001c019803d01f600d4038815902de041c09f80d301422ce201ac1fb03f209cc0e040338a8e00cc3518329007100ce699803d01f600cc67c8323007500ce699803d00fe008c00180fb02f602041f8838700ca00cc0fd833d14a500ce03880330069020601e85950f8207ec1918273007700f403f854701f60ccc0b78159020e01d405e803a804700f407d800706860d140fd865f00e2043c0ac84c1020e008c0e08547007600cc5a4807f87560e0c1f8403b80ca187c4ff402380be06d406980a1146a027c1f885910b2e1a6a001c03d01f609dc6a6865f00e205bc00182330e0a0d5a001c03d000e09dc6a6865f03a6008c0b78065038200cc5a483ab07060fc401d800306ae056409e8106807719f406a4033817a0362011c06100c6118c0e083870c3200ec1f840078112008c0328007007a16dc60780fb084600cc05f8a2b07560dfc1f84023800e16dc04040078112001c25b84c1098e132c01e80e100fe170c1f183e707b2008c07b806502021d04073881101f1008e182802315d616f41428a2b083a037a011c305017e04040738a2b010609bc1a6825504b20944190832703e6065c011855519d5020e05f80e7145604040968305010603bc14c86970d322e02077c0ef00fa1994031819703de0d34191802313ba0ffc68e40238046357407e8da8810702fc0738a2b02020c1400783fb01be0a640f780830699037e34b869906e1020e18880bf1456003c056830503de0d5c37a8525160a0ccc22680eb0c4a12043cc8a5f14ba1fb436b8dfc80ff0c140448007096e132c01e807f04e609bc0328033017e04040738a2b08460dfc5c680df07e20da40418d5b01df1bd4194835081070a542274033860a00cc01e8aeb176e16f4142816f01be28aa03fc305011200cc01e81fb01de2bac5db875701061a5c140816f00fe095c1278ceb187d03be32f81a9007a07ec1828007020204540ef40e18112001c26084c70b92200c5428c8b084613da06fc37f001e0e9c092407f800e12dc263808300fe095c12a80370ddd037650a86ac811300cc0638171176d020e01e808903f502060d982730cbd001e01981eb02de00f408680bf019604bc576830501ce28ac0038081023201940d982730cbe0a642db85cb026a1a640968037026214aa040c3a9074e00de29380010a59001e01e8033021a02fc06580e714562bb401b83ab010200040418a0d000e06cc2274081806600f408680bf025e039c51581eb02de0e9c007830501020c9c1a283210ce230fa040c03303d600f408680bf01ce28ac0b783a7001e09bc1b5836907520eac182834f0dea1c0c35488b1007a00cc08680bf01ce28ac0f5816f074e003c1378305069e1bd45cf87f106d60d9c0f98257049e17c461f4037807a00cc08680bf019604bc0738a2b060a2bb4251811900ca06cc3a082990e8a1a5c34982730cbe16dc0ef8257049e095408285c904721bbc01e81df04ae093c03f8ceb084a0a4c05683350cbe170c2e5802302220202019c03d006e038406f85c30b9604b406e8c8d01c60394097830501ce00cc1d48475028a2de46748aeb05321a3c07a81b303de01941a6837f01de047c1f74145806e038406f85cb025a0374646812f01c6039c01983a908ea04c418280e5007a04d4589852b04de1c1c658413580fe10f40ef83ef0e820dfc0324131860a1bd45dd86d10a2203ce21584f681df037407280e301c2037c2e5812d006e04bc093803d026204d4079826f04aa07cc3a081a900ca00cc1bf83ff075203bc1b840f39626) (ReplayFast.packedGroup 6 0x5045c7893a828300442748b0e82671bfc34e811902661f8c13b8059961e26ac4bb849b00b237ca099c14104f2044418740b396a21bfc368814100ca0c24117868d016614fc35f40b38dfe0fac05984f7097e1afa059c69f0d3a139c05941198dfe16e408c868f0d6d046630a85b90dfe0462061c4b50b660ec40eb844b0185027614082fb16ce0ba404e8133021d06764878b2b1221066e2dd82d8832b000447d4193870a15da08fc11f11b9036606c859881e703cc3684159861a05620c7c913122a13f4000892281a71c04613400d801a034a00dc547036e006c0fe8231036e215209cc305150a187433d813910f9062e141828500e905ce289817283131a7c35b418790920a6a0c1c703162905ee3478693051d05de1a88357049609ea069c5490c16294c0a080650466034c61b41758b6a2e5a006c41d084e00320b9c515001505c6144807482db08dc22285e881af190c322800a81470a0417440998bd211142f7409388ee11d403a4035806a133a01fc03f12ca16cc06b403f924611f433489510786116401f8b970b6a169c48489ab003a028c5098bc716561ca44dc85f3013100fe1e1847d12a201044768bd50f6a00fc00e8c62807f248c34f89510cd2169c2a382c91212006c0db862103fa092413e4035806a30ec4bb403588fa00d44ca84691866024a01ac5cb002224ec01a85450d7e12fc2348b8e806b2cf438086ff006a25dc42c83e5097e26cc34986cd007d00d623e8703006a30cc2ee40338c1e1804019416589761324359808b09e20c2c6af800e82c70a24640415f967a01020adc2bf12850066316845906ee32ec30085ff003211fa0acca590da10446084811102ab00440a9c915029b0aa44a141118212004407582f50fc61c0c2f9842b1a3e151427b8311064a04ec1ab825d04ee26344ca8915131226443168111160a2cf43508957162a32ec4c54111932218b40888807178e30c44ab8b3d156225e45c288e081ff0bcc38182c281d3084c73c40c39aa603a47084089846a06f203cc18d038901ce191800a80c30c14061807900e618444ee861302e201840638d47054216f4140828500ea1b241ab835104de07bc0f6883b011101e61828705150a04ec3b540738d92030c03c8073060a000421580ff027e2ff452c40ff80ca13dc1398cb080e7030c182814d0b5629640a98281085603dc032827306ae0d3c07f816f1bae01cc3a04153829a16ac1828d1105310536061814d046a06dc687414d860a0a84063842b00ca09cc0fe80ff06ad030e18280c30d920c140a68bfd085603dc09d876b032229620a6c0791a49030e1428aeb0532030c11a842b00c902f623d847900e902262a7800b032631aa03cc079085601f203bc98b131e1ddc4c8407580ea01da03ecad70602022203cc079017a1a4c14282830d2e090434c8b0d00fa2ecc52c842b0c4603dc11a80cb0c4609cc0fe81f5008207541d586290b321c443318001081d01f61c2842914b2188c07b82350196054a03cc5b10b6e16ac03c8429017a296407b80cb182101e6215807c80ef01e403b800a80fb16ac2db85b1050a0a041418301017a29643118c7901ee09cc06580410e8216342c580df029a01f46fd840e80fb01f46eb834d069e1c1c0ba414d8d261a6434b80010dea103c52286e6817b02f40a6415388520e04032804115c105366788a3680c3018463284a882971b0c4c3800112f105160008990827b00044c941358b862a82098c69d0dfa1be4547812f8016144c54b4127864a091a08cc571084e2b4208bc4b304d102864a182bd11f500fe633857b0022028434e86f1022e0f94368803f085628dc6798487091a1a6c08c84670cce0fba08ccc690dd2112c37540a1814211bc2388119024b28dc2438d06814304942bd829b146e018c0628c6708ce049c08c82991c1608d401f86d118c20284446412798ce005463f83c1007e12341f74125853628dc0628125072a0462092c01118ce0e041d38a370532382c11a803f0da20fcc3578891187d047e1bb88da804f0bec013807b80c6017c27b40118022047c381894300f6045408fc0110de2024208ac2b311c1044636b862d132103360678994817b03344ee4011802202f4000809080230bec368842b0502004466d867100ca317404e8cf2817b0bec368842b05022c9c1158cdb00c901ee14082fb192e0a6414d8109018e02fc087822700ca01ec043c42b0da101ee14082fb053602fc14c8c970212031c08781850232089c03287010e061bc40438115160a047c03d821713ba0ffc2aa85e70c4a044405e86d682232014548828105f60a6c64b8109015a044208fc281024e0c541988a76823301e403b807502010456140829b017e031c64b81090d4212e408a807900ea14ac7234115850211d434d85a10aaa03940938026821f0a0417d810e810f1bc417d8c97010d04462408968821f33fc3bd40fd85020bec3688a530c3e188409b8df70362009a046c6a10df62a3c55780fd0652148c5cc400f86161b42006c60b0a921c6a005c00b1132040415a8a0e8017002c007800d145604040468a0e820f116c2c1410589ce11a2080c00d001e002c503800d0016003c23e875d00020094717876e81fb00044e040f980be082c67540ef873a1c5454f40e98d4e127c0ad81c481cf00044ab40e1816a120206ccaa90b3d)) (q (ReplayFast.packedGroup 6 0x222a098c1310e060aa4431413190b6014c4478011026104ce029888e82631b0c42f40dd911600b401780dc813f004c4434085856a250a035c18f122d01a6334880300cf2644009899280932d1c4ab4045808a139c4594045809201140a388ca8093027c02288cb0092226c0088132809301144658131112e16d434f88290552228a023c5c3036e0a6434b8ae50315011602282b51145011602282af113501160a280450576224a022c8cf026604c444b8007114e01ac0348067009201140238a6b1cae09fc45586ad06ee02120a3c46911650516369809e82671b0c44f41318572232c09882b1114504c609988b281731b0c01a40978e021ada01ac035132900e64258101031a00e2042c7f315aa0212029c00110e500fe3838b9c806b139c0998053000205142348097002613944a888ed12ee26f40a289a1057e00fc01a40538002051423485b5012e014c00980910a9e1a7c4bb89bd1356132426589a1003a259422c847f0f3e297c5e38ad50f6a2cb41c985990c4a04c429c821b0676254202ec11905d1014e00080531246365415489bf02662542029c00100ba051c6a182a100a602e202ec00102c626fc0a285c102f61adc3d2854109161b3c02e4163845a04fc0b182990d2e187c05c41638d56000402980b90a8e152c2a6812d017e15e44768427059a0c044a8415f82aa26fc15d88ed000e38ea0acc13f194d05564ca815902aa1c3c670803082b338c44df41558e1e05544dc83491329055638789bf02aa26ac371899482ab175c4a8855b0582248c17d81590da210ac032823519450546060848e802b00542ab8114829f056407940e38b7e053c07180910a9218ec305880f0ae205b42f740e381c6053e0a2814b802201fa0a3c22d132905164848e4f026304cc4ca412f993a1992093c9ed012104562f485ef088a102a07fc703060a0d3c1ab814f16fd01d603a829a81db065448440df8b4e2f4a010c6a10a9e2d140c5802108120edc0a380de81cf28dc18584f5146e187c0dc80e7053e1a5c0c9818a81cf28dc0dc84f50c3e12342bb81af01fd038e6058109009d01fe361804e800b001437c8bbe800b001426480010aba04c40714005800a12cc26284c90002039c3e7873912f226344ab839d00fe125a073c0ed065a0cac00586f90d3a05cc373864b0c4a001426284b31c1e131400284b301da0cac37c869d02e61b9c312800101ce04544aa40e7800a03b419586f90d3a05cc373812f000218940738127157e26b2093c801131904564c68abf12f1039e26280e681db049c04840e3822a250a002c6f9000a0e440b940798a36145c00540578d4e015c6a984a101ca038c03c40578d4e1a544e48092809f013c492805701da16d40b440ed828a03b402b4145902a004c49b80551252015c34f8b970d6e30cc49586bb124e132449784590de224ec5148d9b0f6e36b45488a11126105062648268818716cc23980c281a303441e940ff8a9601d2011c02301fd015e49684e700ad04e62658a68809f04cc496403180621572019c04f006504ce5ad8090818b11bc0994075818a01d2060c0c100e902fe05f80748247048c03a413388e201d2080c6fb0d3a2a3c37386eb0caa0ca4080412f8d3a1be4093832d065604ba093c6f90d3a2e64374865702e5045e1768116823f1b0c6da4119850e05c208bc00b0ca21f72087c13f146e139c0628227021d044e4b08025137626bc29884910d5a1fac5628991000235ac58d400d8122064400640ff89ea19c2012c02501fe25ca012c47d028a26f44c880251c3d03fe273899081c7038c69040438086024201cc15d0071002626180088187030c54c40b38d2e00861418020812302cc0008091187d00165cc8a9b000a0cb400540cd8b4e0622059c55d019a02cc0aa40d9855a2382059c7e3064a10ac07f40a18552245204dc7011471023e591847f023e238a040c91f033a2462021c0430d42020425686ba8103152430585710c7636b420d80110bed010e2e08b970d42060c02180810866237c48640818b822e5c0af811280f7074c5254043808601c435085c1022e0442021c5470d42060c2e08b9700e2004c03d8bdb08ba024c06180411b5a006c219804280f70ec403885470b820edc3ce81b7192a01d45cb86a10a8a20a437886a102c610cc0404059855a2452021c94b01361b044a84021850a34c406c401380f602cc2e381190b8a010c0098059011e0084050405980b2067c5868968811f068c009c127002501ee02c819f12d1004e02c819f002605044b44013833e02cc2d6898d00b2067c4b480b3033e171c47d80b30b8a067c4ab80b30b5a171408c8013033e23841da814b12550166093807b016606ac23e819f0b8e046437f808f0fc60162093c0b30356171c08c86ff060a04e4368408f8c3619ec184808f06ad01ee05985c70356049c0cf869d0dfe0fa4099800b0c961ba423e887500f6287422181a10ab904ce05981ab0d3a1bfc09983290cee20b40a883548357067c05985c7035323ec0d2c2b11285068e26186ff1705068630282968143067c0508914833f02cc2d6810482831bfc67d8b0a815702ac03a41338dd2057437340b396a202cc30e8a37141a1814581869d0d262a14029813319b61a740678e5c8267044461f40b396a21a7437f86d10166018c10c84ef09d213cc21181330022) (ReplayFast.packedGroup 6 0x361c71182df016203d4251401981ca09940ae843709461a9c01b401587662b02009c27308d6016c014812900260e141b085ef1afa10dc35385cd0f2207d2009c149022a02ac10286930016282425240118a9215542ab80cf02a10036273803f002200f400689dd0012004c2aa80c102920432009c4f300122864009805b021a0e040a4401381820ea458340118a1e302a006c0c9025500262798a3709ce082400a4005801223ec0d28011001223ec006898b004a001448a80910a1e0234080896912f213e463e8957170a04e44704005800a029c0448012802300d400488fb161e004415589148027004c3818305001e04ec0794009803225a40128009179e238401180588013004c00c896913221c0403886f10e0626244bc803512860acc4708009007203bc4c64039804a1aac4ab80a514f5008e01180110de201fa011c01912d2008c0484019808a262401c88e1001a262c0f080250d56019c4e5895706ee01243788703006a250c00c898d02ea11fc5828ac28033003400c898a809300e447080251396255c3558067008a2624006898b0a8a282c4c68e4312f1011601c88e1004a026a01cc0250072245402289890e02025c0b286b8808b011403780a0808b00e448a8011009e02e401c808312f22cf44ab804909f21aac03381e113ce18940688459001a262c1bb898d105e250c0b58bd5152632ec3db80b50bfe161c29d8b8b0089020e024898d0a621aac033800d131600942488e43160a0efc4ab4049931a00e448a8011009e1aac033800d1316009402489791c86255c50f86f10171012604187b70d56019c59e8048810700344c58039122a161c0418979167a255c1bb855f0be6029c050c2b3128500e60ad800d131602dc01c895716aa1e7c509802508ca2644595898f01e211f4355870314d227b426780ff011a01fa01cc0250b9620a40ad403786ce0412006c00d006e1c0c4a14037801a00dc3788034806f02840088b0e801b03b40128b1511f60334002800d12ae00e44c680e301221524305808d12f20e740e481030d02179c2218036820713e4312810681c70334068c101012100e606685470b4e02440128038801b009458a80d10019033601286ab162a033406880e2819b040c066898c8207255c4c98035004a2c5408b81110bb6040a088c8e1022223ea08bc025006a282c35c86b712f213242dc898901de2642088c3b512f104161d98e54819b03344c94103961e03fe4c980910fc60bd40098d0b0ce2184c088813b02ed03b6048819102a5037e1408aa481bb0c246b04089804a1c0c5e7808881b3055c29540d38196227451b40c5824a0312067c4f31971022607f8231146d00ae0a189b6804b1a74044803501222c3c0088915004a342c0a6402581121a7401a8b0f0022245401281110f35009609380250112250c380802b122a0af447d8ab101b100ae34e803501121c040154025804a022447082ad01121a7401a814b122901161bb8a3d0abe088c06740258d4202244bc808909da25a4044895701ba011431c80250d3a00d4316808901a60c7c4c540d38b82034a06ec0890351011634f8089131900ce02280328077011401d401b8036011463a40cf808a1d4a063c01b008a273a061c01b008a1cfa05dc045003607a2036c01b008a01b204fc0450e61025602289f880ff01fc01a40898d3e041202bc2fb18be03ca029c9bd134226fc0af853d12c900be00083050dea053a016c5b70a9e045a014c16f01ca042a007c30502ee00a4007402b8322033a010c2b9000e0084076800705023732014c357046205da010c30500420a640d68a0d005100861828021053500a600388fa804302fc0038021060a0a645b1808911f600044f889090d82240a010c007060a1aac14c829b036206e406380bf1a8e152c0cd89050d5a1fcc5118021120200a409688fa80530e0c2a5857106f6183448188fb163a02f43a640218706152c2d483ab16120fb408183f08037008400d888b00520aec4294029805a006c4458029056a218a014c86b0fe62b5406e887f00ae215c3f58ac50176010c433802910f627a40154029805200bc60c402d80360512015c05710ae014c447801b111600b401582a7055e217c535885a80af006c15c888a808716dc1d884b700ad006e021886301ba21fc00d8d0d10cd010e00d886701ba21fc1598c3310a5006e00d802189ce21ca00dc02110de00a4017886b0086027c06e887f0036214c2d3869f012a050443b409581ba21fc010886f005200bc22c809507920dcc06f8053111e1b043058882812b00ac3c28ac5155604ca00dc3c30042037443f80f1008202542d38cd5019a133c384870d10c60b2415f88570036216a04ac09510f5010e021887a812b0084437886b005200bc021c37707961e145628c428043037443f80c30a8a04c442980dd10fe030c5d38867008621ec014802f10ae051c256886b06ee210c1e5885b0f0e025454388871656220c0108872828f037443f80c30d3e1ae2098ca0b0187037443f870310c6030c0ba82b110ad030e38188630566214a021c87301ba21fc2d385470186010a06ec581028e21ec3e7878d082621bc06e8131005200bc0b18b4110ce10ec60c886a82c7215c098841310de037450582b710a5051e098841310de037450588530d422c5415b8856826304c406e41458d5a))) (q (q (ReplayFast.packedGroup 6 0xf4302800f05fe03a403d803f008229e4108800b1b0d010617f82e70416029201fc605001e0bfc04b8067041601fc02e4027804e016c01d803d007e0ad40cc403f8c0a003c17d80a3000a0214669401b800a021423f848100ca087400d403b812200ec013403d807a020c027819100b500f6041805500771b040394039818e02ec04f803b16ad005e4ee8016806b1b0c719400f801e021c06b4025813a28da00ac6970aae155403a400f8112003430380248007003c02d80690005003603f85550bcd000e000805300b60164042800500ca09cc3698041061200e40578015006a00f4007800d034e000c028803f0087002c04c801e80171a5c2aa802505d1000e01e85b701f6153c0218a190016000c132404180b6021402c8039002a01e4052403f8f223a1a01acd05007d007e1058dc9006e023471c40158002014c00780450d8600540118041001e02bc02c805b0d820124002808500ca082c035801f006a065c054406b84e60bc410583cc8087153c32880a6802f005c2f3403f8e0e32c4139808a802f01f4032400f80461ab41578095002e010402c8001124602bc01c87f315aa01ac041891700da189460d8c1d0a9e179c01f8043001e106c1c9857101b501b6055804100d61fcc51187ed14be00fc042800500b60abc02c800112461b0c48582f5015e0284032803500b60abc02c803904e601b4508807081430284042806504e60b7c04e88110cfd02ae15780950106000449186c3121601ac3fa87b90fe6288c01f805b00b200e405782af122e0bd4368834b02c2005c036811d00e101b601e804303f62cbc48d406b812a010401f8491002e0abc00089230106245c0558c1d055e02ac48d87eb14ba1fcc5118bc700b2000449181e100b60cd403586310dae140c2bf857d039e030c03687830ece30bc1d1835b15a502ae02c85ab0b6e00d460b807080d70abc02c800112460a8c2bf891b0b6e02ac038403f8fd62b1452e82af0002248c04a89130106245c0358aab007e0a9436b4095815e025402d40af8002014c05886c1015e0122058c2af0002338c057c00513b902ae36a853c814f02042f3400d8d82003201fc01700821ab43fa87b90eda1fac562862d086a18cc40e849301861e0c0bc8ad280731a2c01f82ad007102960028064814315341eb409d8a8e16ac56c4097800a025a014c8490051026e09b81ad012f0214032402981460c5401440958e0a024e368808506110136024805700990246024804d8d82001a00dc0af003500ce0268032811f1a4c059405f80be107a002c4eb0009023626f80048113046c002408782420012042c4e90009020e27280048103101c002407f8812001203ec401000901ee05e8004809711cc0024033809600ca031c47d011d000e2db8002803f018c06e401b803e006a03cc5c31a6501de2a9807a80e7359c02440719882011201ace07006901065b2804080df01e4002406789c60012015c6c30029003e2a7800e801b0034015405b801a1af202cc00d05a5015e006813c80ab00340aa4053801a365a028c00d1b79013e006870e809300344db4045801a258a020c00d12e900fe0068920807300344754035801a26a2017c00d0ba9009e15a8950801b003402786ab0d86009a014c18502f9009e0008006801b008c006400180020012012c1230009008e2738004802b013c49c4007806a26fa002c0051326001c042400f8d4e1662003c025000a264c0138015132a001c4c58a6b161d001e007898f002a26540028993161e00443a28969032e2b8c0038956802b003c4c786f50321003e18280051326003c01185d7002a01dc3608197132a1bd401786d1005228da00ac0230bae0052007c039125a1b0c1828023132a1bd404380d501ce13dc09f813b17fa003a01cc0fd0dea00e200ac0310e0a2c3400a40398d822652011c0051326008c0424027857223ea011c0051326009c0114037864201ca013c9ed0e0e009c521808b005308ac04e8030804f1c1c52182351605001e0028993056a0aec4a1800711c10096002899300470abc48a401980f60ec404984aa802b0bec14080f300ae37dc09b8185004d004e040891c801b04240024009973a1b240068011060a143c68584e7001228dc0098227040a077c28480410e822c3c2b14013801a0c140628a3709ce00442878d0b007e2c340098697031617a42f78cf706c211140058d871c6a093414a848f069a2dfc2578b05161e014a009c00d09e6143c00884e71a1601f45878e3c80230a042738a37041602740878aea801b342c2738993001a139c00882c711c100462738914801b143c01f8b0d001a004c0088c3a8027260c089899c80232c340068d0b007e00444cc89b112ba35b429e4011807e342c316801112c639bc4aa88230d5a12c43f987eb14462b145278a9d03020252008c62d007e342c008856d13c6267a008c0ef09ce25e2006c46b173a143c01f84af0d9200340088a3709e6139c36680150026302c02a401588d6082c6e480f9022a02c420280d9176a3844349812e801b2e7425786c90a1e00fc00682f5146e13cc27380090416005408c80c102920b8c1a2810a802b12bc23583810752155400a805b1432036402883ee801b12bc0068054802711ac00884e70a1e00fc5ce8d0b09ea28dc27980090d9a09cc009848d0182005400c800b0a56) (ReplayFast.packedGroup 4 0x17ba005c00d00163882006c00b0062002c001800f060a0034010801b001e0c1463380cb0a1200540048019031621f45b1802f181a184c2f7808f1889006e3618929124e2b8c668817e8033003c0698b9c801700640058d8c8033002c0ee800b001a003c00180210e8a395c0cb877712be2b8c4b8400b801a00ec001800f05ea0c0c3a289dd16c6037c05180370136002c04c4013801e0bd41408005010a0194105818701450036469800d0052366a006c0291c3e00a404186ad0fd62b1401f8083002600a400c80230d5a1fcc5118bc70fda297c5438003001a3904280850317d21b0c55a893111ae24cc31686370afe00cc0708038803300a470f808300521ab43f580350052020c01186ad1c821fd43dc87f314461fb452f801300062fa4361893111ae059c0068c6f0c5a2e2c00d400d801a0064329806e8053000c011803b002d006602580770a9e1a9c00c802d117a313c03f80668027008c01e80131b36005e007830505021d140148aea802700f4018800f004600f435687ed150e004c52f806301d5003600783050a9e018400680050316382c00b403f8d8638cc6da4035806a2b1408f403d804600ec36189311252305c493403b801e0bd4002808513ba01941058273034e010a013c00f060a3362007c001004e001c01580850076)) (q (ReplayFast.packedGroup 3 0xaa002c001001638ec002800f002a0c140238a6b0d5a1fd43dc8009006100160058e3b0016005401186ad0fda297c4bb800f060a025c0028085036603dc14c80ad0316121465380210039002630580190106002c00489a1137a25946d685ab012e00145a38a8b09f2106c3e589cd06c6019c67b8cdc802b014c005c00b002a000c00d8d9b003f0214121401b801e000c182800b01ce1ab43f68a5f0032025c2cd81b906e60a84056848517d10066305800f012e021400c4015802a234a00cc549003e020402f40158016003c0018305004e2ff40c580e702b100262a4860b001e04d40128008801b2d8c05f855500fe) (q (ReplayFast.packedGroup 2 0xc0048013000e00340154013801e0c145d78018801b0024001801f002d002600a8057000e00ac00080030012003c140819100261b2404b8745035a003457540018002024400ac005002a003a00cc00500ad00260078009002b1c14049861d012d0026002804d000a015c004400b803200aa004c0070076) (ReplayFast.packedGroup 1 0x30012002c0078001161a001400380110055002e0078b0d0031002600180150012004c003800b002a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2170212 : (runProg 6 (evenMask 217) (s2170212,get4 s2170212 0) p2170212).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1.H3 := by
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
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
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
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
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
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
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
  have Z581 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z743 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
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
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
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
  have Z1428 := (m.sepC 28 (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1471 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1604 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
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
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2638 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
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
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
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
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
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
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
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
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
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
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h27 h28 h44 h45 h52 h58 h59 h61 h64 h91 h110 h122 h125 h126
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u92 := (R u28 Z1375 28)
  have u46 := (R u110 Z2329 110)
  have u57 := Z2912
  have u121 := Z2913
  have u49 := (R u61 (R u57 Z2923 57) 61)
  have u41 := (R u61 (R u57 Z2924 57) 61)
  have u25 := (R u61 (R u57 Z2925 57) 61)
  have u62 := (R u126 Z3158 126)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2170212 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3880,(R u1 Z15 1),(R u1 Z15 1)⟩,(R Z1025 u5 5),Z1886,Z2766⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3968,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u121 Z1249 121),(R (R (R (R Z2140 u41 41) u44 44) u46 46) u58 58),Z2903⟩,⟨⟨Z566,Z4042,Z566,Z566⟩,Z1518,Z2390,(R u126 Z3302 126)⟩,⟨⟨(R (R Z814 u25 25) u49 49),Z4127,(R (R Z814 u25 25) u49 49),(R (R Z814 u25 25) u49 49)⟩,Z1721,(R (R (R Z2618 u49 49) u52 52) u59 59),Z3642⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3914,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R u6 Z1073 6),(R u70 Z1944 70),(R u126 Z2797 126)⟩,⟨⟨(R u65 Z403 65),Z3988,(R u65 Z403 65),(R u65 Z403 65)⟩,(R (R Z1321 u92 92) u122 122),Z2217,(R u121 Z3028 121)⟩,⟨⟨Z622,Z4060,Z622,Z622⟩,Z1562,Z2425,Z3333⟩,⟨⟨Z860,Z4146,Z860,Z860⟩,Z1763,Z2645,Z3713⟩⟩,⟨⟨⟨Z189,Z3931,Z189,Z189⟩,(R u7 Z1122 7),(R u71 Z1997 71),Z2834⟩,⟨⟨Z451,Z4004,Z451,Z451⟩,(R u28 Z1388 28),Z2264,(R u61 (R u57 Z3116 57) 61)⟩,⟨⟨(R u110 (R u70 Z679 70) 110),Z4092,(R u110 (R u70 Z679 70) 110),(R u110 (R u70 Z679 70) 110)⟩,Z1621,(R u110 Z2473 110),Z3386⟩,⟨Z896,Z1798,Z2688,Z3778⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3952,(R u70 Z278 70),(R u70 Z278 70)⟩,Z1176,Z2048,Z2855⟩,⟨⟨Z501,(R Z4023 u45 45),Z501,Z501⟩,Z1471,Z2315,Z3247⟩,⟨⟨Z739,Z4109,Z739,Z739⟩,(R u65 Z1673 65),(R (R (R Z2563 u49 49) u52 52) u58 58),Z3545⟩,⟨Z951,Z1837,Z2739,Z3828⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3885,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1037,Z1895,Z2783⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3972,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u121 Z1261 121),(R u110 Z2154 110),Z2909⟩,⟨⟨Z575,Z4047,Z575,Z575⟩,(R u126 Z1523 126),Z2410,Z3307⟩,⟨⟨(R u65 Z828 65),(R Z4132 u45 45),(R u65 Z828 65),(R u65 Z828 65)⟩,Z1733,Z2626,Z3654⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3918,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u70 Z1091 70),(R u70 Z1950 70),Z2808⟩,⟨⟨(R u65 Z412 65),Z3992,(R u65 Z412 65),(R u65 Z412 65)⟩,(R u28 (R u27 Z1376 27) 28),Z2221,(R Z3050 u91 91)⟩,⟨⟨(R Z630 u69 69),Z4079,(R Z630 u69 69),(R Z630 u69 69)⟩,Z1570,Z2431,Z3341⟩,⟨⟨Z873,Z4150,Z873,Z873⟩,Z1774,Z2676,Z3719⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3937,(R u6 Z257 6),(R u6 Z257 6)⟩,(R u71 Z1142 71),(R u71 Z2003 71),Z2839⟩,⟨⟨Z460,Z4008,Z460,Z460⟩,(R u28 Z1392 28),Z2268,(R u126 (R u110 Z3198 110) 126)⟩,⟨⟨Z709,Z4096,Z709,Z709⟩,Z1629,(R u121 Z2519 121),Z3413⟩,⟨(R u27 Z907 27),(R Z1821 u44 44),Z2692,Z3786⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3956,(R u7 Z286 7),(R u7 Z286 7)⟩,Z1190,Z2063,Z2859⟩,⟨⟨(R Z521 u91 91),Z4028,(R Z521 u91 91),(R Z521 u91 91)⟩,(R Z1479 u125 125),(R u126 (R u110 Z2363 110) 126),(R Z3259 u125 125)⟩,⟨⟨Z755,(R Z4114 u45 45),Z755,Z755⟩,(R u65 Z1681 65),Z2570,Z3564⟩,⟨Z984,Z1843,(R Z2748 u125 125),Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3902,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1045,(R u6 Z1909 6),(R u126 Z2787 126)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3978,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1300,Z2170,(R u121 Z2937 121)⟩,⟨⟨(R Z579 u92 92),Z4052,(R Z579 u92 92),(R Z579 u92 92)⟩,Z1534,Z2414,Z3317⟩,⟨⟨(R u65 Z835 65),(R Z4136 u45 45),(R u65 Z835 65),(R u65 Z835 65)⟩,Z1745,Z2636,Z3663⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z3922 u45 45),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u70 Z1099 70),(R u7 Z1971 7),Z2814⟩,⟨⟨Z428,Z3996,Z428,Z428⟩,(R u28 (R u27 Z1380 27) 28),Z2254,Z3086⟩,⟨⟨(R u70 Z661 70),Z4083,(R u70 Z661 70),(R u70 Z661 70)⟩,(R Z1585 u91 91),Z2435,Z3373⟩,⟨⟨Z880,Z4155,Z880,Z880⟩,Z1780,Z2680,Z3756⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3942,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u71 Z1150 71),Z2019,Z2844⟩,⟨⟨Z469,Z4014,Z469,Z469⟩,Z1428,Z2272,(R u126 (R (R Z3206 u122 122) u125 125) 126)⟩,⟨⟨(R u71 Z721 71),Z4101,(R u71 Z721 71),(R u71 Z721 71)⟩,(R Z1636 u92 92),(R u121 Z2528 121),Z3488⟩,⟨Z925,Z1827,Z2696,Z3792⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3960,(R u71 Z302 71),(R u71 Z302 71)⟩,Z1196,(R u121 Z2100 121),(R (R Z2885 u52 52) u64 64)⟩,⟨⟨Z527,Z4034,Z527,Z527⟩,Z1509,(R u126 (R u110 Z2371 110) 126),(R u126 Z3291 126)⟩,⟨⟨Z777,Z4118,Z777,Z777⟩,Z1687,(R Z2588 u122 122),Z3603⟩,⟨Z993,Z1848,(R Z2752 u125 125),Z3861⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3908,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R Z1054 u69 69),(R u70 Z1935 70),Z2792⟩,⟨⟨(R (R Z391 u25 25) u41 41),Z3982,(R (R Z391 u25 25) u41 41),(R (R Z391 u25 25) u41 41)⟩,(R (R Z1317 u92 92) u122 122),Z2201,(R u121 Z2944 121)⟩,⟨⟨Z610,Z4056,Z610,Z610⟩,Z1543,Z2420,Z3321⟩,⟨⟨Z849,Z4141,Z849,Z849⟩,Z1751,Z2641,Z3707⟩⟩,⟨⟨⟨Z161,Z3927,Z161,Z161⟩,Z1105,(R u71 Z1988 71),Z2823⟩,⟨⟨Z440,Z4000,Z440,Z440⟩,(R u28 (R u27 Z1384 27) 28),Z2259,(R (R Z3101 u92 92) u122 122)⟩,⟨⟨(R u70 Z670 70),Z4087,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1601,(R (R (R Z2461 u44 44) u46 46) u64 64),Z3380⟩,⟨⟨Z889,Z4161,Z889,Z889⟩,Z1789,Z2684,Z3762⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3946,(R u70 Z274 70),(R u70 Z274 70)⟩,(R u71 Z1156 71),Z2028,Z2849⟩,⟨⟨(R u27 Z484 27),Z4019,(R u27 Z484 27),(R u27 Z484 27)⟩,Z1459,(R u110 Z2306 110),Z3242⟩,⟨⟨(R u71 Z729 71),Z4105,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1640,Z2537,Z3496⟩,⟨(R Z945 u91 91),Z1833,(R Z2723 u49 49),Z3823⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3964,(R u71 Z310 71),(R u71 Z310 71)⟩,Z1210,(R u121 Z2107 121),Z2896⟩,⟨⟨Z557,Z4038,Z557,Z557⟩,Z1513,Z2382,Z3296⟩,⟨⟨Z790,(R Z4123 u45 45),Z790,Z790⟩,Z1710,(R Z2593 u122 122),Z3633⟩,⟨(R Z1001 u92 92),(R (R Z1874 u5 5) u45 45),Z2757,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3881,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1032,Z1889,Z2780⟩,⟨⟨Z315,Z3969,Z315,Z315⟩,(R u121 Z1251 121),(R (R (R Z2141 u41 41) u44 44) u58 58),Z2906⟩,⟨⟨Z568,Z4043,Z568,Z568⟩,Z1519,Z2392,(R u126 Z3303 126)⟩,⟨⟨(R u65 Z821 65),Z4128,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1722,(R (R Z2619 u52 52) u59 59),Z3645⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3915,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R u6 Z1076 6),(R u110 (R u70 Z1946 70) 110),Z2802⟩,⟨⟨(R u65 Z405 65),Z3989,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u28 (R u27 Z1327 27) 28),Z2218,(R u121 Z3036 121)⟩,⟨⟨Z625,Z4062,Z625,Z625⟩,Z1563,Z2427,Z3335⟩,⟨⟨Z863,Z4147,Z863,Z863⟩,Z1768,Z2646,Z3715⟩⟩,⟨⟨⟨Z190,Z3932,Z190,Z190⟩,(R u7 Z1124 7),(R u71 Z1999 71),Z2835⟩,⟨⟨Z453,Z4005,Z453,Z453⟩,(R u28 Z1389 28),Z2265,(R u61 (R u57 Z3118 57) 61)⟩,⟨⟨(R u7 Z691 7),(R Z4093 u45 45),(R u7 Z691 7),(R u7 Z691 7)⟩,Z1622,(R u110 Z2474 110),Z3388⟩,⟨Z898,Z1799,Z2689,Z3780⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3953,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1178,Z2049,Z2856⟩,⟨⟨Z504,Z4025,Z504,Z504⟩,(R Z1476 u125 125),(R Z2328 u125 125),Z3256⟩,⟨⟨Z743,Z4110,Z743,Z743⟩,(R u65 Z1675 65),(R (R (R Z2565 u49 49) u52 52) u58 58),Z3546⟩,⟨Z952,Z1839,Z2742,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3898,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1039,(R Z1900 u69 69),(R u126 Z2784 126)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3973,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R Z1263 u91 91),(R u110 Z2156 110),Z2910⟩,⟨⟨(R Z576 u92 92),Z4049,(R Z576 u92 92),(R Z576 u92 92)⟩,(R u126 Z1525 126),Z2411,Z3308⟩,⟨⟨(R u65 Z830 65),(R Z4133 u45 45),(R u65 Z830 65),(R u65 Z830 65)⟩,Z1741,Z2627,Z3656⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3919,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u70 Z1093 70),(R u110 (R u70 Z1951 70) 110),Z2809⟩,⟨⟨Z417,Z3993,Z417,Z417⟩,(R u28 (R u27 Z1377 27) 28),Z2222,Z3052⟩,⟨⟨Z633,Z4080,Z633,Z633⟩,Z1575,Z2432,Z3351⟩,⟨⟨Z875,Z4152,Z875,Z875⟩,Z1775,Z2677,Z3721⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3938,(R u6 Z259 6),(R u6 Z259 6)⟩,(R u71 Z1144 71),(R u71 Z2004 71),Z2840⟩,⟨⟨Z463,Z4009,Z463,Z463⟩,(R u28 Z1393 28),Z2269,(R u126 Z3199 126)⟩,⟨⟨(R u71 Z714 71),Z4097,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1633,(R u121 Z2522 121),Z3465⟩,⟨Z911,(R (R Z1823 u44 44) u52 52),Z2693,Z3787⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3957,(R u7 Z287 7),(R u7 Z287 7)⟩,Z1191,(R u121 Z2093 121),(R (R Z2880 u52 52) u64 64)⟩,⟨⟨(R Z524 u91 91),Z4029,(R Z524 u91 91),(R Z524 u91 91)⟩,(R Z1480 u125 125),(R u126 (R u110 Z2365 110) 126),(R Z3260 u125 125)⟩,⟨⟨Z758,Z4115,Z758,Z758⟩,(R u65 Z1682 65),Z2571,Z3570⟩,⟨Z987,Z1845,Z2749,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3904,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1048,(R u6 Z1912 6),(R u126 Z2788 126)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3979,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1301,(R (R (R Z2191 u41 41) u44 44) u59 59),(R u121 Z2938 121)⟩,⟨⟨Z580,Z4053,Z580,Z580⟩,(R u27 Z1535 27),Z2416,Z3318⟩,⟨⟨(R u65 Z837 65),(R Z4137 u45 45),(R u65 Z837 65),(R u65 Z837 65)⟩,Z1746,Z2638,Z3670⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3924,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u70 Z1100 70),(R u7 Z1973 7),Z2815⟩,⟨⟨Z431,(R Z3997 u45 45),Z431,Z431⟩,(R u28 (R u27 Z1381 27) 28),Z2255,Z3095⟩,⟨⟨(R u70 Z664 70),Z4084,(R u70 Z664 70),(R u70 Z664 70)⟩,(R Z1586 u91 91),(R (R (R Z2456 u44 44) u46 46) u64 64),Z3375⟩,⟨⟨Z882,Z4157,Z882,Z882⟩,Z1783,Z2681,Z3758⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3943,(R u70 Z271 70),(R u70 Z271 70)⟩,(R u71 Z1152 71),Z2022,Z2845⟩,⟨⟨Z472,Z4015,Z472,Z472⟩,(R Z1449 u25 25),Z2275,Z3211⟩,⟨⟨(R u71 Z723 71),Z4102,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1637,(R u121 Z2529 121),Z3489⟩,⟨Z928,Z1828,Z2698,Z3801⟩⟩,⟨⟨⟨(R u71 Z303 71),(R Z3961 u45 45),(R u71 Z303 71),(R u71 Z303 71)⟩,Z1200,(R u121 Z2102 121),Z2886⟩,⟨⟨Z528,Z4035,Z528,Z528⟩,Z1510,(R u126 (R u110 Z2372 110) 126),(R u126 Z3292 126)⟩,⟨⟨Z784,Z4119,Z784,Z784⟩,Z1693,(R Z2589 u122 122),Z3613⟩,⟨(R Z998 u92 92),Z1849,Z2753,Z3862⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3911,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R Z1056 u69 69),(R u70 Z1938 70),(R u126 Z2793 126)⟩,⟨⟨(R u65 Z396 65),Z3983,(R u65 Z396 65),(R u65 Z396 65)⟩,(R (R Z1318 u92 92) u122 122),Z2206,(R (R (R u121 Z2945 121) u122 122) u125 125)⟩,⟨⟨Z616,Z4057,Z616,Z616⟩,Z1544,Z2421,Z3327⟩,⟨⟨Z852,Z4142,Z852,Z852⟩,Z1752,Z2642,Z3708⟩⟩,⟨⟨⟨Z162,Z3928,Z162,Z162⟩,Z1110,(R u71 Z1991 71),Z2824⟩,⟨⟨Z442,Z4001,Z442,Z442⟩,(R u28 (R u27 Z1385 27) 28),Z2261,(R (R Z3102 u92 92) u122 122)⟩,⟨⟨(R u110 (R u70 Z674 70) 110),Z4089,(R u110 (R u70 Z674 70) 110),(R u110 (R u70 Z674 70) 110)⟩,(R u28 Z1604 28),(R u110 Z2462 110),Z3382⟩,⟨⟨Z892,Z4162,Z892,Z892⟩,Z1794,Z2685,Z3763⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3947,(R u70 Z275 70),(R u70 Z275 70)⟩,Z1158,Z2033,Z2850⟩,⟨⟨Z487,Z4020,Z487,Z487⟩,Z1465,(R u110 Z2307 110),Z3243⟩,⟨⟨(R u71 Z730 71),Z4106,(R u71 Z730 71),(R u71 Z730 71)⟩,(R u1 Z1644 1),Z2541,Z3517⟩,⟨(R Z948 u91 91),Z1834,Z2729,Z3824⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3965,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1212,(R u121 Z2109 121),Z2898⟩,⟨⟨Z560,(R Z4039 u45 45),Z560,Z560⟩,(R u126 Z1514 126),Z2387,Z3297⟩,⟨⟨Z791,Z4124,Z791,Z791⟩,Z1715,Z2594,Z3635⟩,⟨(R Z1002 u92 92),Z1879,Z2759,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3883,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1034,Z1890,(R u126 Z2781 126)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3970,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u121 Z1252 121),(R (R (R Z2143 u44 44) u46 46) u58 58),Z2907⟩,⟨⟨Z571,Z4044,Z571,Z571⟩,(R u126 Z1520 126),Z2401,(R u126 Z3305 126)⟩,⟨⟨(R u65 Z824 65),Z4129,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1727,Z2621,Z3652⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3916,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R u70 Z1086 70),(R u70 Z1947 70),Z2806⟩,⟨⟨(R u65 Z408 65),Z3990,(R u65 Z408 65),(R u65 Z408 65)⟩,(R u28 (R u27 Z1328 27) 28),Z2219,(R u121 Z3037 121)⟩,⟨⟨(R Z627 u69 69),Z4077,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1564,Z2429,Z3337⟩,⟨⟨Z866,Z4148,Z866,Z866⟩,Z1769,Z2674,Z3716⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3933,(R u6 Z255 6),(R u6 Z255 6)⟩,(R u7 Z1127 7),(R u71 Z2000 71),Z2836⟩,⟨⟨Z457,Z4006,Z457,Z457⟩,(R u28 Z1390 28),Z2266,(R u61 (R u57 Z3123 57) 61)⟩,⟨⟨(R u7 Z700 7),Z4094,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1623,Z2486,Z3390⟩,⟨Z902,Z1800,Z2690,Z3782⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3954,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,Z1181,Z2059,Z2857⟩,⟨⟨Z507,Z4026,Z507,Z507⟩,(R Z1477 u125 125),(R u126 (R u110 Z2358 110) 126),Z3257⟩,⟨⟨Z749,Z4112,Z749,Z749⟩,(R u65 Z1676 65),(R (R Z2567 u52 52) u58 58),Z3547⟩,⟨Z978,Z1841,Z2745,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3900,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1041,(R Z1901 u69 69),Z2785⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3974,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,Z1269,(R u110 Z2161 110),Z2911⟩,⟨⟨(R Z577 u92 92),Z4050,(R Z577 u92 92),(R Z577 u92 92)⟩,(R u126 Z1526 126),Z2412,Z3309⟩,⟨⟨(R u65 Z832 65),(R Z4134 u45 45),(R u65 Z832 65),(R u65 Z832 65)⟩,Z1742,Z2630,Z3658⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3920,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u70 Z1095 70),Z1958,Z2811⟩,⟨⟨Z421,Z3994,Z421,Z421⟩,(R u28 (R u27 Z1378 27) 28),Z2252,(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨(R u6 Z644 6),(R Z4081 u45 45),(R u6 Z644 6),(R u6 Z644 6)⟩,Z1576,Z2433,Z3353⟩,⟨⟨Z876,Z4153,Z876,Z876⟩,Z1777,Z2678,Z3722⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3940,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u71 Z1146 71),Z2005,Z2841⟩,⟨⟨Z466,Z4010,Z466,Z466⟩,(R u28 Z1394 28),Z2270,(R u126 (R u110 Z3200 110) 126)⟩,⟨⟨(R u71 Z717 71),Z4098,(R u71 Z717 71),(R u71 Z717 71)⟩,(R Z1634 u92 92),(R u121 Z2523 121),Z3472⟩,⟨(R u27 Z913 27),(R (R Z1824 u44 44) u52 52),Z2694,Z3789⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3958,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,Z1193,(R u121 Z2096 121),(R (R Z2881 u52 52) u64 64)⟩,⟨⟨(R Z525 u91 91),Z4031,(R Z525 u91 91),(R Z525 u91 91)⟩,(R Z1505 u62 62),(R u126 (R u110 Z2367 110) 126),(R Z3261 u125 125)⟩,⟨⟨Z760,Z4116,Z760,Z760⟩,(R u65 Z1684 65),Z2579,Z3572⟩,⟨Z989,Z1846,(R Z2750 u125 125),Z3859⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3906,(R u65 Z33 65),(R u65 Z33 65)⟩,(R Z1051 u69 69),(R u6 Z1918 6),(R u126 Z2790 126)⟩,⟨⟨Z368,Z3980,Z368,Z368⟩,Z1303,(R (R (R Z2193 u41 41) u44 44) u59 59),(R u121 Z2942 121)⟩,⟨⟨Z581,(R Z4054 u45 45),Z581,Z581⟩,(R u27 Z1540 27),Z2418,Z3319⟩,⟨⟨Z840,(R Z4139 u45 45),Z840,Z840⟩,Z1748,Z2639,Z3689⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3925,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u70 Z1102 70),(R u7 Z1977 7),Z2817⟩,⟨⟨Z434,(R Z3998 u45 45),Z434,Z434⟩,(R u28 (R u27 Z1382 27) 28),Z2257,(R Z3099 u122 122)⟩,⟨⟨(R u70 Z667 70),Z4085,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1587,(R (R (R Z2458 u44 44) u46 46) u64 64),Z3376⟩,⟨⟨Z884,Z4158,Z884,Z884⟩,Z1784,Z2682,Z3759⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3944,(R u70 Z272 70),(R u70 Z272 70)⟩,(R u71 Z1153 71),Z2023,Z2846⟩,⟨⟨Z473,Z4016,Z473,Z473⟩,Z1455,(R u110 Z2303 110),(R u61 Z3227 61)⟩,⟨⟨(R u71 Z726 71),Z4103,(R u71 Z726 71),(R u71 Z726 71)⟩,(R Z1638 u92 92),(R u121 Z2531 121),Z3491⟩,⟨Z931,Z1830,Z2699,Z3803⟩⟩,⟨⟨⟨(R u71 Z308 71),(R Z3962 u45 45),(R u71 Z308 71),(R u71 Z308 71)⟩,Z1202,(R u121 Z2104 121),Z2890⟩,⟨⟨Z554,Z4036,Z554,Z554⟩,(R u126 Z1511 126),(R u126 (R u110 Z2374 110) 126),(R u126 Z3294 126)⟩,⟨⟨Z787,Z4120,Z787,Z787⟩,Z1701,(R Z2591 u122 122),Z3620⟩,⟨(R Z999 u92 92),Z1850,Z2754,Z3863⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3912,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,Z1057,(R u110 (R u70 Z1940 70) 110),(R u126 Z2794 126)⟩,⟨⟨(R u65 Z399 65),Z3984,(R u65 Z399 65),(R u65 Z399 65)⟩,(R (R Z1319 u92 92) u122 122),Z2211,(R u121 Z3026 121)⟩,⟨⟨Z618,Z4058,Z618,Z618⟩,(R u27 Z1547 27),Z2422,Z3328⟩,⟨⟨Z854,Z4143,Z854,Z854⟩,Z1754,Z2643,Z3710⟩⟩,⟨⟨⟨Z187,Z3929,Z187,Z187⟩,(R u7 Z1116 7),(R u71 Z1993 71),Z2832⟩,⟨⟨Z448,Z4002,Z448,Z448⟩,(R u28 Z1386 28),Z2262,(R Z3103 u92 92)⟩,⟨⟨(R u70 Z676 70),Z4090,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1615,(R u110 Z2464 110),Z3384⟩,⟨⟨Z894,Z4164,Z894,Z894⟩,Z1795,Z2686,Z3775⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3948,(R u70 Z276 70),(R u70 Z276 70)⟩,Z1163,Z2034,Z2853⟩,⟨⟨(R u27 Z490 27),Z4021,(R u27 Z490 27),(R u27 Z490 27)⟩,Z1466,(R u110 Z2309 110),Z3244⟩,⟨⟨(R u71 Z732 71),Z4107,(R u71 Z732 71),(R u71 Z732 71)⟩,(R u1 Z1647 1),Z2560,Z3519⟩,⟨(R Z949 u91 91),Z1835,Z2732,Z3826⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3966,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1213,Z2117,Z2899⟩,⟨⟨Z562,Z4040,Z562,Z562⟩,(R u126 Z1516 126),Z2388,Z3300⟩,⟨⟨(R u1 Z795 1),Z4125,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1716,(R (R (R Z2615 u49 49) u52 52) u59 59),Z3639⟩,⟨(R Z1003 u92 92),Z1880,Z2760,Z3871⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3884,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1035,Z1892,Z2782⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3971,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u121 Z1260 121),(R u110 Z2150 110),Z2908⟩,⟨⟨(R Z574 u92 92),Z4045,(R Z574 u92 92),(R Z574 u92 92)⟩,(R u126 Z1522 126),Z2409,(R u126 Z3306 126)⟩,⟨⟨(R u65 Z826 65),Z4131,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1731,Z2623,Z3653⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3917,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R u70 Z1089 70),(R u110 (R u70 Z1949 70) 110),Z2807⟩,⟨⟨(R u65 Z411 65),Z3991,(R u65 Z411 65),(R u65 Z411 65)⟩,(R (R u27 (R Z1348 u25 25) 27) u59 59),Z2220,(R u121 Z3039 121)⟩,⟨⟨(R Z628 u69 69),Z4078,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1569,Z2430,Z3339⟩,⟨⟨Z872,Z4149,Z872,Z872⟩,Z1773,Z2675,Z3718⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3934,(R u6 Z256 6),(R u6 Z256 6)⟩,(R u71 Z1139 71),(R u71 Z2002 71),Z2837⟩,⟨⟨Z459,Z4007,Z459,Z459⟩,(R u28 Z1391 28),Z2267,(R (R u61 (R Z3129 u45 45) 61) u62 62)⟩,⟨⟨(R u7 Z703 7),Z4095,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1628,(R u121 Z2516 121),Z3410⟩,⟨Z905,(R (R Z1820 u44 44) u52 52),Z2691,Z3784⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3955,(R u7 Z285 7),(R u7 Z285 7)⟩,Z1184,Z2061,Z2858⟩,⟨⟨Z513,Z4027,Z513,Z513⟩,(R Z1478 u125 125),(R u126 (R u110 Z2361 110) 126),(R Z3258 u125 125)⟩,⟨⟨Z752,Z4113,Z752,Z752⟩,(R u65 Z1679 65),Z2568,Z3550⟩,⟨Z981,Z1842,(R Z2747 u125 125),Z3831⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3901,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1043,(R Z1902 u69 69),Z2786⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3977,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R (R Z1294 u25 25) u58 58),(R Z2167 u122 122),(R u121 Z2936 121)⟩,⟨⟨(R Z578 u92 92),Z4051,(R Z578 u92 92),(R Z578 u92 92)⟩,Z1528,Z2413,Z3315⟩,⟨⟨(R u65 Z834 65),(R Z4135 u45 45),(R u65 Z834 65),(R u65 Z834 65)⟩,Z1744,Z2632,Z3661⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z3921 u45 45),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u70 Z1097 70),(R u7 Z1965 7),Z2813⟩,⟨⟨Z425,Z3995,Z425,Z425⟩,(R u28 (R u27 Z1379 27) 28),Z2253,Z3083⟩,⟨⟨(R u6 Z647 6),Z4082,(R u6 Z647 6),(R u6 Z647 6)⟩,(R Z1581 u91 91),Z2434,Z3372⟩,⟨⟨Z878,Z4154,Z878,Z878⟩,Z1778,Z2679,Z3724⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3941,(R u6 Z263 6),(R u6 Z263 6)⟩,(R u71 Z1148 71),Z2011,Z2843⟩,⟨⟨Z468,Z4013,Z468,Z468⟩,(R u28 Z1395 28),Z2271,(R u126 (R u110 Z3204 110) 126)⟩,⟨⟨(R u71 Z720 71),Z4099,(R u71 Z720 71),(R u71 Z720 71)⟩,(R Z1635 u92 92),(R u121 Z2525 121),Z3486⟩,⟨(R u27 Z916 27),(R (R Z1825 u44 44) u52 52),Z2695,Z3791⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3959,(R u71 Z301 71),(R u71 Z301 71)⟩,Z1194,(R u121 Z2098 121),(R (R Z2884 u52 52) u64 64)⟩,⟨⟨(R Z526 u91 91),Z4032,(R Z526 u91 91),(R Z526 u91 91)⟩,Z1508,(R u126 (R u110 Z2369 110) 126),(R Z3263 u125 125)⟩,⟨⟨Z771,Z4117,Z771,Z771⟩,(R u65 Z1685 65),Z2583,Z3591⟩,⟨Z990,Z1847,(R Z2751 u125 125),Z3860⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3907,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R Z1053 u69 69),(R u6 Z1924 6),Z2791⟩,⟨⟨(R u1 Z370 1),Z3981,(R u1 Z370 1),(R u1 Z370 1)⟩,Z1312,(R (R (R Z2194 u41 41) u44 44) u59 59),(R u121 Z2943 121)⟩,⟨⟨Z586,Z4055,Z586,Z586⟩,(R u27 Z1541 27),Z2419,Z3320⟩,⟨⟨Z845,Z4140,Z845,Z845⟩,Z1749,Z2640,Z3696⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3926,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u70 Z1103 70),(R u7 Z1978 7),Z2819⟩,⟨⟨Z437,Z3999,Z437,Z437⟩,(R u28 (R u27 Z1383 27) 28),Z2258,(R (R Z3100 u92 92) u122 122)⟩,⟨⟨(R u110 (R u70 Z668 70) 110),Z4086,(R u110 (R u70 Z668 70) 110),(R u110 (R u70 Z668 70) 110)⟩,Z1595,(R (R Z2460 u44 44) u64 64),Z3378⟩,⟨⟨Z886,Z4159,Z886,Z886⟩,Z1786,Z2683,Z3760⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3945,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u71 Z1155 71),Z2025,Z2847⟩,⟨⟨Z474,Z4018,Z474,Z474⟩,Z1456,(R u110 Z2304 110),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R u71 Z727 71),(R Z4104 u45 45),(R u71 Z727 71),(R u71 Z727 71)⟩,(R Z1639 u92 92),(R u121 Z2532 121),Z3495⟩,⟨Z937,Z1831,Z2700,Z3808⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3963,(R u71 Z309 71),(R u71 Z309 71)⟩,Z1207,(R u121 Z2106 121),Z2892⟩,⟨⟨Z555,Z4037,Z555,Z555⟩,Z1512,(R u110 Z2377 110),Z3295⟩,⟨⟨Z789,Z4122,Z789,Z789⟩,Z1707,(R Z2592 u122 122),Z3632⟩,⟨Z1000,Z1851,Z2756,Z3864⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3913,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R u6 Z1069 6),(R u70 Z1941 70),(R u126 Z2796 126)⟩,⟨⟨(R u65 Z402 65),Z3987,(R u65 Z402 65),(R u65 Z402 65)⟩,(R Z1320 u122 122),Z2214,(R u121 Z3027 121)⟩,⟨⟨Z619,Z4059,Z619,Z619⟩,(R u27 Z1553 27),Z2424,Z3331⟩,⟨⟨Z858,Z4144,Z858,Z858⟩,Z1760,Z2644,Z3712⟩⟩,⟨⟨⟨Z188,Z3930,Z188,Z188⟩,(R u7 Z1118 7),(R u71 Z1994 71),Z2833⟩,⟨⟨Z450,Z4003,Z450,Z450⟩,(R u28 Z1387 28),Z2263,(R (R Z3104 u92 92) u122 122)⟩,⟨⟨(R u110 (R u70 Z677 70) 110),Z4091,(R u110 (R u70 Z677 70) 110),(R u110 (R u70 Z677 70) 110)⟩,Z1617,(R u110 Z2472 110),Z3385⟩,⟨⟨Z895,Z4166,Z895,Z895⟩,Z1797,Z2687,Z3776⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3951,(R u70 Z277 70),(R u70 Z277 70)⟩,Z1172,Z2038,Z2854⟩,⟨⟨(R u27 Z493 27),Z4022,(R u27 Z493 27),(R u27 Z493 27)⟩,Z1468,(R u110 Z2311 110),Z3246⟩,⟨⟨Z735,Z4108,Z735,Z735⟩,(R u65 Z1670 65),(R (R (R Z2562 u49 49) u52 52) u58 58),Z3524⟩,⟨(R Z950 u91 91),Z1836,Z2738,Z3827⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3967,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1214,(R (R (R (R Z2138 u41 41) u44 44) u46 46) u58 58),Z2902⟩,⟨⟨Z564,Z4041,Z564,Z564⟩,(R u126 Z1517 126),Z2389,(R u126 Z3301 126)⟩,⟨⟨(R u1 Z804 1),Z4126,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1720,(R (R (R Z2616 u49 49) u52 52) u59 59),Z3641⟩,⟨Z1004,Z1884,Z2765,Z3875⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2170212 ok2170212)
