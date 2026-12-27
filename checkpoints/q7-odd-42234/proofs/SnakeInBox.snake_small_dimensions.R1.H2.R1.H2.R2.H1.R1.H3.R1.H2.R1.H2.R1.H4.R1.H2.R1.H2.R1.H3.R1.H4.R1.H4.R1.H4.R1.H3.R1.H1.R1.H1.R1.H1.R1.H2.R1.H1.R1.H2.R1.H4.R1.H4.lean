import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1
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
private def s2459143 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3195245) (lf 155653) (lf 155653)) (lf 89464347826474012186542088) (lf 12101532530700077006856) (lf 62129856929895)) (node (node (lf 9961593105864873607174) (lf 14630821978) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 12819226791) (lf 114912858317001) (lf 141303956054201)) (node (node (lf 10330428900450345598996) (lf 16107044881) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 101716973658265) (lf 8389369885) (lf 3178765)) (node (node (lf 10671579287) (lf 119860995244116) (lf 10671579287) (lf 10671579287)) (lf 140200551866543) (lf 127558852591782) (lf 3309887))) (node (node (node (lf 172037) (lf 3252619) (lf 172037) (lf 172037)) (lf 58827831894059) (lf 58829979623499) (lf 132507192090855)) (node (node (lf 1187977) (lf 10200743943) (lf 1187977) (lf 1187977)) (lf 3557187603) (lf 51132995510293) (lf 8255266875)) (node (node (lf 50031738724379) (lf 128653061865496) (lf 50031738724379) (lf 50031738724379)) (lf 94905178124558541550600218) (lf 745503) (lf 3162391)) (node (node (lf 2886000675) (lf 131956025983066) (lf 2886000675) (lf 2886000675)) (lf 5033746499) (lf 7584161833) (lf 3227975))) (node (node (node (lf 1122313) (lf 3441021) (lf 1122313) (lf 1122313)) (lf 368683) (lf 630859) (lf 9372026984762366017742)) (node (node (lf 46730922074131) (lf 15435874311) (lf 46730922074131) (lf 46730922074131)) (lf 846777897163456660) (lf 119311441764553) (lf 1720444884832075838)) (node (node (lf 2214830107) (lf 139649252048936) (lf 2214830107) (lf 2214830107)) (lf 33539064504349) (lf 6241787937) (lf 3359011)) (node (node (lf 3557138469) (lf 138555109113976) (lf 3557138469) (lf 3557138469)) (lf 117111747322053) (lf 132506789159081) (lf 3391829))) (node (node (node (lf 9887797121271134814212) (lf 1187973) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 3288719399) (lf 7449731143) (lf 1153054011731804336)) (node (node (lf 7822122132367603810436) (lf 12080021521) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 3825639465) (lf 14832853147) (lf 3195139)) (node (node (lf 14832378013) (lf 126456320278586) (lf 14832378013) (lf 14832378013)) (lf 139100905971885) (lf 7046996005) (lf 3309867)) (node (lf 127004935774371) (lf 127007083520195) (lf 130857655943338) (lf 3490145)))) (node (node (node (node (lf 1204357) (lf 3342703) (lf 1204357) (lf 1204357)) (lf 128105521160359) (lf 119310502125705) (lf 62129856897071)) (node (node (lf 1302663) (lf 15704563818) (lf 1302663) (lf 1302663)) (lf 3288719401) (lf 1080978823360086160) (lf 140754200232120)) (node (node (lf 84122774184073) (lf 16912449553) (lf 84122774184073) (lf 84122774184073)) (lf 1116994424494424216) (lf 139103053766861) (lf 3293453)) (node (node (lf 1318945) (lf 136353669906516) (lf 1318945) (lf 1318945)) (lf 1144019321196232862) (lf 7584161895) (lf 3440961))) (node (node (node (lf 1220741) (lf 3449251) (lf 1220741) (lf 1220741)) (lf 102815948431523) (lf 12175328519692063703115) (lf 140203907735783)) (node (node (lf 1543675923) (lf 12080021511) (lf 1543675923) (lf 1543675923)) (lf 33538661834773) (lf 1531274456545656852) (lf 8389615709)) (node (node (lf 102815008792731) (lf 139648178307096) (lf 102815008792731) (lf 102815008792731)) (lf 103916399583387) (lf 1040463) (lf 3375385)) (node (node (lf 11208532131) (lf 128658296356966) (lf 11208532131) (lf 11208532131)) (lf 13624729795) (lf 66528037642313) (lf 3424585))) (node (node (node (lf 79791760605864921497911300) (lf 3383707) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 4094009381) (lf 761933) (lf 9372026984762097385646)) (node (node (lf 46731190542357) (lf 16107044871) (lf 46731190542357) (lf 46731190542357)) (lf 103366241058964) (lf 119311441666201) (lf 17181958334)) (node (node (lf 4093911069) (lf 117659824472116) (lf 4093911069) (lf 4093911069)) (lf 4094074925) (lf 811075) (lf 3211559)) (node (lf 99517413499043) (lf 1630279) (lf 1080992019110232232) (lf 3539285))) (node (node (node (lf 1286277) (lf 11275378728) (lf 1286277) (lf 1286277)) (lf 4228243499) (lf 16040730831) (lf 1007715)) (node (node (lf 47830836387863) (lf 13422362641) (lf 47830836387863) (lf 47830836387863)) (lf 66524279119913) (lf 6241869909) (lf 3260675)) (node (node (lf 1302559) (lf 138550948364346) (lf 1302559) (lf 1302559)) (lf 1135011022027194524) (lf 61029808136231) (lf 3375413)) (node (lf 11745419427) (lf 127007486173379) (lf 8389533803) (lf 3391845)))) (node (node (node (node (lf 1335431) (lf 3457393) (lf 1335431) (lf 1335431)) (lf 6789194545579406164104) (lf 128106595131529) (lf 61030076833871)) (node (node (lf 1695903) (lf 16644087928) (lf 1695903) (lf 1695903)) (lf 7583703081) (lf 1745043) (lf 8523849851)) (node (node (lf 119309428007063) (lf 92369177608216) (lf 119309428007063) (lf 119309428007063)) (lf 34638710399003) (lf 1135028616763703500) (lf 3244303)) (node (node (lf 270365) (lf 126458199326806) (lf 270365) (lf 270365)) (lf 11806195463340117327904) (lf 66528037642343) (lf 3547567))) (node (node (node (lf 73735) (lf 3162491) (lf 73735) (lf 73735)) (lf 129204361715875) (lf 129207314784459) (lf 140203907735727)) (node (node (lf 10109040946669330530323) (lf 13422362631) (lf 10109040946669330530323) (lf 10109040946669330530323)) (lf 11363464596172608782372) (lf 990910679573102740) (lf 17181941980)) (node (node (lf 102815008776339) (lf 116559507521576) (lf 102815008776339) (lf 102815008776339)) (lf 103366643761306) (lf 6107619359) (lf 3490073)) (node (node (lf 1351717) (lf 139653412798566) (lf 1351717) (lf 1351717)) (lf 46734143692867) (lf 136905372803303) (lf 3162443))) (node (node (node (lf 7379454313395251101828) (lf 3539327) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 11611234469) (lf 14027432133) (lf 7584210993)) (node (node (lf 83418980732527781374738436) (lf 16912449543) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 12416508055) (lf 136903762026649) (lf 141304358969585)) (node (node (lf 6241624093) (lf 131953475846196) (lf 6241624093) (lf 6241624093)) (lf 8389107741) (lf 6913024035) (lf 3408169)) (node (lf 810742502202318980) (lf 56630151028807) (lf 7449960523) (lf 3473751))) (node (node (node (lf 1679517) (lf 12483338298) (lf 1679517) (lf 1679517)) (lf 7449600047) (lf 1071971074416656582) (lf 2039929)) (node (node (lf 10671562903) (lf 14362001425) (lf 10671562903) (lf 10671562903)) (lf 8120639513) (lf 68725718605909) (lf 3449251)) (node (node (lf 2080595991) (lf 119860189937736) (lf 2080595991) (lf 2080595991)) (lf 8523341883) (lf 13208337187768711561254) (lf 3506485)) (node (lf 8486285992611741450374) (lf 8486430125394151096454) (lf 876589) (lf 3539301)))) (node (node (node (node (lf 1597603) (lf 3391859) (lf 1597603) (lf 1597603)) (lf 8560118009301034123400) (lf 8560262138234951729288) (lf 69826438291535)) (node (node (lf 139273) (lf 17046741118) (lf 139273) (lf 139273)) (lf 797232803100295312) (lf 1794243) (lf 8523833451)) (node (node (lf 7969822190145161576584) (lf 116558433779736) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 67624193450027) (lf 1135028616360984732) (lf 3522835)) (node (node (lf 1335331) (lf 138552827412566) (lf 1335331) (lf 1335331)) (lf 1441185969377509408) (lf 66527500754985) (lf 3178821))) (node (node (node (lf 1122439) (lf 3277179) (lf 1122439) (lf 1122439)) (lf 1053937981860438178) (lf 981897982156300482) (lf 140203773485263)) (node (node (lf 10403111059) (lf 14362001415) (lf 10403111059) (lf 10403111059)) (lf 11363464596172608667668) (lf 14564384967) (lf 2089087)) (node (node (lf 837756402579759250) (lf 128654135607336) (lf 837756402579759250) (lf 837756402579759250)) (lf 4094124077) (lf 8523538463) (lf 3244315)) (node (node (lf 3557072931) (lf 139653681234026) (lf 3557072931) (lf 3557072931)) (lf 46734412161093) (lf 136904835915945) (lf 3178833))) (node (node (node (lf 237573) (lf 1106053) (lf 237573) (lf 237573)) (lf 12684992677) (lf 1695823) (lf 141303419363561)) (node (node (lf 99516339658901) (lf 10200743953) (lf 99516339658901) (lf 99516339658901)) (lf 12349390998) (lf 1117012018962530456) (lf 141304291852528)) (node (node (lf 12684861595) (lf 109963645616186) (lf 12684861595) (lf 12684861595)) (lf 103916399665309) (lf 811045) (lf 3522857)) (node (lf 56628003266595) (lf 56630687948871) (lf 109412288176132714901618730) (lf 3375457))) (node (node (node (lf 385041) (lf 14228168788) (lf 385041) (lf 385041)) (lf 16040468655) (lf 5436448841) (lf 206716307046456)) (node (node (lf 14429708439) (lf 15435874321) (lf 14429708439) (lf 14429708439)) (lf 16711622837) (lf 6241820749) (lf 3383707)) (node (node (lf 253975) (lf 136352864600136) (lf 253975) (lf 253975)) (lf 11732696719070832476190) (lf 131407277777063) (lf 3440955)) (node (lf 26940786647049) (lf 44535120453641) (lf 1024077) (lf 3457383))))) (node (node (node (node (node (lf 286739) (lf 3342701) (lf 286739) (lf 286739)) (lf 89464347826477860678582280) (lf 128106595147973) (lf 69826572574827)) (node (node (lf 1302673) (lf 15435874309) (lf 1302673) (lf 1302673)) (lf 16040452263) (lf 132505178595529) (lf 136904835801273)) (node (node (lf 10330428896601853558792) (lf 16107315312) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 136901614280873) (lf 68725718556749) (lf 3195149)) (node (node (lf 12819095707) (lf 126458065109076) (lf 12819095707) (lf 12819095707)) (lf 140200551866527) (lf 1071984270166769830) (lf 3350935))) (node (node (node (lf 303109) (lf 3375481) (lf 303109) (lf 303109)) (lf 10994520702001000833058) (lf 58829979639883) (lf 140203907735787)) (node (node (lf 1319057) (lf 10201653272) (lf 1319057) (lf 1319057)) (lf 3959840803) (lf 186923151433796) (lf 8255135803)) (node (node (lf 10404224882845128286226) (lf 131951596797976) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 94905178115550791936065562) (lf 712783) (lf 3211543)) (node (node (lf 3422871587) (lf 136354072559706) (lf 3422871587) (lf 3422871587)) (lf 11880144576919061954627) (lf 8121032777) (lf 3342663))) (node (node (node (lf 40134926082057) (lf 3506557) (lf 40134926082057) (lf 40134926082057)) (lf 3288703013) (lf 5436448837) (lf 9372026984762366017710)) (node (node (lf 46731190509587) (lf 15436144742) (lf 46731190509587) (lf 46731190509587)) (lf 103366442524836) (lf 136903762043093) (lf 141304358887615)) (node (node (lf 1946378261) (lf 102266661453876) (lf 1946378261) (lf 1946378261)) (lf 68723570860085) (lf 193520221159456) (lf 3391779)) (node (node (lf 88253503491431971867082756) (lf 139654620758136) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 954873085387358340) (lf 136904835670185) (lf 3424597))) (node (node (node (lf 1286289) (lf 10200743941) (lf 1286289) (lf 1286289)) (lf 4228259887) (lf 909391) (lf 1085498367650955440)) (node (node (lf 7822230220957683957892) (lf 12080783412) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 3825639449) (lf 14698504347) (lf 3219847)) (node (node (lf 12684861589) (lf 128655343566906) (lf 12684861589) (lf 12684861589)) (lf 139100905971869) (lf 565285) (lf 3178801)) (node (lf 11745435815) (lf 118211393167559) (lf 15772237994) (lf 3514795)))) (node (node (node (node (lf 1335429) (lf 3375473) (lf 1335429) (lf 1335429)) (lf 128104447402121) (lf 128106595147913) (lf 69826572574799)) (node (node (lf 1433735) (lf 16107044869) (lf 1433735) (lf 1433735)) (lf 7583703087) (lf 1761493) (lf 136904768684216)) (node (node (lf 119307280507029) (lf 16912621692) (lf 119307280507029) (lf 119307280507029)) (lf 1531963) (lf 139103053766813) (lf 3326221)) (node (node (lf 2214846489) (lf 138552693194836) (lf 2214846489) (lf 2214846489)) (lf 4228259873) (lf 8121032807) (lf 3473729))) (node (node (node (lf 1351813) (lf 3473785) (lf 1351813) (lf 1351813)) (lf 129204227498147) (lf 120410416455883) (lf 132507192058063)) (node (node (lf 1812111379) (lf 12080701492) (lf 1812111379) (lf 1812111379)) (lf 29140480991253) (lf 14832803989) (lf 8389369917)) (node (node (lf 120407194837147) (lf 98967321215016) (lf 120407194837147) (lf 120407194837147)) (lf 105015911211163) (lf 1040415) (lf 3408153)) (node (node (lf 11476967587) (lf 131956831289446) (lf 11476967587) (lf 11476967587)) (lf 1630403) (lf 66528037642281) (lf 3457353))) (node (node (node (lf 110512261243017) (lf 3408255) (lf 110512261243017) (lf 110512261243017)) (lf 368677) (lf 14027432139) (lf 9372022478413690945710)) (node (node (lf 46732801155093) (lf 16107233392) (lf 46732801155093) (lf 46732801155093)) (lf 846777897163456660) (lf 136903762043033) (lf 17114710206)) (node (node (lf 6241394717) (lf 119858847760436) (lf 6241394717) (lf 6241394717)) (lf 4094074909) (lf 811043) (lf 3227943)) (node (lf 99517413531813) (lf 47833655337027) (lf 1117020816129196200) (lf 3359063))) (node (node (node (lf 1417349) (lf 12080021509) (lf 1417349) (lf 1417349)) (lf 7449468971) (lf 13893198023) (lf 1007667)) (node (node (lf 10256524826167014998022) (lf 13422960712) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 66524279119897) (lf 8389369947) (lf 3326211)) (node (node (lf 2214846491) (lf 139650460008506) (lf 2214846491) (lf 2214846491)) (lf 1564735) (lf 13208364209916567371846) (lf 3391797)) (node (lf 127005338427555) (lf 127008023044291) (lf 7584178253) (lf 3424613)))) (node (node (node (node (lf 1597575) (lf 3482023) (lf 1597575) (lf 1597575)) (lf 8560118009301034123428) (lf 8560262142083443769540) (lf 61030076833839)) (node (node (lf 1695919) (lf 16912449541) (lf 1695919) (lf 1695919)) (lf 91882494582086001678942224) (lf 1794263) (lf 8389615723)) (node (node (lf 6789122479188201341064) (lf 98966247473176) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 33539064487979) (lf 995415378645057692) (lf 3260687)) (node (node (lf 270361) (lf 128657222615126) (lf 270361) (lf 270361)) (lf 1441185969646010416) (lf 62129454243913) (lf 3391811))) (node (node (node (lf 188423) (lf 3187075) (lf 188423) (lf 188423)) (lf 129205167055019) (lf 129206509461699) (lf 140203773485287)) (node (node (lf 10134659219) (lf 13422878792) (lf 10134659219) (lf 10134659219)) (lf 11363464596172608782356) (lf 1761367) (lf 17181941948)) (node (node (lf 120407194820755) (lf 117659019165736) (lf 120407194820755) (lf 120407194820755)) (lf 104466155389082) (lf 8523571279) (lf 3522841)) (node (node (lf 29139809902627) (lf 131957099724906) (lf 29139809902627) (lf 29139809902627)) (lf 4899512387) (lf 132506789404873) (lf 3195211))) (node (node (node (lf 237585) (lf 57349) (lf 237585) (lf 237585)) (lf 12684992683) (lf 14832771277) (lf 62129856716849)) (node (node (lf 83418980840616371454885892) (lf 16912539772) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 12819161239) (lf 136903761928345) (lf 141304224751857)) (node (node (lf 85837127663781805736280084) (lf 136351522422836) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 68723570810909) (lf 7181459523) (lf 3424553)) (node (lf 1368103) (lf 56630687899719) (lf 7449960491) (lf 3490135))) (node (node (node (lf 1679533) (lf 13422362629) (lf 1679533) (lf 1679533)) (lf 11879702699) (lf 1712209) (lf 25233924200)) (node (node (lf 14429659287) (lf 14362484822) (lf 14429659287) (lf 14429659287)) (lf 66524279021593) (lf 51133398294557) (lf 3482023)) (node (node (lf 4228112411) (lf 126457259802696) (lf 4228112411) (lf 4228112411)) (lf 8523341871) (lf 13208364209916567142438) (lf 3522869)) (node (lf 1384489) (lf 8486466157489704943750) (lf 1024113) (lf 3359079)))) (node (node (node (node (lf 873787397950718084) (lf 3424627) (lf 873787397950718084) (lf 873787397950718084)) (lf 8560118009301034107016) (lf 8560262142083443769480) (lf 69826438291503)) (node (node (lf 270353) (lf 1187847) (lf 270353) (lf 270353)) (lf 1080961229026328720) (lf 1794195) (lf 8523833435)) (node (node (lf 7969822190145161560200) (lf 117657945423896) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 94902964506261946789871642) (lf 745559) (lf 3178773)) (node (node (lf 2617548835) (lf 139652339056726) (lf 2617548835) (lf 2617548835)) (lf 1441184869865881632) (lf 57731273269289) (lf 3227973))) (node (node (node (lf 1237127) (lf 3375485) (lf 1237127) (lf 1237127)) (lf 1053944579064430763) (lf 1053955576194228418) (lf 140203773485231)) (node (node (lf 1269907) (lf 14362402902) (lf 1269907) (lf 1269907)) (lf 103916265447589) (lf 14564384919) (lf 8523833455)) (node (node (lf 981871590655615122) (lf 131952670539816) (lf 981871590655615122) (lf 981871590655615122)) (lf 4094124061) (lf 761937) (lf 3277083)) (node (node (lf 29140078370853) (lf 136355548954736) (lf 29140078370853) (lf 29140078370853)) (lf 5704851525) (lf 128108608430249) (lf 3211601))) (node (node (node (lf 368645) (lf 139269) (lf 368645) (lf 368645)) (lf 846773498580123812) (lf 663631) (lf 141303419363537)) (node (node (lf 117108525703317) (lf 10201735192) (lf 117108525703317) (lf 117108525703317)) (lf 104465954029718) (lf 1794139) (lf 141304157634800)) (node (node (lf 14832345243) (lf 116560715481146) (lf 14832345243) (lf 14832345243)) (lf 139100906021045) (lf 6644342821) (lf 3162411)) (node (lf 10846892702916925472774) (lf 98530627489893313900199942) (lf 131407411765419) (lf 3408225))) (node (node (node (lf 647185) (lf 14362001413) (lf 647185) (lf 647185)) (lf 11745452199) (lf 7583965261) (lf 206716307046456)) (node (node (lf 7895918115861830975622) (lf 15436226662) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 12416524441) (lf 8389369941) (lf 3178761)) (node (node (lf 516127) (lf 138551887888456) (lf 516127) (lf 516127)) (lf 12819325103) (lf 128108608413863) (lf 3178813)) (node (lf 57727649128485) (lf 12101532530700077023300) (lf 1024045) (lf 3506535))))) (node (node (node (node (node (lf 548899) (lf 3285391) (lf 548899) (lf 548899)) (lf 89464347826477860678565896) (lf 119311039013063) (lf 69826572574823)) (node (node (lf 1433745) (lf 15436128358) (lf 1433745) (lf 1433745)) (lf 16040583343) (lf 941365585509941392) (lf 140754200363224)) (node (node (lf 10330428900450345598984) (lf 16643981329) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 136901614280857) (lf 68725718556701) (lf 3244301)) (node (node (lf 12819095703) (lf 128657088397396) (lf 12819095703) (lf 12819095703)) (lf 17114325167) (lf 130857387475110) (lf 3375425))) (node (node (node (lf 565253) (lf 3408249) (lf 565253) (lf 565253)) (lf 10994736874783114616866) (lf 12175256455500821782594) (lf 132507192090831)) (node (node (lf 1450129) (lf 11274616839) (lf 1450129) (lf 1450129)) (lf 3959840787) (lf 186923151433748) (lf 114248139091603012690067514)) (node (node (lf 10404368998033204142098) (lf 136349643374616) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 105016045559979) (lf 1040471) (lf 3227927)) (node (node (lf 6644129827) (lf 138553095848026) (lf 6644129827) (lf 6644129827)) (lf 13356277955) (lf 8121032745) (lf 3375433))) (node (node (node (lf 79790579942186610048679940) (lf 3539325) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 4094042157) (lf 663629) (lf 8855513644349823500462)) (node (node (lf 46732801122323) (lf 15704342535) (lf 46732801122323) (lf 46732801122323)) (lf 103366442524820) (lf 119311441764505) (lf 17181958382)) (node (node (lf 6241361947) (lf 109963242962996) (lf 6241361947) (lf 6241361947)) (lf 68723570860077) (lf 843875) (lf 3227941)) (node (node (lf 95119098552483) (lf 139654889193596) (lf 95119098552483) (lf 95119098552483)) (lf 954875284410613892) (lf 1117024664621465800) (lf 3473749))) (node (node (node (lf 1417361) (lf 10201636888) (lf 1417361) (lf 1417361)) (lf 7449485359) (lf 14027448523) (lf 1153054011731607728)) (node (node (lf 1237015) (lf 12482723857) (lf 1237015) (lf 1237015)) (lf 8120639541) (lf 120960977551514) (lf 3227907)) (node (node (lf 14832345237) (lf 131953878499386) (lf 14832345237) (lf 14832345237)) (lf 851282596235411612) (lf 1603338648525766692) (lf 3260721)) (node (lf 127005338443943) (lf 127007486189767) (lf 130857655943338) (lf 3539297)))) (node (node (node (node (lf 1597573) (lf 3408241) (lf 1597573) (lf 1597573)) (lf 128105521160357) (lf 128107132035269) (lf 69826572574767)) (node (node (lf 1695879) (lf 16107217008) (lf 1695879) (lf 1695879)) (lf 3288703017) (lf 1794261) (lf 1153058409375531192)) (node (node (lf 119307817394327) (lf 17046683665) (lf 119307817394327) (lf 119307817394327)) (lf 34638710399027) (lf 139103053717709) (lf 3162383)) (node (node (lf 270367) (lf 139652204838996) (lf 270367) (lf 270367)) (lf 4094107681) (lf 7047274569) (lf 3506497))) (node (node (node (lf 1613957) (lf 3506553) (lf 1613957) (lf 1613957)) (lf 129205167038635) (lf 129206509478091) (lf 132507192058031)) (node (node (lf 3422724115) (lf 12482723847) (lf 3422724115) (lf 3422724115)) (lf 31339638464533) (lf 14295802005) (lf 1711436586065559612)) (node (node (lf 102814874558611) (lf 102265856147496) (lf 102814874558611) (lf 102814874558611)) (lf 104466222637226) (lf 6107619407) (lf 3424537)) (node (node (lf 11476983971) (lf 136354877866086) (lf 11476983971) (lf 11476983971)) (lf 1663171) (lf 62129453998121) (lf 3490121))) (node (node (node (lf 6198790635083801870468) (lf 3441023) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 499757) (lf 13758980293) (lf 1974385)) (node (node (lf 46732801187861) (lf 16643981319) (lf 46732801187861) (lf 46732801187861)) (lf 12819308711) (lf 136903762026697) (lf 141304359002361)) (node (node (lf 4093878293) (lf 126455917625396) (lf 4093878293) (lf 4093878293)) (lf 8389107765) (lf 7181492323) (lf 3309863)) (node (lf 774711505958748292) (lf 56629748359235) (lf 1117024664621220008) (lf 3408215))) (node (node (node (lf 1679493) (lf 12080685108) (lf 1679493) (lf 1679493)) (lf 4228243495) (lf 16040714443) (lf 811059)) (node (node (lf 10256777031044682629126) (lf 14227767313) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 3825541145) (lf 6241869853) (lf 3350935)) (node (node (lf 4228128799) (lf 116561655005256) (lf 4228128799) (lf 4228128799)) (lf 4228341807) (lf 13208364209916567371814) (lf 3424565)) (node (lf 15503515811) (lf 127008023109831) (lf 1024107) (lf 3457381)))) (node (node (node (node (lf 1335443) (lf 3506545) (lf 1335443) (lf 1335443)) (lf 8560081976655523119240) (lf 7969930299079227113608) (lf 69826438324303)) (node (node (lf 927837191354318982) (lf 16912523388) (lf 927837191354318982) (lf 927837191354318982)) (lf 132503030849705) (lf 1761475) (lf 8389615707)) (node (node (lf 7969714099905612644488) (lf 102264782405656) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 67624059232283) (lf 1135028616763703452) (lf 3293455)) (node (node (lf 88521290514576) (lf 131955757547606) (lf 88521290514576) (lf 88521290514576)) (lf 1441185969646010400) (lf 62129454243881) (lf 3424579))) (node (node (node (lf 319495) (lf 3195259) (lf 319495) (lf 319495)) (lf 129205167022243) (lf 129207314800843) (lf 131407411994831)) (node (node (lf 10403094675) (lf 14227767303) (lf 10403094675) (lf 10403094675)) (lf 11363446580124630417428) (lf 5839052823) (lf 140754468700348)) (node (node (lf 120409073901723) (lf 119858042454056) (lf 120409073901723) (lf 120409073901723)) (lf 1548349) (lf 8523571231) (lf 3162395)) (node (node (lf 2751766563) (lf 136355146301546) (lf 2751766563) (lf 2751766563)) (lf 46734412128323) (lf 132506789404841) (lf 3244363))) (node (node (node (lf 368657) (lf 1105925) (lf 368657) (lf 368657)) (lf 11879686309) (lf 14832738501) (lf 7583965233)) (node (node (lf 99516071190675) (lf 17046683655) (lf 99516071190675) (lf 99516071190675)) (lf 12752191654) (lf 1117012018962530504) (lf 141304291885304)) (node (node (lf 10805813403) (lf 138550545711156) (lf 10805813403) (lf 10805813403)) (lf 95509714816837451367415836) (lf 7047241765) (lf 3457321)) (node (lf 56627600613411) (lf 56630151012419) (lf 7181459499) (lf 3391835))) (node (node (node (lf 918828892453732484) (lf 13422862408) (lf 918828892453732484) (lf 918828892453732484)) (lf 11879702695) (lf 5436465225) (lf 206716307046456)) (node (node (lf 10671546515) (lf 14630469649) (lf 10671546515) (lf 10671546515)) (lf 12416622761) (lf 68725718605901) (lf 3514795)) (node (node (lf 253979) (lf 128656283091016) (lf 253979) (lf 253979)) (lf 8523341855) (lf 13208364209366475784230) (lf 3359035)) (node (lf 26940786663461) (lf 1646665) (lf 925773) (lf 3408231)))) (node (node (node (node (lf 1089541) (lf 3506547) (lf 1089541) (lf 1089541)) (lf 1400875) (lf 8560262142083443753096) (lf 110620845065368920025317422)) (node (node (lf 401425) (lf 1105937) (lf 401425) (lf 401425)) (lf 3959857203) (lf 981902380739608722) (lf 8523833403)) (node (node (lf 1269787) (lf 119856968712216) (lf 1269787) (lf 1269787)) (lf 94905178124558541550665770) (lf 745551) (lf 3227925)) (node (node (lf 2885984291) (lf 126458467762266) (lf 2885984291) (lf 2885984291)) (lf 4765294659) (lf 8121098345) (lf 3162439))) (node (node (node (lf 1368199) (lf 3391869) (lf 1368199) (lf 1368199)) (lf 1417261) (lf 1679437) (lf 140203773452495)) (node (node (lf 1220629) (lf 14630469639) (lf 1220629) (lf 1220629)) (lf 103916265447573) (lf 14430036119) (lf 8523833407)) (node (node (lf 981886983818403986) (lf 136350717116456) (lf 981886983818403986) (lf 981886983818403986)) (lf 8389107771) (lf 761889) (lf 3490077)) (node (node (lf 3020234789) (lf 138554572243056) (lf 3020234789) (lf 3020234789)) (lf 5704884293) (lf 136905372803273) (lf 3342673))) (node (node (node (lf 368669) (lf 1187845) (lf 368669) (lf 368669)) (lf 1433647) (lf 647243) (lf 141303419314385)) (node (node (lf 117110136316053) (lf 11274616849) (lf 117110136316053) (lf 117110136316053)) (lf 12752044182) (lf 12765696388745191309338) (lf 3162371)) (node (node (lf 10805813397) (lf 117660227125306) (lf 10805813397) (lf 10805813397)) (lf 139100906021037) (lf 860229) (lf 3195179)) (node (lf 10847144907794660253702) (lf 98531217785703672605851654) (lf 15973834954) (lf 3440993))) (node (node (node (lf 385055) (lf 14362386518) (lf 385055) (lf 385055)) (lf 12819226795) (lf 7583965257) (lf 141303956185305)) (node (node (lf 1253401) (lf 15704342545) (lf 1253401) (lf 1253401)) (lf 16711622825) (lf 6241820701) (lf 3211529)) (node (node (lf 10805829783) (lf 139651399532616) (lf 10805829783) (lf 10805829783)) (lf 12819325087) (lf 130857454854342) (lf 3277117)) (node (lf 89462576903014139050622984) (lf 12101532526851584983048) (lf 13429788193594112835628) (lf 3539303))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3309935) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 128104447402149) (lf 114912455614601) (lf 62129856897103)) (node (node (lf 1695889) (lf 15704342533) (lf 1695889) (lf 1695889)) (lf 1450033) (lf 1080978823360118928) (lf 140754200363192)) (node (node (lf 10330428900450345582600) (lf 16644186232) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 136901614182553) (lf 139103053766869) (lf 3260685)) (node (node (lf 855771900802187414) (lf 131955623329876) (lf 855771900802187414) (lf 855771900802187414)) (lf 17114325151) (lf 1908841) (lf 3408193))) (node (node (node (lf 1122437) (lf 3424633) (lf 1122437) (lf 1122437)) (lf 10994736881380318609451) (lf 12175328513094859710530) (lf 132507192090799)) (node (node (lf 1712273) (lf 11275395112) (lf 1712273) (lf 1712273)) (lf 1482805) (lf 186922681532436) (lf 2072701)) (node (node (lf 10404369013426501156891) (lf 138548666662936) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 105016045559963) (lf 712735) (lf 3277079)) (node (node (lf 87650737709102135901454371) (lf 139652607492186) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 13624713411) (lf 7047028777) (lf 3408201))) (node (node (node (lf 79791760533807327459983364) (lf 3359103) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 401453) (lf 630853) (lf 9372026984762365821102)) (node (node (lf 29139004497941) (lf 15704580202) (lf 29139004497941) (lf 29139004497941)) (lf 101167217803412) (lf 136903762043081) (lf 140754603065534)) (node (node (lf 2214830101) (lf 116560312827956) (lf 2214830101) (lf 2214830101)) (lf 68723570860061) (lf 876643) (lf 3162407)) (node (lf 99517145063587) (lf 954875284611965060) (lf 1117024664621465768) (lf 3490133))) (node (node (node (lf 1679505) (lf 11274616837) (lf 1679505) (lf 1679505)) (lf 3154468903) (lf 14027448519) (lf 1153054011328954544)) (node (node (lf 47830433718291) (lf 12483436602) (lf 47830433718291) (lf 47830433718291)) (lf 31339638497305) (lf 1810525) (lf 3252619)) (node (node (lf 14832607389) (lf 136351925076026) (lf 14832607389) (lf 14832607389)) (lf 1135011022429847708) (lf 1892455) (lf 3309873)) (node (lf 15503532199) (lf 127008023060679) (lf 925803) (lf 3375461)))) (node (node (node (node (lf 1204359) (lf 3441009) (lf 1204359) (lf 1204359)) (lf 128104447385737) (lf 128107668906181) (lf 69826438324327)) (node (node (lf 1433759) (lf 16643981317) (lf 1433759) (lf 1433759)) (lf 7583703085) (lf 1745091) (lf 1153058409375531192)) (node (node (lf 101715094462601) (lf 17046839422) (lf 101715094462601) (lf 101715094462601)) (lf 34638710399019) (lf 139103053717661) (lf 3211535)) (node (node (lf 2214830105) (lf 119861129461846) (lf 2214830105) (lf 2214830105)) (lf 4094042145) (lf 7047274537) (lf 3522881))) (node (node (node (lf 1105927) (lf 3539321) (lf 1105927) (lf 1105927)) (lf 102816082649251) (lf 129206375243971) (lf 140203907735759)) (node (node (lf 3422773267) (lf 12483354682) (lf 3422773267) (lf 3422773267)) (lf 33538661720085) (lf 121510599237781) (lf 141304224522429)) (node (node (lf 120409073885339) (lf 109962437656616) (lf 120409073885339) (lf 120409073885339)) (lf 104466222637210) (lf 8523571287) (lf 3473689)) (node (node (lf 93469629776035) (lf 138553901154406) (lf 93469629776035) (lf 93469629776035)) (lf 1613893) (lf 66527500509225) (lf 3539273))) (node (node (node (lf 7379382255801213173892) (lf 3473791) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 11879686315) (lf 14832738507) (lf 7584211025)) (node (node (lf 83417800140907063963435012) (lf 16644104312) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 12819308695) (lf 119311307448473) (lf 141304359002353)) (node (node (lf 6241361941) (lf 128654940913716) (lf 6241361941) (lf 6241361941)) (lf 8389107757) (lf 6913024067) (lf 3375401)) (node (lf 810742502000967812) (lf 47834058006599) (lf 1925227) (lf 3424599))) (node (node (node (lf 1417373) (lf 12482723845) (lf 1417373) (lf 1417373)) (lf 7449468967) (lf 16040714439) (lf 203417839222834)) (node (node (lf 10268893331) (lf 14228267092) (lf 10268893331) (lf 10268893331)) (lf 8120639529) (lf 51133398294605) (lf 3416479)) (node (node (lf 270367) (lf 117661166649416) (lf 270367) (lf 270367)) (lf 4228341791) (lf 108202919607636519910162470) (lf 3473717)) (node (lf 15503581351) (lf 7896134315035445444742) (lf 876621) (lf 3506533)))) (node (node (node (node (lf 1597587) (lf 3359091) (lf 1597587) (lf 1597587)) (lf 8560118005452542083208) (lf 8560226109437932765320) (lf 69826438324271)) (node (node (lf 1187857) (lf 17046683653) (lf 1187857) (lf 1187857)) (lf 132503030833321) (lf 1761427) (lf 8389615675)) (node (node (lf 7969822186296669536392) (lf 109961363914776) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 34638576115755) (lf 1135028616763637916) (lf 3326223)) (node (node (lf 88521156264080) (lf 136353804124246) (lf 88521156264080) (lf 88521156264080)) (lf 1441185969645944864) (lf 66527500755017) (lf 3490115))) (node (node (node (lf 581639) (lf 3219847) (lf 581639) (lf 581639)) (lf 837765199746654370) (lf 129207314768067) (lf 131407411994799)) (node (node (lf 1220755) (lf 14228185172) (lf 1220755) (lf 1220755)) (lf 11363464594523139899412) (lf 188022327394326) (lf 16980345020)) (node (node (lf 120409073868947) (lf 126455112319016) (lf 120409073868947) (lf 120409073868947)) (lf 4094124085) (lf 8523538511) (lf 3195163)) (node (node (lf 3020202019) (lf 138554169589866) (lf 3020202019) (lf 3020202019)) (lf 5704818755) (lf 136904835915977) (lf 3342667))) (node (node (node (lf 630801) (lf 1089543) (lf 630801) (lf 630801)) (lf 12685025453) (lf 990906280989769924) (lf 13577312605488242360368)) (node (node (lf 117110136283283) (lf 17046757502) (lf 117110136283283) (lf 117110136283283)) (lf 12752191638) (lf 977398781112287384) (lf 141304291885296)) (node (node (lf 10537361557) (lf 139650057355316) (lf 10537361557) (lf 10537361557)) (lf 103916399665325) (lf 811077) (lf 3506473)) (node (lf 56628003282983) (lf 56630687883331) (lf 61030076801067) (lf 3318163))) (node (node (node (lf 253969) (lf 14227767301) (lf 253969) (lf 253969)) (lf 12819243183) (lf 7583965263) (lf 25233924152)) (node (node (lf 14429642899) (lf 14630920282) (lf 14429642899) (lf 14429642899)) (lf 12416622745) (lf 68725718605853) (lf 3547567)) (node (node (lf 4228112407) (lf 131954818023496) (lf 4228112407) (lf 4228112407)) (lf 69823216705583) (lf 131407277777095) (lf 3391803)) (node (lf 26940786663433) (lf 44535120453701) (lf 925741) (lf 3424615)))) (node (node (node (node (lf 73733) (lf 3539315) (lf 73733) (lf 73733)) (lf 32438747504683) (lf 1663051) (lf 110621361578709332567638062)) (node (node (lf 663569) (lf 1187975) (lf 663569) (lf 663569)) (lf 3557187619) (lf 1744981) (lf 8255266907)) (node (node (lf 32437539397651) (lf 126454038577176) (lf 32437539397651) (lf 32437539397651)) (lf 94905178124558541550665754) (lf 1040475) (lf 3277077)) (node (node (lf 3422855203) (lf 128657491050586) (lf 3422855203) (lf 3422855203)) (lf 5033730115) (lf 7584161865) (lf 3211591))) (node (node (node (lf 1630343) (lf 3416479) (lf 1630343) (lf 1630343)) (lf 3020251173) (lf 5167996997) (lf 140203773452463)) (node (node (lf 29138736029715) (lf 14630838362) (lf 29138736029715) (lf 29138736029715)) (lf 103915996881045) (lf 118761685827734) (lf 8523735103)) (node (node (lf 1286173) (lf 138549740404776) (lf 1286173) (lf 1286173)) (lf 33539064504365) (lf 663585) (lf 3522845)) (node (node (lf 3557105701) (lf 139654083887216) (lf 3557105701) (lf 3557105701)) (lf 97926090784102505085681668) (lf 136905372803241) (lf 3375445))) (node (node (node (lf 630813) (lf 1089553) (lf 630813) (lf 630813)) (lf 3288719403) (lf 647239) (lf 1153054011731804368)) (node (node (lf 117110136348821) (lf 11275477032) (lf 117110136348821) (lf 117110136348821)) (lf 1515577) (lf 14832853195) (lf 3187075)) (node (node (lf 12684894365) (lf 119859250413626) (lf 12684894365) (lf 12684894365)) (lf 139100906021021) (lf 860197) (lf 3260715)) (node (lf 11342766243) (lf 113812943986883) (lf 15973834922) (lf 3473761))) (node (node (node (lf 647215) (lf 14630469637) (lf 647215) (lf 647215)) (lf 16040452267) (lf 101553901283135817486237712) (lf 141303956185273)) (node (node (lf 84626873552489231146975240) (lf 15704662122) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 16711622809) (lf 8389369933) (lf 3227913)) (node (node (lf 12819112095) (lf 117661971955796) (lf 12819112095) (lf 12819112095)) (lf 17114325179) (lf 130857454854310) (lf 3244351)) (node (lf 89464347826477860678582308) (lf 12101532530700077023240) (lf 1957999) (lf 3391851))))))
set_option maxRecDepth 524288 in
private def p2459143 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2b5a56fcadf0d02064c00f8021020e1cb4378878905ae0dac1ca8525112e1b341bf8893067a21ba56fc193003e0084083872f0de61d5439686f10f122b7c4358ad7069a2bce44986cd15e3149444b4adf8046007c54c8a2905f20dac0e9868b072a161c19a82010586081c43349d58dde1cac39b475990f603944ea875895ab2b542544ac58f8220fc3ed49d590aa007417182ed10d6219c51481df13a92a6e37787c1094d291e379872f0e6d290623e84008eb321ec3a9875910ed214e17c868a8eb30094010801f0326041c39586ef0f8212a42748a9a8ea7122c43d47378326041a39ac35b0d6d1ca609b83328dc7161c33343158dee1d62188c8290ea505c64eb86ac80b3211c37c87e70ac900060728021003e05c40c9831100020164394888e80b3290439a86df0ef601641718ae710d6016e54c8525112e0dfc3668a4680b30474335805b00b2008c010801f020e1cac39686ef0de21dac3c482b510d62a641b58395066a0c54437835514061a4444b400182e20c4452087370dc61c8c000885301d92aa65368a209537124c43f431183260c4456f888e949b00940118a4c8e530bc4562431183260394394836b15320c4443549d793ae1db2188c36b023a0b8c56b833506222aa2394ca9b032605c4072872895cf0b7c012801f05c60bb443588671452079c34388830b0e170c4398a3795ce0f4c51b87fa8e531ca442a801d05c60bb443588671452077c4f98aef8a3621fa568c4fb15a229f2576c9d70f852bae3028ae98a8a15aa573c58703a6079c2e1888310e60f4c572c5450ae12aae53e887690b7151430285890ad91ca607e8021003e041c394872d0e5e1be437886f3108e1e243aa87ab15562a744358ad710b62b9444b4aa183ce15fa54ec0250046007c51482f903a61a1c2c38aa104022a744394ae58966047419a8a0310de0cf419b889310d628a417c8acd0d6a074c34382c5095e2a8426b485b803e008408387290df2211c39686f10f12216c1cc4aab823a0e541cc885b112e1b344498aab067a0dfc437485b80b2216c00088530d8214dc2978265154d2a6e0c98a9b15bf0bc456f4ae38c7a1b12570c3e70af92b7e010801f15892b760f38a70953701640b8800110a603b439186e30e6e048c0c980e5111e2a6c1b58311153221ac1718ad695b7296c3ec4ad78046008400f810705722b4e563872a9537223c02c81710002214c07687230dc61cdc092812310f6064c54d8ad315ad2b66140809495af0b7c012802105c60bb44358867159a1a1c26184c70b7e21dc439888b09d212a423e8ad58f86150c37887dc95a70094010851f112e1b34449848b067a13ac43b84a915a31f1c35686f510852a6e0128021003e041c395872d0dde1bc43b587c10f1228e44358ad1159a130c54d4ad1872a0cf444986cd0a3e225a567c5b10d092b3617c868895972b1c3c34ac98e621bd45644aa18046007c2c385c315412b264168676958f20fc3b547e9907e1fa2562c6771587041c560c82d157f1f8c3984abd8c9e150a55dcab10ce92ae62de86848aeb183c2ba4ab78de2209a55ac763156720cc39a4ab1904e20a43c44aaf8b862982556c4630d812aae19a833d15530cbc4374aa7810204943878aa5906e1cda520c05900022902551c35b065d2a861008866953f0cd43594a9d87fa219c1e981e711052a6e253887695330be416b4a97867a1ab254ac6f30ea92a4e27d84a8952318a43634a8f951219da546c50d0d612a2e33c8a898d5a2a1e4128a85907e20f2541c4c30d152a06261868894ff079c16c4a7d804a00842534a4994921d5253dc35b0d6529e653c82b08ee71bdc3b94a7794ee1f0253cc76b14ef1bbc53ac8250ced29ce33c8825107e1dac15a4a7185ea0b62537c6f50f8d29b625387ed10261f12535c2b514d31f1c533c7e30ee129963d38a63907e1f02530c3030d15297e2b28a5d93fe1dba52dc849108d29562a28a5494b315ac52bca231045295601280230aca282c33c4a53904e20a44074a5189d61ab2527c3d10ad529362a2856494971eac524c8131055291e4378697112529164118676948720843a54a4182461a8c0924a3f863a28f637c8774947716cc314858294730a740118021056928b65168754946f0ff43d6c6f50f5928d61ec84630ad528ce1f385808f4320843d04a318a9a19ba517c3c90ad528b6379882b0cf128ae33c8a0994121daa514c2f905b1289e39d875f900a1d7a512c29d06860ac2511c8490fe528861dd8564943f059c28b844f0bc5287634f866e9437113c3584a1588de285250cc2350bc9285e0f085b90b012856142809494271b443624a118a8e1762507c38307020252506c62f0d9e1b12505c7e9141320fc4124a0790261fe2502c0bd0949280e1bf832e94031c044fd49ff8de61fb24fec3bb094527ee2fb806093f30dfc36549f7818a12924fac4a30df21efa4efc0070382277a4f9c49b0932006a4f8c50900e927be36686c893db1c3c4f5c0610dc61c0a4f4c6010ad9279e36f80c513cb1b7400349e3886e178a4f0c00713bf018436e88330e01277638688330f71276e00380810dc220dc38749d98e1e02024ebc6f11081275624a84970035274e2c8867493a3167433a49cf8b3a19ca4e6c1c7058d272e2c886729393260c2c88986938f271c4d685891375271e2c5859d1355) (ReplayFast.packedGroup 6 0x1cc617c82c2895f07d43778825095d1c862c586728de30f4c2b846e78b0e167459e46dd8b0e19ca260c60f0ad912be0d880a50142085446f86730b0e086c16f8676842b169433941f591fe085446f8b7d120e1b7425784c111b606fc47183350b4a0b7c33c88270de21e2441186f90fe6151c2f6890b06b6239c0c9839507360dac1b8829103ea243c48186cf0d8e17fc31486df8ada23ea260c1bf05ee238a257c21511be06fc47181b1095e0b221e5c3b307960ff2257c8ff098212bc35b8b608dbb085446f81bf11c606c416184c116fa241c10a88df0b4a06c40df88e30dba236c0d88b848dbb037416344c5854a19ba260cb7d0982085446f81bf11c606d40de88190f8223fc2f788ef096606c426c84c50ac6128a262c5471136217404b84fb09fa242c03087010dbe1b7417b8b7b05860edc1ad800711ce0a945ba44c1842a237c0df88e311e6131417b88ff16c206c410a88df037e2df447984c50982018c43086e7016e038237ac4e70d6d1b9e47f8b7d120e085446f85a5036206fc0de88f3098a130447785ef11b60b7c471889b10ba025c5a58827105a1bc437a87890e621b9c35b833517020d6c06080c911ce064c030839507361c041b781f90dbe041439080ec8dcf085446f81bf11c62df448385a5098a2d2c0d88b828983236c47988df120e169424f84c111d62d2c413882d0de21bd43c487dd0e62010c16f88e31136217404b8193020e041405e80a905920cd41ca839b02ee0a2407687210e4a1b7c373871b0e22034c040814f08ea150a5c1c8db05be209c378878905920cd41ad86af11ce064c1ca836b06e21b2448744c58f822e0c46d84c9098a23ac47783bb170e02f42534b878146028407981129707085446f8b7d1706241a5c2cb7917030cd45c04b83837e238c0d882c3066a2de42d28b8185e6064c33d8827105a1bc437a87890e620e6c0fc810696fb085446f81bf11c61f040d8856316ee2dec5be88ee96ff16c4369868696fb23fc2f685e71216240c5b784af058d2dee2538b79817a0b1a5bbc8ff0d021a0c2b04b3d967a240a5bac6a10cdd2dce44d885d012e030406489e096e316c459e4b6f8da61ac25b6c33505852dae042808306b60e245b3c6cd0d612d9634c86a1121e0dfc4734b518a0e1ac22b0cb45168508562b088fb036223fc05280a116a2079c10a4b638bfe198a5acc18f018e0402370c8370dc127b64f6808084930924121839a8ac323fc5a187c1036223fc2a3856116b22d9434089070ce6208c37c87f3108e2d9c47181b916c6243c307869903e6226c05280a1012e15b42b581d3042a170447583d10d8209b40bd874b81021c44373874b03b52da62ec844108492d9e47f82f516cb151c05280a10422086c0e9867d120e19cc41186f90fe615b4307890f16c71b3c5b0c5ed12152d662b387c1036223fc2a380a7014a028404380850ac217b42b186650cce242c2ff864b0b7e241c3588b590422074c2b68b5f8fe61be4411867296b31f0440c854716b2141c47b869f0cde2d7c17a88e296bf0a744738b5d86fe1b225adc0c705652d6627384a311dd15860d880a50142161c2c5858d0ac2086c48388eb0606133426988e311de236c06584a696af17fc0e9856c96ab0b9414e833705612d4e5a188fe96a316d45a14b4f8c5219925a6c70100c12d2e16f86789693192c3324b47837e28825a2c0a7014a199a5a1c5e712052a3e1a682e5151d2d065438676967f17a44814b3d814e02943148662967717b447f4b398196129259bc5bb05e6237a59ac2eb0ced279636f89e4966719cc0658b2f10592cc62ce8902965f29bc2524b2d869a1ab2595c0cb05651876040861d0e2a1f5c40347b190661ec2594c3a7089a0f12593c1e704312c9631681eb0afd2c8e50d8438964311541e24b1f814e199a58ec5a712f92c6e1738b198086041a58bc99b0986263258acb1512e6169c49b4b158b1a163c49749f18a1627c2589c3e50af92c462d9857e961f0b9433b4b0d941619ca585c36b05ad2c264128672960f077c16c4b05956e19ca3d5c8130f552c0e2da8662960307b416c4aff8c5215fa57ec5ed110d2bee132839895f3298c4124af78f8e19d437a882c95eb0bfc3444af3860a1a22578c3050d0d2bbe3e286f30fda1592573ca9d0ae12b5e265868a95a3188c5094a9d83a60b62549c8290f9d291e42487ca94830a4410249d5949a220a3bac5bf0dad1dae1b086b28eb315342c8875587a615aa000c001111e0bc4010801f0cee20b437a87310e6d1c5e012801f0b522902376c02500422a4a02dc0810dda1c5a000c0e50eb2000402d886b05c6016c435866b0046008400f876a80b7016c5738021003e291c3aa87ab1539016e33580230042007c02d886b05c61dae15a89d50ed500063ac800101ca2b5c3ba8ae6946f0d0c18f477595de28dc54c8a2903a60bb443381e711062bcc1b58af110de0cf45688877099a21cc1e98af50df21dd43f9831f0a4a19b444b85710da2164c4454af5804a007c3d28af495e30dfc5784af58b1a0ff251bca3715df0b8c4354a3785be1a2c5148a3705da219a51bc587004a007c55785b910e628dc4414adf8fe621243d24ad781ca1d6456f8193004a008400f81070e561cbc37786f30f821d543d58a9d10d62b5c57a833511261ad427384a910ee141c5774af5869a)) (q (ReplayFast.packedGroup 6 0x2041368399072e0b9419a8b608e1f074c05280a110c2227c06688e3060208440e389f28e071c8441388290fba226c04b860901021c3c41b8703157a025c42e819113f51f3e14e82b08ae72bbc251456191de162c2b384b3014e028444f808717c60ebc1dd88eb082a12641f941f586fe0b7208ac561120607d447d857318162f24608850709ce04544718ba716f904562c4854511de028c050886100ce149448786cd168a1f3c5e3856b0fea1fe441f88130f821f4425284b7017a032c08a47cf89320f12396c58907760fec53284a28ae7304460786cd17921b241b585611206139c28388ef0ae61fd43f9883f10921f043c284a307761cb22b9c56112062f246088c0f0d9a1b241b58c0b0a0e23bc2b987c1107e1e1c5ee872d91d6134c3e788da8ae715844818bc91822303c36686c906d607d447d8b4509ce302c28388ef0e5a20a42b947cf953e27d2396c6cd014e02843c485450b1215ac25184a507920f4c1d788eb09a6105c46d868313ea0cd45c0457397923044273850711de128c0fa88fb0ac2240c2c483af1792304460581f511f6141c47785611206303c3668b450ae623ac26988db0e5a029c05087cf07920f5c25a84170b86237c2a283bd05da2cf42b681d50bee2dca3e7c1f511f615844818c110d9a2f122b9c7cf0d9a1b24032806307a6164c25b857301ca074c359837f14520d924fac19317ea0e5434382ed0b86237a379c6cd0d8915865e48c110a0e23bc0fa88fb18161b4c60786f913ea158437949f59792304428388ef1816139c59f85870b7a23ac1dd89f5163d30465db89031822302a609c6d10d0930464858525121e2cee59d8a12978f029c05083c907a62f1a5e2cae9168b17fc30286c5121d07d60fa8b451789303e5be8c0a981b08d42f14bc59792018c0338bc496a72bb425147c390521f0a5a2cc0b16fa2d0e3668c0083eb23fc0fa85b1168507d60fa8c0b0d0a2d4c47f81f5181a2cfe60586850d9a2df20facc0b03ea302c5a28b3f16a71b445be4b3f96a6242c59f88fe968b2d4c47f8b45181b240c2f4890a8fd720a43f54b53981607d45a986d31689302e5e4849311e53026414872c980f20a43e184a48f5320a43d44c058cb2177228bca970a2d300e34c86c0980318cc3624bff877612a228bc51711cd2ff605c832e9793018c033851311ee122c5e44bfb8d9e18a43624bf9940e1f425fbc63317692fd616f83950726064c14888db060e237a5f9c5dd17690456072811511b52fc605380a50bda198c31088fe97df2a5c5f6ca870ce92fae409881097d30f4c5f3c47d07f52f962d48be38ce62f8657c84a294cf1f1c53382b297bf0dc43604bdd8d8a17fc5e988fb07a615845744bdb802a006424e4bd98ce62f5e4128bd5907e1f044fe4bd38c5218cc5a947118e22020252cca590ce52f465438672979f020438988050e4e03aa371c0a7014a1b8a5e6c47d1797064c2a14b7585e62dd446f47e18fc61f825e4c51b11e5145e1bf8516978f10544754bc5891a14625e1c6230d952d2621c85dc8a2f145c19784e116912f065d9890a8a2f018c03386af0a32123428b4a978d2e2a5a5dfc69716592e8e5d18b3b8c462cea5dec37f0d8d211e423884910152eee06e811a97731b543324bb78be6242a5dac5e711fd2ece2f9890297632a143ed4baf85fe04625d6c3650d652eae3008ba98a9a15aa5d3c6cd15992e9654f82b09747029c05286649743132c5794b9f87ce16dc263841a973b131c3454b9b81960ad25ccc84d0fef20a43fb4a5d837e0ac452e8a20972f032c53bca7709492e56178867683eb161c0fa45618d9a161c2c4858f0d0e240c46f86f9060e0c0c2b088db0196238a5c9c7010be201825c8c3350d592e3e1488202971b0f2420a4b8990462c3a5c3ca4710452e0e2d78678970302f40658b61858a238a5a4c08300c61fb605d813a8fcf018c43080b701c51be605380a50c461992379c8ff03ea179c5c341f591fe2d2447f8b6103ea23fc2a386f30bce240c2de88eb14422e0c47746f38fce1be437985bd163e23aa379c67d0d621bcc5c488ee8de7139c3f686f30f8a19f4043808509460eec47585b70c8a1b122b0c8ff170215842de8b428ac323fc5be85610d9a2d822b0c56111fd2e2e24d81389693179c5a48902970323ac47f81f5170223bc5a18b8397162d2647f80a7014a021c0428b830cfa16c45a44b8b91fe17b448586ef1713141c28d88f6963f1b443f98b1e970f2e0c4814b8585fa0b625c1c5ed0ac21b4c4854b818a8e0eec25387c50de61fb451085ed0bce161c48589030da61582586c5a3161a28825bec525121d2dee19a86b696ef0c0c3434b1f91fe151c05380a5163e19942d885ff0eaa23ea5bac0a501420b7c5934b6b83da16125a5c1ed0b0127a636786b28f1f0dc437bc19307291bbe36786b08dbf1bdc3c744af8c1e15aa0fac8ff0a8e06c40fa86ef0e561e1c3fa84af120e2d2c4f488df037e238c36f82c306b62d8236fc547036227a446f81bf11c6029c052806500c62dd45bb88db09a6042c47585a70586179c51482d706ce2dac48181d30d5e199434385ff0af21b7a5bbc8df16ea02f40d882ed167a0394161833505ae0dac0c982ed020e07e41c84b7583620b1a5a5c4af16ee241a59ec193020127a605280a10422086c0e985870b7e16e448189e911f5) (q (ReplayFast.packedGroup 6 0xba3c1c01d0f0501460138050809b009c026404f804e013a023c099008d011604c80448093026402440478062011a022c031008901260188048812b216404a401380260252008c0110129003e00780948037232c00d48359176006a419c8b7003520c6469801a9053233c00d482191ae006a40fc8c70035206e459801a902f22ac00d48059146006a400c8c300351fce453801a8fc722bc00d47d7917e006a3eac89f00351f4e44e801a8117022c00d40898112006a01fc03f003500f601e801a807300e400d402f805e006a3c1c85500350236046801a807700ec00d40618f060182003c783000d02063eb80808e0f201438346eb900a1baa374c8050dd11d9640287648dcb2084372474590421d12392c8210e491c76410871c8dff208437f4743906e1d0a3d9c83710011e5e41b87b28ebb20dc3ae474190661d023adc8330eb51d1e41987468e7f20a439f471990521c623cac83f0fe50e8e41f83a2834f20fc0d34791907e1f523bbc83f0eed1cf6424873c8e27212438941538f22054a058c79101611cce3c887328e2b1f8c38a470b8fc61c2a3c9c7e30fa51a9641c86a48e8720d4352474190621a92337c81f0cdd1cfe40d866e8e7b205c33743a38f260e8a38cc79507451c563cb83a2834f1d0c0d347138e82069a0a9c73f02a51c2e39e815281631c6405840818e2a0202383c7130101018638580608e0b1c1403046eb8e0e0182003c6eb000d1ba637480068dcb1b940034a5d8b4e297255ec03f157920762a2881c96b30b8c5ac47598c021d622bac54d0ae91a36183868c94f300fc53c46e38d9e1b8a149c09d0525034601080d081a7008406941c38046070a076c03301d903ae01980ea83b700d40ed41dd806a07721edc03707b50f7601b83dc877f00941df4047803e011a022c01f008911fe04f847e8093007c02440cf8042033a616c6910d812c860168b208913029c24443f3807e0fca1f7c03f07dd0fc601f83f0878700b41e1405180720142242c0a70909121e053848681c300a407040e38052038a14cc0a50531013601c804c832f028c0cb404f8072013a50ac03f142903ee01d80fa8537029414d41d1805607420cac0a3032907c601e81f0878b00b41e243c7805a0f1a0e7c02b039d073601581cc874f11341d34b29805a2ca2615c19305c60e5228cc1670a3230a60398368984f10d42f14a3187da161240cc83f103228c2612c4350bb9308e33084690ccd2c162d18b04984310d431a85dc904f20a44138720983f10d42384c1d8096046a3b6c8290ed91ffe41f87fe983708b41964c19829e1ab237cc6f901012ea61e98ba8982f14041a986ac8e1301843eb8708982b13ac4c04c118bd2262a370c6e1000d1e6e410879a981f170c343468d8b86134c3464c0b8096044a5fac1ad06592f76128832c979317fc3654bc784f60cca5e2c5ed13092ece2e184c70d19277623f89dd01012e9e11a832c96fb0ebc1e48b7c9703179c4c24b7d88e610525b9c5c317392d962e1868a96c3261c2f9898a968b020437c86fa967f09ec2ef479d90661e7258fc5f3130d2bbe0f382d495b307b416e47ed865a0cc41be87ec957b0fbc233846f0cc529e61be8a1494cb19ac53c4a1d8a1e143403a4a0f80e201cc1b249f585fe03cc4fa8119081612fa4fac15d032a20f60bf82d6903b162c33a8a570ae11f2e16382c302c603823e0c33d12c51c3638687c1007600f451488aa8f8f16fc5bb47c18da21b243e382770c621b443e08a0d13e61f2c33247f3903219ba3e3c7c1141a1f1a386c4930e191f1e1c380948e1b2fec568870c8e1f00f456c470d941a1b444f987c10e021f1c26186850d6627d42c385bf066a27ec38687f30e1d1f1e3808a0d0da227cc3e086b113d2139c41e89fb0e1a1c3c45988bf118e22dc1dd84a30f8e28743f1881c93f718c41c086c693eb20f44f449f3898e2ae241ec4930dde059c41e80730916144a3f9c8b30fe6229a41ec6ef02ce0a9c1b24813837e20461dd85728e1b0a7438647f984ee19823f9c2e114ba122c45b47cb890a114c35847c18966302c377470d8e1a1c3c01d803d03e91c3e50786c88e1b22bc04a8703870e1b2221dc4e5075a10ea380c5450a8e26a237cc8330e190e9e1d3843a8a2f1314485851717651b9e36d86c48a2f1b9c47d86f9121e13144858115120e139c31486c50ce6209441f883d0a2d1b9e47d86f9121e045437389068df3149460544c5898a23ec6058525121e2f245fd8903176a18cc2b0c4df0bb913166058bc90a0e23bc2598115120e226c04b84e70b1615142b084d901fa131439088251056208c41f881310921f043fc87cb094a15ac51a8571096e09bc0548527179d131660583d707b20f245e48507022a12cc27389070ac213542a2858b11de226c05380a50142025c42e872117c620944158827075e20fc4098829082e20643fc87890a4a243c38086cf0df2170447f88df05de19944f485ff066a15b40eb81d50d920dac1bf8b65072a239c262818d13b51c062738c0b022a2f2428384b311de241c2b084d909aa0f242c58be3077a028405383af082e1c84412883f0f82129405e882710521e2441588130ff220441ec85450ace226c04b885d1206171c29387030ada1c3c17d85f700c21c04419870d01020a2c32b853f1136025c42e85f70caa018438088330e1a) (ReplayFast.packedGroup 6 0x318c03f869d1282315c49482e70196323c3b88a6f18aa2ce262bc69d128219a462b89c305c22264487833701fa243446a8897053a31d41fa84d318d226c40df88490b1e1dbc3b889ff152a29bc358856509ce27c41de83b7047a1294674c0cd018a2d3438289e50dfe0754023820098eb29744be4c578d3a31d2629cc570ced01fe03f894105c20a746298ce9125232ae19b8cc298a7250462989c3121a235444b829d1956266c674892901960cdc1b6836f05661dc45638a6f0f0e1294291883f09fa13e437c828d169933a64a08c5313860bfc34484d312fa06fc6744ceb94ce1292674c3370f9e1dc45378c5513f932ae14e8337195224a4065819305661dc45638abf0f0e2c6c41f897d052227cc4df4c5385d219dc412890d11aa225c629407f995601fc6748c3b127933a6170807e99cf07b41f68ccc99cb026404e820499c7099413781fe99bf19dc4128a6319bd338637c89d9169a32d41de84a899bf1be438889d9169a32d41da8cdd0dc9314e0df8c5299bb031453b43b5876a128a66dcab70ef101fe19b8cab0a4a01fc3e78773105e19dc66cc493132d01fe65581bf00fd154e39c873b0dca1d7c2a9822480ff0a7426d88dd114a24f41b8833700fe19dc36088250a5614a4563877719760acc18f831d018a2a9a655ccd105c2334465581bf0a4a1afc18585ff053a1acc3588335141e142c3e783650ed22b1c12b82530f0e33641c9829119a5336633086650b6216f424284650bc21c0439e4cd7898e31a2513c125144e0892669c493132932ae6698cab17bd33562a3899299a706fc66845538aa61cfa668c525199f124c4994cc3819630ac56582b2867f08ac2ef407f90a21b7c4258777109a1db419b8371114a219c46e84db0f9e30f419f807e987b0cdc3b2c18d07290cfe19f829d047e0dc418e407f909a1db465d88510dbe212c3bb829d06e20cdc61e8393063e0acc03f80ab024a1cec3b286eb0bea0a4a65dc29d068232e606682b2987b214436f884b0eee21343b6829d06e20cdc18f831d05660e4c055812504be30f20a0cc6302821a7465d89c48283318c65c814119862712666c013001e00f2665c2b302860c7a664c4410bb1331e552875d044a0c8c0558124998b010c2004cc3931614942458998828332ec5a88141131132960df85450c3632920a0c93105d222d4476852b0a5219dc412882f158e1ddc36f829d06e20cdc0a04cc18bce26ea65fc1bf0b4a28ac3e74cb998c632e44c5893f138a14944cc84c30d120dc44248337158e1e1c6158cbd85fe249a65cccb919772d444c64cb996a232de2928cb3892625fa553c26b154d0506159831f072630ac1ca80ab02820a24068871d0e2131ee0558c7a98c7318c658cca712ad13be2778c4e993f18842be4c63992e30cc62c8c65112e23544868941131a269c64f8c631385327e4c684e912820a740df8cb1195224a2632cc971866316464f8cb30a3e31944c04cb589fa13e44f54c89853a3222632c67118c932ce62c851f1302268c28f829d037e32d46588cb2996b147c29e8cb3037e23d445e887f053a0b9c0658c53056a1cac3b48b1b0e7a25c42a284c718d22672659cca9123932c61738a6b819629ac59c4caf8eda2122656c4e913f932ae426876d153e1f3a654c4cb15e9329e28f894a98af315c4124ca58aca2764651c44713d5328639280ec900717f40308802993f147c49a4c9d8bce268264dc4c30d09326647c88c113d9325e2458c32992b20fc17f89289927179c4df4c9183ae07544ed4c8f953e0aca646c2910725322e07982d699130cfc643c1bb05613216148883e9907059c2894c81819613a42524c7f851227b263ec29105c20e4a63dc12501a21c7439c4c7988de0fba63bc9c318eb2504639c84914122c3a638c5b10d0d31be2688af498db11f41ff4c6b899a31a62db868498cf31244af48f791ee004c00780110fad319643f88bd11ea24d44d18c63837e0ba433b8c53104931862a28547130618cc4c24c5f89a62bd262ec5e71379316e17f868698b31a7435189a68cdf0a7433787731091315e563884898ab139c3584c53853a298c5638795056a1f3c2a4854b019a031419f89e5169a314627c8c4f877a128a626c795189715144c84c498a362572623c94b188b146c4a44c439302310628d897e987f264c3198990987b2a944ec4c3b85de30e6172892a90930cdc4244c378d3a1a6c4af4c33986630d628f8525131d30ce4cd8c318a36269a23dc4eb134511de23d847713d930be2f6881e95d70bcc021820494ab13ac4d348d78b4a2502469c27f050606ba467c1eb0b09232e2f689b4918f08d42ef48c38d2e1a4c4b148bf8bd2248a45dc6950d26267a260c54d098122de2f689b8916717cc2f689b2915f00ac01482c691571a5c348896a80a3028402848a78d2a1a5c4af48a3849e177a44fc4eb0fad22760388138912b00fc01e8584911306fc5124881858e0b14430c2590399216626688558b6e1a2a424c29d05c206fc158483f83260bb41cd48398b122baa41bc58b14a9006e446801a906b21f441a483390f220ca418c895106120a6448882890432264410481f9112207a40dc8751035205e4368816900b21944024801910a20023f9c8690fe51f8e43887e28faf22043eb409590c202523eac8610fa91f4e42f87d28073009c01c402f90ae)))) (q (q (ReplayFast.packedGroup 6 0x149444c4d89832a044a6c3c3051b0b03741624d83866a0b225fcc4b717f215c256fcadf07fd36061d58d7f88ce0fca4edc3d707b2276a6bec36106c601d26bdc3a507e535e619782530665099e13381a1044535de14885ab0cad35d633682b09ae70dfc19649df8372277a6b8c54b053e1e526b7c2f905a935b601b89eb1acd35ae1a184f119d535a631e86ca9acf117c0bd89d89acb079c17e8216876702fc15082b2818f0d34171876d0fd60ae415880c7017e19b414f85650bf217ec1d989e09ac70044009803a9ac318842bf4d5f813e026420088e89abb08fc18e4d5b81962cd450482b2847f067411f82249ab316a43394b2b85c62caa6abc5e7132535561d4846b07dd29a653484a699b70c7466d86749aa7027c04e86569aa31a741bb860d0d81353e0df8ce49a9b00dc01984b69a971be46a4c6fb008d351e03087bc93cf279c5a64d45866e32326a1c5b10d150d1e28083470d5933f62f98950998f0bb40c9839880ff01fc6534c958aa207542b648898bee27aa03fc05d128201fc1708888947b17cc4df4889928222243b98845177e295427d8d1880ff01744a0890d11aa225c03f89c5147a1b4c4df833705c20a440df88490b421dbc5638a950f0e08140ff883f073632541c9804104da24a40c481911a86266c2fa85f713d63442659c6ff0e0932be1b6836f13b532ae66383fa98ef05bc2a14a3d80ba31da3a9c5e7137117565df8caf108106960d285d480bb017465541b38be624ea02ec1b306861a7414e875306e2147c63d84fb177e20ec51e8a5b063e149455686c102ea017263dc51f0ebf14943af405d996631ec14e883b147a0c7413580810e0e1d8439d805c93af275c5df4cd98b7a1a2a659ccfd117931ee47a849311e11d7e65989808ea706cc1a1869d053a127c28f852b06e23364170875f0ea6210441d876d147a0acc63d831e99b3147c34e82e719b21d4a69fc48d1865336617388450dbe175a667c4eb177d11de04f8476998f291c3d241b3836632ae28f8525199e24d2644c2e3195506ce66c807f192e06cc28f8d39134931f617f8ad68aa716dc57041b38d3a0a7436985531a760dc419b82e105220e4c3c487870f0a1db43bb8a5b05661f3c644831f0d822ab40a181b302ea147c3068603117a23d466389d88aa7136c69f884d109621443bb86df18fa154a6a1c0f30996046242ac4d310a92ebe07984cb175d350626985b719ff0bfc34545538eda1a7414e89871192222c1b8833705c230f41c982b30f9e0c7c18e8c89051202ac0d9855319fd34fe26d869d053a334c2958371066e0b8414886c10726183430187890f0e1db43bb8c8905661f3c18f831d0156050c0d98a2699a714946694d3d8a3e269263ec371066e31f269dc51f134134e62928d378926266268ac4fb1a2934d62d286749a6713f467d4d318bce26d2697c3711a5b0cdc6154d2b956e2c3a694c04307f9349e0f785849a4b07a416a4c6d806e00c463688b0992f123464b4d238a96152422489e0954f0a74159831f063a03140ba8aa699b3336428f893518e6268a681c5ff1a0533662928cd9199d348665a89d89a3f11244f54d1d87920ffa66cc52518e6336268dc337063d2d6e0d982b486830a741a08b5a99570a746554d03843a177a67ec49311710d161a28241063933c61b885d680ff01fc653c95719e2329a632c44b0909175e19e86f68283238c00780130022205a03fc07f028231944a08d03131a175c4a08a5519f931960a08c64982b13ec60a4d17930618144c345d785d20b9c68b89c2828305042eb8d19891a263268bcc6f125134565a08bbe9a2705dc0b681049a2305ec29189d89a1f15142c785649a1b2a9409245d7828201fc1b885d7091a24c2685c4d10d11342600887f28baf0c2c45582e10bad341605580d0947f004441445d7996e136c14e83430ebe175c3a9c5250ea628fc680c48b11e128fe292875f147e332e24588b88ebf0a741a18cca8baf210441d876d147a296c3e78c8905660c7c18e86c1036602ac135852b024a1cec3af82250bae1cfa665cc17108220ec3b68a3d199528fe294852b053a0d0c5df84ff147e27ac4ec8d010d822134425876d0eee341418f4a3f853a28fa2eac5d504490006010801f0002040a683c1b313c1341614e8c8905661bac055873b0249050603f81411282340e17084fb19fb2efc67e8840828301fc18588ab06e20502680c29d068609ac18e877919fb1db4444405d853a210441d876d0e7e28f418f831d034a175c112805d0376049406282b6947f32241208a3f0ed132fe1748cbe828313ec5df883b14b614a429586c106860a7451e831d04d60c7c42087c309b61bb44fb814111ba2294383873b19f9050617087c313ee14ac360826b0a4a1db43e78cbb191206cc249814099ff0a7465d82b3018a049267ec12519f703342524c638be6248a0a0c8b911e214a437c814113b101fe631807f19e2255a67cc525129133de1de89ec99eb2544302894c99e703240834cf18a4a124c4a44cef8df2276465a8a7709460ef41db8b4d01861b82676c3bb07f9314e2d98ae082832d341da86e080ff0a740a0807f127e2714629892705ce0dc46554c8f996a2ce22a0c541080131d637c89d90e221b945a68cb5076931a60d6823698a724fc170893f18a627046548c578a4a266203fc141053a) (ReplayFast.packedGroup 6 0x19ec412882f0fd2298c56386df13ce21a410b81e704362004143854514422a6c06582af10ca36d471c410d9b4a002c004800d005600a4160881705a627bc4148e3510f236240138677104a208c3f48a63158e291c08688750b46279c434821703ce20041e98e20821b38d4006800b001227bc4148d890cee208c52382d3021a0f2425b8e2101ca221416b82d903de0f941be8094821b12cc0168029004e105c20c848309b2043408980f10a4a025444c863106f61b2a710cd89096e20740728a9c9b8b074c10b4da5866a36946e288991c3b0dfc7194dc5801600240068e03102e38d443c8d89001a002c00489ef105219dc41786df105a2afc6e28db11c6137160348029004e0b5c1b5837d185606546e24db1801a002c00480e501e638844024da5805200ac0358069058e0da2169c02900560b4c7154ce981e202521dac6a917c50b4e6c4800d001600244f788290b0e19ec41587ab152a20945638a630fd238d443c8857003a0b4c4468ce910d217042da887510020eec2a28a21049606e454d80c5019603346d2844508920ed420089e50df601126d2c85f10ae00744f58b4d0dfa279402283cd07f933a62c3885f10ae0034005801d001206fc4f3881b0b66200468783bd076e2eb4150829f13ca1b9464382b906920d2c3824c87876e0ef40df885f10ae0074065879919d2091c1024bad837e217c42b801d056a321c0658ce893cf06fc42f8857003a0eec51089fd0cda152c2a48449094e32e464389e685a73624006800b001227bc41485870cf6208c523882b152a2094563864d05a61fcc2e381bf0522179c42481ff103e1f8c0e982d506fa0dec04a86351c390b4e3268d89001a002c00489ef1052161c33d882b140e38d443c8bad1002171416982d50a8a074c2b6885b0bfe1b2c44c42d3801a0024005864d175a200441786df1056281c0358029004e00ac1b58e270422074c169885b11320dfc438829d066e356c1ca88650312302a5d6c06b004e00ac71749ef8016002400688af102e38d443c8029004e390444c89ef10ca3694269810d10ea044c1dd80f1175a20c427d84a30f8621042f98bbf111a1f8c3688db117792eb6457806b00d21b345d68e498d9a2d724f7ce411132002c004800d115e205c71a88791b12032c0c98e4505ae0394080872b14c6391c4f788309c8f13ec59c4e4586d60dfc64488709c870cd46154e419c62003400580090a3e38fe24987d6961703945854e3d9bae1ac44184e3b86ea27b271ac009001a002c41ec83d091620d2719c6cf0d9138b66c4867b0e4216944428aef10d120f60058009001a146c24687d6821b01a4086883d032936960348029004e05f26c4c2df001a002c00488af102e36946c488991c5a2244719800b0012003416f88af102e01a4014802705c221a471a8e3a9c670b7c16b80f31c63149443e4d898016002400682df1c5a2244457881705c20b8c43488651c6220046c48e331c72170c40d4d8980d200a401383871c760b4c6c44e3b80d6009c0158211042e16fc7134e398b1a151416b82d501ca03cc0e9887d07a62fe271bc4fb094538d6169811302fe0652719c2df0d0e1b446d64e31804e00ac6b2c5b91ac938b616f8029005638b26dac029004e0dac1698db5072d387616c858501ca0f241f68e1c9c5f079c5778e27042138b61728e2b858e21b2714c6390d95389e13b829a9c4b1b2c32c86c89b370e146cd4e23850207c2710c1930196040270fca850f0d12f62c282dd079212f40728e1d896e21f237bc33506d61bda70dc2a10f2938660f882dc9c2f0b5416e8e1581e60c22708c26d1c21384e0d1819b0561384613083929c1f0bd416a4e0d90da00a40158d829c17064c704c54308b611fa703c5431c0b19541cd4e03805200ac700c35b059137fe37283b70945206634988189bfb13c434a86ac959f1b4c5674dfb89e212926fcc2911bef11f432b4c878692321a121c3490562090c1c94df5818a02c26f9c335065d37c636686b29bdf188c36d4ded89f636f26f5ccb3008937a622f856a9bcf08cc1c083329a0f0d341c941bb8376341a65cc34b1971379633b8ab10729348e42f8857003a128c69185649bc7155433a4de18b721a2a6efc34d019613ec6754dd7801a002c0048dd694cf032c5338b3894d306fc53446158c2a1be23ccc7990df6011c06583be9bbb02ac0914dd79bae227a6edc6771bb32e1c25b477d8dd61df26ebc00d0016002427d848d106537561cf84249ad7032c6b54dd38e7a208a6e8c36b0d9530f61b78c3c82930e640a483929b9f37341ca814b028e12926e6c1511b9705342524b7b96f60e4a6e4cb7b0729371e41687e110562fac32b838b0a85371608988649b8707041a482b09b8309bc12589ec9b7f08cc2ef4bdf8d3a2f7a629c62118a5155e53187950aae128a6dec691165936ee31786c49b730f9c4424db786d61b226dac189022536ce0c983950f122adc5ca4db18c6218bc04a4daf8a92152c4f24dad80d6009c0158217043609d414d4a69877629a415a4dab899636a618386889b4f0a440ff4da585c620126d1c4fb177d36862fd8d9f8a92152c4f04bab87a62eaa0bec11b022e05f40ca4d9d8bce006a6cdc3870129366659688169b2f18c41c286c69b2b27dc0e081b91b2703346c8c3bd076e27826c7c5f30035363639e883a9b17)) (q (ReplayFast.packedGroup 6 0x39c442800d00160024418806d003a21b46c482f910520bd43f985a50cf617b440f8291111a188403481f910561eac2b183fd07921614166809500d620ca04acd89001a002c004806d003a21b417c882905ea1fcc2d2867b104a2a141da8dd70d5901ae006800b0012122c246887d0fae1b2c090406981ce2214006800b001220c4036801d10da362417c882905ea1fcc2d2867b0bda207c4118a4710562a540358069005200ac2f9888d0c420254143821b10ea010c10081d305920d9c2ef83250979086e6c4800d00160024036801d10da0be441482f50fe6169433d882d0fc2039c44285b30cc611cc0c98dd70a8502562d2800d0016002457581ff1036074c588401d803a0252090c52f11310256004800d001620f441940278b6a2a8200ec0cb1b1200340058009003a0d240748ac70f0e209409087f3051a20fa00ec0cb054e03f40368d8910be0034005801d001202540f981bf0612009c3e287c913fe1dcc15a82b90cda0cd41a5834d1062279c2b285a1111a1b4c35940278196009c253402d8b4e0eec536821a804f025403682a701fa07cc184800d0016002459c84e7004e1a0471e40278196362404a81bf01ce221403682a701fa07cc184800d0012002c1dd881b0b6e0b4c4068751005a009c20e84730e6e22347238acf10611cde0df80e7110a362414885a10cae07fc2e8c5ff03a615fa169c85f003a298c56382b505720d2c4f384a6812b36244348121104a20b455f809482430034005800900da0bf44148d890ced0256065885f003a298c56380951972048454d40e780120034005806d01ce0bd440b82fd10520bec4028e3510f236240f98721104a298c4168abf158e032c074809519722a6c42f801d02430ef41dd89eb0dfa012439b40958196217c00e84a7077a0eec1db80950df62d34024818f020d03a61a481c10571039e004800d0016039c419848d0fae048428d887c81cf0034004800b00da039c17f880505f2205c090887d0fe6163c2a28d8901960b4c39587f50326040425a85250ad622642ff8e450d95039e006800b00121fcc2c78545024221f441487211056281c51a882f0dbe20b455f8a95104a298c3f4806d1b1200a4015851b0a4e1f5c24688790ba22014184819301ce0b2425a83350202041441f80c9018203a22e8c00d001600243f9858f0a8a01b46c482ff05ee20a440b8721037e20946878a21158e22ba220c28d037a07fa074c85f10ae0074146828903f233dc69140e7824221f4006800b00121fcc2c785450e4220ac5038823148e28d44168d8910be215c00e84b7103a15ac07480e703ae32444ec83b70e2a1e5c22085d1085127be2c783d3077634a2457c2d3088e0edc643809517590b4e0df87e9158e343c15c82b5049a0d2c4f7412189260b4c438812102a70cdc7064121801a002c00487f30fae0b4c438854500da054c43682f905ee04844148805048e1c8441786df107d0486006800b00121fcc3eb82d30242163c03682f91052122c43c84e917c5048643886a30a8a01b4006800b0012054c43682f9024220a415188919ba61c820a9c6a30cdd0486438854500da0034005800905f20bdc41488050e42208c4178121091620ca090c6a310be215c00e83bd076e1cf415286e50e0a13cc090818f0192054a169c009001a002c3eb82d306fe178628f889885a70024034856705a604ec006800b0fae1fcc2c7806d1b12178440b88af0ee22b1c53788250cf6224417f848b100a320443c45e18012003400587d700da0be4701882910621c8434a8825150a178419748af801a002c00487f300da362415381bf115e0bfc245880510f2032c6f982b893df217c00e89e7888e0edc04a8b4c915f159c0058e17178e07c22f0c335113e1ab2169c00b011e03e470c42c181f20b72157c1f105062cfa10dc1bf14d219b4510410d8c1e300a04ac857003a0a8414f89e480db00a4015806d10ea0abc715406d801a002c00489ef10520b4c086801b1b5a1fcc6c4859d0cf620ac5f5882f0dbe208c52380951132086c43e806d079212dc71080e5110a0b5c1f28d9a80db00340058009003600b4013806d082e11cc6bb85e70bfe207c243806b0016024c23286cb0bc20dfc11b421b801a002c004801b052200b4013821b082e106423984c91aee20142ff8dd1198d086e006800b00120f241f183e71b36200416a81d310390256006800b001227bc41482d3021a006c6d687f31b12167433d882b17d6281c10d83c9012a20e46dc8834843700b4013841708e635dc2ff86050afa221204ac00d001600244f78829021a006c6c4859d0cf620ac5038823148e0f2441c84b7110a03941f282d7012a086a086c10d10e2002c004800d115e205c19b829d13de20a471a88791b120abc40d82c1043638b416b82d5104a2b1c42482b310d2032c0f18ce910c9086e438800b001200344578817066e0b4c4f788291b12009c015836b0cee32fc41788690dbe086c143839285830b4c006800b001227bc4148d89005a009c241841707920f8c1f2887d100219dc5c38e20821b0b4c0168029004e00340058009005636941608817021a20d4157881b13ce025424183e3082d279e006800b001227bc4148e3510f2362471682d7105a2afc6d8409586fa0dec04a42af85a60034005800913de20a471a88791b12009c01585a30776) (q (ReplayFast.packedGroup 6 0x1f522bdc1dd11d60f842bd88e28fab029c0508585082a1f5426c4b3783521f2a3eac1ed092e12543ea4b0392062ca45f945778af215dc72b43e18efe145c0ee88eb1c62243c07e8bd3014e0284033857d15c20f8426c83c50839145e0ee88eb0a2e23fc718890f014e02942f389030c5216cc3314517891e38c44878633010e019c2468b4883bb07744818517120e38c44878bf10bce242c5a188fe8a2f38c44878b0303ba240c59b85670a2e064c178867b105e1b7c2f388ff0c661b2c1b58dc896072f040eece31121e029c052862903ba2c0c46f41dd966e2d3c718890f16e2241c178867b105a2afc4158a95104a2a1453181930d9e242c31481dd008611040828107040202a40df8bfd11de328c54b85ed11ce386447f4ca3812e217427f85010dd61c7c0694bfd89f627f25a7ce31169e243a59bce31121e168c2cf890716e2240a3bfc77f1c62243c5f886f312151dfe7188bd3121d0776718890f17a607744838e31121e074c2bf85b112061bcc5db41dd966e23ac0ee80431c62243c17885a303a6159c28b81930cf620b44178abf0dbe041407282dd06d60dfc1ca839911ce0cd419e82911216240c36786b483bb021c042808311be39640a08e31121e0bc459b88eb0b46074c2b3889b012e21740c9867b104a20ac416882f158e1eac55f86df1cb60b740728b5917fa09b40ee87490e9a290c3bf817b06f202045aa845f08b6092465183fa97fb38c44878e5b032603f404180631a5a0e544738335065e2ff409d849301f5396e1b5837f1a5a239a72cc2f103a602940508a7105ea039410c82d50b6a0dac48189d1032620b44178abf0dbe04041ca8bf7817a0cd41624b3783a6238e5fb8907166e38c44878b1112062fdc48389d1104620bc52386df1cae396407282dd06d60dfc4738d2d03260e64471829114e2237a72bce31121e2c4472b89029cb30f241f384b711e52fde718890f1622240c2db8bf70afd395e5fb8584962318a45884e558c3630b41368e389ca7131435b4e518d020b5a727c4d11a85393627c83bd17c5392e123824d0735391622484450a85390617b82c29c7b1bf40234e398a8a15b271ac48d11ed38c6718852511e538c60428083010e124c28f88f697e317cc48185b117e138be0d481cc9c5b126c24c87d496eb020c0318b75002a08d409c4b75810a01943ea8137046d2cde59b8b749c57052c1ca4b1996320a4a710c26f13b138660438067091a1244247843914321f5270bc3511c1b141435643b98a060ee42514e038b1619d2457c28b115d37ce42087c313f929062d6804305da29026ebcaed1bf536e60d882009b6b0d3c1c94db38c062f7a6d8c2910735222644489d89b5b0b1c05987ca9b4b091c1c94d9b8ca22dea6cac2dd04120b5a6c5c673141615923accb5f0eb1362609b833098332b1c54283530572299460c4d479a8e11fa6c0c7bb08fd35f670f839497332e643604d758d62242a6b1c62311fd34a626286b0969f029c0528b4e9a472fc44854b5b853e2d6a67bc5a30ce533a62b2866d0569339e2df8ccd85fa1a1a647c35b0659321e53184fb1b2a128a5e3c2d91c460b5a5d6c01701c12e1e1618b4186ae0d6403a4b3f8b722982598c35d0d652be63f5876d1aea1592575cb410d5a2b3e29e8de495371b04556816f04ca2762536c57f0afa0f840f6803e876b2b1c5428a6305ca2cb41a689f70cd629941da8cb9097929a606b80df0275201646d80110026003c4024a1d85aa0b640c280fa93e310746c0841893cf1a8c3ca49df858e02dc3e546e38dc62cc24ebc89b012e217435b86ef066a240c1ca839b04c622be14789ec9133146c47b48958ca2223635b8335073500260048d7c910b00246b1487d8012339a43cc0091999022e004808a81130024044403b801200ea046c009011900f6004803c807f002401f487580122252438c00914391f2e00487ca90db00244f84075801201d2434c0cb032603a40838c8f0dfa0122432cd950949217e2f3881e90af095c14d483d85e236ca3ebc15902711cde12882368def056c09d45e1858a0b2418181cc897b0ef41db89de843715140a981f904350b4e22f84b6843732444ec81ff048e27aa0fcc1d719c615b20a9c1bd036a2782090c4a7037e02541db82b505720a846e686e5049a1c12073c009007a00ec14e81f50fc502560dc829f056901b657c84a680d3032c016401d85fa16fc347400b93ae2892004c00b0011003631b8dbe8017124c43e801d1b150026004800d00161f5c2f0801d80120034005806d003a219417b881705f61fcc0df82ff105236242d2867b104a2b1c5aa87e301ce22141bf8069111a18a4365406980120034005806d003a219417b881705f61fcc0df82ff105236242d2867b104a2b1c5aa87e306fe039c44285e7103e00ae31986ca803b064c00e40298c661b1a00ec06d003a21b40348e0310e2054c6c4800d0016002417c882905ea1fcc2d2867b105e1b7c1ca839b06e20a4444c888d00d20074436802900560b246c4800d0016002403682f910520bd43f985a50cf620bc36f80e7110a18a437b806b8d9e1b1a034c01d10da00a40158d830012002c0068d8900da007443682f910520bd43f985a50cf620bc36f883f001a002c004883100da007443682f50fe617b440f80e7110a0a1c148888d0c4201a410d881a80d3) (ReplayFast.packedGroup 6 0x10ce23583a90871047e00c8433047102c64f586e10186047c0584a338b7628ca64cc63f0d952dc60c08b70992304bc1984c87845a177a5d5cbab12a131a65f8895098cb0e1c1c2814098bb19cc2ab8824983317a44a74bfd809613625f9c4dd02ea37725f8c5e7129d2f9e0e98e3897a7197c5e0c46518c92ede1278298815f02bc0914bb583de15fa5d5c5f312a92e8e2f6894e971b06fc4964b758be625925b8c0b902712d662cf8b4f87762f9a5a4c063001e2212225c4650896121a5a2c1e305a92cf606582e316792d0e13e85de967721245658d4496270e145894b378c721b12589c63b0d8d2c2614286449607018c0088013001e20c24edc419083611441e249d7830a2852487c6d1120d242e0df8a6a920f17cc4ca490385061b8e03186e291ff17b42f989930c462652479c03d00760b72321c1f311e519061758d5a80bb0a9c02e45158c82024c32145118a2201c428a48fb8042321a479c6b900fd054e0118152897b008c25e48ef806e276a1a2c6970689017635c805c8eb300d464845978b2e1d62475c29d1ad5239e4418c9891bf0b8c6ef43478d2e0d1a257c54d095d236e2c98baa913700dc6b342418c6616120d2c2410349225613d8c688e6f06ac39b48798be626aa42ec0630022003c00988008fcf31744db47d596261df23bfccc113691df6031800f0026004443a470f80c61c3a371c01110f115ee62b89c48aef0a445638787107d135639987c8898b0b1416a833506d60e4a169c2f9058907762758a96822b02fc15a40a785ca0d345328b2c814b12e434240a3875a10e2050c37f05a9025e07982f705b1021e3048d20810b1f2c6d68015178d020e29d83fa80cf037418082c680cb0c1c345406380c60454032877f1ae901960318e31121e1b343688bc080c7020c042808703ba236c2bd80a30142019c48386e31c62243c3ea80630ce6208c523811301ca03cc479851b11ee01940a082e5105e1b7c4128a630d9e240c262889b012e21742468e2d05a623bc0cc8527014a033406285f50bee275c382853d1bfd02960ee88db014615ec0508067022603cc47989070dc638c448780630ce6208c52380e50a4e020c04280870a3623dc24688ef05a601940a082e5105e1b7c4128a63098a129427c84fd0a7a275a033c087010a020c03285770fcd0196718890f0af6241c37187d500c619cc4118a47104a298c367890303ba236c042808300ca021c052835b00ce0b1c05e80dd11de129c25283af077613a447588f7092623cc05382d705b22ed43618c690bbd029e05380a101ca042c5c684b680cf02940318e31121e077446d89070af61b8c3ea86731046291c36780a7014602840428083010e019c15f81130236039407988f30a3612dc47b83c9091a38b424c889509aa06a41e284171cae171a354c1ab039915ee48386e30ce62094563857b11ce077446d80850106021c17b82fb0282212446f457b85be241c3718e31121e1f5403186731046291c4158a07152a20945638a630d9e240c0ee88db1136025c042808310ba021c17b82fb06fe050446f81bf0522179c0ff88ff03a60b7407280f311e6146c47b848d11de17d409084b70a4e0314365863311f615140fc81d513b515063be835485972d1402240a59ca6018e48585f30dc6241c03182ef11be0b2c5844063920e018c3ea89031216029432c85ed11fe177c37180850106021c33d88250596150434a869711ee239c11a8e2c8a8315ec3ea85ed11fe029448386e30cf620942a08a850cb2177c03286ad152e0cd44738235039a0b222a0ca6303ba236c05e80dd11de13ec25242cb950a298c3f481dd11b6018c4858903014a1b8c2da85c1060223ec47585450a8215ec35683351b0a23bc51083bb036212a405e82ca8a83242c48185ed11fe1f54052865911d61aa434b89fd11ce386447740638faa240c48580a50cb238c448785ed11fe177c602808501060194031808702820da42a086950d2e23dc473843716ea280a2a0c903014a241c172834d160606fc46f85c111d6158c371867b105e1b7c41587ab104a2a142fc85fb03ba025c42e86ad182e1c244f587670dfa0f84022854096071b8c483867b104a2b1c54285f90bf6077404b885d14ca306415882b90d5a1bac15084fb0e3e0342052ce31121e029c05285ed1ac6198a371c9071c62243c2c3858b0b3a1b8c47d8d2312051f5669487d491c7077c16a4895858e071c71647d592161dfe718890f0be62e8c481457b810a020c04384fb09d638d447741dd83ba021404180870aef122c246889911e50f861ca839b04c60a4a0eec1dd098a0f844818e31121e1bbc0eec3e1120638c4487890b167623bc27d83e103ba23ec04b885d120e1c84412882d14c61f842fd85f90aee27ac3dd89fd1c1515de17880c914ed0f865db8e31121e13141f08b67120d145e00a8b3687c30bc40ee88fb0e4220bc36f882b140e13142c483e10326145c71c81d30d6e0cd41cd839505220dac70788de8a2f077447d8721105e1b7c262851687c3077447d8721105e1b7c26280850106021c0a083e10a2f064c44a43e183ba23ec2c48721105617d450385450ad638e441786df105a2afc4128ac7098a226c04b885d0bee1adc19a83b31c263844615845f02f635b438889db19422d620eec0fd03ba23ac28b877f07c216cc2bb857b1606))))) (q (q (q (ReplayFast.packedGroup 6 0x35da6a2c5e912c928c624b8a310d8a18a46a24a3194621b2c7448ad9092a00f416e4a31870a0e1c3618a310efa12540464d4595c61b247618c3b06d60dfc1c2838718ca3484518800f0fe6006c6a285ab15753b160f182dc9d870e141c380129d7b0bec75e4ec18b76395a75fcbc5131503d61c380f505b9395e31e8e569467079c5194ebd870e3aee07882da96472c8c4ca4eb9993a267a744c0f91d1136766ce881e85830e1c1604eb787da29e41bd837d0ef93ad648185809d6717cc4e24eb187d61612757c753137d3ab60078013104133ce0c78cf29d5718dc31a8b488e8b1d143824ea981f20e1c56c8495092e0222753c33514a13a9617a8aee946307b4008863d14613a8e009800f002220d2750c0a901d93a7e19d847697db16ac55d8b0a8baf0cf42eb8bed0f0d3a765a4838512061b2a74dc5f3135d0a6e10c821704aa0a6a5a2c2f516893a663e580e11d2f01bc0e64e9592f62b062f6897482070bcc021867b1582040a749c57f03de1f52748c46707dd3a3e5438a969d1b07bc745c38505a93a2631e863f1691055608981550329185630b86149bb337643394d1f93f61b1c3178b489a0f13a453b4af3869a1a443c48841109a341c1ca8b2d048e2a6c0a58d1e9003126424d880095e32bc457984d30b912b2e1c98acb05613a1e17f82fd0099306e1ae8c1a9d0b170c2668e8385fa1a2a73fc2f1124139ee350869f12bd399e50e81df0079399626685bd1825398e19a83371406258263cc6b30d6214340044c4d835e0b0c11dc253047530fe1c28c9897db2a145284b0b8522331a515c1c7058523fe2bf8c790b010afe7318e65105e1b7c4118a5b104a2a142458a2b13360afc4cc88ff12ba12344c788f1117221ec351833d06e22a5c1ca839309ea13dc6d289eb15352bfe026841494572bfc2458e63057e266447f895d067a19c4246898f0db629445158bec95ff122c73182bf133223fc4ae833d0922123c41a848d131e29444208ab715fe380c4c84aff8d92131636282850c7a1312515c48b0b0e162c7338aff132113161c38010846308c400842bf992e0afc2458e83132a12344c788ff12ba1a8c248848f098a2524515848b1cfd28ae245848f092223fc4ae848d131e1a8c7418995057e13144a4859d106a19d4416882f157e1b7c61f8c4d066a2c2c16381df14552c2e245848f092223fc4ae848d131e1a8c7418995057e13144a48335017a037415e8b0a9bc706241ca4b0b9236064c1ca8b0b0201313647f848b1d06265415f848f09222574246898f0d46131473d8948987f30fc19a8e7a987f122c2488c3f07260a4449982f5058e037450e4c3f86d60b5417a8a2b85ee24cc642891a898b167441a829d05ca0cdc62681af043a32fc6f1867512661de4412831d0f2a0dac2a285471322264c61f8d69048215fc2dd83ee857f122c74189950b3a23fc4ae81b1057e25241728a2b16a90afe2458491091e20d40e38933039221c40d48e83132a0bbc4e8882f0dbe1adc14882bb057e1312741c48b091a263c47f895d0d46124424788351d0621c42558e8512920b9419b851f133627a41298259035e399c626c29d197e19d4499882503c23132742c1c906c20b22741c48b091a263c3778e818a3e266a73fc2df05e20b1c06e891a9bc72adc3b6829d05ca2d546f1873e9cfb15347094cdb86e2336a73dc2c909561ada73cc37b002139de35b8e7586be0d7403a4421884227b2591c5f3133123fe64b848b11fe266459186cf0dde39ce3598e6986ba21c2591c48b11fe26647348e651056281c248848f106a12344ca859d0bce264c2ef8c0d0bfe18ec31c8c3f1646004471c86c303a60ccc738c18105b923fe734848b11fe17b42ef89929cd3122c248848f106a08d44c98e691cdf17b44cc4e69891639a44cd8491091e20d411a8993045221c43778e6d8bce2652735c5ed132539a635c8c969ccf122c2c589910922123c41a81e10b4a24ca732c6771cc7122c73182e51291398e16f848b0922123c41a8e6305b2287406e8e311cc1398e0ef8e6185de24ca30ec6c1155a18726d2c24d1b49397e09d807503060d74114832c94a3136c4538a509cbb162c2d28936970f169449f406380c62e1a004c06300112216031888490fb018c43e401180c60042007c063001d004e031801293eb018c4fa487180c621c253cc06314f121b6031886c809b018c026404f80c6013a50ac063142901d603180748def0cc419681830ded396e6e986769cb316cc3158e5787ca160a729c0630dc6003c0098011007e160a71ac629162215f41f2870e9c63123c24882c7038e00ea716c15f1b09386617289d29c270a741728dd313a50ece17183b2947f018c0098a3e9c1f1b1c48182dc9683018c5a04dff84b2377e0b383669bbb018c2db84170826134c0264d0980c6004c68449d780c60b642c089d70afd37261e8847507fd32ae65584b69aeb35ac24d849910621a444104d6b9ace271434a89a69acf1a4434d89a49ac726f434889be9ab7178c2ee827f046d33066ad8cc10d660d6c3588ca1186e1b244b54d5b80c63304359835b0d62328461b896b0012113c2ee82851a5318e4691c3871a43018c008800f00261f8a660c0630d62328462c86b306c2002422786c900c60c2c2f185dd04fe328c31c83870021328e13e82369943018c28480090d65) (ReplayFast.packedGroup 6 0xf273ec6a11cf9282e3658a0b09c90c7e123865684d324646428930844b0c8c18f8269044904ae2ed822b09ca04ac03a4fbf83d20b72786c8d308193c2e065806c8e8b13ec4bf41399e1a3c2c2468b290272178c7c780591f6d070e3a281c29f7701b40a78be282733c2c7c7849b091a3c3404481391f763bca7decdd30ce53eee04780911652016427286cb03022b643224f0d9e1612345948f8f09363c341e248cf8efa233c43a4fb9816600ea7d6c6a112413c2e02c8fad091a126c59083c5165201c42f18f0b1f6f04cc2724fb58bba09fc2f141c5838a06ba7d9c08f0c913ec634b8b749f5f2c0c6c7c0111b1d3eb609c8ee29e8f22140f182d505ba0bec7a34fab83960b0a505c46d074d04e609c8a0b1f1e3ea624686b116523012505c139075e161c246849b078a0f0c59480730b6617042ee85e31ab6188c0d58a0b00e2100c7834fa78462177a099c18102660b740d680889f4b01fc7d1c95d1f4314944b54a0b80fe259c4968b8d12c230ec33a8a0b1a1d3e7631085dc9f1b3c7c164413980b20ebc2c38f8d091a124c24d8b21078a0f0c1e38b2900e216cc2e08f9d0d6e0cd450784e502722dc40b4808903320b7416b81d305be0bdc7d08ef70ce620ac5038f8109823c0a7d0c90d112e270c4d8898d133624a40c5881d00da20f4060827111dd3e7603980711f393e7e16b82d5007607a45a44f9d89ca04e4325c091011e192c5dc4f9b81f60b5a442c00f110a1b8c16e4f998bda26ba7cbc37112d13e563078bde9f270dc44b14f91837e25527c7c50716413e3602c8e249f1706fc7774f898d5a17b43e04f879f0e181430189a89f0f26ac30789b29f0b12341e24f839dda2f8c3bf4f818a4a264a60fc639183d3dfe5a1822d1efb177c2f184350c913dee0c28b4896632cc44364f7997c620ca7bbc52512b93dd601c821095132a243394f7382ca059c1644d4592c635144b44f7185ea0b1a7b7c95b131a01744a34f6d95ee128a5f6c2f117d93dae17b82c69ed317a440f4f6796ea25a2613c22b184e00427b2c0111606003c6c74f6396063d8600980111ebf003c6174059891a227402c4f5d81260e224ffc7ef13fe29bc4158673094626227adc5bd1dc5227624c8b2082b7056c0c1813886572d041644059891a016444e8b2906553d662de85b70c910cae272832b0bc5016602c889d091a2ca47938f591e7a2ca400983c500e6356a7acc2850bb93d5e323877c9eab259c4e1805d12a5000600088629ea70b9468a4ef9906220cc77c88289a370a7468d4f5192d626e44d8895713860a741728f4f8a9a396a7a6c07f12d53d2e19b8640913b123444e4b8d971a250a7a4c2fd0d113d1e05c80fa9e7326dc30789ae9dd30c04162489d913a2ca47748f38885726e42a3842a9e8b003c00d4f439b1e20c279cc059093612646178830913b016479c889c9e8301fc79fc9630bce259244ecb291e4e2ca479e889d09c93cf624c849b01192276009800f113a0f1279dcf3b0d3a1a644b14f3b92d61a844dc4f3980b2103278fc0b51e3d3cde46189690d4226da206c4990936022a1e3c40d08a20f1a201c07100e60d9a1d2c403074a0f0a79ac5ed1351016624680589e6708bc0d74f2b87020e0c00840599e56016459484e5026a39e2772c6931dc93cc610a89329e5f08544a04f2d91561a744b44b43850a2d0a795c019078a2ca47938071002a3c2a772cee513893ca651e89c49e4f060c2724f25870e0e140084f2392d23c862f689629e333c6403f8b749e3f055c09c4f1d92923c6e29289569e3301fc4b44059891a0162378c99b13621bc44be4a37853a28da608c9851822261a036c06d0ce53c5e08b811902ba038a78ac54d0ad93c4e4b289511912248a787c9850a9a260a02cc0590122006400a83c516523c360388f0b8272139202cc48d00b13c2638085650bda253c0df89389dcb1a4434c89b6909f26d42f689c08a2b043478140598a2a006402c85bd078510ae784895680b3006428a8b291e1e161c1d783c500e20f0c2d98493181a1c041b5842b09ca3b9419583270bfe213c0d88f0b1e1a1a4c02c86c0909f1c0400a836b1e0e06bc0e98f11109e281c2b68f02909f20ac4278f1313822c3c4aa4f138d261b02788c8b713893c3e3178ee49e1b362c4e04f0b9b16270a784c9c3128206fc6c54bb985322ee2783c2c305920bdc0704a2b860628aa782c3030585145624685149e0714944c84f01937e3bfe2928994917f22fc4904ef593560f4c4bb45159dea0dfc00c83c516520f0c22884030b6e145277ec5e713511a4e348869313713bee71b898c9df313ec5f14515981a14542384ef78a4a265a77ac48d06fe2ca46068ee31de71b643584ef185860b2418080e09ddf151c6c54eed930a3bae2f389869cef355c4ca442b9dd210ac73b4ee989ca0c9c35b4c1998322542773cc0d1dc53b9624683c50786114420184709dc722cc3f34ee1937617cc4e04edf86be01d276ec0751db710c42ee4c9196823242768c18503020cca100c1bf05c208020c5c58b1da238e20bcc18b02f2041276cc1d71daf184c2b64ead80223ab276aca6309453b4e11585e29da3295c33c4ecf854a1cf2766c63315c137ae0c881931bd51e0637e804486f31e041bc4c8d85de3232765cb29082d3b263678c789d8f126c0444a538b5625bc23e867b14a6)) (q (ReplayFast.packedGroup 6 0xbbc33a8247196d1e8641687e103263912123c82f0dbe20b43f08247013e026c04e854309ce2232123c58707ea1e8441287e90a8a20ac503900f149a20bc36f8a9514c6091c6d247a18b0e0fd43d0486790ce40762498f02a00f158c5f148678b0e401c43388a511ba24fc80dc673202720944158823150a17e45038a5b1caa17ec80c50078b0e19cc2e582ef200d401623f85428f4320ac50390150a8a403c41287e9149a298c29285290a5640143d08710a00f161c4158a07202a151480788250fd2293441786df1046296c54a8a6307ea406c484898b0a52401c12386bb20263254802501b905a1f8480d809f013623b427d8542a03720943f485fb0bf2161c4158a07202a15148078a4d150a406634885290a5627644f590178a020d44356501583ae186c71c5013905e1b7c6d25011845a01d2715c82f0dbe209454283511c561ab2807c037006a15c2806c61b20170dcc3604db58862115a146c28d1b6938361a98e0c8f431e84801500993d615043b289d88d5309443544e3b9c2e38ea803c2ef0a5614a429282470d82186c38887a120063694677424785de14ac29486bf06e632548028711037a091c12686ff040a20fc02350058a5633ba282c5051b9a1ab2801c00503aa0f6c2b85001996a3ffe0c885429ffb1494499474d8c1e1a6433a818b104a20ac4118a0714b612bc086845f06e605ec040874d03b6068c3ca4ffb819a0d2c15c4ff98be2099a652c61919493fde4d584c113653fd617782f1122128265048b549fe71b643594f7d8d66096443640ef81de00ea2a7c54f0ad507a61578ff303d23df2681c779109a0c7468186c09fe706b41574feb86860a7418e4fd59f0e1b027dbc97b09f625b27d4cb310d6139e61be8e789f37303411a81af086a177c14186489f232adc36e4a3f801e28fa7c6c6271b7d3e2e21a86250bb93e1629288349ef33c042f9857a9ecb25f46fb89be80b3123444e80589eaf0d344a94f338a4a25fa784c2530d653be632286ca9dcf13846bc4b71811619124ffc47d12d927ee51f80111ef123ce2a2875480b3126402c47ef85fe3fca3ebc7d71f1915e62f68f84889b251c0df8930881f290c0ed43a5929e261459e892084eb2e8c4aa420d8da227ea09cc1df05aa08340d740e3826a0cca02cc13900b2123424d8b290af212341e28275074a0f0c208840f00e22ca424d849300b21fbc358867f089a038c0ca811b1f351fbe24683a51eb60f0a2bccc0d11e511367e482d6878f16dc1e143a58936123409c827500b20ebc2c383c507860f1c59483a500e6113435885791f52170432c81d10fde27fc09a8fb7066527fe2388b708fdf20a440b87f31f16207a2bcc139089a1adc2468b290af20ca619485e28af31134779849b0af204e42268d9d0b8e1adc02c8f330fde06bc10680a08fdf077c2e3444d891a2ca424d8139075e161c2268c0d1df111362bc844d091a09d41e185c1075e161c38089ff183e3c243f78a6f0bda3f5260fcf91127d11362bc848d074a2ca41e3849b0272307c2268ee2983f1234594849b1dc630347da8c1f1ec915e624683c30b663b9c779848d078a01cc13a83c30b7607442d9849b0272016401585791b393b9e24683c30b662ca424d8ee702713d0e045808d01123d5a325cfeb130d0ca619484e48af3192c2bc8bf51ad23b722bccf33035e15e43654bdd936636c449c4bb9846a0cca195cb4117ba0caa13ac48d164204e4594849b0e6a0f0c13a85bd1dcd282e27d89848c9704d45054275878604e4594849b0e6a09d42d98ee684eb04e41e383c300b22ca42c38f430b823fdc2498735075e126c1e28ef900e601c47fa8735181a192c36a849b04ea2ee4783427580223b7446982750cc92ee66068f1101262ee42ff84e5065206bc0e98ff9138224fc4d782ef03153fe62f68f809fef01647128f4293ff15946c589ff131213ec4e04ff5839a38bc0d5832d05760b527c2c9b5042a24e27a1c13916521cd424d8ee79dce3d0a799c32914153b76799801096e3004411781e9035d297e3118edc889b303404685dd1f6a192209cca5f1f1e1adc09c8a0f1f0904e652f8f8f02721adc1b18009089a016454c8b7109c93fce7e480fa94bf123452f4f6581123d9278ccfb9178d297e52f8139078616f42e18f1902720f0c2e18059078a01cc17c8d6f1c5e100c1614a5f82723fcc52f85b7091a0f0a7f9c1390d9a2d4459086b094bf123452f4fe7926e21244a64a5f82720ebc2c383c507862ca42de85c314be3f9c7f98b8d12c2256c2a285729fe72d847f989af127e25542a281bf0ae53fce34b8ff196a63f7252fcfcf1fce2d847f484fb127e25542a281bf14be21227f3c07309363f9c0e681ab0bc63b8a7f7cfe913053fb63a289989fd713ec4de4fe989f626ba7f3c07108063f9616482c3060a03827f1c8ab0d593f863028bde9fbf22ac356833d12d636f44a14fdd8d5a0cf4596894297d326bc4cc89bd17d225ea7edc33d069a250a7ecc0f116911456339882314b63e047bb83710a29020e4c6867310561eac4cd8be307a6020a7ebc37112b13f564db8e3713093f4e3718b4905b5292e3398a4b19893f0624d8fc09fa3259402e8950817302e401d4fcf92d213ec4ad4fcd86e225827e5cef713853f260c084e49f8f2f7c7bb4fc585ca255a7e1c2f505853f0616e86e31f7e) (q (ReplayFast.packedGroup 6 0x123403188730012091c4d8811d08560164358865d08ae107c21e904313723cec153896b066a270c2c3898d0106161c4c68673105e1b7c4158a07104a298c2a288d5112e24342e0894105de17c476c832b09fa32d45a687050e3a14546c584a70f2a0a940a980cf0746064c1ea839506de276228ac3b70f2a0a9415189e48857270c27385070a1200244ee411d80c621cc12389b1091a39d424c849b104232444e1835b1f8a0472031c87300c61adc123896b136215144e184e70a0e21b411e89dd085617bc28a832b8b0e19cc41786df105a1f844158a0711aa225c486864d07ea17044a082ef1db218445ad81910676150c195839496b72d344f586f90f76063480249dd8b0e26343398825158e298c4b588d5121a255c7e289f70e172d5465d84bd094510ae4e1823d12d61a9c4d8842b0a2b404c2e5442b8b0e2634339882f0dbe20b43f0882514c6139c2a288d5112e243432683f50b822504177842b077a1e846c584a9125206c405e8f6a8857139c40181910676150c1ca845b06da0cae1b789dc80c721cc123851500c61ada08ec5871372270c33a88250be22b1c44b890d131a17bc08e84fd0e0a0cac2e0808392fa0eec24980828657255c46a8897128210ac0df83b709422d6c15a82a10dc904764e189b90b0e19d441285ef12ae17c44158a07152a2b1c531854511aa225c4868bd513ee0472031c247137226c42a289c311aa225c486858709ce141c284886d0a16263411e8673104a20ac5638a95140e17bc03189571f8a33745ea811d92fa17044a0842b037e0edc3088ffb0a8a2d3410d879d13ca149c80140638b0e091c4c689c30ce620942f7882f0dbe298c11e830b0d4e0a9c7c8811d065e0cc41b5825100c60b7c1ca819305ee24a208ec24713620c2c4c6823d1386161c339882514c617bc1538f910a8a047409b832b1d1e172a195c2a70b0e19cc41786df105a20ac503823d0616235444b890d0b8225041778ed90c2240240c8870b072a02f41b5832aa0132d34804817b0df118463088de89f23225c4868dcb0a8121ce1238f9110e540860e9818a9f2327142f689b90932126c4108235205a04d41be833290e7123412389c510e621045c5c96b152e13ec4c6432380060a8c0ce831d06460dbc0924873848e3e444e14515893221cc8168f3d0a2921ce09a8331046a126c4104515a05a3ab441082331b110d7e5c584e484b700540704247a042161c1af824709261452123c587048e170412d835f209607cc43989a912e6161c246888311f2260c1dd8673104a20ac3d585f10e6a25345ea853b196a100437e8f0b008921ce12d824706be1c0424685c103e619342c384db10e619cc41587ab140e403c82386990c1e40cc47683bb1abd411e41287e9149a1a9c47e8985161a092c82484fd09f2200a439c873116225d4339882b1046281c2f88a5b208d412e0f984db09ce21b4283823d0ce61c04412904912e62f544c150499046296c4158a07104a298c3f48a4d201e411c824869913fa2612824c8250fd220ac503882314b62934807904717b22614476860f2065411e474897512da043425784c10a4a14a429585ef04da016c37c8b4d0f4641161ed83b71f75410e02c9043111940fe4fe8a2109fa40fa821c43108ae1974358503b855601b277bc95913fa256a1afc35f09263bda1afc25b06be091a784c33705ca0e4a602c86d0a1240ea1afc48d09263c0c2c386731056281c3d5882514c61fa42e786a70b8219342a28a4d208240e41af86bb11e625fc1dd8b0d18a23eec81f435f8a8a161c33988251e121ac435b87950cb230142ef843104a6223403a835f0a4a257414e8948a08314944b74f0990da137c6028f090bc540fe1258802a07b027c04d8542a0770024809414b82960f8281cc09f013223c41e983fea06f0aac25350359c7209b4360425b84b64082819c8251056208c3ff8a0714b61304257810d04da117c44d83cd02f61c443cb8a4316d206840ed425b891a096a809c1cb1f85096e12d82470b82161c36e882b1046404c5038a5b112624244d789b712f6262c26084af021a0eec2f785f12065404e4128bc514c617b437688fd118a404c4d4503384da3eec6b64e8f83963bc212dc2470b82161c246825b1d1d40be14e873c9d1f262c4bd89af0a8a2c3433988250496298c1dd89091126173c3268c511f76200a12dc5870ce6096c2c3902f1d1e13ec818c983116a23b443b9012a05b3e2c8168010a05f21bc45688e520262582816c6271f4d40ae2a2873ca05301142005027952e2582812ca9712b1366654b87e2992310c4606425b891a161c3398825150a208c52d849904b6126c249857b1b3208d46488f8589f620ca6ccc5df0bc617fc2718c2d06d60cca6bac1b919dd3246249849b1aea36642bd425b8b0e091c2e08673104a298c542882b140e096c24c849b09260a5c11a8f84852f0a5c5f3c4310bc50a5e648807484b7096c24c849b052e25cc4c18fe913f90a5e1168297067e07142ff8be6852f205c4188ded1065096e1ab829704b5408e01d803d14e1096e11681cb04b538ee1b98e3a848f091c810c4931f95091e2468246a03f011c1025011867a2baa76fc09b013a0e62684c4930af533460078d08996f370c401486790ce306c76f488d80121ada433c32f065a04bc80842478b96219c80e8cd10b0e) (ReplayFast.packedGroup 6 0x1c044d989a911fa23144438985132627ec1728b55048628d41458c3d1ae93fae1c286ca944f0bc448949fb9e12253a017c33f0b8e018c11b863b0c723df401781398e961b0c09c48658d6e22341b1843106bd04e624982f51fd61452017c58700c63df411b86390c7600bc24d8499025718ec31c86b10d6e1b0c5078d95169200ec0958138805f12343398825158e126c24c84e710da142c26f85e31da61cdc12987e301121e0c7788141005e2d522b0c393072a097c0b58a26805f19cc4128a63002627ec3e9802f10c908de0318f7d0d9615841c28387046d40be2a2894c846f1adc2ef8c250462094c11b501390da1abc80950258516337a432c8651065406e4d98d771271402617b80fa8faf1f5c78684e508da1912802c091011e1912801c54d1a5d2bfe26c8afe9efb0cfc0318f7d20063fce3628ff316631b241428b30984b18e4612500380c60cfc7be86c90d8a0a147f983871b1d3fce31c8ee29fd73f4c0788d949f23177c12983669f1705fc0c281189f0b1ab419e8b749efb0cfc36d4d8f8026003c6c74ef793063fa48134ecf89f6260a465c6971fd515e65438fdc867f018c2bc8b5b00c63894031833f0af20e041c18a3f13823e2c465457980c6389419f80630af21b3c7074579867e018c2468e25138226244b38697067a13ec3568841156e3a6c4bc85c1070e0e1451f8579205a3cf274dc69709f637cc3564e0f870e0e146dd8a3e9a5f1a848174d1fa07223a25eac37f1a3e383a5adc6ef10da0d744f4433f80c6297c19f46dd909224c219fc0630dba2d6c5068bd509260cfc377886d0ed608f42e08b510b0e19cc4128ac70e021b1471285ff0c620dac74d8d2f0d42253c42489389d3730ec339882f0dbe20ac503882514c621bc456896111ca258c4ae8d2112b624b44a18dcf02d228d476c8c9519bd31de4328b5497ab018c36e8b5b16a2161c339882514c60cfc38086ef09ce31dc6978bd49ccf260c4bf88f312d934be377886d0ed6208c6dd8e250e7a0a746324bd592b22f544ad4c779dee1a844c289fd12e92d6e19f8f370dba1c040318587091a19cc412882b1046298c5428a071416224c4688909135e25a44db898b09260d645ad85c10e7a28d449f82a31db217c41778dbb19de05a46cb8b02978736ec3628e250c622cc61c38b028dbb0cfc03186cf1e6e1c042c3848d0dba2094415882314c62a145038a0b1126234448489af12d226dc4c5849306b21cf451a82a316622d6e4d7898b146a17bc48488d1112625ec1e98755077617c4293857104de3eec4f64a0b9e6e3e242f68a0a9663170449f82ef1db217c42938cee956b231c045433f891a0cfa40bc125156a0a4a3a6c37f17850cfe031881700c63894031833f070e40b219fc0630b0e0cfc3678673104a2a143a6433f80c60cfc1dac6cf102d0cfe19f83b500c5205e31186c4876b161c33988251c4a0e0c8168499093620c47c287d3102e20cc017878307691d3624c874c94bf0dfc712433f891a0cfa4eec97b1f6e40921acc9dd13310cfe03186230bbe3e2c1ac833f14be3c947124a5f80de328c59849dd9fda2a5c4ae433f80c6297c2c380630ce6209454283590c460cfc38589dc9663389403149dd8bba10dc3a6c49b10623e146cc435980c61d341ac812f14051d360318a5f045a0d5c6b9470b8d9e1d2a215c3831e56004c0078832874718243278c7713b10a5e116874d13c62082031c29700c6270c1d186d90e963f1421545c5818a12f2215cd190d6226fc4d8874b12ae38644128ac714c6235448684e716623374385896a852f018c14b89bb135a27745ad83a2852f161c03183a30b8a0a5c4ee894d1de6247c27385071666260a14bc06307463bcc2e289dd0746018c2e381f30b0e1514339882b140e403c41786df1046296c5f588250a0e139c36c8b311cce0a5c302885b1072354c2158d891a5e256a6c4ca63167110ae22f89430a561a742154cdb92860bac48a474d845a36222e2c0630b8a1dfc03185c50e0227742e381f30b0e1d3477e80630db2336c2e389dd0b8a1c041d181f31f0e161c3a68bf11c32208c52d8bdf0d62142473a8e8f8bce258a3a6c901119226ac4a889b305ca1d322e2c9dd0746018c2e289ad13762d6e66d86d916b618142a2895312ce2d7e34e829d17be1cfc4264b5b9cea142435845c580c61b642e286b1074517164ee83a300c617142e3858710da2d6c66d835d04ae0bec733804b0422074c5af884d0fee2adc42d8675197f0b944a64b5f9cce32fc5af8bdf12c12d7e0e98b5f10b532fe65f8e67935625444b285450ce61a74681c29d1ba5336e0318ff3074532fe2ff860519ea177c4b082e5043a1a7419b829d19b5301634e8371066e0a746814b5b80c60e8c36c8f7c93bb0e8c03185c70db2301435848738db21d2e65086b08cbb072c03a43a380c60e8c79446118556159228ac4990936399a215c6c10f2a09b40d1874a883f08d40d743a380c63b840af85871a1217cc480888b1192406a195c5f30d5a0d344a8415f9d3626aa0aec15d02be0b1214bc9151fc2248a123c915152e249a08ececf13c9020e0e681ab052d018e12389b10a8a21cc031811d12d60cd44e1808312ae32fc4a0848d12ae161c7e28675104a17044be8a630fd21a9c44b890d0c9a263419585cf13ba13e481f432b92d60a7479d87948107)))) (q (q (ReplayFast.packedGroup 6 0x2c7c3968b75053a33f2396c4fb0fe508de11b86d11b76284c59882370da2071434382f9046e1b443648dbb142618c40e2868715a21cb45054e9b870e3a8a396c8410f862f1417f838718ca391c402423789261cb411b4a1d85f2255211bc493047615ec50e81c51d3608dc3454e9b915625ac4c68957053a13ec5968bf18a8a363211bc1e909f608dc269854517e23e8a50ec4930af607143458e9b0f97126c24c8a1d0eaa1f2a74dc1e909a608dc4b5897d067a3a6a05ac0b502ae0382731c4cb00c9281650282c497e32fc44e2892912ae309e14e88de97e33cb467c829d0fe615ea5b8cfdd15972bb472347f39b1a3f72396c2f905fa3e920f4cf3313190716246802e82b725b4498897f13fe24641e9804315bd00be0f4802f02b5018e1e9847d0e5900be01781c50d9a1ac401782fd038a1b3436483870b7e1bcc142886d0fe6018c5b847f390da0a1431c84990d66309c371800f10ae09647ba4683837e2b2a0adc1e9038a00bc37986cd0fe6172479386c9070e317c50a804d14ba2c242348b6709323e3c0ad86830829056e0f481c5005e1b3436487f30de63c9c2e48c5f14ba2d9c24d815b0e02124c1b585ff0b0e2de47478bf11e26398c4a64f13838a00bc0f486f30bfe1b3479387f30b92317c52e86c906d62de45c08b6709361c04249858717e224dc4a6891f05c20a746614bf1970228740e984e70ada1fd45318bf1053a12943ca80cb1f592de6789898694bb1b241c3828506d62de431c8c651d863c940078805191220ca3f9cf27038a00bc0f486f30d9a1b2414285bd076a28344f483350e0231941c38ec31e4a2d24690800f10662f1c14e881b0fe60b7c52e4f27838a00bc0f48ca18d9a32845b34d4b81ee2f1a0f4c49303d1334e1dd847d0196064c56a4a9d92b225147eb8c89122d07a60178d4b0b860bf466981e90476161c2a28b5f133625f44c683d3077611f45a78cab0f4a03945118a9d0de12d7e2a2860519f214945af895c9a9707a42498fa499a700bc6a585bf19a5352e0f4802f1a9625844d58983136224dc4a6829d0b7a25cc7f3833705c21db452e8c050e01352e0f4802f1a9616f47cc4d4b805e07a40e285870b921b4c35884e70a8a01fc4ad8959171a2042337c5450cdd204e4ab897d102625020f4c1e9203a26c20f4c4931a963d7c6a581e9092600bc2e1849907860714017874b20260c0c2e185871e4e3ecc7bb4f278a8a266c4be898d07760f4c23e8cab155203940048363153210c47934fb38a8a1d2c8098d290c0a2f7c42687f70ada074c5148d6f030a0e2404984891b6b36d44464f279e4e0d7a0f4c1e90926352c7afc7531b3f179c7c04d4b805e07146948cd399a626fa0f4c02f038a07a4694c6d30e9517560628d9e838b07142ea815e96f31b243628b131a511756246802f16f2071424985d49a4b0e1469245d58b0e3d7c1fa85c30baa25a44688909137a24fc4cc8955183e151414e884905c20a4419b876f158e2b2c54a8a070f0e0dbc1b68205146a20fc6a545d58b8617cc4b2893b0c9617544a84f5f8b0e3d7c58f8bc38be6259434b8bc29f333f444df4f8381223eca7afc08713152de62468b789a7300447a24adf95be15aa69bc03b14512de62498b7899df3ee44404c2f877625f25f4c38712062d2451441e983d228a46b7818516860e225bcc1c5005e161c5bc898b010e170c6178ee2810f26642a289bd12122344449897b07760f4c23e8be90e5a148c29387a70f4a1fa45118a2111e6092c0434c2f96f200bc2bd849b093220c461282f91e4a2a646b78f9f035203c40424bc392ee192c1dd8b531f092de60e28b75005e071417c8b1f0932126c2f985450d2e222c46489010c96006c7c28199108220ec3e185fb0bf238dc25283b7017a047416382c5169a0724201813f00e92bde0d88b7884773c0c4d841c5891a00bc0e28ad1047626344e284fb12d616f44be8af710822a5a57bc98d07761f0c77d423b9a72123411d4aa987760b1416180bd03622aa23aac1a9007908ee01785bd092608de7bb9041067a149474d897e838b071401782370e0216f42c3823b12d227144bd8f3917be21343fb87551a6d08ee246823a8f833e043078fc6847700bc11b85bd1e223afc505883b14b608ec4ba8fd7021908ee2f689630f823a6a11bc02f0da21b143188dbb0d922f0c1c38f251d863d7a0e2cf99135104e60078013185d04ae57b84a480c7077c0e2823b0d6500be017833f0efe00bc11b833f0b8e018c31c863b19de126424d88291efa04e40954f7d90da137c7694237805e0cfc4dd82371a613bc606685c499df00bc19f8ee098ef26ac4d9900312a131365aa894e93f7256c4a18b3d12291f5e0c98920805f0cfc2e3802f1efa018c2c3849b0926123424c8c77189a40144fd8b71038e1f5a5b8c49b09323cf45b849fb8ce6208c3808f3f206619cc41786df1056281c4128ac714c61c044d488fd118a221c4a789851326207c14e89fb05ca30f451a819906da370c6774c4d891a124c24d84990d960dac7788feb20460bd40e381df18993bc679f8c690ce6208c3808d2f13f531de273886d0a1631dc0e583611de131de7c18673104a2b1c53188230e023cfc63b90338bce34bc4a84c77804a23f4462894f18ee26126bac98712a22cf449149fb853a19cc41786df1056281c4128ac714c6) (q (ReplayFast.packedGroup 6 0x3f02549c54d1db129be2d98e3494bb18ec55a4a378d2e28da51cc4b3057d21f60f7887c823f024c08f443f887e375247dc9eb169a276438a89e491b70a7427d86971b1a2efa40cc6570fe714fc1cc47c186de06346f245c5813602741cd40a7814e021c0e2888f119a24144d68989132e254c7e589bb053a0cdc65e892504761f043f985450b891fce06684fd19d51f064a982df05c224f402587190f63126c24c88288e33238c0ef838505351c5630481d90ad917162e784db13760cdc14e8989132e26b448288cd111e271c19180c505661dbc3b88ac7140e29bc3c38a35187a17dc2148ce086470cdc191876f0ee22b1c5038a6f0f0e28d46288c3d0bee2d3437c84298c1238442b64323866e0a7415987cf038206e42e285f5066e2d344f587b113ca0f5c1918789187a10a43fd85710ad6384428ac60713b110a638a852308510c8e1eb87f70e3228d4214423b810e1dfa053c0a704760ed47d18087014e08ec1da864d1f9607a478e85cf0d4e0a741728677104a2adc5318ac7147232ec191851505ca0a7434e8e5a8a2b243428a4323980a15144d8423b814e08ec4ae852512d61b3c50686c51c6618c4691423b814e08ec19189491e3613fe5068c651c650c8e191829d05ca19dc4128ac7197219dc4128ac71472298c14e86a70c9a13fc35088fd0a2913fe3808e5a8647021c4d68953136a0a74350854d0f2a212c1738f9513850b9e04382cb8d9e383c719423b810e26244a38161930a3c3c0aacb0f053a1a846e940a7810e136c05381550b9e0b2c0b08c570d7213ec7ef8cf9108234ac7e541619312262c191833d06e220f20aac087014e0b9c0b0815504761f044258a850a4a0d62053c8e512ce256c4b488ad1f9e250c1728a77161e209454288fb014d0b2e2e782cb01fa021c26d832309fe25344a9895509f61a5c7ee8579904e210227fc5cf0c9a0a7427f82e50cee345441288931212298c5638cb90a2b314465b44ff853a26b44e08da30d2e2fc2191c989131621dc476894705ca0cf434b8b0f053a20945428ac70eee2cb41a382b1056613fc12586eb169a1cec38f875b0646034420bc0ab0449058616580871e6e3d440aa896712d23f3c547894282ab021c28a8f37038a15e44a98955129213ec7ee8ff110820ebc3e18a93156e129433b80bd05be30ec02587cb070e31942418417079211ac25b80e5022605540ca816109c91f2e36582d70c6218bc7ec4579853a15e41728d15135e3d3c4db4579853a26b44e089b514ba368a28ac9891316260c4a38985161e0a7440c88248597021c613851505ce188c2bc82cb0cd61a5c4e089551e96249a2bcc9891316246419e8dd1107914564b3895b19b63f3c48a8b9712850b9e79b851505970b9c165895312aa2e5427d85788a2b26244a389191e1e340c59a42cb853a0b2a173c925124e3d4c48942cb91be0cdc32089c082172b6c5ef408789262c2404382cb05ce14543f981c511b61d2c3e5810b09321adc1e1800906c636d4573c43106be024424447cb96120b9c28a87cb11b73c045af8f028fe7071446d87f30f96236e17381c511b61cb47d248db8a2a2c2446d8ae712c2220c46088f9130626444a68cbd123d2b9e5af88db96f2259228ac2e71612266c4c689b1112e235448689bf0a8a162428a8c2312fa13f427c83d3169e148c29387a70f4a1fa45118a210de237044794515838a14543f987cb0a2b0b9c58489bf038a3d3462d872d12fa11f44cd89b107a6164c183898d0a8a0eec5a78cab0f4a03945118ae685972c2417381c50a2a0b2c56b8307060a3d02165c51501fa2c2417381c505fe1a2c26982cb1b3e3bfa165c99b1362235448689b9137e25f4300854d0b260f4c46d847d15be1fdc2918527101e3d94148828b059536c638087948a2b124c3e5851499fb01cc446451589260b9c5848f4105fa1452085c3050d5e21b4809868b05860b140e4810b178d1f2e17c87ca98b7263462d896a9847263461189be96f30dc45bc4c5b9336225c46a890d1252255c65e89be9847266c4d8806312f92c261738087038a1b4c69486b1161227cc6738fa49613142443686b304ae22763338c2309090b9e04381c50d9a1a1c17c80870d9a071462d82e7010e1b3436486f3070e28540e286871d0e316c3428cfd09262c2426b8469082e22745b34cfd810e1bcc36686c9050a07141da8d291b761a1c16f8c5b18ca3b0c1c38f25100a003c690885d01ce20cc065881f066e15341598d2f0ed133c654b8e1f19e1309e4c68957138a25ac61389288d1f0c1c3474cbd866e0a740c980cb05c632245958ceb06de0db456387870a460e6c4ec828f196929762a68d8c943b3ed439b85e28fe7134c182868a8e5b134c03242e794ba1b1211bc2f90d0d01a61738068818f1fdc0638ae503623712043c2370e5a262c0438a1d137a25a465e8337053a0b7c0c980cb05662b1c17e87871b6224fa043c72d131608dc0e2868b010e249c3f98bc389261f2a043c9af137a162426584d3010d1fce4b48955066e0a744c58c8901960b8c1b582b30ee22afc59e80e505ad1cb639682f9038a1a2c11b8cfd09a62f0c3f94cfd846e21e411b8b750fe613ec3968237038a1a5c7c288410fd61f0c67e8b9d0be6151427d89770b1a288457b8bfe99fb1f2c39647f3846e2c7a396c23710f208dc7d88545046e) (ReplayFast.packedGroup 6 0x4409a833119222d02041c671005e020c4098a5d17f320a40088f2b13dd297604181210ce200bc650881314ba20a44f18d8e810719c40178b9b1f3619c401781211736071c0e48082945708d400a835b191e28ac198812f1fca3dfc0414b9b968e04825bdc1cb10da1cd25a3c49b093200f469b4adf841a1b446dd81391d4521962c98df68fe7139c5bd41f58dc62d240fa47539af208e2378c9c50de224a2396c34d19091bc627d88df0cd62cb22a7c47d115e195a14bc3d70a9d04e61c186c882432fe478e8ce102722fe4432812110f623c445c8991133626542a285890c0a0a5c23e85f50bee1bec3f58b470de11bee3ee880f0cae0a2c295852913b2400445746f1877611f42c485450fd61f0c3b687a914422d6420081b9079a128c27384fd196a1adc5a686fd066a27941d98044852f04e4090899513222fe44cd86050b1233844328671005e0a5c3c4880f0df6355c49982e10522195c24c86f106d61fca378c86719221bc237dc96f052e203c3ee8789132a1bec0c884fd0696150c032891b05c6381237dc99b0a5214ac4ca89910b1218142fa88b911e221ec45786570a7e17dc23b806506e6246c17183988de3126c41a4297932a26444cd86050b1222e4478887b0fd60c443b687f70bee0a5c49982e1037e0a442fa8c951a1e08141db8ffb13d62d3437e89e5008e0a845cd429792de07cc2e1872d11e221ec5f3891a82432fe409085251361048667c8ce117f22194338802f0df6149437883f50a8a162456f8897121a2504170829102421e243ee880f0ea6148c29382970c1227642fa85f70c9e32d43d2cfff13d50a5e14882e10b12195c29f839b07320cd41b586b7174e0a5c4364121837e15142c48adf0f860c443b685f5024208ec10280cb1c791bee6708cf917f21bec29286f18a8a162456f8897121a25f452685230a4e1e9c3d28a63144608ec3788e2111e529361e98b588df7338467c8bf907ea29343c487dd101e019429281f30a8a162456f8897121a24a406582e30326148c2938d030c12276437c86fb0092041c3958a630475340e0c982e30a8a162456f85f50bee340c27e834b1c0d340e293852303260b8c0658b4d13d61be437e828b0092195c083853b1b121caa3a9c5250ea529361fa81f30b121fac52680650a4a24345f3892899f32fe409c8f0099c32fe40f44cd9832601040824bf990ca19c401786cd1f512f9e3e18c090eda21a256fc037006600d45fc486582723de409c8671005e21947718a5d902620a4581838313dd20a641481371bcd27be09a8bb913c5219609c8671005e17cc43249e389323b1a032c4d30b860192432c5ed1366204c43289e31b1e18ec6df49e3826a126c5dc8499003521961c083831b1d20a631d823314ba10dc2f24813886a18e450c8f3c88570e0421541398ce200bc09c84678da63ea209cc1391e3a04e42bd813908ce1a4440988291fda2cb442087c31c8e246c17f835f13fa25ba414c1390a4a119a409c1391e66119e4d8898d133613ec2a284670cd6237c49482ff06be25f41e983bb0b1a27f42b988130f7e1f140d885bf14461eac37883fd03a6010410b47b19de20ac2233c98d09f62cb442087c31df6391c1dd892912fa0f1617f835f89a6336209cc671005e1b446dd86d1041a1b241c18b030da208343648ad11e560e0c09c42bb8d2e1a744e240878dea1292017c0871f96021c4d68545005d029e15d86b6805f021c0538953131233844e0870b138e26ec4d689970f620b7c17b82f5124a1364026893d0efe0f14273853b093200bc4bc83d313de010c3d78adf0dbe17fc6e88d9a805f00bc1af43c5809a021c26c802f014e254c4d689971312018c4bc882909320d7e4ed83f3012211ac233835f083a01c41e248298e96013428586af1052126c783482983621aa42b989e3075e276c6bf841c8f63021c05389530e161dfc3d8886510521d2c43686af05861aa40e489e31e31219616382c50d522f9c00447b18e96404c3d8482990ca0e1c16b80f117851ec624c8cf90f623c7c272849b086a20a47928f9e8f631ec41c388e299f30b1c0e387b099c3029c043898912ce265c466888f0d2e13ec54b852310821f0c39f8e37094a0a9415184fb152e210c3f088410f8620ec34b8c5107760edc08e871b0f7217cc23f8543032606440674cdb8be625a2607c303181d2e465318a8517222812347c5bf0d1d330e5958928996f0e1465b4c5b801e004c62d4cb78da218c43634cab89ce2d9a652c00f0026004440d4a6798aa299a62dc0111065315e2e18ccc91b71b4c6734323866e0a74595884912210b9e3688ce6855b339c03f40a7810e26b42a280a6847731442fb89eb196a33ea053c0871312259c46d8087135a265c4b382a7014e25e41e984db13122334482888f13820b9c4dd823b0b26173c1dd8b5900c61e9c3f48a631442129c062814f055a0c8a173c08705ce3f2a613c58f1949175e18585d6984703e474e4b79802a2de2602c0151a952d7e04d8b5e91e716344794bf1854237d210dc58f043521a61718868824329f40904aa788c62a9a5f4c6911c75294e1778a529537027454d4b9785c6330a4fac4d313e9230e4618f8896f3397c09e4133830604ca5afc01f1bd5040e2d78102969f162c72a4643854e190a38ac5510e292c261428be895b7163c80a4ab58932))) (q (ReplayFast.packedGroup 6 0x56e6d4815a82c329f470389d882b712342598c3f02c200bc4e386731046023c049815b12ca272463b415b987e1234259815b02c200bc04780931dfa179c39489c99fd6126c481838510530b5480482dc8e53271c339882b140e1c044118a47146a35344128a6314fa09743fc4161905205843bf45eb8bd6153a0b0c15b070220a42598c3f04ba023c04989c70e0219cc412882b1046298c5038a4714fa35347f585ff120609fc647872902c228d42b583c90ff2028416e833301f63d1c088810f0b8e10642f38ef48ff323f44d9894f0a4e08ec4ec416191f226a42f789a9129a149c29185f11a6627b20adcc3f1c1e07140ad863100d71b3c3fc806a82b7383c61f8da9070a12344c38989139207144c184b3011e024c4c28f0f02c218047f58b4512060b5417b84d9009a056c64889f09c43112c7654e0f891a0e0403588291dd901ae318806a9c0f373c76f88af13d60ce41c94e05867227aa6fbc291203d37d60a08a7119a137c600780111ed12f3e0198bce9b1b20944118a8517f236344b1894f1b4626da6c6cf370a9a363427d8fdc9b6320944a68961053a1a846d84deb8b16168c4b94de78ce6198e5438a0a880f101c3314161928e05844ad4ddd8a8e34ba0f2c5bb03c9375672e8674997f19dc3908cbe9ba3079c72b4dc58c623faa6e0c3851f7d36fe17d804b03c5353e4708d4f11b936a631d8fea9b3f169449d4d9d870a3b126cdc95112462cd41758193105a2afc08080e505b9363e36d86c69b1b26dc4b48d2f12a936262a389b69aff00446ce4d7b92b223cc4ae4d7985ee0b5a6a5c9af133225ec4db858b175134de35583929a5700ac3198b430efb0e1c3be4d2992d234b44aa470f870e1c3a691cd030d9534562ce89bc925f168c2d2892e9a0718a477141e583ca160a67cc191072931c63688c7099c318a45094b3b927e25a459d8954992335ec20c4c2985c22442592c00f002600e2590c6d11dc52af62668aae945713446d44a159fce2582467c4cd145521d60f382fd10cf275c57746379d3222022f2c6370bc90da6041803b06d202441c18135027200ac36687ef065e0ccc19381ad1add1fbe09a838308ad0da601d808306d216c4368820d1b7618a472947538d9a3b8a28cc30510a91026181840886d300ec04185190ea60da4008415d82ba06523a9c49b010600ec28c8f3d00261df400d863310bd14661c08c9886d318f4379836884d309a44c344898c7a0fa42be44678532198a22bc08f01c510ee5928010881b26fc2cf897c81c71d4c199403d924624ec03489768077020c01d85b101c600f40f68cee864f146421d81eb80e230a2071c083007616c40e8403d8076038c04185b106fa00f201dc03b03d60c9c04183699dc610d431a8a18864f038c0f5808300760ca4127832709c21ada127c24f09c90ca6236846b16d5093e284886d1cea08a6114833083d73cf401dc0e31cf200ec771803b0932126c249808903d5074624c849b045d00f667c870f142a15fa01dc0e3010639e424d8329093200ec01e8fa90cfe0b62071c49303a2126c04185b101c60244049862b19de1f542be83e9011a07842d8824f1579038e23380830b62103459280e30022188409a8d79065e0ccc0d6836900e2059c21d43699ade0da2206c49b010616c4194c499045f00f401f858083d71264041840d007e21d41178f5903d5074624981d10126024404183290b6e0f943ea846908ae3cf400c8a171642377222bc1d101060ca41f2849b09321222194c1d101060ca46108ce11dc50ca624c8457010607441948ee288af07441e187ef1d2211ac22b47ef83a2126c041848989120232323c98d12fa255c4a08069125112260f68b6b15b20b5423687ee8653126c31a8499118e02320e8c1d11dc6126c04189ef093207ac2db822f007e231c31b8010845f3ad446741eb87de233c31b8fae83a33384433808309360ca424485b709323d0c0718647045e3c34196835d191e0742071c57f03d606b40718e528913020c194849b091212641f783c31e86340c3238c9109c6115a681c585119e06b407148679a06020a204c68b08120862194c86708620ca435b4d0385fa2bba67cc581120615f2677c57f08de1602670cee710d9318e6318926849f0a64127825706593246199822f893608bc24c808a852b221c46288fd13d9078e14a81e304312fe677b89ae973716fc73142798cce197c13c8298890f13ec2434acb9316249c4aa893f00d225ea243cacb1b7911462f689208833106c20c8451090d2dee1828ad696cb170c7314b47898e2c1e17e8b6488af1adc22b8e7495a72b4c59e4adf84b20742554c0f3160d29762638a2b8b861a12041c4930105278e01d803d05b1242e2a2858d1551204e4a0890b1251048609c81f4810719c40178121010628ac56f8b9b1052204c5fc89e31d4528ae0418a2b132639bc0418a2b132604846948e6c9457020c0908671005e28ac5918671005e29745a34a2b968e34a4515408382422dec69480830ce200bc648820d0da236ec09c8f62992304845bd8d2901063242650c6d10f8d32462bd8525116d2e6e771835b1be12dee0418ee316f619c4017812106b61cd400a850b10da07247f24b7b81063b8c0908b7b05f22f1c24c8cee96f719c4017835b16f63c12041c671005e04840418b9b14bb08d47c685df0c4a) (q (ReplayFast.packedGroup 6 0x26dc4b488d11126242479b8d891cb604bc14e82a5054613e427e8161127e17c465a8b4d0e0a047438e83b7094e033c66382890a4e27620b0ccef1e79055617882e505de249c4aa893f15ba33bc077412f92d2234444989090cee396c4128823105e0a8c53186df18a2128c6e783b7023a2e4a088c9b712d2234444989091e6e161c33988251056208c5318a850f5616cc2da89dd1b1224fc58687951a5e17bc1dd85f1054a3eec253870502a61c741e58043019d043e36d86e715c62cc2084c001091a3afa02cc48d000201ac4fc837f0bfe1b2436d86590c5218bc0fa87ef026a016400c8333064e0fcc0d68c910142136475f82df05ea19dc02688251056276c5318a071a9613ec4fe8e9480b304d41c1832e80030004165877e800301ac02c8109000226547198a0d1d3504264d98e33141a0e1c7928ec3001e207a000c00100b20424035854d02222834097896502c205544e3836b091a043c5068965038a222c464890108b2084c0eb893a842719cc41286a10a9a1e5415182a5105e1b7c4158a0714c60bbc2f88dcf0a4e2a4c63a41d785ea3cf40e381df1f86215c1094155941a00044e3815482c3254463b8b8882ab283402c896501220004339882b1046281c63b849b0b2d04be02c8001022228340488109091a01ac4fc837f0bfe11bc234812f12a22c3c415882d140e2afc4e3837f091a2ea478a897703a6028416e80e5062e35d2088c1090a9a01ac08881610e1613fc719838702aa34820b0cc4d1df104464fc837f1c661912087c9871c6628341c38c5a821326a44d581090e1613fc6d88b0e80b3355c246800100b2071477e806b022211641e785e712c610544e5882b140e1eac4128a630b22056c048864d0e02126c5268c5112ea165c1b5810f0ada074c0b082df05de39fc49c804b053505864e5882514c6314447e8a7d105e1b7c6e78527115e05841cc87f30726075c3eb84a5066a24e405e8ee8821f23f44e584590c9a182408782df05de39fc49c804b0e323cf22cbc6cb16ae20a220ac9cb104a298c53e882f0dbe20ac503859102b6253c17283370c9a1c0421487f886271a8439e82a5054632bc18943cf891a2e02189c6a1054a0a8c37080070e921edc5b48221062632340ed41118c9a191436583871e4a3b0c690800f164a00fc40f85971cfa206c0a0841913c60bdc26c410f905e1b7c4128a630a4e058202cc64d000201ac24689f906fe17fc802864508de11a409783cf129225fc4c989911c321644415882d140e2afc78a81d301420b740728b3d12360bec08781111266016452943cf891a0004035837f0c9a27e4802812f1dfa17fc2c889cb1056281c14b8beb1aa6191422c830b0d4e1ae426d85e7130a253c1728527139620945318d33118a221c4158a070b221c042fb8c5111f62d3415087411cb50c5e087811100b3106c02c8414825f0d6c6478aa3025e04dc4148f07035a094411c410996b626aa000cbfb091a01ac26d8001079e261c48088c9111626ec4b289b30d422f7415381091276151c17782150b4a396c412882f0bde0a941518a630be21b7c18b863d0d960dac6e78b4d0dd6279438f83b717c601b427380cf18db1adc19a883c862f085441786df0be220943ff8a630b4a17bc4ca86a105de151c72d888b1192240462686cb0bfe31b40b48c911246148c18b8dcf18fe331a18bc6a106da0c5c4ec8a110f2e27ac21f8fba98db003c3718828989b0e1c7928ec31e892f76350895105ca0a742a38e5a879f0f3c69841099d4a0e1c08443cf80d60f3c17882e505de2f741c385e7129e24e4084cadd02122d225eec2df0d9618f47e98bdd1d4a0b5c078891097bb30ec6268912879f12340008bfb00d619dc4128823158e291c1e7824f070e3a3c5c0885f17ba179c4c98c6d129e3a9449c8bed124232460788d7897bb19dc4118a4710be0e1c36585ff02d220bc36f882b17d620945638a6306da179c443899318da253c752901b0bee11dc0c88dcd17b931b647e8887109232f449c8921189b079c75e485f806e00cc25b88b8879f123433b882f0dbe20ac54a8beb104a298c0008bfb00d6116431e86cb06d63b7c79f8b81079e0424648815b0bce24e44438291191a2fb46e78c5107320cd419c89210e0a2d340c682f70dfe1be416181b1040a338c2a7804682132fec2468109038e3cf21e7c677105e1b7c76f8459104a2b1c53185e7110e23144a78c4d1b9e06e414e8c3d04864094784421183ce3b02084cadd03ce3dc47e182f51b5a042442b8210849f003c009801110bd056e01b80331bb222e2000cbfb091a01ac4fc837f0bfe18f40fa8169026a2a8c501833301c639d40d68ad9049e10f405080e501e20b7c1848001130e26ec4a889230196366a000c1f3079e0fd42dd815b079234c433b8825104620b45318ac7148e2afc25b800111e225fc4a4886912350f3e6988729170219ec412882b14c62fac3d58c6d079e34cc634433f801e0cfa6cfc3bb0b462c3403681b1017a3802677c1e119dd35fe1dd806c9a9b32446cf89ba992316842ce893c879f0f3c38bc5e712e90f3e6a9871716b2153c1e78e7697fb1ca44dd89c98b4625da394c59d0b3e25e219fc0131afd01ae035848d187e020a035cda91b8a01aa0adcb29089638845fe841280d7124c73b8dc500d636a4771406b987e056c318833f00d5) (ReplayFast.packedGroup 6 0x1ec42928358903f20045e144b990022dfc6388d4306d230cc25c881e904334f44e2481f9e22147c3bf481b86d2269a25cc5b10972327a400cd4318e2130c69f47cd8f9a123417c87cd0b62214c2618c7118651fe652a89c48fe72664275898e8f9b0be45bf85b110a618043e684cb0a321fbe24c81d103da23fa3e6c2f916fe2f0c30040b3910202cc31b422f8932126c11781e111fd1d164c6884110861f0c3f084a30a860c4c2398b9e86b326643a2897f12de37cc1ac47b1862625ac77d8aed152d1dfe4d285ed133d1df66fd84a70eab0eec4bd44d589aa041a3a4c5bf14c11c2e34c869b133d1ba67d580748bab130c7a4404180822c144e1440d8bea2802020c7c3131a0fd418980410946139c27d8b6f138901061fa8313137e10343f5898d0f521f0c48688d5112e11f437484011362010451085f50bee34cc2ea84a6808301040d881bf1aca2502374c98d0f86159c04189a709d2128a32dc0f31e2d107620e848b0922196c53689f08dcf1db43e1898d16560a744b5803b1902269a331c39d07b5196624a87550585180660a89a509d2262a205c40b00a1165e56387951ae20ae415084b793ca0d2c5a6420f8b721a1a08dc2ff01ba1344033868b040e083c16a84b7023515e66c380dd0d5e00241e084b089ff16e443a44b79f160572244caf7094d11a64cc851b1349112e2c5872114ae2b9221fc5f3134110562528c1509d226921f9c1c703be085a1eec28906da331a08ac2eb054204521e7c0ad029a27821e5c48f0922208206fc0df060a1344716811a874f1f1453187ab0fb610045af8542867f128c4c6432785fa378404142db864e03944ab896b066e0a744948083131a330c563878716fe0b8c0c989bf172e0e6c1b5829105b6079c4a0432792ae25ac14e83371a3224a45698cc2862f0d341538a511fbe00044af41878d86061a189cc2f13190b2e451866081eb004c69c40eb96921b8c6fa406b867a250a000c001091a020c07a806b184203aa099c1ad0bbd03d600080f5091a020c099829b9a061b120e2c5b916ed05867b98fe482ab0ea41f7413381ea2c8400040f580021b343648387091a000404186f30c661b345718bfb00d60cfa02cc5e7124500be31786da8003124c246800100b203d40178c210002016424680f5005e01ac075412f94c62b1c3d884a281eb0004612806b000203ac24680f500b2044424c8f25070e2c0c62d800f10ba13ec2bc8d9882231b2c6f786c881eb000461280f48213251c696891881eb1234084897f00020ed44ca806b01d626444e5882d157e20ac50385911d460e1c36585ff00b207142a28e390ad6074c1e480f5093220d416e82d501ca03c40b084d91236112c5948b3d0826252452982f51265043e50486768213000402c81090bfe01ac07583b5138e19cc412882b105e298c5f586df021e056c53e811106d6313436183871aa61d2c6908c650a4631441728c3d1a6622bc784411180020ed403580eb138e19cc4128a63021e29f40ad882d157e20ac5038ac700b204240e2811109320fcc09785ff076a12344798e3903a603d416e82d50112039407884d902aa058422584310bb62ca40d7841303622d54099894482c33df47e441559af627ec4ed82f5009904be0358b491569044603580eb10ba12641da89ab022210c4763812f0267137c446412f92c223e450a894d11c632f417d891e822304442728f7d1001044609985e2821f123400083b500d603ac4e38673105a2afc4158a0700b204242ff81c518b6260c1c38e3918c2399c0e9856b0792126416e82d501ca03c416f84d9123233644ed410980d603ac0e283b5091a1b2c24c8c4d1e4a0e1c1f9885d139620ac3d585dd18b62c947108a4d194903ae01586330ef90166000806b06fe38a44f781f480030004427848d0002016408780eb132215e41ac40eb825e01640878109000201ac0aa81610e4211643398f37091a220c4608fef17f225840888b95108220ec3e687c30a4e128c380873d0b460edc15282a3000e1ba43d1872707ba03ac25b4213870e3b0c0ebc00f13c5058665f872110ba2e541c38c91123d05560978059000212343314111891a0442097c10f000226bc39084db00d60004084810f133201644b4812f02aa18bc365836b08b226dc4d7854d1e6e209453187ff0f2a0a9415181d709f213f42a688250f2a0a8c15288231a5e234444989090b16084c0b08d8b0be2070a0b0c8250ffe05820ebc8d11126242425181618a4e0edc00386e10f6e276421f82210c2628420aac00100d62c0c1c38155172a2c3c4938c9112a9055626d806b00021234084810f133201644b4812f16060e1c36486cb0cb617fc4d789b7038a20944158d8d14c6281c64884d902aa0ebc1d384a309ce3f245e182dd05ea074c49f85991e2905564db89af0a9a352c2c58a2f082504be4db89af0a9a23444498909137a1b9c32289cb0c02164422c88251056208c41787ff140e1b7c78a82970625043e02c848d000201ac087899906b204bc0aa88410c522adc33b82ef154224ca087c00100b21234035810f025e055431486cb070e12345058841156e19cc5508a6f125d055636d8ae30d923b0c1c38df1189904be2c38de682232a14505410f8212000402c810f091a044403586290d960e1c581848902aa19dc41786df104a298c411845906d6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1b406582eb012a158c08a82b902a2364242ac5df08da178a41fc2f905860b143548331091602d2419c497092a0222418c2910b4207fa402ce750da62a323bec4e9134e127c4ab872d85f22f0a37bc0911eb91b8e69f8583810630ca16dc4e9134d00ee37182fd093e160c37b80830076215416d46f796e630ca2c1c5830dc73a144c6458386062dcc00d849f1866020c204c2870a32170c56e8ea503ce36b40c281cb0712389c14284090b0514463ee87db0f862a143be8bf71bf910ae1b48511003610ac3668cb106d2139c288801b08561b4c37186f70e5a1b3440289a7137e24a46408a630fb60bf45e68b731111201628f89a1123a147c6698b4712e11cb637b86e306d2144421586cd0da6139c0f9830716ca132c56b8de10b0e1cb428f89a112e211f41dd87e38bee1f7e2fa87d3874e128a396c9bf12fa26c418989fd08fa15142b981c10bea0e9a394c9fd12ed1bde1b489810a2210ac366851f13191b8e1b48511007e10aa227c44f086519664ce862b8a3626422f5ca9f025d0e061c18381001d10ae1b485110036139c31588b5128e23b443b89810a3a147c290851b131a25fc36286c9085629746d5870d15c62cdc2ff836b12da24644c38983130a164c5e687df0fca2fac36f85eb069630aa315cb5d0c5519064a88913179a2512315c3690a22006c619862b134e255c6d589291902298c3ed8a5d12fa139c49488db0c5b2f344df462b86d2144400d84e70a3e30cc52e894b12e2339c65489a119a624722f0c98d0937147c4c0444d846a0cc21bbc61b06ee1b02046c08d0ce5102e24d84990111022e2ce89a081130224045408d8e522722045c08d0116003a191c4f1131909460f385b51ac1093e316862b001d082e4cc898f0fe6246c4a489330d2a2cb470f872c83eb168449a41659342058628d899482830bdc64540f5870a0e1c6e8800e81d70e1c00740e7854e0cdc158832308990386424893480730eec48b401b8072125c00d403f8d9a30ca01cca7b0d9a30cc24d801b8e6a29ec366801b06b600fc37b803910e20944398403982c206ac128803901c2178201fc507007500e603781650bc1006e1ad86b306b60c141628d8506d20354366801b186500b6252898080370c1432c809680272dec265815d012e03cc1058011881612fa007c9751d5a00440078013005a006c01f80eb049e2172016c9751d5a0044009800f007e03ac42e86e301ea00e4668802d147e28ec65285af0cf220945318ac7022620c436780e702821ac463c84e713fa20ca073c6cf01ce06fc5d241138dc625d475680110026003c01f80eb10ba09047b040eb81d625d475640eb805a28fc01c8cd10b3203d433c80eb104903d601c8cd1005a0bbc51f40eb81ea03ac58140f5802600440078545000223dc07a814101ce1e54351883e81eb00e4668802d147e085441786df0ace004401c8b49178e0bdc40286e305ba0dac0168a3f19a20bbc07a803919a200b451f8b4900221b8c16e8bc706d60bdc5f6880481eb064c07a83950d9e2a7a075c1f5005a28fc4ed8825150a00040098011001e227c6cc40398022004c0078039106625d4756800111ee146c2458ea2807325d4756800111ee13a44ba8ead005a28fc3e981f3002600440078039169207d43f180eb05ca039c19b864114ee19dc40280bd105e0bec36f8de3022520fe0fa87e28fa70dac442478385ca2bca397c4e914d500b60168ea313de00b444c8ea2849f1b8c120824e83af1f743e18c80805b0044009800f13c6075c26588050022004c007848b10662d243718a290282032c016801b098e329423e87d30f060bf466881930522010c2d68b1b0e5e30245f587ab0f121f746fc83ff107e2c2c722824d04e20d2c6b641d78022004c007803f169212fa016c02d09163a8c0eb8899800222620ebc02d091627bc751402d93ba20145a486e3145205040098011001e20cc4f08ead005a1b4c2438b02805b0044009800f1066075c17e8b490dc628a40a089dd100a032c17189f11d4627cc0088013001e20cc6688b490dc628a40a0802d194927c60088013001e20cc4f089ef8a4a3ab24f0cb490dc628a40a089dd100a0b8c0098011001e00043688bd501ce23dc3f188eb066e299c41849dd85fe075e009801103ad276e33b82ef05ca03aa4bac0130022003c292851f1c7e3a8a3bac7750d1123f618182868eeb1dd434548c5931a13ec4e2465f8eaa128a1acc66106b2197a444c945093e245c43280010d9a25c44bd8fb719021a5443acaed165921964be849f153a00ec28f897090af032425248358a3e24a2414c51f12f905fe0f680b282bb0c145d78c8b02fe057240fc47d0b4233143d787a90dbe203c58586bf1bf1200636687b08f9b14a42958d5111111ec62f989a48e8b23d4000890c85532a1453186951bfa128c126814d088e2d34375871f0ad2033c1548daf0f2915a6056855688bb117421344b98522164c23e80430326150c3ee87df06221ea45f58b8f07fe15a4432448585f20a1a1acc48500e60a62143c7cd0b62350c6388b7f100212e41ac8c3310422dec263804f0e8a147c48e828712bd1d16494896b03261d1454b435989260d62239c33b1c090a1e2d887cd152e211436f88430fc220ec52d833d06e2064c2a1839708e60a1c5b18bde86b331c425c8b7f0af61f34400881f0a32) (ReplayFast.packedGroup 6 0x144602815d1e2d28be247850d10e23b4c11588550871285e4de86951ac600044d04a0f8232122c4ca4119823212cc7804a0981ba3daa08cc00102312806268868a939b134c58389cc93b7364c15c49cd94021a9c17f8a0913e2276c4d08001139a020a4edc51f0a3626fc4ed8994941328244df80011342283c4a8851b00262652507c93b12ca280434b89f10cde26aa504ca0112ca01744a883050d721a9c2698626940326f462f86cd137e27c469d89fb891a020a4f8c9ef13e23c0208cc51b1341036e16b8119022e3e2c06d819490eb13ec43a8e3693e300044d089ef02c105c60b882b08aa316dc66b8ae10d9a15424f7c2ff01e62c0441949e38bbe1b0c6b749e18b6e27761f38b4b1065276e1bf8c8a939b1334313474989861d2244ec865113a20a648181cf92e620a4266804f098616e40e7497389a20c1c6f0490389fe020a0e7c2fd03ce359459383e104aa073a45fc8651dc5227647e8ee290cb059c000849310bb3abc7c085e71e0120a617e8de08e5b1234396481386062732402c48d1785125e24b80011e761dae24683688e1b253c34c8956892f125c2f4470b8a36264a32dc5e7133d17a645d85e9136d125e2158e4903a111be73986b088571c2c4dc869f134d075e035883305fe075c554805083af132c245849705fe196a035c06b092632c4237806b0916124c419842b03ae1c3424d851f0776247406584a70f921ccc59e80e503be2e120ebc98d134e24a416d81d70c591c3621586470936147c48e806912691bc660a8dd7165911be035848b092611ba2f0cb2d0196375a237c5e102ce32c4300848708de2082243c9290de22bb459c446f9962147c243891c85a30424614891282130b8c176892a80d7124c24582d1021201ac1bf863680d720cc249848b05a204240358dbb1e4901ae249848b0c020b44084837f0e0601ac386876d08dd1c363ee88410da61082084c6cd0da21b0c30081090fba210421089f90da7229c7ee41098da21b34300836b0f860dfc03586670da63f7442286df007204244ad4039894a128c065803880d718044a589470c8225540358bb11bf91b4e34a891d16722602333c9271672262a2f4c69f134911be6a2833718220a7459588bf124d10864de8927179a25ea1d2cfa710650b4624584930d921b2c36686d10c020b4416e82d50582039417e8acb074a0fc631c863b001d0b4636486d10916179424984210d9a1804365883303be0fc431c846f05a20b5c07283a5137a249c4aa893f12f60b8c25c43a5983222ec596884118120e942f48d7485a31a0416884be87e312541f8890301f2394425f45e5906612ec6b48c99001e07b416044bb906612ec36184c59e4a0fb45b544bb898a20ca052c8330b72029450b42db85b62632215c86512d9108648f899d1356260c4b9842109d2108e5628bcc8843247c4ce8c8112990d964af895b122a32044a1427d884610820aac27d1a4e05542f241678976199c369836509661c340b38acd0986126c58b416788560d9425d866702ce16c42df848b1026256a215c3650e1a12ec333842b0bc10d9625d866706ca10ac62143658cce319c25d866702ce16f42d885bf0da61dac4c086a3100a2b3426b836510b91dae3b581670b7e01fc3698c78897712ec3b5c1670da6365c7128a0d01d518de3598a0f11b5084e792821286cb1b4c3b586b10cce059c2df8d970532236c22986650c5e0d945848c908977059c2de8667097620a44b844bb893e276c0b385b10b7e1b4c44e89dd05f22b340428c050c6e06a425d8a2893bb22744ed849f02ce16f436984d71599227636989db174222724edc6d3113a32a433381670b7e276c49a894b00d224724edc1670b7a16fc24f86d3113a32a428f8646913b199c619481393021a8c402c95b1262260c33789468ccf059c2d886d316a2020a215c6d3100a1aca202c37112bd0d9665b800e84f325ac14e895684af204c4ab41d19cf6258c351899e82cf1b4c35886b302ce1a1413c807504ae199c44e84cd080a236c0418b4b03a109e6369816700e61434229827908561f1c1b24551898e335c1f386d71d1212fa25bc5ed127103a62a88795034615c204ac09501d212dc15c4039807224624e4c96512b2207c496497586da0dbc19c8e9e90e700044394703966e2c4c381800e91ff252462385250002255a47bc8c710651da62d6876891b71ac464186b2908f036417b82c48a27000428947798b5a37e23b4cdf9108e2f7a2c0c019075a356a24ec5c301060be41638085016e27d424e43cb8b6a079c43382df05fa0f2c16e80e5138616042bf83c9049e03e46ed899a879722dc43382fd13860bec4ab82511372151c0f385b506d616042bf8a7912d63cec19b829d0e7e1cf43bc8769063a2d54661821d036226340d783ca90cf079c2da8866916f079c2da889f85ea22664eb8ea491130bec75d43e1803223fa063c5bf05c6193407e81f3093e243446a889711b63a1417e89c512fa013c3458b17069a064c44489b107a6031c3c48c2b0736148c29385fb04c61be43b183e0818f1634063488984a222da313c68b0d1216f436b40d3820a041c05480d28c4b1894313800e910b03a415a809505720a841a58d908b2f0b840df858f0a8a1fa4563856501d20ad422383b70cd6165a42ec083002630ca08acb35104a2b1c065859d0bee)) (q (ReplayFast.packedGroup 6 0x101e3bf800104ef149478841e5916616cc4ee41e383ce39642d98aef14fe0614007824f04ee078c20381e493af275c3538a670efe12dc14e83430616074438584eb037e05c2533c9d7054e000403f49d791661a9c2df8a671e22149473589d70efe27cc4814a6786860a741858a8693af275c53382e308a12a1e35380010efe294442088b303a21cfc3808a798c52009a533c8b30b7e275c22888eb178a27ce2618e8293af2e6c45949c989e20aa24b9c07f041d22b61f583ed01f210ec07b486185f603cc53f48298bda17ec14a470b90520b7c771870b127e0bbc170884f12aa0a1c1af805101be020c43086d11e22057461a4861974211a2385c4b710520b7c77185ed05de0b844278ba3050e0d7c028870b130a037e06e84d101bd1c2e2f68ee3093e020c3bf870b0da23c440ae852f13251c2e5d0870a905320a425b82ed08a120a649f82ed124d1e964208ab70cee147c4d140b98172060453540b98172060400b43a38c0e193c3d283a28de318646f4455393ae0b52256c673150e383220cc619149d0d961a68dfc862f129425189f71b25083e12c8f67153a12b4107895b13e610646a0891509b60c5c12c8965154e21bc47288ad05be0be417e8943171a0d9449680cb0f9216843b988850ae512b626d89f3083216dc3458687098e00fa255c0cb0de110664f984ff041e256c4ac83bb04b210644b589f3095627bc4e4891489573e8c20cc25912ca336c12c896513e61b346008e8e862f0c5c4b589f30a8e258c12c89651596300218bc9f3062e13fc496431793e609642a3896303e60c5c4ac8f7707cf16dc4f784c707ce154c0268418862f09644b285a1041e256c55389f3077611f425187c50f563314292891513de257212cc259122a0c5c4f985b119fd0c5e25584d3062d12ae4ac816712d2083c4ad83bb1c6e1f0c420816715ee25a455389f3090a3f7218bc91504b3059c57b8969041e256c55389f3090a2dc44a1420f84b2083c4b484ad12862a9c4f983171d0a25a44148b74841f12b417e84ad091625744f984ab041d12b65338259171a24b42568a6f13e512b643088450fca25cc0b38965095a245455389f3179a2564635848b0d9a2574297896a92e709644a18aa7062e25a2430c9f312e625a466d89650b6221824b9c315095a24544f9816712ca29044ac8c6b0d9a29e2430cd611e4112b64f982ff18de27bc727896512ba336c255c6cd1f41096625584ad13e60be442c8195009e0a1c16282c704b225cc2618b0310c216e47528e27164d25ce17c82c7058a096459f81cd09162c0a0cac2f910b225cc26880dd00a2037e08b80df177603c40ca44ab85f22c142688c6f01ba12ac2584b0385f207b45814b05960a27ca255c49109560b1416386af0392377a582c2f9091612445378b0385aa28a407dc18501f52a9e5818aa712d52c0e273800112be13ac5b38968954f2c0c553895a960713a454ec95f000225ac2498f76945f132c51749f3960600044af89f30a362a72580c2fd0ee929e65808a67891a257a4f9c08312be2c04041895f14ce25a458289f314f21b445ba4a798d12131c62449f394ce0be44b4808312be256c27886d313e63d9a533ca67010629e2533c95b0106257c4b08b0509d2059c4b285890d9a21bc47288ad181e2bc4496891503260bb41488b090f860c4462884a50946032406083b702a6299c2fb81d51b212c263c48db707312c164ac8b0912ca2dd44b486cd160a315448a895b08470eec21184a2960b2c244b289590106257c4ad8961163625742658b04963713a40314b0596122c145174b0982ce25a42f68ad112c52c164fd895f1ece2c0c3668dab18912c0e4b589fb0a3e257a580c51f12d529e63668636905325644208ab719ee259c414895f10822adc67b89670b721f0c27589fd12b6146c28f895d12d61b4464d41d194f2074257bc969057600044534af588c6099437c4ae7911a36d40388ae695e706644194ae3838e20ca569c4c70b6e214a565c6cd19b527ce4ad84f110821f0c25183bb12b2147c28d896b12ba1b444f94a0f8a06111c5074ac58bf22d3c4f64ab58c1a402a553c525153b122c4ae4a8d829a12a2154ca63055237ea53cc0011e750fde1fb84a28d8f1b343634a6f83da124226ac4d509491d6602188410f8630241888dfb094605e405e80c107620b1c3ac8db894db11f44de48fba01e23ea51dccbb154d28be4f78a3a88133a142044415893e1052505c6a714150f3e01083ce811b19c404643778d3a0dda3f7c4930fdd08be249822e88af04c422b413d81ae28ba09dc6330bb9035e7be840a8113035c044412d825a0222098c131011103de07b808881ab03540444137826e022205dc0bb011102de05b8088802f005c09d4015802a04f2535c015027503ee00a80fa94cf0bb46d344b985da12e225fc3e3099212fa530c6f707120a141d24a578a36266246fc8df123929564e6892294a7064c4934a4d931626044ad85d712311246248848f0111106631a841885770aec4558968941f2f8433b49f189ce3bca4e6c9f1141e020c4d089cd099605824e6c9f1141e020c4d089cd147f147c4df49cd939a1b3457a49cd93e2283c04189a102c231f42c389f1141e020c4d08987137a13c450b89cd12ee26ac394854507761f0c2b98841036237f459683350e62254251dc0f305fe) (q (ReplayFast.packedGroup 6 0x9642428957069a0a344208fe31bfa206a146c957008225f212cc99b010630c206dc2ff00a213443b2825902ce27140818f4d091e036c07780f1205a234a12cc87d0b923abc02884d105fe02a4248848f14de036c16a80f11d562dac1f7832914321bda054c0a909162632054c0a9093e28ba054c48b131a25f449484b31282243444b88d50152059c4e288c5163a0c4c12c828c815324a41768193131a25f4021890d112e23544df85ad08fa0c4c66287a70f5e1ea45318733062a1b7c40785f719e624440838179171e29045858df9015209b40da846318e90a36176819300861cac3a887870f4e33cc488810702f20ff466280a901da117c23c87230e4e27ac383844104da0a3212cc167138a26345318a851c8e2a5c4ab825906d2269c6fe86491bf524ae1fe87af0e6624460c982ed0209234e2478491046a11b442a88d288330be4581841891d7214c4ab446d8bbe178c236843891a707ac461c32d06fa0dec00748ad86d235aa07ac0f51d4921f617f8a008de71bcc77188650a3e2684301899e89131fa453184890ac91ca6274872890531c5c4bb46f38bfe3abc3798ee28ecb0c1406f475981e6322c5e384bf1cf11aae21f85f3147d192605e86488d2718b44be46918986124c60a4649866a0b4a2f0c6210bbd17061db85648a2b235c2c58251136114462dd8b26896f14d429986f8882f03440018416895716ec55044979342295464089508907234c42a864888eb055c05c44578c121452228cad10205106e1428f7a883322044ef80b71d2e2eb21fbc5c9046d0fce4958935126223ac48843c592e225144b688eb122d0e1e48e80cb13010a4e0068491181a08d41948e79001e3b4456c41218c5e0482081c6a711660e1c5608113109e040c1e2845084ef1dac107410382062f1424586a70226213c0818bc5052609dc73542938d4e044c42788b3070e2b042668ab882070e1c56086a70226213c14984c70206127c041877f116616f424b84ab10a62e8a149c6a705263c44089884f0206127c041877f0a5e39aa149c6a70226213c081849f01061dfc27884970bc21a9c089884f11661b441c38ac10b7a08dc5d1411388ea115c20d81030e020a4c0898e5d0d4e10644158a07201e20941fb8f1100021dfc57e89c907e62f1220dc5f900ee01e403d882887e71a9c1fb8f1100021dfc1efc51b057d044e35383f71e2200043bf84eb0bd20e1c56088b3151e2e8c23a84510a22044c28886a707ee3c44000877f09d617a45478ba308ea114418083871582012c45985c11b7e084c241841b07c612da089c301009617046df83f31922044c16b848301de0f7c20d45118d4e0fdc78880010efe11d422883871582132425bc51b1cd511d635383f71e2200043bf85210d4e0fdc78880010efe13ac22b838715fa17e4459864d05e2064c33b851d105a20bc41487e10dbe01e42a18e4b1a8d115e149858b0d4e0fdc78880010bd20d443bf84f715110fde149869107ee208c52d900d104a2a142fc85290a56115a22dc3510a022a2a20cc70b1ba90fde5ca8451070e2b0408186730cee161c72e82df05ca012c5d183f30a4a20cc735438787ee1a9c7888387109e168c339852b05261a9c1c3884f07ee1a4c788882314b6403408185a30e0220ac5038419104a2a142fc8457a02e20a21fbc6a700021dfc2f48103070e213c2d182930e022bf42758673104a20ac416851b150a281c3f08e6b0d5a403c81e835107ee0aa451c8bc487ef1a9c1c3884f0206168c339882d0fc220ac503882514c613ac14987010bf22f2c23a8521105209bc1fb848b178909be2b8826f0ad5101e1ba876487db0bdc6c243eb9afa1ab21c3c3ed07d62e8c35383870efe22cc4eb820f0a3e3c4452f8c1287db1a9c1c3877f080e39ac24b83f50526040c57e88b30986132c5e28451182a12ac5d182f90a2240f428f851d1e221b446508237096e1c2c58a8a5f0eb2282a1f5c6a7070e1dfc4598acd0da2147c7884387880e124c735411b81be046c02843598da22d7213bc8b30d4e1b4413b429382063cd20f2c2930731040e0818e6b0d4e079413b41ef94fe009c45941e5820639ac353800114cd040e53f86a703de040c3658f1082072a1c1f581ef020603e456c83590d4e0dc422b8f2282070d640f78a8707da0f240f288b30d4e21f400782dd05aa097407288ad01e60b7c2c385b10b6a114442784b700862e0c081882b105a1eac55f83ff020a344c222845b070d0d6634881ef150e0fb41e481e511661a9c1ac887d001e0b7416a825d01ca22b407982df0b0e16c42da8451109e12dc0218b83020620ac411882d0f56296c55f83ff155a04142228179070f051c414435983de03e4144cad9106507be54383ed03ca22cc353836b03de044c1c3837d1e221a4c1ac85b10b6a213c25b870b0d562e0c1448825105e2a1436f8d3711850d6654386a707da07bc089838706fa29fc0f283f511662a9c0f38359153a1b52553ca7f0afd07be1b58a7f0d4e09740f7838506f63c44349857f0d5722cc35385b50d5616c442746ab8d4e1c2c25b81e517062094411882f1c562a1452d86df11862ab435584490eca20a254ec48504b2275c5d14a8794fe2dac4194a7f8d4e22cc3148f1114fe39ac28f84930efd29fe35388b30c5209da0f2cac103ca39ac203c6a70a36101a533c51b0efd) (ReplayFast.packedGroup 6 0x33940e981b1034a24040a280db0591051619a8144834b161c04c809f0c4216cc2c28d1d11d105ce2f98908828b274455885c481b702f42c380990136158c33c8825105620b453187ab157e357c08385b311b2240406e85f311da242437a84a8818f161475582d8817f14542ce89be812b32540ea8ae508c20f6a035c82b0e41010602084f709ea1c22020c6ad06a217e4384403b808234fc01d4041891600ee05f89bf00d602540f9898d064e0b6c02089b10b12031c01d897d062611f43f140c7817e3ca2020c09500820c1c0358de0808324a404a80c70b720a3402040c780d63a0c04a4041818e02fc04a85c312fa01043ee8692818f263405f806b012a255c59f8aaf01060c4c16d84a314c61f6c34940bf80d602540b385bf017e263446280c7090e23aa063c167012a01ac06340bf82ce025403580bf018f0c1c3ba40bf812a24a405f80c712ad02fe04a85bf10a601ae035849f01b62c5a035c095131a01ac26384d30076231424389570b06121436b81c480d701ac05f87dd0f8605144c683130efa0cfa035c06b0996266c04a86e30b72146c11789a680d701ac26b40bf92fa051405f8928828b025426584ff0b0502fe4c6809509fe26c404182db0c5a059c05f83351be60eba05fc09512ae0c0c485406b854e01aa03ec69700fa0a742ac407d958e0a741a182b7150a1a5c356814f089200843e781450c4e1e5403e82eb017e23346d0407d853a040c2e78ac706860adc542869706861ab40a784490042189c3bb829d0bf635c437587090e761c7c3b08417044a13c454286971c1a1ddc14e80c50f2a04940b988cb146e01f40d24145828a2a1408185e115a217cc2d641458bc2051454283430d4e0eba2f0c145000227ec51e8001079602522d6cccf134101f603e8124828b1ddc34b829d06e2232c10e8145020616b42f086490c8e260a324c48d0eee0dc4465821d028a040c2f08649158e1a5c14e82a70616191c50a4649828a30d42df89f2868b173c0814145853a2b1c1a181450be6261c5958a54828b2a146de84490eee0dc451b8145053a0d1431383430d2e2b1c32480210e0a1c74055849f01a20b8c51285598ab21e52324c2b305c617cc52a46478a8a1e52321c5f31201189e1858343150a189c52888f48c4f16b424688ec8bd7149447845ad950a368a2bbc4f7151511e604b8e23191511b6339882514c627dc5f18d331b2104be006800e800f3ca436c89c3137e11b4003897d08f22634189812f0e96269a23cc6d918f211b2097c4e917c9001e23686d9000e31e44c64007938626fc2ce812f12d611e462c89a708da225c46a867309d22094415882317c6298c50383b7094a15a42bb866d054a047400386e10f4614844d383f5121a2354619851b0a3a20cc2f589d90b5a09bc4d845eb88be0f6a2d6c90d112e07b404b8929019210322bbc9bf138604bc4b5847918b2269c274859d18b915a62a5848385461cf223cc87308db04bc4e189571f8a1b6413c846d192e2632236c96b066e270c33b8825158e0acc062896b138619dc4128ac719762d5448688d5097a315476a412f938626fc2ce8c9313721b6462a890d11aa11bc4c68673104a298c23c84a5025e19ac66085eb12ad04be36c846f131a31544e189bf0b3a19cc4128a63094a11b423c8569025d11b6237898d019a11b223cca7b1f8904be2378a9f131a29dc2ce8675104a243444b88d508da298c2fb812f053e3644251446d94f6255a20ec6eb0e0a1cec372839f17e50f0e0df85ab05d217dc38286ff1bed0ebe6b587f90d5a27121aec9351296190c4af4293803211b20b8cadb0c360dcc5cc40a98a2e29846b74095815225041e18293136202540b885bd10fa01342de895702ce27141a684cd0d0a0b842c781bf083a0ebc6878af90fe221043b982b10cd61ab424687f884af0df40074171812a0a4c1e18eaf1e52123412b820f02e21adc56f8491046a120c2ef41718a1e21c41ae817084af0f0c03f4171845a1fb204ac9410786255c170894101520f0c4ab829302e227140b389bf01060b6c4c689b104ae0a8414f80950ea226342a2858f037e0fd4486889711aa0a441028573077a0edc23c89e50ee21e645974479876e22144f28798812b06fc486889711aa1fa45638d0f0bea17dc1db8d91019a025212bc3c30526263404180a905b6095c17f82db131a095c7a68759186505c604182db131a26c42c7890d112e23543538259037e0b841a68b2d02e221042fd82a1053e1db44ed8af885270f0c4ab829302ce11e44c688c51e9a0da424389ef186511e614981671e220a4c05485b707cf29bc6b0429387ce3abc4df80a90786255c4a08d4112520a4c1078441866e15dc42443e79d5e02a41f383c3128202a46a089bf12ae24a46198369041e0cdc373878919090f0e05483c315a602a41e1851905f2216420c43c38dc60be405484c70c4e059c00d8eaf0026122c4198517145235bc07c8a60851b020c16d40db8a3612344d340a9851a255c06d80a9192e10642c1428d81b60a9c64b864684b322b445540db81b602a42c180db04b23abc51e89c5051a139c16d836909320f0c5738f4c851b036c12c894112fa02a44cd82ff137e2634189851b0946269c3e287c906d22fac3d58773041e1de45ac88490bfe0f244ab8b6b1102126406a4259931a02a40b389c5118a)))) (q (q (ReplayFast.packedGroup 6 0x14e04c8905018e237417e848b013a026448288ed010623d402a805311d1015604c8905018e2dcc46e4053877601dc03c805500f6014c02b809d11ce1634063809f09d21f4a04ec0c711ba026427f8904813704b403a40998132238406d8677105a20bc3f086df207a171406f84e7066a1adc48440998132036c07f809d013620bc36f839906d605040a2c8f10a3614943a240ff81b619da04cc8d901b6026404d80ff01ca0426564810481ff236406388dd05ea036c04c807b00f201dc02b809b00a6015456e88e71c0620b455f8107017a0b1406d8e03105e1b7c0fe40db818e237406d89010212243407f8a7911f103fe084890d0002036c48082e511c20bc446c814511e2050404b870f141a122c30080fe828b042428d8744821317ac17888d905be031c46e8aa91065036e17288e105e2236406388dd00f601e403b805700a6015406d8145021223c20a2c5250e8a05cc06d82e511c20bc446c80c711ba01ec03c807700ae014c02a8109812e079c4e588e681b720b43f0903d01b61d14274851b0211036e41582f111b2031c46e80db0a4a1644478886111f1036e5f587ab01b6354a07fd03d104e1f7206dc5ff018e237404c809f0c0a23e40f3858515420f242dd83ff11d1019e03381c70921031e06d890505de01dc03c805500f6014c02b80c711ce036c4828599145a036c48280ff11c201dc03c805500f6014c02b80c711ce16640d2807700f2015403d805300ae031c473809901b624142cc8ce50362026c16182c905ee02f446c8ac30cf503fe03b807900aa01ec0298057018e239c06d89050b3207cc15380ff10562a546a741099a0223b207fc0db1a6a241206dc07700f2015403d805300ae031c47381f301b624240b38901021223a407f88ed010623d42748b1b097223c451788d881ff051407f8744828b146c680410981b6242407f890d0d9a00040b381090bfe1bcc0a288db143617720a2c0db121203fc48681090bfe1b1c1b586cd013a13342378c790d661a2447288e1066a0b7c14e86828213036c48480ff121a1b343a2807700f2015403d805300ae031c4738167120216540f98d53101e205418887e118be23640a288ed099a2b340848d4e828b026c04f84e90a8503fe03b807900aa01ec0298057018e239c06d890902ce240430285951aa6202c52d880f0fee0c440f9885b03a603fc47082e11a9d03fe00d8d6f11ca0dac34e86c081b7036c32140df869a171206dc07700f2015403d805300ae031c47381f3013a026c0a288e101b60b7c17688d906be23a4028859b01be23b404188f501fe37f442088450f521b7c1cb836b028240e207fc2ed11b20b7c06381f3066a0cf439888e501fe0dfc486852f11e211e40d4809681b7051447080c703e6036c2e28edf066a0cf41b588e501ff1cc46b781a903e2024c13d88c281b70514470807700f2015403d805300ae031c47387890f1a1f8407f85870b3623a442986a70136027c06d84cd0a86000430040ff8f520c4460488e100ee01e402a807b00a6015c06388e7013a026404d8ce5040606c40e982f914520b1c07280bd01fe23641af80971a3d051603b807900aa01ec0298057018e239c0f982a705c20d342e287890622163c6a740c7818e24140a281b10b4a0bbc0c2414583aa2384063890505d206fc2d28184818f015403d805700f2014c03b80c7052a05144848167044907560ea8905018e0a342428900851b015403d805700f2014c03b85e7052908962f3890083ab0bbc0ea80bd0132026c10a882d105e2afc36f810711b239040fec3350b890516063814483ab0bbc33b882f0dbe360c2e241a5866a2aec2e2414580aa01ec02b807900a601dc2f6829481b7243481e85250d2223c2063c1451212190c06d8145018e24242428642818f0514484864311c2051448480c71ac2074c0d2834d152a1e2c17085c4834b06fc04e809905c207f20c2c675149233920a2c0c703aa24140a282df05da1a2c46c84d30fde06120a2c1d5120a051448085a1013a026c112801b11ca06941cc85c506e20cd41468744834b031c04e80990f121e2c1888beb03490a3635982738d9a08be28f803a844b031c0a289010b4207cc4708d4f0ea22a541888ac70f16203c42485c51aa6239419a85ff190e1adc2be85dd10da113a0eac14512021684063809d01320bbc4e8882b17d62a540d2cd530ba2080a0a2c16701b724142d282ef018e027404c867510562a5410181d31ac1035e31085df0cc20b2c1398298818f031c06b8904818f0bbc06340d781b6031c2d885b7028a238400d81850932123406b83c715cd061647a82ed11b227bc0b9c51b11e1051617080c681b7242406380db05de241206dc5b10c85031e06d89050b6e23a42d889010b0e07cc04e809b018e23846a787510eae2a541888ac70f5a1e2c4078d5f077623b42f98909109223940a2846e818f036c48285b711d216c44808587013a026406381d304061d5c54a83110f5a1e2c4078d5f077623b40b9809d013631e40a2c6cd0732354c35f803a818f036c48285b711d216c448085870132027c063875706221eb440783ff079216142ff8d52818f036c482858719ca161c2db88e90362027404c809b013e1cc46b782f914520cd41b58185018e0f241ff87af0dbe0e4206dc58703e6027404c8d3510562a543d58d4f0406) (ReplayFast.packedGroup 6 0xec302810b17990e26106894b0c2a269400d867100f61b342f38389133d189e4ce86710c2a269403d820d129612cc0318c3312e21b346074615841a252c30a8ca1087d1856106894b0c2a25c430ecaaf098e30ca30ac6a7041a252c43f85f31342328447e803b1ad626742fd85f9077614a425187bf0f86296c4208315064e186c36045e1819603f46038841165a19ac46f420d819619c42f0897117fe298c3ed820d134a2f3403d45e18bc226945a385eb807e315a2f0c0cb094a08363e18841087e36f4173803a8243083c10681210d8917465ae838995a22c4c36283890d9117161bf8036881f103c0ad45ad890e03ea083c19305da244475081068b53308c6b74389871218e407543899f060e222bccabd099a059c2bc8af08b4f0dac16a4467812618bc23345a1838e3dc208cc11913290f8606e8301099e012c718811683c307841f040eb870a03aa2cbcff50cf62e0c2d4893a8b2b0e642c6c245056d160e0c6834c8afb133c25845639296323c4af454f9386062c4d841c98392072c17b80ef178d15064cb8fcb0a3600044d145158d52177a27bc1a502b513661a58cf889a715144c144bd830a03ea236ca210496070a029c14501f501060298040806300c4029846c883b00c4029841c8787014c1e144b78062014c4e443a380a600c41d144a98062014c25b431780a600c418b44578062014c22b427d80a600c413e448780a600c457a447780a600c456242a98062014c154447380a611ca230c03112e90456018805302291036029840c8377014c01881ba88ab00c4029859688a7014c0188884879f00c402983ce889f014c01887828897014c01887cc885f00c40298d908387014c0e144198062014c63a441780a62f3a11dc0530475104e01880530a9d0ff602988fa878f014c01886fa875f014c401439180a62f9a1a6c03100a622ba08ec03102390d0e02980311de10cfe0298868864f00c40298be8862b014c018901885b7014c018861c859700c40298614816300c402980b0856f014c2a042af80622a6a0a9c03100a6054a14ac03100a612f210dc0530062086a146c05311350a1602988ee844b014c6b6421180a632d2104c053006228ea101c0530062309a100c03100a6337a0fec03108ed07be01880531a21075601886e0834b00c43724185806227920b9c03100a627620adc03100a61c420a2c05300621be202dc03100a6016a098c03100a61c1a040c03100a60202096c0530dd504a6029870880c3014c030410980a61c1207fc05313d503ee0298b4c814b0b6407d82d4813f1a1c34484c70b9100de04f8af6806300c40948cca806709440f740318066233401888a105e20422018c0370062229445a80ff118220ac41187ab148e217c51988b10066029446640378062229401988cd01fe230401b88c91ab222c4519859d02b500de01988cd006e33dc45840378062229401988cd0cee03fc46085b50066233417288a903ce2b746df8e591fb100c601988cd0b4a00c201ac24f1d2500c601988cd02b6051401b88a5006623340b98d35006a00cc4668037114a00c409688b902e603fc4608131116216944158a95030a16cc5c788c8830b03fc4ee88c0826300dc452813102e700cc17788cc826322d40988037114a00cc4668bd7170500de09688b901fe230451988b5026200cc4668031006e22c41dd84a30f8a1eac2d183fc8263000427488bc825b12cc01988cd10be1e4c4168677116a0b7c01988cd01fe230417782e5114a22a40968ea511623a341088212825b12cc01988cd10be1f443d580a5806200dc2d18cec806700cc09488b8806703fc4608031006600dc0968cd7116205cc45080a5114a169c24588b5077624aa052c0ff11820294096c12d026105ce07f89ef118104b609686cd0a3e2352096c12d11921b440a2c17311a904c624988bc81ff04c40a28129117203fc2c6858f1162297445240ff8a8a00d4018900f0ffa0c540c280ff201e1fec3d68131028a04a445c82fd176622c409488b90262051401880370349061680787fb0f5a04a445c8131028a00c401b88a9030a297418188b1034b2a0467688b4830b04c4454900f0fea1fa40a281291172159c17c8acd030a2a0426381b1116a2884458418597420be45408084821300c401981930211055617d8aa880d7281c0354145826205140aa88d482e7124c28f88bc82ab159c28f89fb1179051636888c90d9a04b2098c8cd006a00dc225412d8be62342094c51b117a000429288d481ff080445240df85f210640598bc681b71bdc1c4828502a9031e0f3889e813f229c35189a481330e0c196822d065e04a403a8ba7026202740c0802b0002177435986230d9a027c35b84e710e2114c22a8833075619645d388331886271c5d388330ce6209453184a5017a026416282dd05ea0aba04cc0990ce6209453184a5105a1f8426c80c715fe365420940c78c822ccc1c3892312362c6c48b409f87060cbc196809d174e04c409485dd0d661b34311822d030200ac00089a30d6e26b44dd807510e2114c22a898910660eac4cb8b1b12f2026416e82d709b22bfc1048412813b08d41168131025210bc03a40918122230a04cc2dd05ae0bec157407b9342059c4d1407997a6177203bc503189d007e029801f1966012202bc053003e00c44f6405380a6051202ac6cd18ad)) (q (ReplayFast.packedGroup 6 0x45a005c49f07e60f1427d86d3108221143e18c090dbe1bb425183b90a4214741d881071226002c4fb8d3303750cc601d833106ce127c0418369090a083c481807e86cf0d5c02e435d8f8617cc24b435789261aaa1a2c33100750d062f989cc8663147c0094311824a2a940b9430792a2244c4a2894705d713a421142e983be107a156c2fd13bd058e0b182ad10410b4e4c5860113f90ab60b18d08831f063c2064259891a20820b1c2d315a200042348163055a26bc4de85890a8a09640008893173a0b7c17f82fd05f2249c4aa8c1f091618044c58667019615cc3e4877308a50b4e12c800105a6131c23442d382c6304c77142ad855a1b4412c8551050d0ab612c800119ae11a20b1c2590b7a3b8c12c85b7135e0b4c00082ad0cfe170c49f8da9014625540b1820f006e19ba0b1cda9000202840f888d317b5028e00082e90e620b1c051816306fe028454c81f101722ee2174c6a913c6094e0d481f08147000439882c702c6100c7c883670c72094c05185e285a70b4c7ad825885a70ab433f825905a6125424582e90d8618e42d482d685d3170c2db851509390b4e12c85bd137a16dc4d785c30b0e0fd416985ff0c0e182417488f712d10ba649f895505c2307c148830b066e212459d876f158e0dbc54a8787028a08146428d4885a709642e1893f12aa0b8460f82ad0cfe19f42de89bd052216dc4d78587112617dc169820f16760cdc424836f06da1dbc5638beb0f0e195c1cd819103f90b4e14885450eb2028402681d310621d443a783110fd2288c40785650ade2df432b42ad84b216f47f942778086244212cc2590da209dc3178b3084ef284c12cc00108d2000413b848b0c02262c12c842084ef26f4000889304ee26bc156860113160b4c32f85f714c617d43ed83a285a709dc4d7897b137a0004156898b0c0229b44bd85930cbe1d542fb87c50bea2fac3bc83a6855b122c143c00108d109de00080130a3627bc4cc42598fba1f0c32f425582b202e20b2c5f302c9086619a833d05a6083c1bf8a0308ea2a6202ec05d0026146c02e810b121e30ca106c0c5019a12f202ec00100761dac107810b0d4e1b5c10689fb090a017447f420d8002042c35386d7091a020c128889c821708341a2821915a230cc13b8345043208340858ad1046e0ab2114c217132108664c982178a4a146c01d80010025042e106810b186616c44fd410b88a20832083c04307ba042c083420d8be604620fac91d12be0bac1a0419b98b230dc4b541778a1a21c42838e7516f208a2048c2e90121055e17d80ef05b104a6094876682171c940ad40918b4a06fc539407b842e095410c40698a3e30d42458980802701a44d0865b002601ec4d286cd0e0501ee21f806982ce1dfc568801280c70b1416186a90662024405a815714d6005c06a4055918e1242022c60b02e5004e0098c971301006e0a2840c8027127c6198013134a006c48e803b04b2180402289350bc20bb40c98cf11296083c17c8055050e1aaa02ac2f9008a24d448e82ed093e021441f833506ae0fac71785a68037011417f8ad70be626842de8a2e802730cc01d80550026006c107867100f62474022893506e22c2c3c28a5b00c625c45698fe11339018e1dd881e80ab00ec338807b008a07d4619849f126a21fc4a5805512e2018c48e838700d227844ce40698522181422a872b0f0e1fd440685f7167a32145858adb0cae05dc1a581fc80c700ec02289ef05fe1d641ae4055893e011449a83f500d228bc48e404589fe2674183804512e20154338830700f600ec085898112e2019448e806303e621fc0cd861d1295066e30284f90b120e442fb853b078d0116338830700f6042c4c0806309f213f4022899d0b12151427381f310fe11f410686cd00761494302898f1cc617dc206891d0d6e0f1c19a87eb0eda1ea43fb8a2116b2216c0cd83cd07110116338830700f626742c485450216260403184e703e621fc2e18971077611f427e84f9041a1b3401d86050bee103435b83c702120cd43f5876d0f521fdc37f8a2116b2100442d819b079a01141c4c46d07660612183c10b0c02018a085c10b041b018c2738ce7134217cc35889a4824306640c2410b8916263c08589a10a4a200401d410b89160832031c06313020484515891d119e25c41c485b9133a0c1c085894b0baa263c292803b13422f343f286df0fba1fdc479843f0bfe269436386b306d6390a1c4c12119990c1e673812180c6260409085bf0da20bf45418c328243018c4c0843f134a122c01f410b80c62604245810b024208363688c328243042c21f803f1349042e03189810f8e10fc63c89a480c7042c48e83070d1a25c4090894b038a1f1c5d0899d00c62682090c20d134a0e2401d810b123a0c1c34689710776128c3e188410be62efc09089a08713042c48e83070d1a25c41dd820d134a359c43a430787122684368803b0b7e08344d2810b123a0c1c4b8844b12962dec619444b87762d4c6de430787122684085891d060e0d7a1c4c7b1041b042c48e81f30ce201ec03289710bee11f42cf83bb0fbd018e031898e821708344a58615134a006c107867100f60c0c43f810b038a1b3401d8389081225c21c4c193077611f45e68ad50fb2032452d85f50895042e106894b0c2a269400d820f0ce201ec181899d0c4e263c5b989710712) (q (ReplayFast.packedGroup 6 0x27433b8b0f02d6252a04ec82f0dbe325c04e813d0262252a09ec1af027a004c4d18c97013a0dac76489a103fe31b448e41ff8026268c0338935191a0cd41f6416b8026268c17782f102d624d2098c0ab0262257a0d7cc97013a17144d281250026268c04e836b035e40444af41af992e0274098c2351e56029e31c85de813b02744d28c970d96188c21f409d992e06bc053822b10e204c44a581ff133a004c4d1848b0e4220bc36f882b140e263c04e86cf134215142c581991c521b2c11885ff146a05a471c86b7066a3244214891d190a103a0d7c01313460b7c17788e31269029e098894b03fe267400989a30e4220ac503858b0d9604f42ff8e3903a606bc05382d4826307fc4ce809d0d9e268435c86a70a8a004c4d1858b0b9e066443f80ab05ca38644af882b104620bc4638ba7140e1b7c24585ff07e20cd4574898f02d210a41ec828502620a84352873c813b11bc63c809c848717ec23b423f82b229aa0ffc157192d07d63678a9082af004c4d1815703ce24d4177815703ce24d40e9823f12be004c4d181f517f6268405585ab0522252c17f882b105e090c54a86df0d9607fc1b582cd03622db464641f58026268c53a815703da08fc4af8a85134a2a5c248860082af055c4d08bfb134a17b44cf825f1a55055e00989a3047e257c055894b04d60b7c17782f103ea30fc16c8213126a2474079863d04aa055c0e38a0917b509ae11f895f05fe090c36580eb0cb6097e120846b0275095676183e90b09090e41786df10562fac00989a30156252c43f85ff0c7a18fc075800f1d4a324449a891d1aee2fb42308c84847f27e431489a106fe00ac32d42338c2201b2116c5f10bde03ea0fdc2f7154602d470041f58026268c17782e5126a3a944a5419d9186047e12a8332813b252c055895e813708cc116809d001e10b408f809a82fb17e407f41258026268c09282ef1269049616f8013134604942d1858b011625c40f1899c824b004c4d1812513021a9c30082df10fe19cc412882d14c62a143f082f1152e17ec48e895f0be617e44d0817d0d5a35ac1bf87ca82fb0d441c684a300c20eec3de8e08824b049400989a305e205ae033891c828f15143788476824b004c4d182e512950386045867281a3095419640ab853a02ac00989a306ce2094563855916a902ae18580ab080a269c1b3882506da0dac00989a3158e2d541728337105e1b7c4158a0703f6193433481d102fa03441cd8291037200ac4ce89350026268c43f86cb1b5238a42ff800f0ada074c0ed88890e8e07d420640d186ce209456380e10616064c48e811701a2263a055c01313460d9c4128ac716aa0b9414e8337056620bc36f877703f60e541c9819d05161a840a38337053a21fc121823f063605ac055812515661032121c87f0eb610320cec3370026268c1728367105e1b7c1ca829d104a2b1c159814703f6090c5aa8777063a346c0ce80ab0bce15820fdc337053a0c2c00989a305ca0d944d3819b080a07ec5ef8aad04be0e541c9816f090e1c6c1b38825158e1ddc15982091a3606440c98d0484bf0cdc14e87890f0e1db43bb82b3063a346c13581750156050c18841fb866e0a74172884d109621443b68ab70eee1b7c5aa82b30cea0c7468d839504860e4c0fd814704be05ac055881686cb0d944d0436780262c3c4d143658026268c1728677104a01f40fec219134905f6009808b13450346259895f066e004c4d182e518662c3c3e08523104a20bc1ae8ac70eee1b7c4d080d106d60db40f786cb0bfe05f41cd853d0a7e022c6e3417d92be0db400989a305ca0a7419b8b0f104a2b1c15980bd06ba268441687e114c61f04148828f071624d40fe813f1a66053c0fa89810a860bec23e89710096133c0be41fd934221fc0fe80ff0892150a068c01313460b9414e833705662d5426c8243072634b414580810ec203440558d1b06361a8411f40d182621cec0a2871b053a004c4d1887f01a20494100819d06350d764af882500fa269410c801313460b944af829d066e209456382b3105e1b7c4118a5b0eee269c0cd84050a720e4c1ca8d1b028e0abc0558d0c84330864719433186fe38cc3bf432b83262472183c28b05250bfe009867713450bf6253898085cf129c7dd80ce85a314dc5078052852702041bc4219941a03aa103ce690ddd05b63288457072605b41cd41eb822e247a0ddc2291306002c4d786cd195105fe11a8ba703d60a4a06dc0db081607b46b741658bbe2edc3324039884e2fca005c3310016179401c40a389760be427f8a9902fe35ba027c633005600f6262883280730cc40058ce1002300040b2400b80ba0cc4000801309660044027803905ce1b4460983590b7a2b34005820e80730cc402786a700722c1c01e82f9159a22cc0518d25106500f61988001002613ec01e835d108100f634a832a80730cc402780110002004c27d849f007a06ec183803915da0d920ddc2fd0d160cc4000801309f608646fe88410f86129405e8f710b42081c514849501ed00f602780110b92214c01e404f80220cc435384c703761b44340804f007a22cc6d480a2807b0cc40008013093e0c1c2f9803c809f0cc40dd86810da20044263804f0cfa1c64419400b85a2002a0ddc3310e06040a008c49f002228bc08bc1551065004617f8ad7099603cc03289f50022) (ReplayFast.packedGroup 6 0x209456387e905ca21fc0aa816b09b21b0410181da82d7074c001894b06ce208c52d8013010e00b44ce900d0a5214ac1b5840f05ba0b540f98e1482ab162c2a282e51b8636940e082a10d7e362c0ea839d15d103b600989a3005a26742c580870006252c1b3882314b614ac806852902e61d744158a07104a1ffc09986b9133e17c4260826702d501a60ed81a1000a2da2016c0870d7230cc016836b00d22474079828880d312cc043802d06e6004c4d1800312960d9c295882d157e209456382e510fe14a40b9815b0e4a049459e806919ba03b2092c09d130101a659e821101da0d241d9402d810e000c4a583671046296c295882f0dbe04cc4af85250d822ab44c785ff00d2247404e8013134621fc016898080d303cc4198ad91d6e2daa016c2e509b2064c61583990692099457982008007004c4d18003123a0bc45228003123a064c00989a305e2021c43f8a5b005a0dcc03489a50cee2094416882f150a1f8436f8e4b00c501a652d802d06d604cc4af8aa3054e158c1ad800300d20bd409286a91c01049604e80b480d30b1416b80b5030229a2016c0870a56000c48e81330d822ab4034802d134901a60c9801313460bc4043887f0cee2bac3d2882d105e0d3c3f086df07320994031ce45062900b60c9801313460bc415386a70cee20b44178abf0fc21b7c1cc839504ca121c12287630ef61ee41aa805f029a05442a18653163211fa001c02d05ee04cc4af800306b60fb40314003805a24d400989a3042a209454282a70006021a016c2a7010e004c4d1802d134a049433b8825150a000e001849f00d1000e00189a4805b0bdc099895f06b60b141f680bd0e6a139c063882514c600b2063c013018e268a001c60100061ab2099c0870d72004c4d1813305de0bc449a891d1866055417f40c78ce61c842c380c713390bfe35c883318650ace00488470dd104ce00989a3010e19dc4118a5b17be20bc36f882d0fc214ac1b8887f0266064c3c7839906720cec2438e4501f504ce04386b90026268c33b882314b630cc1b88bdf0156252c48e8097022e04cc4ce828f83da20ca099c2f70d7230cc04b85ff0ace043423c8133133d09ae1b88ace84bf050407580f3097d081e00989a305e216ac33d882f0dbe20ac5f58013134621fc5f68c8506d611845e48d76810f081c04e80131346021c48e8b95104a2a144d389a50c022a5c2f9810312be1d344d04207813a260400989a3010e24745ca882f0dbe20b455f882b140e064c17882071296269c43f825f066a00241cd8395087a098c1b58157133a162c2a28e3313423214147893505ea0b5c16a80e503a604042b880c90449097e353809d0026268c043891d172a20bc36f882d0fc22094531819305e2081c4a589a710fe09ac72589e90d6e268427385430caa0e6c1cc846105660ada036c55b00d905de17b837f108e280c05c82d6810f269c00989a3010e162c0bb4087934e097c043426b887a17e42fa89a5134200244f4408784d6027400989a3130219cc41786df1056281c4128a63010e081c4a582cd134d0b9e084842f0e3a0b9a166c0131346314443f815705ee2674166898f012e05040e9836b01d6062c1ca83931b4a11640c6819104ca014a166c157133a004c4d18c5110fe28d416682ff06d60b540e98bc903150bfe1c98da51b9e03ec0a28e1104ca062a166c18d02f60e52135c09d0026268c4c08673105e1b7c41687e1104620ac503882514c6021c07e82071296269c43f82df024a0bbc4d2893502ae26742a282cd18a2128c252879507760edc50280ad06b6045c4af898f0ad209ac2938a3503aa1c6c3dc8173019e0db40c88543072e195470442cd934e004c4d18157133a1514103894b024a269416f809d130219cc412882310fe139c27e87350dde257c4d0840d04d712242b482cc810f004c4d1809d1302081c4a589a7066a000c4d2826b05de24d40ab8ee9133a02f4390882514c6021a135c207013a000c4d283350dea09aa166c3b7023909ae04e8013134619dc1038003134a0cd44d382cd04d617d44f489a0859b209453182b39b962602135c09d1302004c4d18677104620941038003134e21fc76a83b7049a0adc07d8569023a097e2a281768007004c4d18981024a305433b882514c6128c07e81250026268c33b8825069e21fc1a885f902121c7453186a7076e097c00180cf0829097e2fc8557079e29da12ac9fd1c12011c1c78204813b02742484207934e05dc10389a5134e095464e80ab1c3a257a12ac99f040e2694055895f134e0954055895f06fe097c00989a305ca274c41786df1056281c2c8899f10fe1b2c2ff83f102d209ac336829f054210a42b6856b03a60a14160898e84d740ac411425f933e2694055895f066a097c365809907e1097e055837f12bd09564d082318c461b3c5de4207934e17b42f9899f1342188c05589f912bd07fe15081a4835f14a40b9417782ae26720b5c99f0a9a269c294899f0856183c6018cc90bb212bc78a826d074210943cb828c822b0eec2a2858b1ab211f45868825105606fc0e087ab1daa100408a82110f0104f604d85dc81c316444d0409d81c2269404e810281c3325c070809d1d7104c6287817681c3004c4d180e1057e3b24367894b0d66081c1ae40e18026268c0708ec9161e252a070c01301c2268a04ec0131346))))) (q (q (q (ReplayFast.packedGroup 6 0x61c1f84051860a02ac06d876501ba342c36680ef00a2204c24840ef81ba13441828a010eca02dc2088d85058e37fc25840db81560c1405180db06be01944e6817915e1036e05580db01461b342e840db8002029c05181630016260c28d897f16f604e42df834081ab06442c140ab8076028c4fd80aa814703544f780db01aa055c33880ef10ca000c28f80a3011503be06a81570926000c13980d50926000c600822e81b7122c06ac15702ce19c406a808b0d9a300406d8e7681ab1ae417c80d5100a30ca06ac0db02ae0574077880f0f52146405b819512fe059c499896f132a083c73b8b59079203545b585ff0ed103be0b38519032a03bc2ff86f30bbe1aa406a873117b63b6c004415d82ae02dc18181c50d9a10240ab85b903c20714366803b081630d20abc0db02c6055c242890682af055c0d385b900a205740d7848b014506be242835702c5069e5bd848505f208dc54180a30dad055e56981630016036c4bf82f910b1036e06d81a681ab13fc18280b7110203541d68581143a0d8439840db896602dc000848505f21cb428c815710ca1d2c27f87ef01b6014433e8f8b1921055e0ab89cc834f146c001419b816e25ca085c229000205fc499896f1236042c4ca820b195612e2085c1670da2042c0b1417f8002146c05341798d9a055a0b6c6cd016e18da0abc5f302c5027e17c86cd013d04e600584b3016e083c498808312da30542cd8a971082211460487a90dbe28bc48c82ed00863724083c179020d04960b381630016014405b820f091624c4041896d182a2a5c4208c090eda21244a3815d05f2076c48c80e504ed02de05b848d024904c64328100824b02dc2488125068a0dfc05b813102022e9c11a8a1e824b0d141bf8b67024a04e4463823507e23b4454c817e8273124405b4125868a2d9c080411f835a047c5fa40ef926625bc3bc8994816f03bc05b41018206058a077c3690006392411740ed89d23bb205bc163001602dc1b48359093600ea05bc16300162c7a055c51f000502761078966811700ec4e140138a7a1372001c0131346000c04e894b01da26941b38825158e029c055895f0cd621fc07080b70db2022c077810108de2602080c1b913e200c2077c0131346029c36c80030cd602744a580ed134a0d9c4128ac705ca2e9205bc0131346000c335809d12960d9c4128ac701c2298c05b8c51024903861728dc2816f193400989a3000602744a582e501da0d9c41786df014e269c058869910fe0eba058c6bd09b1029e04e894b0156257c05389a101da26941188330814f179c00989a30b3a1ae4076809d12960d9c41786df1056281c17280ab000619a443f87410e86055c4ce840d06961364214816d051a15aa04ec0a7013a2682053c0b701da07f204ec09d123a004c4d180b1126a0bbc33b882f0dbe02dc05380ed134a081c642895f066a3804063c6a91ae5027600989a3016224d405b8157133a166404e898105de19dc41786df1056281c4128a63014e000c33482f7058a0cd416640b1816e029c00989a3013a260407689a5000619ac334887f02ae3dc417a899d03620b142c5835b0e42362c1de895f03a22094415882f076e330450386cf134217dc063836b06320dbc16b82d501ca074c71c81a70162115a063c013134602dc0ab899d013a26040538721000619a407689a51ee206c417a82c506b6074466086cf134220bc36f882d0fc220ac5f5858b161a25c419a81cb0b4221fc06382f1123a045c4c7852301c20e5c32a81390a8503860c48c0b0b0203ba063c013134602dc0ab899d013a26040538721105e1b7c4158a07104a298c17a82c5066a162c0018669059a0cac1ca40b78006004c4d1809d130203b44d2819b134e1cd427380a706b60b1416f8677104a298c251882f0dbe20b43f08a7718b20a9c43f82f505ee24d448e81930192150c35e8443198e16341ca40a78026268c04e898101da269400180bd014e066c39a84e714ee12941778a63126a209406340a7817a038427380131346027407689a50006055c053891d016a0bc40c98b95105a2afc08080e5016e24d40d781db85b2145c5e340b785ea29c410181df075a02da0d7c2bd0d6a280c367895f040e2682053c0bd01c2076c04e80ed134a000c10c89a10026268c0ab899d1302272c4158a0717d61644334887f035e0bdc0a0809708f20dfc07581ad014e0742101cd9d05ae0dfc10981d10c7217720edc0131346000c0ab899d013a260407689a5043226844e5882b140e2fac05e859101c219a443f8117035f263c51a813989fa13e429d8527069a195c2fb821108ad038600989a3013a260407689a5094a298c4128157043219cc070899c81db000c45386a71ad622ec00980ed0c460fc436d813882d703fc6c0413393f235aa076c0030d4e35ac4fc88a6810f0dcc18a402d86e606ba001c0131346000c4a582e50266021c1b3882510462b1c52d852b005a2674294900d02e61d742a280ed0b9e05ac0ed829f03721c4c6e1822683b7021c00989a30006252c1b3882302d621fc4128a5b0a5600b44ce900d0a8a0b9440e81db131e162c294817314c61fa439e82a103aa0e742b2848b05560bf20edce1b050905ae001894b06ce20946b880870d7230cc00989a3005a2674001894b06ce208c52d852b201a14a40ad8a4302e620bc36f882b140e) (ReplayFast.packedGroup 6 0x37c41284eb172a2a3c08b89128177002c00083b5138211ec00e8073014e19343a68967152e21043e180bb01b625e205dc00b138211ec245800b07ea259c54b88430fc221043e1883b135a15144478989022e24942908077094637ec0c983b70192030470485430a3a1ee40b58145030a087c15181b703b21c4a00ec623003a1b2a042c00b138225a4639893e803b0e1400e86230d9603ac311883310aa1774115846508cd007600586230d960dac03983b50002172c41988c70bbe1cdc0d6848b0c0202ec07982cf010a007205dc0010d9603ac24586010b0e0dac01b80a7097e0b6400e82df149a02ec53b8673017a20bc16486df066a2a24529839480e7188c4fc813b0c46177c1da8001014e034444a81ad00e610cc64f8587106600bc3398825150a1244300806b08d1037e542800101be029a068c00b02760ed40008b11048235841d4846b0b0e0fbc06889c112ce11ec4bc8a9710821f0c06dc9fd09162622068c0d10ce6209454280da81bf3f6c52840db8002122c3008a9712b6028c4ac40d1800225ec67b882514c6122c16940bb801627044b385d71249028e2d18bd8810709bc30f406b952e3122017c00b0a81005e1bf8001005e023c03582dd1b8209ec19683330176056400b406b805e024c1bf8001033a09fc4fc402f80020dfc051808306fe2d744fc8001023e01ac0d5802f01f2040c14340b98016213a017c00b005e3b72041c0e301060342051c0a306fe0b740f389f9020602de05b89ae8147002c1bf82d705be0b740e980a313f217fc42787011baa39744158a070ada044c4d740a39a0627e2041c0e3047201bc05c406b9da20cb411f8332806f00dc2f480011dc900fe0058673138100de06d806b007e000c34a8d6b014618cc4d7803707e20e0c05b800b007e35ac0018695066a028c31989af1382188c50b859107e205a444986a31ace19a407880f9124e2664041882b105e281c36f8a3508520514149818f1bc901ae005803f00061a546b580a30c6626bc4e08623142e164401b85ff05be02840e9806b1c71036e01f80030d2a35ac0518633135e00dc1f88383065e060405bc00b0bfe270416b82dd05be4082059c13d0bbd028e01f8133006d020e00580030d2a19dc4e040658016363a014c00b0db600a2028c61f00b6202201fc03f00020aec24c813709c6303201fc03f00020aec2058a19177210d473c403f80020aec01f84350bb60ccc5a18256807f000415d8c0d081500ee25184a5019210ba00ec037003a000c01d803f0cee0b94513403f801624944a989c105c6175a01dc825105e2a1436f86d31a52091a00ec94312d22a3c04e4007800e002e00e800b02c600ec24f8051010600fc0b680de80a300ec01f89e103ad007601d803f003a0fd40eb401d803a122c01d401d8076007401f80b7130e25b42638b071ede014436687031701014600e8b1f02c500ee01d80510106310c0058163007601440418003007e19c428f816d0115014601d8051042e25fa028c051003a002c0b18001014e1b34600805d8a3639da028c4ff00b900ee00e8119014600ec0328051042e17446ab40a3845e027e246800280cb00740328c6f139a05e402e4065842e007401f80b7041e252448d89330882265201dc6cd02ad007600e8ce1016e083c01f807f0076059c0b1800b18f60074028c03f039d00760b3801d00a201940b180db16010196028805d807e066a028c01d1cca1b4402e84c319ce014202ec6d1003a399460985bf024a014601f8c6f021500760b38163001600fc05b820f0ce2251c0418601152e0a7400188410eda147c04586d100a22464171805d003a039a02ec16702c6020c33880030a3e022c02e86d1098e339c092405182ce058c041800b00a2132c62140518da2059c0b1800b016e083c34786dc807f028c01f830500a2059c1af8163013e002c04180030a3625fc5cd812480a300fc05180b300a215e40774051807e028c059806515e2020c0018051001609cc0b14051807e01445c089cc816702cc028809f0146020c0018ee3045e028c04f8083000600fc4e680510d9a06ec5d08c431636355a059c051007e1c5c4e6409f807e0c1408d403f8166122c0288101117e000c076805102023bb404f80510202028c01f80b301be1c0400581630d9a2ddc2c382ad0362204441440df8916037a080c0b3013e028c0b38ca10e92058c01d80830016126a059c051016600ec02e8c3510ca058a059c09f00a23284771809f007e0c0c366868918f2135a054c001014d027e028810100a221940018273007e028c0b383f6807f028c09880030152127c005816302ce0be401f81db0166145c052809f045d00fe17c800b02c6315c5b9803e8263014409840a980a2136c05484cd159a214c2de8753045d02a617c8051130a061c0b38eea80a3028c0ae8083000602a4028816702c6002c02e8983027232841174051815202dc10780a302ba020c00186a300a2037c0ca87030d9a058c0058f851232261c4ff88430fc22f2a0cac4e716ce180206fc083068902a617c80a302ba020c0288187015217ac0418bdb01bd02a6028815d0146020c17c818702ce02dc5b9809f03b603e405480b2830f02dc10781630c02002c19e8a97108a1b7c02e8b73173a16f4134415d82ba31e43668c9682bb122c0abc05d02c5036e261805c8157)) (q (ReplayFast.packedGroup 6 0x5402685ff0c8a1164055848b1dda047c38080af0ce62094416882f0fd2298c3f086df13aa02dc1fa806f00b2392c06189b3124617bc27485431a0e03240b540c38bce26a40618a58816f3bb465688288157047c0a080f3091612fc3618eed10521ac427380a2809b005408f80a90d9603ac02680f3091612fc7768829011a20945318cac809b005402680ab06c6122c419825b0b4102ae5718fc280b3061c178805880df1f5c2f381931245017627386af1409013636580eb08b227e40e8836b023e1c0405784b3018e013402e8ff509160f8c77686731c4220bc2388fbd0dbe12046d2888d09ce144c5f18a77027e01bc7b980ad039a06640ce405d905200642cb882f0dbe20b455f8ff512ca24ec4918043020d00662f3892117da24e200ac48b0e0602a402e863907e21b0c1608c9101f20b5c17a825303e207ec00c81ad0bc604dc0388197002a02aa02ec6cb13f203ac42a88330bba1cdc115842d00ea3dcc446400f807a007410c81030172122c10c805d01d6003c31886ca80bb02a410c898b135e162c00e801712d2224c4db80370e02193422c803f09d220ac4118fbd01b62f8c5038569054a24fc54981a2801f03ac00786cb01f202da01ec03d00ba03ac50684bb0232017410984bb042a02a208fc11f0bce046a02ec03d042607d410b805d0151085628d8d56807b084c14d821301520854361803d0206295a10bcd6919323aa400742159a46084e06a8633003a08345de837f01662a8c080420d803a30040808d2b0c66177c09d8e29085a0ca4651888d092201bc28940d581da035410a820d128a23fc76685bb146108360768167041a209453180a9195a251c24588fe83470edc29084f681ab02a428e81a3042a00744a880ed042e27444158beb129a162c43585f50bee03540c880ff031a115c29f865681ab085400e89510bee17d406a80ed042e274441786df104a298c10f86a710d602a41cc839b06d60c3419a8943056e306c276814d0d6e129443889468347035410a801d12a203b410b894d05160a44328818b0346084c20740d5842a00744a880ed042e274405480d50a3620945318cad057e251a06ac0a9042a00744a880ed042e27444158a07129a162c28d822f15d217fc05482290d460352117c0a9045e085c10a801d12a22534076886b1292030c2458946818727444158a070b16341c2748be3076e14841ed82270f3a030c206422f8a3a02a2114c215003a2544076821713a220948178794844f0f6c3cf87a303aa1c5402d421f842a00745d5421782ce03b210ac275043231a2109c5210151083e2a68e111dad03564fc894280af11f46bb86570516015c1e8852102b61bfc10780d50326111c814420f8a863914276834c80af11f432b828b063e35dc1ff83fb088e2d7c2a185210a3a13b402b420d8cee03b2105c5b30aa507b60f68552840f111432b4203803a040a0fec5a31afd079604b8281028102562c7809480831a5402040b3918e02ca00ac4db002904de26d8438800704dc00141e18a16000a09ac1350005076e270800283af137c00141cf8a12000a0e2c4350005070e21b8002837710c400141b98816000a0dbc6a7006e305a0d8c6a7006e2cb20d7c021083902560028094811319ac044417789b60b4a05dc0bb0261000600081768357008410641a78b5e292a0cec025085d066e01181c281e33cc407841959e5e022a0c7c2f7056503d62dd80f4813708d404d40bf817e022a085cd150215061e73f811e83032e1c085417991ae022a0bac837026101ee61c81328097012c2dd807a82db1394001416785ca23fc1788913022e30ea03dc1e70a2201ec7138aee82c716442b6400b801635320aec00b0a9d05660058bfc8223002c088415780163b8209ec00b1ea904e600583088267002c49e41318016223a092c00b0db1047e00589b48237002c4dd411380161b52085c00b1381040600586da81e3002c4cb40ef80162622076c00b12a5039e005892481a7002c4d640d180161732063c00b0b8d02be00589c6814f00bc00e808b00e7147c035c4930005007600583b500e6007403585410002180401b80a70c9a02ec0578a568177009444188770b162f8a057cc410a36147405189910b161c845448be3104a20b41a8834f077a0aa43f0816b1795022626e8175015d01ae247800b00d6000405383b500e6007431580370c4602244e08f5712a611ec2a286ad10821cfc14e89f90139022600080a7076a007405d806b0002029c1da801d006e295c5478c4480d70ed4039801d0c4601ac0338001014e0ed400e80730c56193401782a7093e022405dc4eb050d022601b84690a3621ec625891b0b161c841788193151220ac41687a10a4214741a8834f140e2afc3f0810901f6150c38e814502d6034c1fc826e80d7002c2a08001014e01ac28d87f281070f5c041829680d700042348e5d006e00040538a89066a01ac4638089018e0b22035ce5d0ce62094542806a803b1d3405d801d00e60ed432680d081c736940f240df935e13ac81340d180020344245860101b60bd406f88250cee1c8417881ea81bf180401b8a85152e2e444ad40db806e224c4b489af1316162c2a280a317c619cc7de83b7077a20b415282a3022e1f840c28a530f723822068c03701a225a44d78955053a162c2a282e51ba619d2068c001014e) (q (ReplayFast.packedGroup 6 0x1a64292887b043a25fc29585290036009c0b388ff0cee20944118a630ffe296c699802317be1b047bb836b06e6051406d82168047059c33b882f0dbe20b43f0882514c6149443d852b0a52193430b86bf0596008c0b94027843a14944bf801b01163ddc0138bdf109a2adc67b867701e2410416f81e2804f14942ff8045004e3982022c52b059614a430b817306e2149443d80448117149405886770116208c52d8c0306d62a8c0ed87348163006c45b8e60811714a42958617059605cc35f852510f608744bf801b008b193433b8825105a20bc53187e10dbe008e3dc85ef0be2084407d816300a611fc1ca83bb1519006e00d80070a3e00bc0228115043a03bc09280eb0045011600d80070a3e04941b880eb0139008e076809d1912039c08b813c8043039c08b802e80371a9c10e80070116173c010811502ce02bc0a180b118f619d44118a5b008a12cc33a882b17d617d441287e913aa20bc36f882314b614a429580230a5614a433a882b17d617d44118a5b17be20943f489d5105e1b7c41687e1140e253481788390bee081c00d817300b6058c3d1847d208902c60578675104a1fa44ea882f0dbe208c52d882b140e261c4d58951158e05543358e4d0162370c1d741558a8a29645638a631ae21b04806828d02aa34cc6288224828708740038021022a059c0578675104a1fa44ea882314b6049468b8cf502861814134869b0d3a03ac4b04143822a001c0108cf5043a345c0b380af0cea20943f489d5105e1b7c4d5861b0c3214ac35d86bf1ae213646d28200822b04940c38006804309c40108073000d00860108143022a011609280070a3e00240b385290b3a19cc4158beb0bea20945318a7d105e1b7c29588ff004709a405886bd069a2062010c143022a049400385ff018e061c0b38673105a1f844128ac70fd2183430585f70bea193c295804502c60094010802319d221aa0c3c51f0011058e02982110a85050e003821d18f5045600380730231031e2c38aa10015022e037808b015e19cc4118a5b000e022c7c3821d17be031c08a827512c5045610e80070116031c42e8f871056281c38085e71352058c0e9811502ce025c0c34115828619ac003808b1f0e02bc10e88250fd22754063885d096607fc2f389a90e0229642fa882f0dbe2b1c53181a1129e32e408a823b0f3e1af4294852b069a198c1cc853d094506860928a7a8287001c04580af043a20943f489d5018e21744118a5b03fe179c7ea824502ce09a44a740c79f0e208c52d8bdf015e20943f489d5105e1b7c4158a070ffe2b1c38089b303f625944d58525180609b428f86f10a5626541b58173018608dc3ae81a112a20554133408b8456087404580c7109a2adc4e740c7843a08ac04580c7104a273a063c00703a214a42958ab502e61d740928ac70eee09d47c9896304ca147c4a780098d661ac40e780088117001c77681f503a2222c4d9821312ca17bc2f88273104a208c531877714b62f7c04580c70ba603ec23982110642050c25242758c062f7c79f42738ce602342c389dc83eb07d4138c84d156e19cc0468b950016012c2ce892283eb001c7c081190a4a07d2134c5f714c62ad429585291ae234cc100422b800e147c09280ea82f705ec14982710455099614e83371aba2d52130c2a1033a40dc2b2425d89e633ea0b2c5b502c9096e2c38ae1015d095e2dd824783ce154a08fccfd023d081e1b9828b0852052410382b6841308245ef4245843a0dac11b423f991e3a9405a86a91c8108e63f48a630f2a40dc5104237828202d20ffc21d170101a603484c083470a7c0ff4197803a01ba02bc0570c1211f42fa81a3032d08c60f38240832f014c2a184ed01fe065a117cc53129908ae136815c8453225c1cc84d901f6121c0a2826102b9087e72580fa8007000c09a862480970bec02540f5801603d4057419b833e066a10ecc9701520f7c0d642178be203ea10ac51b1335084e4df837112c907ee7fb89be83ef146c74041f59b6625720e2c0dd0389023e0278015811e00520f8c1cd03bf0bbc7fe41cd85de25020e2c3c10af90066153801883870b7c05241ad891600ba052c48b0922019c0ef80a4834715143038a4e832f14840b9418d8376178a001c137118e000a09fc18302d904de0e185dc808b183402241078c6a041a08fc5dd037601d208ec4c91839041e0e285dc81f3005c4b440f789060472075c6b10d66073c73a40db887a036c66440438086382206dc21d1cea0cb2063c6991806185c2958aad02e502d61ad8c8f154602d416282c905ea1aa2061c1730f2e1a642a38a1116d200141d084af0aea163c207408b8d3214ac16586c080df01bc04540b99d4a2b742da81e70dee03e420d843b1d6203da05bc4fd10ad022e045851f015701ac01740938a3e022a029c191031a014a037c0b90432047a026c10302fe08644cc4019801e02a410a8119001f00f400780af01aa02a4026825d070a07945a28059011e1c0408f8feb0bfe0a0c13f8e8b05ba323c16f80e503a200644d9888b124626ac4b2893b0326380c0c585f1104a20b441787ff157e1b7c08281f707320e6c1b7830f067609f42ec4019823e01bc2f3801913a2221c49c8963105620bc1488beb0dbe0e6c2308656811f023c049863b07490136007803d01aa013402ccee302021c0a026c4b30152) (ReplayFast.packedGroup 6 0x8a028c00900020832011c009054e003c10e8009188202a200cc00904320062000c009043a0d6c1bf80010169006e04680f50ce50026004809300ba002400d8023043a01440b38677104a298c4c68957190224a427484a31a0e0974290882b140e2a5456384ef06860edc5aa896b131a255c0b38d07018a225c0fb851d00be045c4d8821b1281017e31088f680bb0024049800900a201740e682f11252045c10a405d80120874028898d09d219dc4128a6309460a9c011801b062601744b586a309d219dc4128a6309460edc62880a3017e20b43f08521105e1b7c4118d07112e19340fb851d18a602444d885451f7a03dc056871b0f72382c067405d843a0144004898d0cee20945318c51105e1b7c68380bd112e0d6c16282f703ee24a40c980b700b9014628f80098156006c01180d90b9e193410e86a70012225c4c680bf0ce620945318ac700a2059c13c895701c232e404a4051801208744c68023003603644b5807f01d6036c06c896b06da0dbc05f86731056281c4d885cf0c9a1a9c03881e1039e01d411e805115d2117c14681150f66017c2fe405188c60142038c071016217fc0e9815c81d7002400d8023039a0bc4078892881b7263405f8673105e1b7c6d280d912d6022c4128a63112e173c32686a7012902c644680b100e206ec09f86248013006c01180db0011014e2a2858b0cee20ac50388250fd21bc46b8805302b608040d181c10b81036e1b880d901d902c6446807103761894738816c8013006c01180d90b9e193406d80eb0012059c3908823105e296c36f80b10d3a14ac1bb808b155a04366d2810c81631c8441786df0d4e250c437858b1b4a1364058400981d6036c00d8023023a0bbc178811f05be008c00485670e42208c52d8bdf0bfe04dc03881e1039e1abc03a82c3039607247fa411f81b224b40788914823b036433b8823105e296c36f80ed0d3a2f7c295808b06ee2ab42ff8071022b07840e78075047a04360a281750b16393407d40eb81b6006c01180d901d6059c33b882510462b1c3bb8a5b021a25344b083370d3a0822086c0d900fe03b60358f7681d7006c01180eb01d903c60c781bb039e01c40b6862503063242076c06b1e0503ae31085dd03ae01c64468071023d036e10e875e80ff188412885dd00fe06ec0eb888c81b3000c06c81bb181a06e206cce75089a06e2058ce4d075d025662883ae8117064419d839480a7151444840278a5214ac013403b812a06d4586402380de006c011803b032a1c84045403b843a008c4c689b90a8e006c412882b105a20bc5318a95140e1f8436f803b0d3e13a465684ef0f2a128c25283b700a6255c699804502f2162c045c3cb1361014e29084e9054e02b432681f70a3a022c4d88053039a0bc408b892880a702f44be88970122086c02989410312064c49483010239022e056864d07960734045809183220534704839b072a1ee413181448117225c32680530326033c41981210e35014e0458542808b17c453185471ae2036201dc82d157e20945638a63043a008c4c689b9112e006c32680451362162c2f7803b03a21a8405881670e1a34cc2f880ff01221bf44a080eb067e24a402981171335014e412858b14c634cc1168ab30be217bc084882b140e20bc2a3852700a6049c309826f03160a5c25a81d917e20692058c01b043a036c0e682f1016224a206dc98d0a8e367c35089b10b1617bc4158a07112e193406d8929016225042f88a9300a601ac4cd4053905a1f84293852300b605cc02987bd0422382206dc2a7104a26344d8858b0bde20bc36f882b140e298c44b86a7016e01ac2f882b701fe266c10781ef107903663ca82a1033a129c1558eee8077008c4dc804500d600ea058c35b06023ba439a82c301b2073c32e405d854e1a9c185823706d6036a01dc825043a26344d885ef105e1b7c53188971336149c291803b00ba059c47f8d7102f617c418b853d045101764b5821d131a148c4128a630d4e0a9c00480b1039a0bc402e89288077151c2c58523104a1e544158a070ffe298c15282a301da3764137841702e617c4108803a81db0f5c14281a50442184c3da8b68816320944d8858b0bde20bc36f882b140e298c44b817b1b4a373c15b80fb041e0512022c0231372151c10e898d112e006c32680b103a20f2c0bc81cd128217c4048804512ad02464128a6318a219ac41687e110562a546998091037e018408480cb1dde29943de86ff01d901164c680451b3e0df41bd897d049e16cc3ea40ed89420952075c82b0f56209453185a3077627f4785853b205102c601189b9003608741e581cd00d60f2c4a08179104a298c4c6854713361e5405888ff1a6635c415085f1037e067477740b18a46149c412898d079605e42f7894114c6151c44b82a701da25f42d980eb12520bdc05840eb905e1b7c4128a63131a225c075896b054a0a8c2f883dd007613f420c40eb854e20bc36f882514c61a9c185804506d6373c07540ed87762c3405181fd1f76067c0de853b015a069c173405d8602017439a40eb8326165441e40db9b4a0adc1ca40b183da06e2045c5f102d501161ad823e8047147c01140278102014c3b380e2804701ac29585290a4a264c66a869900463c0c307858b0e422964412882b10461ffc5038a5b1e2a04348068bdf051a030c3ae8ff88047)))) (q (q (ReplayFast.packedGroup 6 0x19d44128ac706a62a2c01881bf004501762c586750bf6208c52d882b140e2adc0a38375089d015e0008013135e1bc40ad8a4300b61edc4db8f390a3e01a2029c9af10f2000410189ae806707cc018c0130b1619d44118a5b1056281c02385f90bf620bc36f803102de0dd4715812901c500c6009858b0a8a1bc4023814701020d443b3814b151500a600984a901f60d442bb4019806217cc01889d110562a543268019006600a2028c00100a226da019c001002a3b8c09d8633095608c42458d548053000432680d5127e307c2f389b70c6600cc41881d3048215fc06883e5070200a2018c0190062014c02b81590152040c319825b02c1015e101801880a700c400c80d50cea209403e80010206007431989650bbe02cc0148325140500c6000801901aa26f400e8d89006101464118d2f01f100c600089bd003a00c42af810f01f100c600089bd003a03e40008675104626f400e8d2f136d0066000803100323aca018c0150062027a024c107025d01160008ee2807f000412c403380020212018c0010062147c4e28033137d00de29789948063329c28f8001138a250469a8825150a13ac0d84023829e054415c40198a3e027c00ac001002a055c00080191316005458f401982ce000401180150062006433b859d104a192c54281b08047059c0098001002a042c01f882314b620944de88930062008c05482691e51008e0098d71004500c60008baa802b0054016c0a700dd00560008031128e262c022896d19ee209454281b70bf62adc43b8015003a26342fc80ff0a5600b4227403182ce01140248677104a2a1401884fb036100c600080130cee20945638a6312f61d542d18d7103fa314401b866d0a9203840d540198cee20945318ac70bf600c43368018809300044aa894509f6028a022c167000201144c5894710ee19dc00a8825156e0074542898d0bf617e4043844e808b004c00080490cee2094022801d020636243ca801700a1011633b8825158e2a14531804900ae014c2fd80450206006402e40538002004c33b882314b620945318893138a26bc806852b1a66014a02bc0130cee20945638a630092015c2fd810300be006472d405f8cee2094542866d00bb00c46f680be80af16cc4ee804e8063004c0188676808b004c0008677104a2a1470685fb14c619b414f82a1008a06742c58fe909450146000829d1e4500662a58018809f00042bd40198a9201dc00c40498002004c06a895510d6255c27d86770a56040c2fd88251056208c5428a0714b61ab429483510a4a11dc1178948808f004c30d9034808b004c3f48a63150a35c43ca85fb1c1a098201cc4f10176006a01bc013047100c64128d71002617ec2568fbd0542067481d8d8a8037006c339402b9b16092c0cd40218a720b4200fc107026e0fbc5b581b8803712dc412401580023afa009c001006d00260f28253012d00060098009032e004c004800101aa005417082e3004201ea00ac21d001202a400080d50026006c08d80af01de13a435c802b0ea21e1c3fa880d0a421474017801f032213641a5801507360a74183401f823602a428e852101a617d40988031069a17dc00f810901fe039c37f84570826011c08b8133037e081200fc4e90326032c39782eb09aa09240df801e80630a7404e89f90bfe38e40e982c107e201ba015c009043a02a400080d50026046c07784e90262298c56385f704ba13bc4fb84a302120a541db81a300de0ac419a8337013a280c6b9809901360fc42ee401b8012004c2f2802e802b03341a58cea8027004c00081670056002406a80a90d4e005410c8008802b19dc4128a6309de097453e882b140e2a5456380af09d2341c6408521195a33742518295076e2d5400a803101c2006c33483af0a3a0f0c1fe893703d618aa018ca6309d2128c1db84ef04ba29f43c8866b03461ce43da851d00710056531825d0d3e0112009c0090432087401589830b16134c00081670cee20bc36f882b140e002406a80a90d72261c00984d906961474214852105261a8c7094013843a002400080d502ce00ac33b882510562fac503882d0fc2261c05487ab10ee260c2c585f700ae05fc4bf8eed157e004c33580150bea03fc018816907e227e2018c37f0dfa115c71c81d301420b7407280f3123204e40c9810503e60122009c825130e02a443b89830b1617dc26987951c260a8429088251ae217d441786df1056281c412879101f603fc559818508ae048c71c8ae907aa0e841a68145002609b41cc402b809e00240008bfb02ce03540188633018e035405481670cee209453180510bee006c35189f9005612ec624401b8cee2094531825d0fd2006c6b88fbd05420674119405181521ca4255851b14622652018c0a90cee20945318a7d00a216742fb84e90062146c0cc85e71066264a028c0a90bca0582027c21d0002059c33b88230012035402789870d9e00743148bbd130a37744ad404f81522e0428d804f12fd008e27485f70061006e3368677104a2b1c53184ef01c235c42a4801983560ad42aa806c802b134c4f3895a8003002400085e5002a0062000c02f001200640478023001202a402e8019003a006c41288231056281c0008051015e046462486a30ad2147453184a3076e29f405185210c5615143ca82a503aa05cc137851b044d017600480a909d2) (q (ReplayFast.packedGroup 6 0x220419a8b410352071410584e71cba036201ac03506fa324204bc103009b000402681b8811b19cc41287e913aa2a14498898301c203a201cc03900be147c0464051801a014201cc039011a03f404b809d014213ac00d80511319028600a809d07da0cd427580d88073005404683e101fa025c08b81e90072147c077408d811a00f204bc0150602025a026c01500060132046c08d0205027600a83010b0e091c6f5408d800206e4033c015038e0ba2028cdeb206219ca026c235089a06345a0401f8b160282000c01f00a20004054804d02b20232026c015003e014400080a901ea023200fc04d003e0bc4038404d809a019c005801f00120004054808d97a202ca033c01f015e013600080a9013a0134033808d104a298c54280b301cd019e0338014809b027400080a9003a013453c8deb0ce62094531810301cd0136000801d1472013204ec015000202a404e80f50ce6209454280b301ed0276000809d01e502e62c5898280372f8c012801a815f000400e80e280a3080c000c01f00a2000400482ef0365000600f800100a2012e17880d0800300540288001022e012c0f38ea515ba1bdc20d858507560fba028c051003e0b7c000886703e1025e2da81e71131014600a8001003e01447fa828f012d014605c8014809f0bbc4984001803e013c000800985de014a000c01f009e073400081df003d000600f8ff5001201ac72e8000809f01440278051003e0bc408b807080a303ac0628015015e007c0288deb07c203b6178858b123d014600a8673104a20ac4118a85140e296c0288ea707d903ae057801f022e03b2000c673104a20ac41187e9150a281c52d89d5000203ac5c540ed85e220d2057c0af00d6031606280ef0b163c0a062c673104a2a140788b8b0ce620945428a63155603e2028c01f05e203b40288928815f00540e1801e81172504179892880a314ac5428347123e218c2948242803f007c080805080e7017c039804e803f007c02f851f003e00f6035804e805f185c03e401f820600bc01e81590cea209454280b3003d00be00e801f007a0144128892f0cea2094542802f03ba25aa017c51f003f007c054803d02b219d44128a851046296c531806b013e2aac045896b12ca256c4ae85fb005d022e51e803d02b219d44128a63155600f40ac85f3130e084c045401f80a21884035801f007b037c028803d015e0144082800b16ea17cc05780c5137d041600a82f504ad02b62f980ac806f17cc01b89be8203037c01e40ff802a06e40e389de817f00540f382f5041502be06f8051007a01dc02880af0cee20945428a0b0b6618841288bb50cc2228c14c40af80a2040c2d983e680a302bc02880a9017e003e06f800e81ef02a404e80bf8a360162059c4eb016502be07b8051015202bc05f8675104a2a140ee40f780a2037c00780f281cf039c02e40f3803a013204ec25f0029024600d8918811f147c02f405180a2013c047896b00a226c42c58675104a2a1419e899b112e0d1c011809106da07ba047c09d110625847e6833d0cee3794411882f01e6008c52d86df011e0e4a062c33d04d62fba04ec58b0cea208c52d882b140e20943f485fb13aa031404e40f386e202c204ec58b0cea208c52d882b140e20943f485fb13aa01444ae8539028e0d4428080ca81170cf433a8bef104620bc058850314b61b7c2fd8bdf080e16b41c94051891603cc034805100be01bc2c58673104620bc52d86df06ee14ac294809d01160432079c48b01ee39746ea88250fd22a144ea80f101e6209454280f98bf217ec4118a5b1056281c5a7831481ef122c0f98677104a2a14078858b150a17cc07887e913aa00c4079c96b01aa2fba078cecf204d03be2c589b081db1fa44ea8a8512c225ac075c04701d317e42fd8314801300540048a0881bf0a9c00a402f8126034c010401980ea01e200ac015003200ba00ac48b002900660b38018818b2a141a3852b028d01e659b83810189006600a801903590036310800d0bba01e45e081648003000406f40178002005a032c00100c9039e00081768027004c0d740e580261412071c0010e150386009817081b7004c80640d980262a2206ac0011189034e0098ab481a3000463140cf8002294a066c01301d1032e0098a8a818f00046c440c58002044205fc0011ecd02f60008b228177000408540b580022d82059c0131f0902c60098e2a815b000432540ab80023ce2053c00102ad028e00087e6814300047f4409d80023e5a04dc01305b502660008180812b004c5f940938026385a048c01315d5023e00982ae810f004c2ab408580261cf203fc001112501f600986c080f700044db40778002044a03ac001020101c6000892680df00044c5406d800226f2034c001135d017e00089c480bb00044bd405980022662029c001127d01460008968804717ec0be40198002006401180530002008c02c8023003a15142c580d50cea040c028402380020064011815f0002006401180af0cea20943f489d51046296c4158a0717563ca400a85450de214ac12c8a850bf606dc23b40238032008c4a689b11e0629d400089af150a06c4275806a8047000400c80150b1619d441287e9150a275401189c512ae06c4275809e80470004009858b0cea208c52d882b140e008c4aa85fb0a56116c0a34023807e193402e80130b16) (ReplayFast.packedGroup 5 0x122c01b800d82060014007800100ee00342d980d6801f0944002c005001e00441018005800a040a003c01b016900160048013000a19cc4128823105a20bc3f48a8514b61f8436f89d51fea002406880070326392c03180db01a626aa009c5cf192e004c0268021003614bc4bf4021801200144c68941112e26c4494808b133613c47b6812b1a6a15141de83b7019203044158153152a281c0fc85310a5a008c0b94013992e173c00280091fea3754412882b10461fa45038a5b13aa01ac00980cb049a006c01a898c802700a419140058206001405485cf0026006e2788001061619cc06c8be3104a0d441a7802514c61e446fd844700c204b43db873b012a0e7c22e40138036001400e8b1e800b040c00d8009007a001405e804b016a13ec05a8673104a2a1453180e50fd227544118a5b1056281c06c8a3d18a2093429c8537064e008403c860d1859001600d803d0ce620943f489d50b9e07cc32680310082002433988250fd227544158a070f222a145318001061613c46fd8dfd00560244049834f09460304223801300c204b400280cd010e1edc39d845f0065010601c801b001203fa01ec00100ce20ca018c0091232263401889828067109c044401b8be6040c00d80a9003a003c0b04019803a0062018c2f10061006e04f80090036122c178851b1235006e04f848b003600ae4c8852f1361006e04f86751056281c411848b104a1fa44ea8a85020600042e7849f03e60c2c019899b0bf617e42a280410a5a14c4042880702f6020c0588023021200ac0b9879b077e0f4c1374009803601d405d801b00ea01b403f8001007a019402f809d0012014c33a85330522208c4178a5b0dbe034c29a8145081a05241b5852f011a016204ec0750002006c032805f022e0272028c36b00a100f603a80a900790276297805880e702a401f40558c660152032c01706fe01cc1f8806480f3090c4d540498092011203ac01b00ea00045ae801b000e01e429280bc80f3006c03a800100d6027403c8102813b006c28f80068037000400d8097803a005a015c0df005500560528014811b050400a407399220052028cea50029013e5a0801480730bd400a401b803601ca01ac9830a6a0232014ce5d09e213d443b8931009e260c2fd80e10051006e01c80fd000201dc01a892f012e325c275801b020601444c6400d801a040a01ac0390c9a03f401a8179128206540e68825105620b45318a85152a1f8464b85f9112e03544c680cb0126008c37e87bb200e095201ac039006a025a046c351028d00d600a8001013a02342d98034811b13ac07e8e5d0036023204ec01505ee000406e8a0907da))) (q (ReplayFast.packedGroup 4 0x5640828002800b040c1288003800a19dc4128a630002000c05c801f0aba128a002c001001203b2001c0011cba00e400a4001800a011400180190001001600080970007001400180a30c9a001402f800700de00240388b951046296c001807b002617bc41786df105a1f8455f82f100fe033c006852b0a5217c4007801100a5004e1b9802e802305140b987b901f608440218cf2801f002403882f100be01fc0f9805100fa185c013400d800a000c03d80c7001201c4003806f172a20942f8805f0a52208c52d852b0a3e20ac50387ff00020c2c03480ab008e1494040805b00ae030c3b087a30076088a001c00500be001c037800900e22e544118a5b000601b4069882514c614ac294814500da01fc05b840c8007193400085cf000a00240388b95105e1b7c4118a5b05e2017c067851f0a56000c0068069001e0dac197804f03763e72007c07d15f6026a006c00500be001c037800900e22e544118a5b019e14a4295882f0dbe20ac503882514c60bc403f8047028a02dc628821e800f001401f8001003201140008007002e0014047800500e5001e04f8005003a023a002c103001e001400680a90b9e001a002c001001a001402a8102801f080c006c103001a003c2e78007001a003c0008005009204d41be832f066a02b406c400f813e) (q (ReplayFast.packedGroup 1 0x29a001c02d0003000400280bb0006001400080990b4602fc02e4005800a00040058203020600140008179125e002c0018c530b4a3ff2002c0050002) (ReplayFast.packedGroup 0 0x30002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2459143 : (runProg 6 (evenMask 217) (s2459143,get4 s2459143 0) p2459143).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1.H4 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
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
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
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
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z923 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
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
  have Z1163 := (m.sepC 23 (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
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
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1438 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1443 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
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
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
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
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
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
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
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
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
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
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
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
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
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
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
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
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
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
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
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
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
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
  intro h32 h44 h47 h48 h50 h54 h58 h59 h64 h91 h105 h114 h122 h123 h125
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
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
  have u41 := (R u105 Z2064 105)
  have u111 := (R u47 Z2382 47)
  have u112 := (R u48 Z2435 48)
  have u118 := (R u54 Z2753 54)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u121 (R u105 Z2942 105) 121)
  have u89 := (R u121 (R u105 Z2944 105) 121)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2459143 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3811,(R u1 Z5 1),(R u1 Z5 1)⟩,Z975,(R Z1825 u44 44),Z2807⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3922,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u71 Z1153 71),Z2038,Z3097⟩,⟨⟨(R Z550 u44 44),Z4007,(R Z550 u44 44),(R Z550 u44 44)⟩,Z1415,(R u48 Z2345 48),Z3372⟩,⟨⟨(R u71 Z723 71),Z4114,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1575,(R (R Z2644 u113 113) u123 123),Z3611⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3854,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,Z1019,Z1860,Z2833⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3943,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u57 Z1226 57),Z2135,(R u57 Z3123 57)⟩,⟨⟨Z590,Z4027,Z590,Z590⟩,Z1452,(R u48 (R u47 Z2386 47) 48),Z3422⟩,⟨⟨(R u1 Z804 1),Z4136,(R u1 Z804 1),(R u1 Z804 1)⟩,(R u1 Z1653 1),(R u50 Z2660 50),Z3645⟩⟩,⟨⟨⟨Z141,Z3876,Z141,Z141⟩,(R u54 (R u6 Z1067 6) 54),(R u54 (R u6 Z1915 6) 54),Z2853⟩,⟨⟨Z425,Z3967,Z425,Z425⟩,(R Z1316 u89 89),Z2251,(R (R Z3233 u59 59) u64 64)⟩,⟨⟨(R u6 Z635 6),Z4047,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1487,(R u48 Z2450 48),Z3477⟩,⟨⟨(R u50 Z863 50),Z4165,(R u50 Z863 50),(R u50 Z863 50)⟩,Z1730,Z2692,Z3708⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3902,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u7 Z1116 7),(R u7 Z1977 7),(R Z2907 u118 118)⟩,⟨⟨Z469,Z3983,Z469,Z469⟩,(R u32 Z1386 32),(R u105 Z2309 105),Z3319⟩,⟨⟨(R u70 Z674 70),Z4084,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1525,(R u50 Z2557 50),Z3524⟩,⟨Z928,Z1775,(R (R Z2750 u118 118) u125 125),Z3762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3825,(R u65 Z21 65),(R u65 Z21 65)⟩,Z986,Z1834,Z2813⟩,⟨⟨(R u71 Z308 71),Z3930,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u32 Z1168 32),(R Z2062 u112 112),(R (R Z3101 u122 122) u123 123)⟩,⟨⟨Z555,Z4011,Z555,Z555⟩,(R Z1427 u96 96),Z2363,Z3378⟩,⟨⟨Z739,Z4120,Z739,Z739⟩,(R Z1584 u96 96),(R u50 Z2648 50),Z3616⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3861,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,Z1035,(R Z1876 u5 5),Z2837⟩,⟨⟨(R u1 Z370 1),Z3947,(R u1 Z370 1),(R u1 Z370 1)⟩,Z1275,(R (R Z2143 u44 44) u58 58),(R u54 Z3166 54)⟩,⟨⟨Z609,Z4031,Z609,Z609⟩,Z1462,(R u48 (R u47 Z2390 47) 48),Z3432⟩,⟨⟨(R u65 Z821 65),Z4153,(R u65 Z821 65),(R u65 Z821 65)⟩,(R u65 Z1679 65),Z2664,Z3654⟩⟩,⟨⟨⟨Z164,Z3881,Z164,Z164⟩,(R u6 Z1074 6),(R u54 (R u6 Z1925 6) 54),Z2857⟩,⟨⟨Z434,Z3971,Z434,Z434⟩,(R (R Z1320 u89 89) u122 122),Z2258,(R (R (R Z3260 u111 111) u123 123) u125 125)⟩,⟨⟨(R u6 Z647 6),Z4053,(R u6 Z647 6),(R u6 Z647 6)⟩,(R u32 Z1492 32),(R u57 (R u50 Z2496 50) 57),Z3500⟩,⟨Z876,Z1746,(R Z2696 u114 114),Z3715⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3906,(R u70 Z274 70),(R u70 Z274 70)⟩,(R u7 Z1124 7),(R u71 Z1994 71),(R u57 Z2923 57)⟩,⟨⟨Z481,Z3991,Z481,Z481⟩,Z1390,(R u48 Z2330 48),Z3323⟩,⟨⟨Z686,Z4088,Z686,Z686⟩,(R Z1533 u96 96),Z2613,Z3563⟩,⟨(R u91 Z935 91),Z1784,(R u54 Z2755 54),Z3776⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3829,(R u65 Z26 65),(R u65 Z26 65)⟩,Z998,Z1841,Z2818⟩,⟨⟨(R u71 Z312 71),Z3934,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u32 Z1181 32),(R u121 (R u105 Z2100 105) 121),(R u57 Z3106 57)⟩,⟨⟨Z563,Z4015,Z563,Z563⟩,Z1431,(R Z2376 u112 112),Z3385⟩,⟨⟨(R u48 (R u32 Z755 32) 48),Z4126,(R u48 (R u32 Z755 32) 48),(R u48 (R u32 Z755 32) 48)⟩,(R u32 Z1608 32),Z2652,Z3620⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3865,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1043,Z1886,Z2841⟩,⟨⟨(R Z391 u41 41),Z3955,(R Z391 u41 41),(R Z391 u41 41)⟩,(R Z1291 u58 58),(R Z2169 u122 122),(R (R (R Z3205 u118 118) u122 122) u125 125)⟩,⟨⟨Z618,Z4037,Z618,Z618⟩,(R (R Z1479 u89 89) u125 125),(R u47 Z2395 47),Z3437⟩,⟨⟨Z845,Z4157,Z845,Z845⟩,Z1695,Z2678,Z3661⟩⟩,⟨⟨⟨Z190,Z3886,Z190,Z190⟩,(R u70 Z1089 70),(R u70 Z1944 70),(R u54 Z2863 54)⟩,⟨⟨Z443,Z3975,Z443,Z443⟩,(R u91 Z1356 91),Z2265,Z3295⟩,⟨⟨(R u6 Z653 6),Z4059,(R u6 Z653 6),(R u6 Z653 6)⟩,(R u32 Z1497 32),(R u57 Z2503 57),Z3509⟩,⟨(R Z897 u114 114),Z1752,(R u54 Z2703 54),Z3721⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3912,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u7 Z1130 7),(R Z2005 u111 111),Z3052⟩,⟨⟨(R u91 Z506 91),Z3995,(R u91 Z506 91),(R u91 Z506 91)⟩,(R u32 Z1394 32),Z2335,Z3333⟩,⟨⟨(R u7 Z697 7),Z4104,(R u7 Z697 7),(R u7 Z697 7)⟩,(R u32 Z1538 32),(R Z2618 u59 59),Z3569⟩,⟨Z947,Z1795,(R u54 (R u50 Z2760 50) 54),Z3783⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3835,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1002,Z1849,Z2823⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3938,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R Z1210 u96 96),(R u121 (R u105 Z2107 105) 121),(R u57 Z3116 57)⟩,⟨⟨Z578,Z4021,Z578,Z578⟩,Z1443,(R Z2381 u112 112),Z3410⟩,⟨⟨Z792,Z4130,Z792,Z792⟩,(R (R u32 Z1612 32) u64 64),Z2656,Z3632⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3870,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R Z1053 u69 69),(R Z1900 u69 69),Z2846⟩,⟨⟨(R u65 Z405 65),Z3959,(R u65 Z405 65),(R u65 Z405 65)⟩,(R Z1295 u58 58),(R u105 Z2198 105),Z3211⟩,⟨⟨(R Z627 u69 69),Z4043,(R Z627 u69 69),(R Z627 u69 69)⟩,(R u32 Z1483 32),(R u47 Z2401 47),Z3445⟩,⟨⟨(R u50 Z854 50),Z4161,(R u50 Z854 50),(R u50 Z854 50)⟩,Z1704,Z2682,Z3689⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3898,(R u6 Z258 6),(R u6 Z258 6)⟩,(R u70 Z1100 70),Z1958,Z2890⟩,⟨⟨Z459,Z3979,Z459,Z459⟩,(R (R u91 (R Z1372 u89 89) 91) u123 123),(R Z2272 u112 112),(R (R Z3315 u96 96) u112 112)⟩,⟨⟨(R u70 Z667 70),Z4078,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1513,(R u54 (R u50 Z2548 50) 54),Z3515⟩,⟨Z911,Z1763,Z2726,Z3758⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3918,(R u7 Z286 7),(R u7 Z286 7)⟩,(R u71 Z1146 71),(R u48 Z2022 48),(R (R (R Z3076 u44 44) u58 58) u59 59)⟩,⟨⟨(R u91 Z519 91),Z4003,(R u91 Z519 91),(R u91 Z519 91)⟩,(R u91 Z1405 91),(R u48 Z2340 48),Z3341⟩,⟨⟨(R u47 (R u7 Z704 7) 47),Z4110,(R u47 (R u7 Z704 7) 47),(R u47 (R u7 Z704 7) 47)⟩,(R Z1560 u27 27),Z2627,Z3593⟩,⟨Z963,Z1806,(R u54 (R u50 Z2770 50) 54),Z3789⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3817,(R u1 Z15 1),(R u1 Z15 1)⟩,Z976,Z1828,Z2808⟩,⟨⟨(R u71 Z301 71),Z3927,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u71 Z1155 71),Z2043,Z3098⟩,⟨⟨(R Z551 u44 44),Z4008,(R Z551 u44 44),(R Z551 u44 44)⟩,Z1416,Z2346,Z3373⟩,⟨⟨(R u71 Z726 71),Z4117,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1576,(R Z2645 u123 123),Z3613⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3858,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R Z1025 u5 5),Z1866,Z2834⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3944,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u57 Z1234 57),(R (R (R Z2138 u41 41) u44 44) u58 58),(R u57 Z3124 57)⟩,⟨⟨(R Z601 u5 5),Z4028,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1453,(R u48 (R u47 Z2387 47) 48),Z3424⟩,⟨⟨(R u1 Z806 1),Z4137,(R u1 Z806 1),(R u1 Z806 1)⟩,(R Z1661 u41 41),(R u50 Z2661 50),Z3651⟩⟩,⟨⟨⟨Z161,Z3878,Z161,Z161⟩,(R u6 Z1069 6),(R u6 Z1918 6),Z2854⟩,⟨⟨Z428,Z3968,Z428,Z428⟩,(R (R Z1317 u89 89) u122 122),Z2252,Z3246⟩,⟨⟨(R u6 Z638 6),Z4049,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1488,(R (R u48 (R Z2461 u44 44) 48) u64 64),Z3479⟩,⟨⟨Z866,Z4166,Z866,Z866⟩,(R Z1743 u114 114),Z2693,Z3710⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3903,(R u70 Z271 70),(R u70 Z271 70)⟩,(R u7 Z1118 7),(R u47 (R u7 Z1978 7) 47),(R Z2908 u118 118)⟩,⟨⟨Z472,Z3984,Z472,Z472⟩,(R u32 Z1387 32),(R u105 Z2320 105),Z3320⟩,⟨⟨(R u70 Z676 70),Z4085,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1526,(R u54 (R u50 Z2560 50) 54),Z3545⟩,⟨(R u91 Z929 91),Z1777,(R (R (R Z2751 u113 113) u118 118) u125 125),Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3826,(R u65 Z22 65),(R u65 Z22 65)⟩,Z987,Z1835,Z2814⟩,⟨⟨(R u71 Z309 71),Z3931,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u32 Z1172 32),(R u121 (R u105 Z2093 105) 121),(R (R Z3102 u122 122) u123 123)⟩,⟨⟨Z557,Z4012,Z557,Z557⟩,Z1428,Z2365,Z3380⟩,⟨⟨(R u48 Z746 48),Z4121,(R u48 Z746 48),(R u48 Z746 48)⟩,(R u32 Z1595 32),(R u50 Z2649 50),Z3617⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3862,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,Z1037,Z1880,Z2838⟩,⟨⟨(R u1 Z373 1),Z3948,(R u1 Z373 1),(R u1 Z373 1)⟩,Z1277,(R u105 Z2150 105),(R u54 Z3178 54)⟩,⟨⟨Z610,Z4032,Z610,Z610⟩,Z1468,(R u48 (R u47 Z2392 47) 48),Z3433⟩,⟨⟨(R u65 Z824 65),Z4154,(R u65 Z824 65),(R u65 Z824 65)⟩,(R u105 (R u65 Z1681 65) 105),Z2665,Z3656⟩⟩,⟨⟨⟨Z187,Z3882,Z187,Z187⟩,(R u54 (R u6 Z1076 6) 54),(R u70 Z1935 70),Z2858⟩,⟨⟨Z437,Z3972,Z437,Z437⟩,(R Z1321 u122 122),Z2259,(R (R (R Z3263 u111 111) u123 123) u125 125)⟩,⟨⟨(R u6 Z648 6),Z4054,(R u6 Z648 6),(R u6 Z648 6)⟩,(R u32 Z1493 32),(R u57 (R u50 Z2497 50) 57),Z3501⟩,⟨Z882,Z1748,(R Z2697 u114 114),Z3716⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3907,(R u70 Z275 70),(R u70 Z275 70)⟩,(R u7 Z1126 7),(R u71 Z1997 71),(R u57 Z2925 57)⟩,⟨⟨(R Z495 u27 27),Z3992,(R Z495 u27 27),(R Z495 u27 27)⟩,Z1391,(R u48 Z2332 48),Z3327⟩,⟨⟨(R u7 Z688 7),Z4089,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1534,(R Z2615 u59 59),Z3564⟩,⟨Z937,Z1786,(R u54 Z2756 54),Z3778⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3830,(R u65 Z27 65),(R u65 Z27 65)⟩,Z999,Z1846,Z2819⟩,⟨⟨(R u71 Z313 71),Z3935,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1186,(R u121 (R u105 Z2102 105) 121),(R u57 Z3110 57)⟩,⟨⟨Z574,Z4016,Z574,Z574⟩,Z1433,(R Z2377 u112 112),Z3386⟩,⟨⟨(R u48 (R u32 Z758 32) 48),Z4127,(R u48 (R u32 Z758 32) 48),(R u48 (R u32 Z758 32) 48)⟩,(R (R u32 Z1609 32) u64 64),Z2653,Z3623⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3866,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1045,Z1890,Z2843⟩,⟨⟨(R u65 Z396 65),Z3956,(R u65 Z396 65),(R u65 Z396 65)⟩,(R Z1292 u58 58),Z2170,(R (R (R Z3206 u118 118) u122 122) u125 125)⟩,⟨⟨Z619,Z4038,Z619,Z619⟩,(R (R Z1480 u89 89) u125 125),(R u47 Z2396 47),Z3439⟩,⟨⟨Z847,Z4158,Z847,Z847⟩,(R u50 Z1696 50),Z2679,Z3663⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3895,(R u6 Z255 6),(R u6 Z255 6)⟩,(R u70 Z1091 70),(R u70 Z1946 70),Z2869⟩,⟨⟨Z446,Z3976,Z446,Z446⟩,(R u91 Z1365 91),Z2269,Z3301⟩,⟨⟨Z656,Z4060,Z656,Z656⟩,Z1500,(R u57 Z2505 57),Z3510⟩,⟨Z898,Z1754,(R u54 Z2704 54),Z3722⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3915,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u71 Z1139 71),Z2011,(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨(R u91 Z510 91),Z3996,(R u91 Z510 91),(R u91 Z510 91)⟩,Z1395,Z2336,Z3335⟩,⟨⟨(R u7 Z700 7),Z4107,(R u7 Z700 7),(R u7 Z700 7)⟩,(R u32 Z1543 32),(R Z2619 u59 59),Z3570⟩,⟨Z951,Z1798,(R u54 (R u50 Z2764 50) 54),Z3784⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3837,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1003,Z1850,Z2824⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3940,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R Z1213 u96 96),(R u121 (R u105 Z2109 105) 121),(R u57 Z3117 57)⟩,⟨⟨Z579,Z4022,Z579,Z579⟩,Z1449,(R u48 (R u47 Z2383 47) 48),Z3412⟩,⟨⟨(R u1 Z795 1),Z4131,(R u1 Z795 1),(R u1 Z795 1)⟩,(R (R u32 Z1613 32) u64 64),Z2657,Z3635⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3873,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R Z1054 u69 69),(R Z1901 u69 69),Z2847⟩,⟨⟨(R u105 (R u65 Z412 65) 105),Z3960,(R u105 (R u65 Z412 65) 105),(R u105 (R u65 Z412 65) 105)⟩,Z1306,(R u105 Z2200 105),(R u47 Z3225 47)⟩,⟨⟨(R Z628 u69 69),Z4044,(R Z628 u69 69),(R Z628 u69 69)⟩,(R u32 Z1484 32),(R u48 (R u47 Z2437 47) 48),Z3446⟩,⟨⟨Z856,Z4162,Z856,Z856⟩,(R u50 Z1707 50),Z2683,Z3690⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3899,(R u6 Z259 6),(R u6 Z259 6)⟩,(R Z1105 u118 118),(R u47 (R u7 Z1967 7) 47),Z2893⟩,⟨⟨Z460,Z3980,Z460,Z460⟩,(R (R u91 Z1373 91) u123 123),Z2276,(R (R Z3316 u96 96) u112 112)⟩,⟨⟨(R u70 Z668 70),Z4079,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1514,(R u50 Z2551 50),Z3517⟩,⟨(R Z919 u27 27),Z1768,Z2742,Z3759⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3919,(R u7 Z287 7),(R u7 Z287 7)⟩,(R u71 Z1148 71),(R u48 Z2025 48),(R (R (R Z3077 u44 44) u59 59) u64 64)⟩,⟨⟨Z522,Z4004,Z522,Z522⟩,(R u91 Z1409 91),(R u48 Z2341 48),Z3351⟩,⟨⟨(R u47 (R u7 Z706 7) 47),Z4111,(R u47 (R u7 Z706 7) 47),(R u47 (R u7 Z706 7) 47)⟩,(R u91 Z1571 91),Z2630,Z3598⟩,⟨Z964,(R Z1820 u44 44),(R u54 (R u50 Z2771 50) 54),Z3791⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3823,(R u1 Z17 1),(R u1 Z17 1)⟩,Z977,Z1830,Z2811⟩,⟨⟨(R u71 Z302 71),Z3928,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u71 Z1156 71),(R Z2059 u112 112),(R (R Z3099 u122 122) u123 123)⟩,⟨⟨(R Z552 u44 44),Z4009,(R Z552 u44 44),(R Z552 u44 44)⟩,Z1417,Z2348,Z3375⟩,⟨⟨(R u71 Z729 71),Z4118,(R u71 Z729 71),(R u71 Z729 71)⟩,(R u91 Z1578 91),(R (R Z2646 u113 113) u123 123),Z3614⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3859,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R Z1027 u5 5),(R Z1874 u5 5),Z2835⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3945,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u57 Z1235 57),(R (R (R Z2140 u41 41) u44 44) u58 58),Z3129⟩,⟨⟨(R Z602 u5 5),Z4029,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1456,(R u48 (R u47 Z2388 47) 48),Z3425⟩,⟨⟨(R u1 Z811 1),Z4138,(R u1 Z811 1),(R u1 Z811 1)⟩,(R u65 Z1670 65),(R u50 Z2662 50),Z3652⟩⟩,⟨⟨⟨Z162,Z3879,Z162,Z162⟩,(R u6 Z1071 6),(R u54 (R u6 Z1921 6) 54),Z2855⟩,⟨⟨Z431,Z3969,Z431,Z431⟩,(R (R Z1318 u89 89) u122 122),Z2253,(R (R (R Z3258 u111 111) u123 123) u125 125)⟩,⟨⟨(R u6 Z642 6),Z4051,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1490,(R u57 (R u50 Z2490 50) 57),Z3491⟩,⟨⟨Z872,Z4167,Z872,Z872⟩,(R Z1744 u114 114),(R Z2694 u114 114),Z3712⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3904,(R u70 Z272 70),(R u70 Z272 70)⟩,(R u7 Z1120 7),(R u71 Z1988 71),(R Z2909 u118 118)⟩,⟨⟨Z474,Z3987,Z474,Z474⟩,(R u32 Z1388 32),(R (R Z2326 u111 111) u125 125),Z3321⟩,⟨⟨(R u70 Z677 70),Z4086,(R u70 Z677 70),(R u70 Z677 70)⟩,(R Z1528 u96 96),(R (R u50 Z2565 50) u58 58),Z3548⟩,⟨Z931,Z1778,(R (R Z2752 u113 113) u125 125),Z3764⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3827,(R u65 Z23 65),(R u65 Z23 65)⟩,Z992,Z1837,Z2815⟩,⟨⟨(R u71 Z310 71),Z3932,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u32 Z1174 32),(R u121 (R u105 Z2096 105) 121),(R Z3103 u123 123)⟩,⟨⟨Z560,Z4013,Z560,Z560⟩,Z1429,Z2372,Z3382⟩,⟨⟨(R u48 (R u32 Z749 32) 48),Z4122,(R u48 (R u32 Z749 32) 48),(R u48 (R u32 Z749 32) 48)⟩,(R u32 Z1599 32),(R u50 Z2650 50),Z3618⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3863,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,Z1039,Z1881,Z2839⟩,⟨⟨(R u1 Z376 1),Z3951,(R u1 Z376 1),(R u1 Z376 1)⟩,Z1283,(R u105 Z2152 105),(R (R Z3181 u58 58) u64 64)⟩,⟨⟨Z612,Z4034,Z612,Z612⟩,(R (R Z1476 u89 89) u125 125),(R u47 Z2393 47),Z3434⟩,⟨⟨(R u65 Z830 65),Z4155,(R u65 Z830 65),(R u65 Z830 65)⟩,(R u105 (R u65 Z1684 65) 105),Z2666,Z3658⟩⟩,⟨⟨⟨Z188,Z3883,Z188,Z188⟩,(R u54 (R u6 Z1077 6) 54),(R u70 Z1938 70),Z2859⟩,⟨⟨Z440,Z3973,Z440,Z440⟩,(R u91 Z1353 91),Z2263,Z3291⟩,⟨⟨(R u6 Z650 6),Z4057,(R u6 Z650 6),(R u6 Z650 6)⟩,(R u32 Z1494 32),(R u57 Z2499 57),Z3505⟩,⟨(R Z894 u114 114),Z1749,(R Z2699 u114 114),Z3718⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3908,(R u70 Z276 70),(R u70 Z276 70)⟩,(R u7 Z1127 7),(R u71 Z2000 71),(R u57 Z2927 57)⟩,⟨⟨(R Z500 u27 27),Z3993,(R Z500 u27 27),(R Z500 u27 27)⟩,(R u32 Z1392 32),(R u48 Z2333 48),Z3328⟩,⟨⟨(R u7 Z694 7),Z4102,(R u7 Z694 7),(R u7 Z694 7)⟩,(R u32 Z1536 32),(R Z2616 u59 59),Z3566⟩,⟨(R u91 Z939 91),Z1789,(R u54 (R u50 Z2758 50) 54),Z3780⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3831,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1000,Z1847,Z2820⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3936,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,Z1196,(R u121 (R u105 Z2104 105) 121),(R u57 Z3111 57)⟩,⟨⟨Z575,Z4018,Z575,Z575⟩,Z1438,(R Z2378 u112 112),Z3388⟩,⟨⟨(R (R Z789 u96 96) u112 112),Z4128,(R (R Z789 u96 96) u112 112),(R (R Z789 u96 96) u112 112)⟩,(R (R u32 Z1610 32) u64 64),Z2654,Z3625⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3867,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1048,Z1892,Z2844⟩,⟨⟨(R u65 Z399 65),Z3957,(R u65 Z399 65),(R u65 Z399 65)⟩,(R Z1293 u58 58),(R u47 Z2188 47),(R (R Z3207 u122 122) u125 125)⟩,⟨⟨Z622,Z4039,Z622,Z622⟩,Z1481,(R u47 Z2398 47),Z3441⟩,⟨⟨(R u50 Z849 50),Z4159,(R u50 Z849 50),(R u50 Z849 50)⟩,Z1698,Z2680,Z3665⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3896,(R u6 Z256 6),(R u6 Z256 6)⟩,(R u70 Z1095 70),(R u70 Z1949 70),(R u54 Z2875 54)⟩,⟨⟨Z450,Z3977,Z450,Z450⟩,(R (R u91 (R Z1370 u89 89) 91) u123 123),(R Z2270 u112 112),(R (R Z3313 u96 96) u112 112)⟩,⟨⟨(R u70 Z661 70),Z4061,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1506,(R u50 Z2545 50),Z3512⟩,⟨Z902,Z1758,(R u54 Z2707 54),Z3735⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3916,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u71 Z1142 71),(R u48 Z2016 48),(R (R (R Z3074 u58 58) u59 59) u64 64)⟩,⟨⟨(R u91 Z512 91),Z3997,(R u91 Z512 91),(R u91 Z512 91)⟩,(R u91 Z1403 91),Z2337,Z3337⟩,⟨⟨(R u47 (R u7 Z701 7) 47),Z4108,(R u47 (R u7 Z701 7) 47),(R u47 (R u7 Z701 7) 47)⟩,(R u32 Z1544 32),(R Z2620 u59 59),Z3589⟩,⟨Z952,Z1799,(R u54 (R u50 Z2765 50) 54),Z3786⟩⟩⟩,⟨⟨⟨⟨Z35,Z3840,Z35,Z35⟩,Z1004,Z1851,Z2829⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3941,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u57 Z1223 57),(R u105 Z2112 105),(R u57 Z3118 57)⟩,⟨⟨Z580,Z4023,Z580,Z580⟩,Z1450,(R u48 (R u47 Z2384 47) 48),Z3415⟩,⟨⟨(R u1 Z798 1),Z4134,(R u1 Z798 1),(R u1 Z798 1)⟩,(R u1 Z1644 1),(R u50 Z2658 50),Z3642⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3874,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1057,Z1905,Z2849⟩,⟨⟨Z421,Z3961,Z421,Z421⟩,Z1307,(R u105 Z2211 105),(R u47 Z3227 47)⟩,⟨⟨(R Z631 u69 69),Z4045,(R Z631 u69 69),(R Z631 u69 69)⟩,(R u32 Z1485 32),(R u48 (R u47 Z2439 47) 48),Z3456⟩,⟨⟨(R u50 Z858 50),Z4163,(R u50 Z858 50),(R u50 Z858 50)⟩,(R u50 Z1710 50),Z2690,Z3696⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3900,(R u6 Z261 6),(R u6 Z261 6)⟩,Z1110,(R u47 (R u7 Z1973 7) 47),Z2902⟩,⟨⟨Z463,Z3981,Z463,Z463⟩,(R (R u91 (R Z1374 u89 89) 91) u123 123),(R Z2301 u41 41),Z3317⟩,⟨⟨(R u70 Z670 70),Z4080,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1516,(R u54 (R u50 Z2553 50) 54),Z3519⟩,⟨(R Z923 u27 27),Z1769,(R (R (R Z2747 u113 113) u118 118) u125 125),Z3760⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3920,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u71 Z1150 71),(R u48 Z2028 48),Z3095⟩,⟨⟨Z527,Z4005,Z527,Z527⟩,(R u91 Z1410 91),(R u48 Z2342 48),Z3352⟩,⟨⟨(R u71 Z717 71),Z4112,(R u71 Z717 71),(R u71 Z717 71)⟩,(R u91 Z1572 91),(R (R Z2641 u113 113) u123 123),Z3602⟩,⟨Z972,(R Z1823 u44 44),(R u54 Z2777 54),Z3792⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3824,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z981,Z1832,Z2812⟩,⟨⟨(R u71 Z303 71),Z3929,(R u71 Z303 71),(R u71 Z303 71)⟩,Z1163,(R Z2061 u112 112),(R (R Z3100 u122 122) u123 123)⟩,⟨⟨(R Z553 u44 44),Z4010,(R Z553 u44 44),(R Z553 u44 44)⟩,Z1421,Z2361,Z3376⟩,⟨⟨(R Z735 u111 111),Z4119,(R Z735 u111 111),(R Z735 u111 111)⟩,(R u91 Z1579 91),Z2647,Z3615⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3860,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R Z1028 u5 5),(R Z1875 u5 5),Z2836⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3946,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1269,(R (R (R Z2141 u41 41) u44 44) u58 58),Z3158⟩,⟨⟨(R Z604 u5 5),Z4030,(R Z604 u5 5),(R Z604 u5 5)⟩,Z1457,(R u48 (R u47 Z2389 47) 48),Z3427⟩,⟨⟨Z814,Z4139,Z814,Z814⟩,(R u65 Z1673 65),(R u50 Z2663 50),Z3653⟩⟩,⟨⟨⟨Z163,Z3880,Z163,Z163⟩,(R u54 (R u6 Z1073 6) 54),(R u54 (R u6 Z1924 6) 54),Z2856⟩,⟨⟨Z433,Z3970,Z433,Z433⟩,(R (R Z1319 u89 89) u122 122),Z2257,(R (R Z3259 u123 123) u125 125)⟩,⟨⟨(R u6 Z644 6),Z4052,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1491,(R u57 (R u50 Z2493 50) 57),Z3498⟩,⟨Z873,(R Z1745 u114 114),(R Z2695 u114 114),Z3713⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3905,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u7 Z1122 7),(R u71 Z1991 71),(R Z2911 u118 118)⟩,⟨⟨Z478,Z3988,Z478,Z478⟩,Z1389,Z2329,Z3322⟩,⟨⟨(R u70 Z679 70),Z4087,(R u70 Z679 70),(R u70 Z679 70)⟩,(R Z1531 u96 96),Z2594,Z3550⟩,⟨(R u91 Z933 91),Z1780,(R u54 (R u50 Z2754 50) 54),Z3775⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3828,(R u65 Z25 65),(R u65 Z25 65)⟩,Z993,Z1839,Z2817⟩,⟨⟨(R u71 Z311 71),Z3933,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u32 Z1178 32),(R u121 (R u105 Z2098 105) 121),(R Z3104 u122 122)⟩,⟨⟨Z561,Z4014,Z561,Z561⟩,Z1430,Z2374,Z3384⟩,⟨⟨(R u32 Z751 32),Z4123,(R u32 Z751 32),(R u32 Z751 32)⟩,(R u32 Z1601 32),(R u50 Z2651 50),Z3619⟩⟩,⟨⟨⟨Z88,Z3864,Z88,Z88⟩,Z1041,Z1884,Z2840⟩,⟨⟨(R u1 Z385 1),Z3952,(R u1 Z385 1),(R u1 Z385 1)⟩,Z1286,Z2156,Z3200⟩,⟨⟨Z616,Z4036,Z616,Z616⟩,(R (R Z1477 u89 89) u125 125),(R u47 Z2394 47),Z3436⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z4156,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1693,Z2667,Z3660⟩⟩,⟨⟨⟨Z189,Z3884,Z189,Z189⟩,(R u70 Z1086 70),(R u70 Z1940 70),(R u54 Z2862 54)⟩,⟨⟨Z442,Z3974,Z442,Z442⟩,(R u91 Z1354 91),Z2264,Z3292⟩,⟨⟨(R u6 Z651 6),Z4058,(R u6 Z651 6),(R u6 Z651 6)⟩,(R u32 Z1496 32),(R u57 Z2502 57),Z3508⟩,⟨(R Z896 u114 114),Z1751,Z2700,Z3719⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3911,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u7 Z1129 7),(R u71 Z2003 71),(R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59)⟩,⟨⟨(R u91 Z503 91),Z3994,(R u91 Z503 91),(R u91 Z503 91)⟩,(R u32 Z1393 32),Z2334,Z3331⟩,⟨⟨(R u47 (R u7 Z695 7) 47),Z4103,(R u47 (R u7 Z695 7) 47),(R u47 (R u7 Z695 7) 47)⟩,(R u32 Z1537 32),Z2617,Z3568⟩,⟨(R u91 Z942 91),Z1794,(R u54 (R u50 Z2759 50) 54),Z3782⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3833,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1001,Z1848,Z2821⟩,⟨⟨Z315,Z3937,Z315,Z315⟩,Z1202,(R u121 (R u105 Z2106 105) 121),(R u57 Z3112 57)⟩,⟨⟨Z577,Z4020,Z577,Z577⟩,Z1439,(R Z2379 u112 112),Z3390⟩,⟨⟨(R (R Z791 u96 96) u112 112),Z4129,(R (R Z791 u96 96) u112 112),(R (R Z791 u96 96) u112 112)⟩,(R (R u32 Z1611 32) u64 64),Z2655,Z3629⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3868,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R Z1051 u69 69),Z1895,Z2845⟩,⟨⟨(R u105 (R u65 Z403 65) 105),Z3958,(R u105 (R u65 Z403 65) 105),(R u105 (R u65 Z403 65) 105)⟩,(R Z1294 u58 58),(R (R (R Z2194 u41 41) u44 44) u59 59),(R (R (R Z3209 u118 118) u122 122) u125 125)⟩,⟨⟨Z625,Z4042,Z625,Z625⟩,(R u32 Z1482 32),(R u47 Z2399 47),Z3443⟩,⟨⟨(R u50 Z852 50),Z4160,(R u50 Z852 50),(R u50 Z852 50)⟩,(R u50 Z1701 50),Z2681,Z3670⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3897,(R u6 Z257 6),(R u6 Z257 6)⟩,(R u70 Z1097 70),(R Z1952 u118 118),(R Z2884 u64 64)⟩,⟨⟨Z457,Z3978,Z457,Z457⟩,(R (R u91 (R Z1371 u89 89) 91) u123 123),(R Z2271 u112 112),(R (R Z3314 u96 96) u112 112)⟩,⟨⟨(R u70 Z664 70),Z4062,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1512,(R u54 (R u50 Z2547 50) 54),Z3514⟩,⟨Z905,Z1760,Z2713,Z3756⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3917,(R u7 Z285 7),(R u7 Z285 7)⟩,(R u71 Z1144 71),(R u48 Z2019 48),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨(R u91 Z516 91),Z3998,(R u91 Z516 91),(R u91 Z516 91)⟩,(R u91 Z1404 91),Z2339,Z3339⟩,⟨⟨(R u7 Z703 7),Z4109,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1549,Z2626,Z3591⟩,⟨Z957,Z1800,(R u54 (R u50 Z2766 50) 54),Z3787⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3841,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,Z1006,Z1852,Z2830⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3942,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u57 Z1225 57),Z2117,(R u57 Z3122 57)⟩,⟨⟨Z586,Z4026,Z586,Z586⟩,Z1451,(R u48 (R u47 Z2385 47) 48),Z3417⟩,⟨⟨(R u1 Z800 1),Z4135,(R u1 Z800 1),(R u1 Z800 1)⟩,(R u1 Z1647 1),(R u50 Z2659 50),Z3644⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3875,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u6 Z1063 6),(R u6 Z1912 6),Z2850⟩,⟨⟨Z424,Z3962,Z424,Z424⟩,Z1312,(R (R Z2221 u111 111) u123 123),(R u47 Z3231 47)⟩,⟨⟨Z633,Z4046,Z633,Z633⟩,Z1486,(R u48 (R u47 Z2444 47) 48),Z3458⟩,⟨⟨(R u50 Z860 50),Z4164,(R u50 Z860 50),(R u50 Z860 50)⟩,Z1715,Z2691,Z3707⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3901,(R u6 Z262 6),(R u6 Z262 6)⟩,(R u7 Z1113 7),(R u47 (R u7 Z1976 7) 47),(R Z2906 u118 118)⟩,⟨⟨Z466,Z3982,Z466,Z466⟩,Z1375,(R u105 Z2307 105),Z3318⟩,⟨⟨(R u70 Z673 70),Z4081,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1517,(R u54 (R u50 Z2554 50) 54),Z3522⟩,⟨(R u91 Z926 91),Z1773,(R (R (R Z2748 u113 113) u118 118) u125 125),Z3761⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3921,(R u7 Z297 7),(R u7 Z297 7)⟩,(R u71 Z1152 71),Z2034,Z3096⟩,⟨⟨Z548,Z4006,Z548,Z548⟩,(R u91 Z1411 91),(R u48 Z2343 48),Z3353⟩,⟨⟨(R u71 Z720 71),Z4113,(R u71 Z720 71),(R u71 Z720 71)⟩,(R u91 Z1573 91),(R (R Z2642 u113 113) u123 123),Z3609⟩,⟨Z973,(R Z1824 u44 44),Z2806,Z3803⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2459143 ok2459143)
