import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1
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
private def s2458782 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 17249067261) (lf 155653) (lf 155653)) (node (lf 29140078370853) (lf 17046683655) (lf 29140078370853) (lf 29140078370853)) (lf 1441184869865881632) (lf 16980353243)) (node (node (lf 9961593105864873607174) (lf 3211559) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 129205167055019) (lf 138550545711156) (lf 129205167055019) (lf 129205167055019)) (lf 119310502125765) (lf 6778806307)) (node (node (lf 10256524826167014998022) (lf 3195229) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 12550840499) (lf 14966972619) (lf 61030211084331)) (node (node (lf 10537361557) (lf 1105925) (lf 10537361557) (lf 10537361557)) (lf 34638576115739) (lf 122610110881943) (lf 140203773485263))) (node (node (node (lf 1089541) (lf 3326211) (lf 1089541) (lf 1089541)) (node (lf 125906229502117) (lf 14630469649) (lf 125906229502117) (lf 125906229502117)) (lf 1613893) (lf 69825364451415)) (node (node (lf 1319057) (lf 3195187) (lf 1319057) (lf 1319057)) (node (lf 11879686315) (lf 126457259802696) (lf 11879686315) (lf 11879686315)) (lf 12175328513094859710530) (lf 8634112179769926238370)) (node (node (lf 10330428896601853558792) (lf 3424615) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 11363446580124630417428) (lf 5839167571) (lf 1071985919098699946)) (node (node (lf 4228112411) (lf 13422862408) (lf 4228112411) (lf 4228112411)) (lf 8389107771) (lf 136903762043081) (lf 130857723101360))) (node (node (node (lf 1368199) (lf 3162383) (lf 1368199) (lf 1368199)) (node (lf 15503515811) (lf 102264782405656) (lf 15503515811) (lf 15503515811)) (lf 125908377215173) (lf 17114587295)) (node (node (lf 10403111059) (lf 3440961) (lf 10403111059) (lf 10403111059)) (node (lf 3154468903) (lf 128657222615126) (lf 3154468903) (lf 3154468903)) (lf 6241755211) (lf 125909249589412)) (node (node (lf 7969822190145161560200) (lf 3482023) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 12416508055) (lf 14698569875) (lf 130307900350669)) (node (node (lf 8191210140627843104918) (lf 16912523388) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 139100906021037) (lf 52233044189211) (lf 140754200232120))) (node (node (node (lf 9887797121271134814212) (lf 3490073) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 828759099802173604) (lf 119858042454056) (lf 828759099802173604) (lf 828759099802173604)) (lf 127007083520195) (lf 17248805073)) (node (node (lf 99516071190675) (lf 3424597) (lf 99516071190675) (lf 99516071190675)) (node (lf 1450033) (lf 136354877866086) (lf 1450033) (lf 1450033)) (lf 8707854109071898132676) (lf 1071983720075411622)) (node (node (lf 120409073901723) (lf 3219847) (lf 120409073901723) (lf 120409073901723)) (lf 8120639529) (lf 121510330671253) (lf 69826438324271)) (node (node (lf 3422871587) (lf 14227767303) (lf 3422871587) (lf 3422871587)) (lf 69823216705567) (lf 999920078253867162) (lf 2089087)))) (node (node (node (node (lf 548883) (lf 17249050873) (lf 548883) (lf 548883)) (node (lf 88253503491431971867082756) (lf 11274616849) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 5033746499) (lf 121510733455517)) (node (node (lf 1302663) (lf 3457321) (lf 1302663) (lf 1302663)) (node (lf 1053944579064430763) (lf 117660227125306) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 119311039013061) (lf 7181459523)) (node (node (lf 118207768879251) (lf 3211615) (lf 118207768879251) (lf 118207768879251)) (lf 1466531) (lf 16040845519) (lf 61030076801099)) (node (node (lf 12684894365) (lf 1187845) (lf 12684894365) (lf 12684894365)) (lf 11584825526706189451290) (lf 999917878962176198) (lf 9372022478413690945710))) (node (node (node (lf 565253) (lf 3482023) (lf 565253) (lf 565253)) (node (lf 8412526040113757855876) (lf 15435874321) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 46734412161093) (lf 69825364418639)) (node (node (lf 1812111379) (lf 3424565) (lf 1812111379) (lf 1812111379)) (node (lf 11879686309) (lf 139651399532616) (lf 11879686309) (lf 11879686309)) (lf 129206375243971) (lf 59930162520101)) (node (node (lf 88520954929289) (lf 3359083) (lf 88520954929289) (lf 88520954929289)) (lf 103916265447573) (lf 6107619411) (lf 59930565189677)) (node (node (lf 6375858207) (lf 14362386518) (lf 6375858207) (lf 6375858207)) (lf 68723570860077) (lf 16711885013) (lf 811059))) (node (node (node (lf 79791760605864921497911300) (lf 3293455) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 3288670247) (lf 119856968712216) (lf 3288670247) (lf 3288670247)) (lf 8412670172895966150788) (lf 140202699612367)) (node (node (lf 7748434236364146507923) (lf 3391811) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 7449600047) (lf 125358956118106) (lf 7449600047) (lf 7449600047)) (lf 7315497029) (lf 7449927779)) (node (node (lf 50031738707987) (lf 3473779) (lf 50031738707987) (lf 50031738707987)) (lf 104465954128022) (lf 51132995624981) (lf 16980484325)) (node (node (lf 10625473221738958618640) (lf 1105937) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 851282596235411612) (lf 52232909840411) (lf 68726792364093))) (node (node (node (lf 1286277) (lf 3244315) (lf 1286277) (lf 1286277)) (node (lf 828759099802157192) (lf 136350717116456) (lf 828759099802157192) (lf 828759099802157192)) (lf 118211393151171) (lf 17248788641)) (node (node (lf 117110136283283) (lf 3359063) (lf 117110136283283) (lf 117110136283283)) (node (lf 11879702701) (lf 138554169589866) (lf 11879702701) (lf 11879702701)) (lf 5302214727) (lf 8121016393)) (node (node (lf 1286173) (lf 3441021) (lf 1286173) (lf 1286173)) (lf 12416622745) (lf 972894631594852500) (lf 16040943847)) (node (node (lf 11476967587) (lf 14630469639) (lf 11476967587) (lf 11476967587)) (lf 140200551866543) (lf 1810525) (lf 210015244501054)))) (node (node (node (node (lf 1597573) (lf 3162371) (lf 1597573) (lf 1597573)) (node (lf 95119098552483) (lf 12482723857) (lf 95119098552483) (lf 95119098552483)) (lf 14161584323) (lf 16980353237)) (node (node (lf 1695903) (lf 3260715) (lf 1695903) (lf 1695903)) (node (lf 4094009387) (lf 128655343566906) (lf 4094009387) (lf 4094009387)) (lf 972888033719779464) (lf 15772459235)) (node (node (lf 10671546515) (lf 3514795) (lf 10671546515) (lf 10671546515)) (lf 1482805) (lf 114912858317001) (lf 13355938164705535279146)) (node (node (lf 14832607389) (lf 10201636888) (lf 14832607389) (lf 14832607389)) (lf 855787295844221082) (lf 999917328870719638) (lf 17248936113))) (node (node (node (lf 1613957) (lf 3178761) (lf 1613957) (lf 1613957)) (node (lf 96218610196643) (lf 16643981329) (lf 96218610196643) (lf 96218610196643)) (lf 97926681079912863791333380) (lf 14967070935)) (node (node (lf 3422740499) (lf 3359035) (lf 3422740499) (lf 3422740499)) (node (lf 15906218149) (lf 126458065109076) (lf 15906218149) (lf 15906218149)) (lf 129207314800843) (lf 6778560549)) (node (node (lf 101715094446217) (lf 3178861) (lf 101715094446217) (lf 101715094446217)) (lf 828761849185206420) (lf 14430150867) (lf 68726792429613)) (node (node (lf 12819112095) (lf 15301910628) (lf 12819112095) (lf 12819112095)) (lf 8389107765) (lf 136903762026649) (lf 1859763))) (node (node (node (lf 7379454313395251101828) (lf 3227925) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 89462576903014139050622984) (lf 136349643374616) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 56629748359235) (lf 9371950412022486253726)) (node (node (lf 46732801122323) (lf 3457353) (lf 46732801122323) (lf 46732801122323)) (node (lf 16040468655) (lf 138553095848026) (lf 16040468655) (lf 16040468655)) (lf 14832738507) (lf 131407143526599)) (node (node (lf 87421711769747) (lf 3375481) (lf 87421711769747) (lf 87421711769747)) (lf 1515577) (lf 1531270608053633044) (lf 16980484269)) (node (node (lf 10805813401) (lf 11274616839) (lf 10805813401) (lf 10805813401)) (lf 1135011022027194524) (lf 12765570287955624935450) (lf 1711436585126035516))) (node (node (node (lf 1679533) (lf 3178785) (lf 1679533) (lf 1679533)) (node (lf 58827831861283) (lf 109963242962996) (lf 58827831861283) (lf 58827831861283)) (lf 7896134315035445444742) (lf 1153043565163249824)) (node (node (lf 117110136348821) (lf 3490135) (lf 117110136348821) (lf 117110136348821)) (node (lf 1466419) (lf 139654889193596) (lf 1466419) (lf 1466419)) (lf 7449731143) (lf 8120999977)) (node (node (lf 6241361947) (lf 3359103) (lf 6241361947) (lf 6241361947)) (lf 16711622809) (lf 52232641470487) (lf 17114718439)) (node (node (lf 12013854883) (lf 15435874311) (lf 12013854883) (lf 12013854883)) (lf 1144019321196232862) (lf 68725718605901) (lf 140203773386943)))) (node (node (node (node (lf 1335443) (lf 3227907) (lf 1335443) (lf 1335443)) (node (lf 125906229436579) (lf 14227767313) (lf 125906229436579) (lf 125906229436579)) (lf 15235342531) (lf 139103053717709)) (node (node (lf 139273) (lf 3211569) (lf 139273) (lf 139273)) (node (lf 4094009381) (lf 116561655005256) (lf 4094009381) (lf 4094009381)) (lf 58829979623499) (lf 15504007363)) (node (node (lf 7895918115861830975622) (lf 3424613) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 33538661834773) (lf 14027432137) (lf 1071986469458690250)) (node (node (lf 2214846487) (lf 12080685108) (lf 2214846487) (lf 2214846487)) (lf 1548349) (lf 119311441764505) (lf 15906513073))) (node (node (node (lf 319495) (lf 3244301) (lf 319495) (lf 319495)) (node (lf 127005338443943) (lf 17046683665) (lf 127005338443943) (lf 127005338443943)) (lf 125907840311491) (lf 14967038159)) (node (node (lf 10134659219) (lf 3522875) (lf 10134659219) (lf 10134659219)) (node (lf 3288719403) (lf 139652204838996) (lf 3288719403) (lf 3288719403)) (lf 1053962173398221003) (lf 125909316706469)) (node (node (lf 7969714099905612644488) (lf 3162479) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 12416606375) (lf 14698602707) (lf 16980484331)) (node (node (lf 14966579355) (lf 15704563818) (lf 14966579355) (lf 14966579355)) (lf 68723570810909) (lf 136903761928345) (lf 25233924152))) (node (node (node (lf 630789) (lf 3277079) (lf 630789) (lf 630789)) (node (lf 101716705222821) (lf 102265856147496) (lf 101716705222821) (lf 101716705222821)) (lf 56630687883331) (lf 14967087265)) (node (node (lf 46732801187861) (lf 3408207) (lf 46732801187861) (lf 46732801187861)) (node (lf 12819226791) (lf 136354743648356) (lf 12819226791) (lf 12819226791)) (lf 15906513101) (lf 130857387704518)) (node (node (lf 120407060603027) (lf 3473785) (lf 120407060603027) (lf 120407060603027)) (lf 31339638497305) (lf 119311307530389) (lf 1957999)) (node (node (lf 2885984291) (lf 12482723847) (lf 2885984291) (lf 2885984291)) (lf 8523341883) (lf 121510733439179) (lf 140754468831420))) (node (node (node (lf 647185) (lf 3195173) (lf 647185) (lf 647185)) (node (lf 102815948431523) (lf 125356405981236) (lf 102815948431523) (lf 102815948431523)) (lf 1646665) (lf 1859683)) (node (node (lf 7822230220957885309060) (lf 3440987) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 3959840803) (lf 14027448519) (lf 1621361843262521384)) (node (node (lf 6241361941) (lf 3473791) (lf 6241361941) (lf 6241361941)) (lf 136901614182553) (lf 1540282755446259734) (lf 17114718383)) (node (node (lf 1351717) (lf 16643981319) (lf 1351717) (lf 1351717)) (lf 1441185969646010416) (lf 12839352759550854397980) (lf 1153061708313116862))))) (node (node (node (node (node (lf 286725) (lf 17249067257) (lf 286725) (lf 286725)) (node (lf 55528357437477) (lf 17046757502) (lf 55528357437477) (lf 55528357437477)) (lf 1597507) (lf 14832853149)) (node (node (lf 1302673) (lf 3227943) (lf 1302673) (lf 1302673)) (node (lf 129205167022243) (lf 139650057355316) (lf 129205167022243) (lf 129205167022243)) (lf 110514274869385) (lf 7181492323)) (node (node (lf 10256777031044682629126) (lf 3277149) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 12148170915) (lf 16040714443) (lf 59930565173323)) (node (node (lf 12684861595) (lf 1089543) (lf 12684861595) (lf 12684861595)) (lf 11584834534455804051498) (lf 122609976631447) (lf 140203773485231))) (node (node (node (lf 73733) (lf 3350935) (lf 73733) (lf 73733)) (node (lf 6641602578041397330052) (lf 14630920282) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 46734143692867) (lf 52232909938719)) (node (node (lf 1450129) (lf 3277107) (lf 1450129) (lf 1450129)) (node (lf 11611234469) (lf 128656283091016) (lf 11611234469) (lf 11611234469)) (lf 12175328519692063703115) (lf 1876069)) (node (node (lf 10330428900450345598984) (lf 3457383) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 11363464594523139899412) (lf 6107603027) (lf 1941613)) (node (node (lf 6375596059) (lf 14227767301) (lf 6375596059) (lf 6375596059)) (lf 33539064504365) (lf 119311441666201) (lf 1153052362329948336))) (node (node (node (lf 1630343) (lf 3211535) (lf 1630343) (lf 1630343)) (node (lf 15503581351) (lf 109961363914776) (lf 15503581351) (lf 15503581351)) (lf 125908377247941) (lf 122610245099727)) (node (node (lf 12013723795) (lf 3473729) (lf 12013723795) (lf 12013723795)) (node (lf 4228243499) (lf 136353804124246) (lf 4228243499) (lf 4228243499)) (lf 7315497035) (lf 1062975421309026468)) (node (node (lf 1269787) (lf 3359091) (lf 1269787) (lf 1269787)) (lf 12819259543) (lf 8043744303020015894674) (lf 130307900350637)) (node (node (lf 1318945) (lf 17046683653) (lf 1318945) (lf 1318945)) (lf 139100906021021) (lf 51133398278171) (lf 16711876792))) (node (node (node (lf 1286289) (lf 3522841) (lf 1286289) (lf 1286289)) (node (lf 792726454291169416) (lf 125355600674856) (lf 792726454291169416) (lf 792726454291169416)) (lf 118211393167559) (lf 14832836817)) (node (node (lf 117108257235091) (lf 3473749) (lf 117108257235091) (lf 117108257235091)) (node (lf 3288719401) (lf 138553901154406) (lf 3288719401) (lf 3288719401)) (lf 1695823) (lf 8121016421)) (node (node (lf 120409073868947) (lf 3375485) (lf 120409073868947) (lf 120409073868947)) (lf 8120639513) (lf 990910679573217476) (lf 69826438291535)) (node (node (lf 3422904355) (lf 14228185172) (lf 3422904355) (lf 3422904355)) (lf 12819325103) (lf 999920078253801626) (lf 69826438225983)))) (node (node (node (node (lf 9518817198302440767492) (lf 17249050873) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 88255274378863047984037892) (lf 11275477032) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 97322144410151951708749891) (lf 139103053766861)) (node (node (lf 1433735) (lf 3162411) (lf 1433735) (lf 1433735)) (node (lf 1417261) (lf 119859250413626) (lf 1417261) (lf 1417261)) (lf 972891882211819716) (lf 7181459491)) (node (node (lf 10671562903) (lf 3277151) (lf 10671562903) (lf 10671562903)) (lf 1466515) (lf 8781650092566125297862) (lf 58830516477995)) (node (node (lf 14832378013) (lf 1089553) (lf 14832378013) (lf 14832378013)) (lf 11584834533905444192282) (lf 999917878962176150) (lf 17248936173))) (node (node (node (lf 1122437) (lf 3514795) (lf 1122437) (lf 1122437)) (node (lf 1368103) (lf 15436226662) (lf 1368103) (lf 1368103)) (lf 55531042054213) (lf 69825364418591)) (node (node (lf 3422724115) (lf 3473717) (lf 3422724115) (lf 3422724115)) (node (lf 12685025453) (lf 117661971955796) (lf 12685025453) (lf 12685025453)) (lf 129207314784459) (lf 55531981545509)) (node (node (lf 101715094462601) (lf 3391851) (lf 101715094462601) (lf 101715094462601)) (lf 103915996881045) (lf 5839151171) (lf 68726792478797)) (node (node (lf 86441664369572614550798358) (lf 14630469637) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 68723570860061) (lf 14564368537) (lf 679987))) (node (node (node (lf 110512261243017) (lf 3326223) (lf 110512261243017) (lf 110512261243017)) (node (lf 3825541159) (lf 125354526933016) (lf 3825541159) (lf 3825541159)) (lf 8412670172896167501956) (lf 140202699612319)) (node (node (lf 1220629) (lf 3457347) (lf 1220629) (lf 1220629)) (node (lf 11879702699) (lf 126458467762266) (lf 11879702699) (lf 11879702699)) (lf 7315628109) (lf 7449927751)) (node (node (lf 10404224882845128286226) (lf 3506547) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 101167016493206) (lf 51132995510293) (lf 15906676941)) (node (node (lf 88521357631641) (lf 1187975) (lf 88521357631641) (lf 88521357631641)) (lf 1135011022429913260) (lf 50033349713947) (lf 208915598770268))) (node (node (node (lf 1417349) (lf 3277083) (lf 1417349) (lf 1417349)) (node (lf 1400875) (lf 138549740404776) (lf 1400875) (lf 1400875)) (lf 127007486173379) (lf 17248755921)) (node (node (lf 99516339658901) (lf 3408215) (lf 99516339658901) (lf 99516339658901)) (node (lf 11879702697) (lf 139653681234026) (lf 11879702697) (lf 11879702697)) (lf 6375989323) (lf 8121016361)) (node (node (lf 2214830107) (lf 3473789) (lf 2214830107) (lf 2214830107)) (lf 16711622837) (lf 990909030104334484) (lf 17114718443)) (node (node (lf 12013838499) (lf 14630838362) (lf 12013838499) (lf 12013838499)) (lf 140200551866527) (lf 51133398294605) (lf 1720444884026638398)))) (node (node (node (node (lf 1204359) (lf 3187075) (lf 1204359) (lf 1204359)) (node (lf 99517145063587) (lf 12483436602) (lf 99517145063587) (lf 99517145063587)) (lf 15235326147) (lf 14832803997)) (node (node (lf 1695919) (lf 3309867) (lf 1695919) (lf 1695919)) (node (lf 7315234859) (lf 136351925076026) (lf 7315234859) (lf 7315234859)) (lf 972891882211819656) (lf 15369789635)) (node (node (lf 118208171532435) (lf 3342691) (lf 118208171532435) (lf 118208171532435)) (lf 33538930286643) (lf 14027448521) (lf 13355929156955920744490)) (node (node (lf 8117414157133615939732) (lf 11274616837) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 855787295844155546) (lf 14564384981) (lf 16040730801))) (node (node (node (lf 1105927) (lf 3211529) (lf 1105927) (lf 1105927)) (node (lf 11342766243) (lf 16644186232) (lf 11342766243) (lf 11342766243)) (lf 117111478853827) (lf 14967070927)) (node (node (lf 3422773267) (lf 3391803) (lf 3422773267) (lf 3422773267)) (node (lf 15906349229) (lf 128657088397396) (lf 15906349229) (lf 15906349229)) (lf 129207314768067) (lf 59930162274341)) (node (node (lf 119309428007061) (lf 3195245) (lf 119309428007061) (lf 119309428007061)) (lf 846776247694688404) (lf 14698586323) (lf 13429720636300764741676)) (node (node (lf 14966595743) (lf 15435874309) (lf 14966595743) (lf 14966595743)) (lf 8389107757) (lf 16711885001) (lf 1728691))) (node (node (node (lf 237585) (lf 3277077) (lf 237585) (lf 237585)) (node (lf 97318121824421) (lf 138548666662936) (lf 97318121824421) (lf 97318121824421)) (lf 47834058006599) (lf 14967087321)) (node (node (lf 29139004497941) (lf 3162443) (lf 29139004497941) (lf 29139004497941)) (node (lf 11745452199) (lf 139652607492186) (lf 11745452199) (lf 11745452199)) (lf 15906480331) (lf 131407143526567)) (node (node (lf 102815008792731) (lf 3408249) (lf 102815008792731) (lf 102815008792731)) (lf 3825639465) (lf 12544200348022960848916) (lf 139104127590605)) (node (node (lf 725166411895472272) (lf 11275395112) (lf 725166411895472272) (lf 725166411895472272)) (lf 1564735) (lf 12765561280206010400794) (lf 1711436585126035516))) (node (node (node (lf 918828892453732484) (lf 3211553) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 10994520702001000833058) (lf 116560312827956) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 8486430125394151096454) (lf 1153043565163184288)) (node (node (lf 6641530511650192507012) (lf 3539287) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 3959857203) (lf 7449862223) (lf 6778593321)) (node (node (lf 2214830101) (lf 3383707) (lf 2214830101) (lf 2214830101)) (lf 101716973658265) (lf 1540282755446358086) (lf 16040911055)) (node (node (lf 15235080355) (lf 15436144742) (lf 15235080355) (lf 15235080355)) (lf 4228358201) (lf 68725718605853) (lf 140754603065566)))) (node (node (node (node (lf 1597587) (lf 3252619) (lf 1597587) (lf 1597587)) (node (lf 99517413531813) (lf 14228267092) (lf 99517413531813) (lf 99517413531813)) (lf 14161633475) (lf 139103053717661)) (node (node (lf 270353) (lf 3260721) (lf 270353) (lf 270353)) (node (lf 7315234853) (lf 117661166649416) (lf 7315234853) (lf 7315234853)) (lf 58829979639883) (lf 15504007331)) (node (node (lf 1253401) (lf 3457381) (lf 1253401) (lf 1253401)) (lf 29140480991253) (lf 1712333) (lf 1071986469458690218)) (node (node (lf 4228128799) (lf 12482723845) (lf 4228128799) (lf 4228128799)) (lf 4094124085) (lf 14564384969) (lf 17248690353))) (node (node (node (lf 581639) (lf 3260685) (lf 581639) (lf 581639)) (node (lf 15503532199) (lf 17046839422) (lf 15503532199) (lf 15503532199)) (lf 125908377182403) (lf 17114587351)) (node (node (lf 10403094675) (lf 3350935) (lf 10403094675) (lf 10403094675)) (node (lf 3288719399) (lf 119861129461846) (lf 3288719399) (lf 3288719399)) (lf 1053962173263995074) (lf 130307497435301)) (node (node (lf 7969822190145161576596) (lf 3285391) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 12416606359) (lf 14430134467) (lf 15906726093)) (node (node (lf 12819095703) (lf 16643981317) (lf 12819095703) (lf 12819095703)) (lf 103916399665325) (lf 9150562459341049888920) (lf 141303956054201))) (node (node (node (lf 368669) (lf 3375385) (lf 368669) (lf 368669)) (node (lf 97318121808009) (lf 109962437656616) (lf 97318121808009) (lf 97318121808009)) (lf 56630687948871) (lf 14967054545)) (node (node (lf 83417800140907063963435012) (lf 3178833) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 16040452263) (lf 138553766936676) (lf 16040452263) (lf 16040452263)) (lf 14832738501) (lf 130857387704486)) (node (node (lf 120409073885339) (lf 3506553) (lf 120409073885339) (lf 120409073885339)) (lf 66524279119913) (lf 121510330785989) (lf 69826438324327)) (node (node (lf 3422855203) (lf 12483354682) (lf 3422855203) (lf 3422855203)) (lf 8523341871) (lf 121510733439131) (lf 140754468700348))) (node (node (node (lf 385055) (lf 3227941) (lf 385055) (lf 385055)) (node (lf 129205167038635) (lf 126455917625396) (lf 129205167038635) (lf 129205167038635)) (lf 4899528773) (lf 6913040483)) (node (node (lf 1237015) (lf 3490139) (lf 1237015) (lf 1237015)) (lf 3959840787) (lf 14966989007) (lf 1925227)) (node (node (lf 6241624093) (lf 3506559) (lf 6241624093) (lf 6241624093)) (lf 1116994424494424216) (lf 12617996332616565440534) (lf 140203773485287)) (node (node (lf 29139809902627) (lf 16644104312) (lf 29139809902627) (lf 29139809902627)) (lf 1441185969646010400) (lf 12839492372788972978204) (lf 140203706269886))))) (node (node (node (node (node (lf 286727) (lf 17249067257) (lf 286727) (lf 286727)) (node (lf 55528894308389) (lf 10200743953) (lf 55528894308389) (lf 55528894308389)) (lf 4765294659) (lf 121510733455565)) (node (node (lf 1433745) (lf 3309863) (lf 1433745) (lf 1433745)) (node (lf 837765199746654370) (lf 109963645616186) (lf 837765199746654370) (lf 837765199746654370)) (lf 114912455614601) (lf 6913024067)) (node (node (lf 87421443301523) (lf 3342685) (lf 87421443301523) (lf 87421443301523)) (lf 12148170899) (lf 14966972615) (lf 59930565173291)) (node (node (lf 14832345243) (lf 1106053) (lf 14832345243) (lf 14832345243)) (lf 11584834534455804051482) (lf 118211661586583) (lf 140203773452495))) (node (node (node (lf 172037) (lf 3416479) (lf 172037) (lf 172037)) (node (lf 8412490009117514285188) (lf 15301640209) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 46734412128323) (lf 69825364451407)) (node (node (lf 1712273) (lf 3375413) (lf 1712273) (lf 1712273)) (node (lf 12684992683) (lf 136352864600136) (lf 12684992683) (lf 12684992683)) (lf 129206509478091) (lf 6778806309)) (node (node (lf 10330428900450345582600) (lf 3178857) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 11363464596172608667668) (lf 5704933443) (lf 68726792478821)) (node (node (lf 4228112407) (lf 14228168788) (lf 4228112407) (lf 4228112407)) (lf 33539064504349) (lf 136903762043033) (lf 140753461969072))) (node (node (node (lf 1122313) (lf 3244303) (lf 1122313) (lf 1122313)) (node (lf 8486285992611741450374) (lf 116558433779736) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 7822338331541218279556) (lf 140202699612375)) (node (node (lf 14161207443) (lf 3522881) (lf 14161207443) (lf 14161207443)) (node (lf 7449468971) (lf 138552827412566) (lf 7449468971) (lf 7449468971)) (lf 7315529805) (lf 129757741613220)) (node (node (lf 50031738724379) (lf 3391859) (lf 50031738724379) (lf 50031738724379)) (lf 12819161239) (lf 1744981) (lf 139104127639757)) (node (node (lf 2214846489) (lf 17046741118) (lf 2214846489) (lf 2214846489)) (lf 139100905971885) (lf 52232909905995) (lf 140754200232120))) (node (node (node (lf 1417361) (lf 3162395) (lf 1417361) (lf 1417361)) (node (lf 828755251310133384) (lf 126455112319016) (lf 828755251310133384) (lf 828755251310133384)) (lf 127007486189767) (lf 17248788697)) (node (node (lf 99516339626131) (lf 3490133) (lf 99516339626131) (lf 99516339626131)) (node (lf 3288703017) (lf 139653412798566) (lf 3288703017) (lf 3288703017)) (lf 6376005711) (lf 6913040457)) (node (node (lf 837756402579759250) (lf 3391869) (lf 837756402579759250) (lf 837756402579759250)) (lf 66524279021593) (lf 8117540287063797563540) (lf 69826438291503)) (node (node (lf 6644129827) (lf 14362001415) (lf 6644129827) (lf 6644129827)) (lf 12819325087) (lf 990912328639266970) (lf 210015244632158)))) (node (node (node (node (lf 1204357) (lf 2105597) (lf 1204357) (lf 1204357)) (node (lf 88255274414894044026257412) (lf 12080021521) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 13356277955) (lf 139103053766813)) (node (node (lf 1695879) (lf 3195179) (lf 1695879) (lf 1695879)) (node (lf 3288703019) (lf 125356808634426) (lf 3288703019) (lf 3288703019)) (lf 7969930299079227113608) (lf 106993846205060452603936802)) (node (node (lf 118208171548823) (lf 3318163) (lf 118208171548823) (lf 118208171548823)) (lf 12550824099) (lf 1712209) (lf 13355938164705535475786)) (node (node (lf 12684861589) (lf 1187973) (lf 12684861589) (lf 12684861589)) (lf 105016045559979) (lf 972895731106496662) (lf 16040960209))) (node (node (node (lf 1220741) (lf 3547567) (lf 1220741) (lf 1220741)) (node (lf 56627600613411) (lf 15704342545) (lf 56627600613411) (lf 56627600613411)) (lf 55531042086981) (lf 12913148743045081579550)) (node (node (lf 5570207763) (lf 3506485) (lf 5570207763) (lf 5570207763)) (node (lf 15906250925) (lf 119860995244116) (lf 15906250925) (lf 15906250925)) (lf 120410416439491) (lf 7315693637)) (node (node (lf 119307280507017) (lf 3441003) (lf 119307280507017) (lf 119307280507017)) (lf 846777897163571364) (lf 6107586627) (lf 68726792478765)) (node (node (lf 10805829787) (lf 14630821978) (lf 10805829787) (lf 10805829787)) (lf 4094074925) (lf 136903762026697) (lf 203416228479026))) (node (node (node (lf 6198790635083801870468) (lf 3490067) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 3288670245) (lf 126454038577176) (lf 3288670245) (lf 3288670245)) (lf 1630279) (lf 140202699579599)) (node (node (lf 29138736029715) (lf 3195205) (lf 29138736029715) (lf 29138736029715)) (node (lf 11879702695) (lf 128657491050586) (lf 11879702695) (lf 11879702695)) (lf 14027432139) (lf 61029808365639)) (node (node (lf 10404368998033204142098) (lf 3539315) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 104465954029718) (lf 1531274456545771588) (lf 15906676909)) (node (node (lf 10805829789) (lf 10200743943) (lf 10805829789) (lf 10805829789)) (lf 1135011022429913244) (lf 12765570287955625001034) (lf 208915598770236))) (node (node (node (lf 1417373) (lf 3490077) (lf 1417373) (lf 1417373)) (node (lf 58827831877675) (lf 139649252048936) (lf 58827831877675) (lf 58827831877675)) (lf 127008023044291) (lf 1153043565163249872)) (node (node (lf 117108525703317) (lf 3424599) (lf 117108525703317) (lf 117108525703317)) (node (lf 11879686313) (lf 138555109113976) (lf 11879686313) (lf 11879686313)) (lf 7449731147) (lf 6912811049)) (node (node (lf 1946378261) (lf 3506557) (lf 1946378261) (lf 1946378261)) (lf 12416524441) (lf 990910679573102740) (lf 16040943823)) (node (node (lf 15235063971) (lf 15301640199) (lf 15235063971) (lf 15235063971)) (lf 17114325167) (lf 68725718605909) (lf 1720444884026638398)))) (node (node (node (node (lf 1335431) (lf 3195139) (lf 1335431) (lf 1335431)) (node (lf 125905424130211) (lf 13422362641) (lf 125905424130211) (lf 125905424130211)) (lf 13624729795) (lf 16980353229)) (node (node (lf 927837191354318982) (lf 3457325) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 3288703013) (lf 138550948364346) (lf 3288703013) (lf 3288703013)) (lf 972891882211803272) (lf 15369789603)) (node (node (lf 14429642899) (lf 3375461) (lf 14429642899) (lf 14429642899)) (lf 31339638579237) (lf 14027448521) (lf 13355938164155175485482)) (node (node (lf 1302559) (lf 11275378728) (lf 1302559) (lf 1302559)) (lf 846779546229620890) (lf 119311441764553) (lf 17248919761))) (node (node (node (lf 73735) (lf 3178765) (lf 73735) (lf 73735)) (node (lf 127004935774371) (lf 16912449553) (lf 127004935774371) (lf 127004935774371)) (lf 125907571876035) (lf 17114587355)) (node (node (lf 5570256915) (lf 3440955) (lf 5570256915) (lf 5570256915)) (node (lf 8707709976289488486564) (lf 136353669906516) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 981897982156300482) (lf 13134568224772871192612)) (node (node (lf 101715631349897) (lf 3309933) (lf 101715631349897) (lf 101715631349897)) (lf 846777897163456660) (lf 14295916739) (lf 13429788191944442740780)) (node (node (lf 10671579287) (lf 15436128358) (lf 10671579287) (lf 10671579287)) (lf 8389107741) (lf 14564270233) (lf 15168323762))) (node (node (node (lf 368657) (lf 3162391) (lf 368657) (lf 368657)) (node (lf 101716168335525) (lf 139648178307096) (lf 101716168335525) (lf 101716168335525)) (lf 56630151028807) (lf 14967087313)) (node (node (lf 46731190542357) (lf 3195211) (lf 46731190542357) (lf 46731190542357)) (node (lf 12819226795) (lf 126459138850916) (lf 12819226795) (lf 12819226795)) (lf 14027432133) (lf 127008828350631)) (node (node (lf 120407194837147) (lf 3424633) (lf 120407194837147) (lf 120407194837147)) (lf 3825639449) (lf 1531274456545656852) (lf 139104127590573)) (node (node (lf 1335331) (lf 12080021511) (lf 1335331) (lf 1335331)) (lf 4228341807) (lf 12765570287405265141786) (lf 139104127525053))) (node (node (node (lf 253969) (lf 3277089) (lf 253969) (lf 253969)) (node (lf 10994736874783114616866) (lf 117659824472116) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 8486466157489772093574) (lf 1153043564894748832)) (node (node (lf 7822122132367603810436) (lf 3359067) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 3557187619) (lf 100949364644900102929465414) (lf 8120770601)) (node (node (lf 6241394717) (lf 3408255) (lf 6241394717) (lf 6241394717)) (lf 136901614280873) (lf 1540282755446358038) (lf 16040911023)) (node (node (lf 15235113123) (lf 15704342535) (lf 15235113123) (lf 15235113123)) (lf 4228358177) (lf 68725718556749) (lf 140754603065534)))) (node (node (node (node (lf 1597603) (lf 3260675) (lf 1597603) (lf 1597603)) (node (lf 125905692598437) (lf 14362001425) (lf 125905692598437) (lf 125905692598437)) (lf 15235375299) (lf 9298154428528259072156)) (node (node (lf 401425) (lf 3309873) (lf 401425) (lf 401425)) (node (lf 7315365933) (lf 119860189937736) (lf 7315365933) (lf 7315365933)) (lf 58829979607107) (lf 15772442819)) (node (node (lf 18143619768341) (lf 3359079) (lf 18143619768341) (lf 18143619768341)) (lf 11363464596172608782372) (lf 1712329) (lf 1071986469458493610)) (node (node (lf 6375612447) (lf 12483338298) (lf 6375612447) (lf 6375612447)) (lf 4094124077) (lf 16711885015) (lf 140753462198480))) (node (node (node (lf 1122439) (lf 3293453) (lf 1122439) (lf 1122439)) (node (lf 11745419427) (lf 92369177608216) (lf 11745419427) (lf 11745419427)) (lf 117111747322053) (lf 14967038111)) (node (node (lf 12013707411) (lf 3375425) (lf 12013707411) (lf 12013707411)) (node (lf 4228259887) (lf 125358687682646) (lf 4228259887) (lf 4228259887)) (lf 1679437) (lf 129757741859012)) (node (node (lf 7969822186296669536392) (lf 3309935) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 12819308711) (lf 14430134419) (lf 15906726061)) (node (node (lf 14966579351) (lf 16644087928) (lf 14966579351) (lf 14966579351)) (lf 103916399665309) (lf 1794139) (lf 17181909208))) (node (node (node (lf 630813) (lf 3408153) (lf 630813) (lf 630813)) (node (lf 101716705222793) (lf 116559507521576) (lf 101716705222793) (lf 101716705222793)) (lf 113812943986883) (lf 17248805081)) (node (node (lf 83418980732527781374738436) (lf 3375445) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 16040583343) (lf 139653278580836) (lf 16040583343) (lf 16040583343)) (lf 15906480325) (lf 127008761233574)) (node (node (lf 102815008776339) (lf 3539321) (lf 102815008776339) (lf 102815008776339)) (lf 66524279119897) (lf 121510599237781) (lf 61030076833871)) (node (node (lf 6644080675) (lf 13422362631) (lf 6644080675) (lf 6644080675)) (lf 8523341855) (lf 122610245066907) (lf 139104060407996))) (node (node (node (lf 647199) (lf 3309861) (lf 647199) (lf 647199)) (node (lf 102816082649251) (lf 128654940913716) (lf 102816082649251) (lf 102816082649251)) (lf 12101424440460528091144) (lf 7181475939)) (node (node (lf 47830433718291) (lf 3539291) (lf 47830433718291) (lf 47830433718291)) (lf 11289668610479358230546) (lf 16040730831) (lf 61030211084387)) (node (node (lf 85837127663781805736280084) (lf 3539327) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 1531963) (lf 119311441748167) (lf 131407411994831)) (node (node (lf 55528088969251) (lf 16912449543) (lf 55528088969251) (lf 55528088969251)) (lf 1441185969645944864) (lf 14832853205) (lf 141304359002361))))) (node (node (node (node (node (lf 286739) (lf 2105599) (lf 286739) (lf 286739)) (node (lf 55528894341157) (lf 10201735192) (lf 55528894341157) (lf 55528894341157)) (lf 5033730115) (lf 139103053766869)) (node (node (lf 1695889) (lf 3424553) (lf 1695889) (lf 1695889)) (node (lf 1053937981860438178) (lf 116560715481146) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 119310502125705) (lf 6913024035)) (node (node (lf 10268893331) (lf 3162463) (lf 10268893331) (lf 10268893331)) (lf 1532083) (lf 16040714439) (lf 59930564976683)) (node (node (lf 10805813397) (lf 139269) (lf 10805813397) (lf 10805813397)) (lf 11584834534455803985946) (lf 122609976533143) (lf 140203773452463))) (node (node (node (lf 303109) (lf 3449251) (lf 303109) (lf 303109)) (node (lf 8412526040113556504708) (lf 15302008932) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 55531042021443) (lf 69825364451359)) (node (node (lf 1204243) (lf 3391797) (lf 1204243) (lf 1204243)) (node (lf 15906218155) (lf 138551887888456) (lf 15906218155) (lf 15906218155)) (lf 120410282221763) (lf 59930162520133)) (node (node (lf 88520954929301) (lf 3228009) (lf 88520954929301) (lf 88520954929301)) (lf 103916265447589) (lf 5704933395) (lf 59930565189709)) (node (node (lf 6375596055) (lf 14362001413) (lf 6375596055) (lf 6375596055)) (lf 68723570860085) (lf 14564368585) (lf 140753327751344))) (node (node (node (lf 40134926082057) (lf 3260687) (lf 40134926082057) (lf 40134926082057)) (node (lf 1384489) (lf 117657945423896) (lf 1384489) (lf 1384489)) (lf 8412634141899923931268) (lf 122610245099679)) (node (node (lf 14161240211) (lf 3547567) (lf 14161240211) (lf 14161240211)) (node (lf 4228243495) (lf 139652339056726) (lf 4228243495) (lf 4228243495)) (lf 6241755205) (lf 1892455)) (node (node (lf 50031738740763) (lf 3424627) (lf 50031738740763) (lf 50031738740763)) (lf 104465954128038) (lf 51132995625029) (lf 139104127639725)) (node (node (lf 2214830105) (lf 1187847) (lf 2214830105) (lf 2214830105)) (lf 139100905971869) (lf 52232909905947) (lf 2072701))) (node (node (node (lf 1679505) (lf 3195163) (lf 1679505) (lf 1679505)) (node (lf 828759099802173576) (lf 128654135607336) (lf 828759099802173576) (lf 828759099802173576)) (lf 127008023060679) (lf 17248788689)) (node (node (lf 117108525670547) (lf 3539285) (lf 117108525670547) (lf 117108525670547)) (node (lf 11215841098488869093392) (lf 136355146301546) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 7449747535) (lf 6913040425)) (node (node (lf 981871590655615122) (lf 3416479) (lf 981871590655615122) (lf 981871590655615122)) (lf 12416622761) (lf 990910679573217428) (lf 13503516619794991923246)) (node (node (lf 11208532131) (lf 14362402902) (lf 11208532131) (lf 11208532131)) (lf 17114325179) (lf 999919527894007962) (lf 210015244632126)))) (node (node (node (node (lf 1335429) (lf 2105593) (lf 1335429) (lf 1335429)) (node (lf 88255274414894044227608580) (lf 12080783412) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (lf 13624713411) (lf 14832804045)) (node (node (lf 1433759) (lf 3244331) (lf 1433759) (lf 1433759)) (node (lf 3020251173) (lf 126456320278586) (lf 3020251173) (lf 3020251173)) (lf 936859236700815496) (lf 15504023779)) (node (node (lf 14429659287) (lf 3342687) (lf 14429659287) (lf 14429659287)) (lf 12550824083) (lf 1513254010252525584) (lf 13355938164705535475754)) (node (node (lf 14832345237) (lf 10200743941) (lf 14832345237) (lf 14832345237)) (lf 855787295844221098) (lf 999917878962077846) (lf 17248936145))) (node (node (node (lf 1351813) (lf 3383707) (lf 1351813) (lf 1351813)) (node (lf 10846892702916925472774) (lf 15704662122) (lf 10846892702916925472774) (lf 10846892702916925472774)) (lf 97926090784102505085681668) (lf 12913288357382577569822)) (node (node (lf 1812127763) (lf 3522869) (lf 1812127763) (lf 1812127763)) (node (lf 12684992677) (lf 125358553464916) (lf 12684992677) (lf 12684992677)) (lf 129206509461699) (lf 7315693605)) (node (node (lf 119309428007063) (lf 3457387) (lf 119309428007063) (lf 119309428007063)) (lf 846777897163571348) (lf 6107586579) (lf 68726792429645)) (node (node (lf 10805829783) (lf 15301640197) (lf 10805829783) (lf 10805829783)) (lf 4094074909) (lf 119311307448473) (lf 1859795))) (node (node (node (lf 7379382255801213173892) (lf 3178773) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 3288670217) (lf 128653061865496) (lf 3288670217) (lf 3288670217)) (lf 47833655337027) (lf 140202699579551)) (node (node (lf 46730922074131) (lf 3342661) (lf 46730922074131) (lf 46730922074131)) (node (lf 12819243183) (lf 136354072559706) (lf 12819243183) (lf 12819243183)) (lf 13758980293) (lf 13208364209366475784230)) (node (node (lf 10404369013426366930962) (lf 3252619) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 104465551376534) (lf 1531274456545771540) (lf 16980484301)) (node (node (lf 10805829785) (lf 10201653272) (lf 10805829785) (lf 10805829785)) (lf 1135011022429847708) (lf 12765570287955625000986) (lf 208915598639164))) (node (node (node (lf 1679517) (lf 3522847) (lf 1679517) (lf 1679517)) (node (lf 58827831894059) (lf 102266661453876) (lf 58827831894059) (lf 58827831894059)) (lf 127008023109831) (lf 999920078052524192)) (node (node (lf 117110136316053) (lf 3473751) (lf 117110136316053) (lf 117110136316053)) (node (lf 797232803100295312) (lf 139654620758136) (lf 797232803100295312) (lf 797232803100295312)) (lf 6375989319) (lf 8121000009)) (node (node (lf 4093878299) (lf 3539325) (lf 4093878299) (lf 4093878299)) (lf 16711622825) (lf 1761367) (lf 16040943791)) (node (node (lf 11476983971) (lf 15301927012) (lf 11476983971) (lf 11476983971)) (lf 17114325151) (lf 51133398294557) (lf 141304358887647)))) (node (node (node (node (lf 1597575) (lf 3219847) (lf 1597575) (lf 1597575)) (node (lf 125905692565667) (lf 13422960712) (lf 125905692565667) (lf 125905692565667)) (lf 14161600707) (lf 16980353181)) (node (node (lf 1187857) (lf 3178801) (lf 1187857) (lf 1187857)) (node (lf 7315267629) (lf 139650460008506) (lf 7315267629) (lf 7315267629)) (lf 1663051) (lf 15772475619)) (node (node (lf 14429708439) (lf 3391845) (lf 14429708439) (lf 14429708439)) (lf 31339638579221) (lf 1712335) (lf 131407546245291)) (node (node (lf 2214846491) (lf 12080021509) (lf 2214846491) (lf 2214846491)) (lf 855786745484361882) (lf 136903762043093) (lf 17248919729))) (node (node (node (lf 188423) (lf 3195149) (lf 188423) (lf 188423)) (node (lf 11745435815) (lf 16912621692) (lf 11745435815) (lf 11745435815)) (lf 117111747289283) (lf 14967070879)) (node (node (lf 82814444134824463330082835) (lf 3506491) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 1433647) (lf 138552693194836) (lf 1433647) (lf 1433647)) (lf 1053955576194228418) (lf 130307497681093)) (node (node (lf 6789122479188201341064) (lf 3342701) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 12819308723) (lf 14295916691) (lf 15906726117)) (node (node (lf 12819095707) (lf 15704342533) (lf 12819095707) (lf 12819095707)) (lf 68723570810925) (lf 16711884953) (lf 2039929))) (node (node (node (lf 630801) (lf 3227927) (lf 630801) (lf 630801)) (node (lf 97318121824393) (lf 98967321215016) (lf 97318121824393) (lf 97318121824393)) (lf 56630687899719) (lf 17248805085)) (node (node (lf 46732801155093) (lf 3342667) (lf 46732801155093) (lf 46732801155093)) (node (lf 16040452267) (lf 128658162139236) (lf 16040452267) (lf 16040452267)) (lf 14832771277) (lf 131407143297191)) (node (node (lf 102814874558611) (lf 3449251) (lf 102814874558611) (lf 102814874558611)) (lf 8120639541) (lf 119311307530437) (lf 9298226494919463764140)) (node (node (lf 2617548835) (lf 12080701492) (lf 2617548835) (lf 2617548835)) (lf 4228341791) (lf 122610379350227) (lf 140754468831452))) (node (node (node (lf 385041) (lf 3178789) (lf 385041) (lf 385041)) (node (lf 102816082665643) (lf 119858847760436) (lf 102816082665643) (lf 102816082665643)) (lf 8486466157489704943750) (lf 1153042465383121056)) (node (node (lf 7822230220957683957892) (lf 3391835) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 3557187603) (lf 14027448523) (lf 1621361843396739112)) (node (node (lf 4093878293) (lf 3441023) (lf 4093878293) (lf 4093878293)) (lf 136901614280857) (lf 1540278906820018198) (lf 17114718415)) (node (node (lf 8338730055520019054755) (lf 15704580202) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 4094042145) (lf 68725718556701) (lf 140754602934462)))) (node (node (node (node (lf 873787397950718084) (lf 3293443) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 125906229469349) (lf 14362484822) (lf 125906229469349) (lf 125906229469349)) (lf 8338874188302428700867) (lf 1826911)) (node (node (lf 1187977) (lf 3162419) (lf 1187977) (lf 1187977)) (node (lf 90673421238059478307651620) (lf 125357748158536) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 12175256455500821782594) (lf 15772442787)) (node (node (lf 10330428900450345598996) (lf 3408231) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 11363464596172608782356) (lf 1728595) (lf 1062978719843958954)) (node (node (lf 2080595991) (lf 13422362629) (lf 2080595991) (lf 2080595991)) (lf 4094124061) (lf 14564384921) (lf 140753462198448))) (node (node (node (lf 1237127) (lf 3326221) (lf 1237127) (lf 1237127)) (node (lf 127005338427555) (lf 98966247473176) (lf 127005338427555) (lf 127005338427555)) (lf 125907840344261) (lf 17114587343)) (node (node (lf 14161191059) (lf 3408193) (lf 14161191059) (lf 14161191059)) (node (lf 7449485359) (lf 126458199326806) (lf 7449485359) (lf 7449485359)) (lf 5167996997) (lf 129757741858980)) (node (node (lf 7969822190145161576584) (lf 3342703) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 12819308695) (lf 14698569923) (lf 139104127639781)) (node (node (lf 14966841503) (lf 16912449541) (lf 14966841503) (lf 14966841503)) (lf 139100906021045) (lf 52233044189259) (lf 17181909176))) (node (node (node (lf 630829) (lf 3424537) (lf 630829) (lf 630829)) (node (lf 6789194545579406164104) (lf 117659019165736) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 118210990497987) (lf 14967054497)) (node (node (lf 86321931657363) (lf 3391829) (lf 86321931657363) (lf 86321931657363)) (node (lf 8781505959783715651750) (lf 128658296356966) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 15906611405) (lf 130857387475110)) (node (node (lf 120407194820755) (lf 3187075) (lf 120407194820755) (lf 120407194820755)) (lf 3825541145) (lf 119311307415701) (lf 69826438324303)) (node (node (lf 2886000675) (lf 13422878792) (lf 2886000675) (lf 2886000675)) (lf 69823216705583) (lf 999920078253867210) (lf 1153060608667254972))) (node (node (node (lf 647215) (lf 3162407) (lf 647215) (lf 647215)) (node (lf 129204361715875) (lf 136351522422836) (lf 129204361715875) (lf 129204361715875)) (lf 114912455614661) (lf 6778806339)) (node (node (lf 47830836387863) (lf 3178845) (lf 47830836387863) (lf 47830836387863)) (lf 1482931) (lf 13893198023) (lf 61030211084363)) (node (node (lf 10805813403) (lf 57349) (lf 10805813403) (lf 10805813403)) (lf 33539064487963) (lf 122610110881991) (lf 131407411994799)) (node (node (lf 55528894275619) (lf 16912539772) (lf 55528894275619) (lf 55528894275619)) (lf 1441185969377509408) (lf 14832853197) (lf 17249067261))))))
set_option maxRecDepth 524288 in
private def p2458782 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xfb44cd80950c7e201c3f984fd0ce617a43088bb7137d000e60b89bb004e00943dc8953104a229c48b800306420c945b482f10f520e641d8899b137e203459a4003982e26ec02c87b912a6209446f8bc3134625444178971023603ec4c08021132e0bfc00189b309ce0f4c3f4861f0c4226ac29985fd0f6a177c347841d135e03a437785670b4e267a273c2ff13122604010834906ce264c02686f50de2267c4d785a70a3a2d92001c059182e26ec3dc8953104a237c5e189a3132e0bfc4a8882f12e2250c07f80fb171e210c40b88a10006139c1e987e90ae218843d689ab0cf2143629987b489cf0bfc5cc4003932e0bfc001800105fa1b8c1ec89af0fd21f9c310875b135626dc29983f58d221ed202cc9a7182e26ec07d805906ba009c01280230f72254c4ad88251056229c4308325064204941fa87ab1729139610f847d8d22040e39b86be80b3305c4dd8363134e03ec012802300b2040c4e18bf3024a070c60d87b88207016460b89bb06c6265c17f89a701f600a40128023000225fc3dc895112a625644ad882f104a20a4415897111be23444308125038606640818857103621145c789b315f2268c2aa8be70aa22d6c2f4859b0a3e26ac4cf86310a19016602c88071385016660b89bb06c6265c17f89a701f601644c38029004a008c000897f0f7225444a9895912b620bc4128829105625c446f88d110c204940cc810310aa215c409881b11b621145c789b315f2268c5f385510b36197428f899f0b22113423e850f09ca139a57cc531173a164c1e9858b069e18e457c4b8f85fe2e3c1e98b9986920d9c5cc4c1b9736268c31d8029004a008c4a98959104a20a446f88d1183a306a483c95f120d30762cd85510aaa267c28f85e90a1b1644339844d0a1a11f2425c90f10470204411884a98372e6c5f389a2982f2fbc60b4c19874e0e1260bcc17101e1ef401380250b52268c5e089971786238c47288291056246c456832506420e641d8839b05e21ea44df899b166b2624014802700422cd43ec87db030a1c8c26f80730d6a1d544d74be58a722f9260bcb53134d30563d58550982710342394c118ec61f925f3c029004a2f9a607c163072d30363a5807298171cdc3d04af993122604010824304822be2443c957110d2be657c809498130dbc3e14c0798061f3a602c4410d791d1e3a7874698072bf44544c01860e0e425ffcafd11c12fbe4078bee97fb08ec36d4bfb860e0f9c1c84bf98a0e1e925fbc4670db12fd60928bf390c220ac4ad87b897e30b6404a4bef86a21efa5f6c36b0f812fae5f488be89cf139c3f24be992ce229a5f3c55116b6147c4d58be58c62162a5f1c967122d2f86488886097bf11043604bdd8eb61b3a5edc43d0ac52f66413895490cb257c4324bd792aa255c4604bd58fd213cc3f34bd386020e425e8c081029a210c5e7c96110cd2f363dc8bcb96f21fa25e4c57309e21f925e3c3bf07212f162d487bc978700a40128bba966b26240108b3497830dac3df4bbf8c7e2cb25dec44300e52eee290855097730bfc1b58348976f0e843e74889905222225dac7ad114a25cc4a14437886e158a5d9c75500e52ec63b887f4975f11b42c84bad92a62eae4b3896497530dac5d24b5b805200945ad4ba786de16745d2c80f0f812be657c863d0b152e8e2ce8ba1900a1ef25cfc5a10f792e7629887e90b26187c2c54b9b8a62164c31d858a97331bac4c94b978c8e16425c7c98712fe1ee44a8882f12e21fa43f384f3171d2e56014802512a2254c417882512e2237c2a889a30a62164c2c5861f0c761fa44e14b918a662e425c9c82f12e21f9a5c5cb8b114d2e462fe85e0971f1d9404048af905a22ba5c6c7710fe52e2e4128b8992a61ee25c3c7490f4d2e1617f836706952e0e41588e49703154448d894111c52dfe4728b7d922222b25bdc96711bd2de64a88b7792e625c248ec91d12a119163228590966b1f6c1ca87d90c2e137c59a4b758fce2dce4b8882f16e325443dc4b6f86160c2400f4883929e220a5b6c5a116a122c641788b096d71dc436f4b6985e62d9e013802506412d662338b5896cb110424a4b638e7e1f625b0c8ed12ae25da5afc4670db92d7634187ac96b7148c2a84b598a6216542c64b578ee21e92594cb29114d2d5617f836b06952d4e2ce8b51901e1ef2448c93b11212d3e17983a7063924764b9891c969b20142db87c0966713445994b4b8d821afc26e874d00e52d2636086bf09ba111259dc50716752d1e1418720968b1da43904b438cfa1c943864b418cfa1c94582870d167f258c59ec97312512cee16e80949673200c3f9441d883a2cde34d801e966b0a9c0394b3389a61f5a598c7ff0fed2cbe34a87b4965b1ffc595c7770fe52ca64b38952924725044914b019602002a593c0cb0a9d2c963ff87f49647058c2f04b219052246a58fc5750a9e2c6658c88e8963b1a5c3da4b1b904a237c2a74b19905e2372584c00b040e2c2258bc60b00e52c5638d87210566134c0394b138ffe1f5a588c843106f018440b8836961f20440054b0d8d3a1a7c00f4b0b80162c26030881112be20d23a3c75100e51d163a3874500e52c1e3d88af2960b0ec43e64b0388ce1622580c081102a25844214aff9086020257ec82712d12bee1b6813e95f314ec29e801e95ef08d436e4af5821e1632579c23b0db9) (ReplayFast.packedGroup 6 0x32cc65bc369028132ce29080a1013e032c6594c95814a028c64a4cb3988a0ca446e813f105e03ec6594cb580c6263405f80f6996723a42ba4cb1803a00642eb863b0a8532be05280a30ed61ce43d14ca58fda15d41e980fb177132663ac87a0991318d43394c878a421532494c5b3125132063ac87e49253285c414ca2f18e620a4640491b86de0d2a414c67d0a4210ac2a888e31052246c64c86b48abb31cc517867d019615745038c87146e16ac50d89290b4a16e450f8a170a4210ac2a888e31052246c35a880918a924a62ae8929140d321e33e8725190e24a651985b5122f1bbc50b455d819631cc644855d122e24a45194c7986ea1efa622c5210a9d24a6517867d18e6321a48bca3700ce01943518757145e31e451d867d1312029405180970de21b8c5058a2b0f421d6463e87b912a2254c4178825125225c448b896516861c3c3f286b519161f2c20384bf052216fc275817b00c2127c622883498fb028c04f8351187931e635186e318f1157665287ff0d46046c63e8ca500c626343ed855d01f203d400c801b017e0c143da86a10ee2194c3f94ca5945e31cc644880d0cfa046c63e8ca4995b09043704cab84821b72654c0a5013e1bcc6254ca5994a288c653c6010fb5329605280a1010e020c2de8ca50aba164c3288672994b16f451d80cb190e28cc35180a50142027c043808300ce018c4c68a1b01ea148c00d86ef0892285c2cd8a1f0ca2188433985e90a9e237441788e90ae611342474c878b3a321c50f4c9f86c61ee2644ca2f0e4a28dc4068c88992312dc2f34c8998fa1c8c51787250fb228da63ecc7d14660e640658c731912283c1ae8b8b97160c92644c32b0652028c04f86f104d2282a63ec11b019631cc517867d010e019c031898d1912287c2cb8c7d143603d400d80bf017612dc64f86b5123620a447185510aaa148c2f48c90993f28bc64cc0a501461c8c3928c9d146d322605280a3191232643918c9d90121e9a64cc0cb18e628bc33e8c86918b25f41fd882d905a2312644c0cb18e628bc33e8a370e4a321e2d985a9142e286c290842b17032e0435a4c738d460294051806700ca07e4639882510ba25d464c8a33193e32745058205141e32241808331065a032c1df87570b6e281c1af8c8701f60d241e983e714761f9c3ac880f0f45328e5ff87d0991307e464e8a0b040a283c6518a070b723222651ca0b1946032c0fc808501060194031835f190e0bfc07d832d079e0d241f887fd0f7d328e0fc8b5a993f32645198c9f19430dac5074c878242011c6434c9f840a0dbc5054c9d8146027c1344afd95fa246264ccc73104a254c0fc8c9899371b8c5154c998146027c3788a0b04d2325e1a887b8992b1fc43d14c938de2282a648c5e51445323e40687d6991b1bbc2cd8a1699171c943e64c7f8a4a149c5854c7398e6282c63f86f11465320e031898d065a0cd418280f498ff31cc5058205141e251446f81f919060dac63f8a1f0b42322263fca2f18fe286c2d68c898de6285a63fc67d0a4231fc2a880cb0661315605280a318a931e663c8a2a9907320c643c5b3142d32161b58330990710ac640c5a9143531fe17887ac98fb16842cb8a170856286a639cc73145607e4051809f0476098a08fc1c701a6047a63dc3d3069d20564b0881496232c440404c79814a028c03380650ee22d5c63bc7570f4131ce46f8c7298eb034c18f4c7383f2028c04f86e30dca1ac41348a33142e0dd42d685a10b72283c50d8a1f140e2eee06b8bba98e30d8c5034c6f86ae0bcc1cd831c98db0bcc5094b57814a028c3ff8b5698d720d40304c69814a028c3d34c678d621542632c35d0f71318e1d8835718c3209c3e74c5f8a42317606b854e98b7201c51d4c5987a60e3a587c6e916ae28aa409c813161d315e22b857298a7314c4ad4c558e461e9a629cb830a9d209e4b4882712aa1ee2628c3b10f9d313e1798c4d81ae0c7a625c48f142d312604087671092243449e45d98f6a106c61b85d90fad311e13682710b9e17340a28149093a12645854c4592be234a1e6c40f099e11221e5c3cd00da0f2a621c5330bc131063ed87d9187f186c3a34c3d8476099a61dc5390a62187261cc775047e1b6a61bcb3309692cd62378b34986b137c03986170ead30ce26d8444986314ec23686d90b221dd43b98117012930be26d8448985b1dd43d24c2b8142029450f859d0ce930a60328067014a1d5c3d34c27805e00c44d086ed0de626d44d88c258d1e1b02611c3591843011c0924b17962e2a843798a64962f1b943738a5a8c1b183458b4c1f8fa2258c417892912861c342e287ac983b1ddc28a87a4983716d433a4c1788ca1b625f3c51d0ced2f0e1ab87b8973b14742494b9985d61e925cac7a705a21e725c7c23306952d6e17f8330966b1dcc36c4af98e461af24cfc9b70e4a26ba4c3cb7b12a525fe157807291b70ddc3e048d19786269a453c82f11d215ca450c7cb10c32ddc4b1482b8ed62ce240dcb610ae5205e4ab88ec8ae32c642b9441d92e623a2001cc1713760d8c0014059843e1afa001c059182e26ec07d8003083a270a287c75109cf0f143ec441d8236009c01280230f72254c4ad88251056229c46f891712ca21845e181251346070c20e84e7132e0c841928b6905e21ea41cc83b1133626fc4008b34883b26244c083ef07ce)) (q (ReplayFast.packedGroup 6 0x281c50d884307ce284a2a1c019003a150a421c5e9108631144728911115a2f04507835507360bcc18f484381ae13a65e08a0e82df288c332806300ce05bc3108a3b09d232fc30e48358b6a285a384c845010113a6511816f0c4228ec33283818b4e0dfe50b80a501462c3a0b7ca230a5219944e380970bd205bc51d837f0f72254c4aa895112ce255c4b988df11ee25144bb88e90b9a173c3f287e90ae615d416484f1034a102405780811086258443388d50702286c3088cd7146d0e06622854d02da12fc0a584a107021c243d6437f82de28ec51185e906fe184450d8363140e16d450b852909d2255c47c89770b9e1fa40a183d306ae2f1c50744e991c223b42a6847b0ae50dfe031806709d105be031806702de0dfc274c61d0b5631c21bfc363140e16d45ab8a1682df288c2948665091a17a43dc895312ce237c0b7861114361534210837f0b6a332450b437f92a225cc4748573089a1edc2b780a5013e123c2dd416f944614a44a8897311d215d42b9895312ce251447b8965138e025c4c485e9146e1f2c3e785cd0b9e130c1cc816f053a13a42048143015e018441a8bfb12be284c40888d306fe002c250868b0f5921660408847127621640804cc98fe60294051877114561b946644cbf814a028c65f4ce786ca31f45054b578dd22d5c5154ce58dd228aa670c531160532c66588a2a99bb0e641ca4c918036058c6484cd18762318259fcb3f0e1d32c63478a26985303ec2ba482f86c63304503810701de32c2246c65709192096412896518a11236668882f091a17a46148bc5146530a651b80a5014633743b8876b14561e9c61487230f962594412895319c2338e3748a1699c3029404f8441092a16bc66fcc710f71337605280a30f49336e1f387f4905f20bc2468087010617f43284cd7814a028c66b4cd381de0502417c48d19a628cc3ea882e99b321843e7482f905e334c3dc8a3299af1e9c3d287230eb21f2c66ac8610fc920be31d8cd1146e28ec30f85e9014a028c4a88953105e20944b889650fca1f2c3ac87230cae1e8a669c48d0b2e2d42668c61109191f56050809f06a20d8c503810f0b3204fa246c48d0c761f52667cc011425333605280a310121e92665cc3d1415331e06b83208fab194c32b87d50f7a28ca490c95712411f5651d8cc70faa283a664cb87144d32be050809f06a20d7466447d5891a18c45118a1b0a46195c657861f0bd20294051835716e220bc47a89710b9e1f943f481430eb20f4c1ec8a13060e0e443ea87a2998f12343188a231436194c65785e91476187c29180a1013e331c4178951192e327c664ca07021e04fa663c8f512e2173c3f4814307a62f1e17f87e907b22f1c5094caf891a019c03186310c3932863a486be8d43006400d86a0966f23ac4b389449633035c65049298a42115c2158573163215323fec0a5013e021c4e58067131a11dc224848e8bb31ff437387bf141632bc1bc83751252281c06b8a0e8baf272c4c68699166d12362eb8a1b143e148430f85e9014a028404f86530bb22c7c5198cc10f7225444a9882f104a23a446f8573188a153422680cb084204e42468a07142e035c22b842b141e28ac5138cc585fe330e34787b49983028404f835106c604fc5034cbf8f4a1e9c3b88749197b28ac65ac6e3144d32ce1cc87ce963f195c3de45718ae231123bdc2050649176607d8a1b143e148430f85e90142027c32b877b141e2c7c51985750bb223a406580d7105e281c4a88c9702812c7e50d85e90c3e195c3bd8a0f01f6287c2908cb3140e035c58f4cb38142027c031898d020e0dc407b81408ef71dec6598bed146532ce07d8a1f0a4215d4474882f11ba15342108cb1060a32cc65a8a170856289c198821f196f1bd45054cb5814a027c24a4cb3814a027c1b38a0b0dea125450b4cb18142027c04189cb196e04623bdc0fb143e032c2ecc521163d175e50d8a1f0a42187c2f480a50142027c04380831396019c031898d0bae18743288cb11002194c66085d90ef603ec0628cbd003e105c208848d142e32cc1b4814101962c7a659c0a1013e32d40a0836d06e2282c37a8a32992b10744a8477b8f66325405280a1013e272c4c6877b140e04e405f8cb5003e236c1b98417082228cc505848d0dea285a3bdca1b0f6632543ec877b188a032c06b8a0f066601944c683670e9208923bdca1b0f66325430f8cb311ba20bc47487f50722284c6628a0f07361dea659c8dd105e23a430f87f10f5e286c29080a5013e15cc226833d0dc232fa64ac0a501460d243f887a48bb3175c660806700c6194c30e8083010e19444008cb114461ecc3d78a1b143e187c2f487d5192a32cc5038cbd06921fd43ac80870bb2330c474882f11ba331c62f8a0e998f23ac41288f70a42271c4c48097010a01941df832714260a1438f8a2f188e23ac412892b11d220bc46e854d08421b0c513867d0d5a1c3a661c7f5073202144e5877b1986283a662c0851396330e1a783670ee209123bdc52101ae31145bf877a9983020c03180c702cd1dee052809f010a01941a8831f05e615cc509844d072e0a1c3bd8cbf9456115c2498a16997b020c4e580c5023132ce3d78a1b014a028404f89cb00ca26346598cb502720504062801f06da0dc420b8411044628cc24686c31977285c65cc6ef144d32ce50f80a1013e) (q (ReplayFast.packedGroup 6 0x10be014842e8093008c02440db804a036a609c043182530ce0188c32985f00c46174477808611da238c04308e111d6021847488e7010c2394051807a0142079c02d01e503d601680f481ef00b407b42ef81460bba0e9c0a103a5013601e804c809f00f40274b3b80862cea08cc03f02311116018844481f300b407c4229805e08a2122c041048911260188448888f00c4223444b8062112a113c02f044d08960178224844700bc1114d45805a351267ec4cf19f90f3601883cc90ef084c10d8286902319ec34286870016082c408895f10ed35d61838d3296bb01c41e8494592ce25145ae4d738a1213ec3d24d718f3e13f43d34d6f96f231926b6c04b092524be4a0892e92cb25943dc4d6b904e322a6b4c04b02811c5e38b86be9acf0c74454c95711513596294881a9ac71884556492b92ce24aa6b0c43f0d8925964b289529abf06e41c84d5d8a522aaa6adc73b0e7a01ca6acc1790f9d210642080809aaf18ec3fb4d5587721f3a6a9c0d307720c7a6a8c179063d20f6030890d1079353e31085290ae535360c7866e9a972eac4754d49889a162240ac8150015351e1cc838e919b25844664d458176060407b41f183e207bc1c74d438f621a4434a8287071d3506025849492cb259c4b287cc9a7f1d6c3f24d3d85060e3a69dc4350d7920be187882e9a7314e43da4d378a522ab269ac43f0d792c561cb838f03062c52606c74d181934ce11d83469a6309041a74d2f8c561fa2655c69b195534b623884f90a0e1e82695c3e5167534a630d861900e5349e30a861700e5349603780710791348e0df83f09a430cc4196818d01e9347e1d08a9096932d2468ec0310d81346e4a287ac9a33085435f4bf180822fc268bc77907d21fd268ac2eb0ef21e92689c7791a230fb43fa4d0f805a00c42b44d0d8b3a1ef2685c5310b2e159a684c8e514561b945134d0783761642682c3ef0fed340e2f085e3083612da680c67b0cfa2b7a420c95f108133fe1b787be99fb103c25b4cfb805a06343a34b378f5a2cdc2b94c7d805a00c42b54955945633ac51b8b191466289c2f486f1141632943e5896912ae255463e87b89273257c49c4cf985e60c7267bc3e7069d33d639287ca99e70c1c1a74cf18ed21b62605c0a501461da46054ce197fe1532470c95711c12c6658c8b5099af284c615c3070f692c663328ceb163124664ab891896331efc51b83f302de17a462a85fd0b6e286c50385210f9625a44ab88e11632153a5bec8f1122225ec3f2485f92ae217a1f9c3f3146612344078c2a87e7287c67583f316f932ee2ca8ce096fb123405280a116fa19d42cf8cde96fb05bc29c848d0cca162c0878cde87e732ec66b8a3b146e029405185e912a625544b3895712ca25dc3e587cf0e462df43d1875907e61f9a65dc7b9146e2df467841f5810a01944c689cb03e92df62f4895312ce25940b78539091a19942c58589022a31445078b7d08ce331465d4b7d8a7228ac37486e3142e289c22f8b7c99e328dc2f487b919df254c4b3896518aa1f2a676c0e9065d33ae300816e99d31ffc65f4cd7891a029405088070cea1fcc2cd877119ca285a5bec98d1396007c5b78b2e961b1b8c3748a27142e16545be41f583ea2c341434cc98106018c6644b6f931a272c5b74ccf8106018c1838cc986160592474c2ff0f6920be060839082df123405280a100c6019c0b7882f11d2187265bc10f140d32be5bc87e4905f184424680a502de028433a880f14661234052816f014219d45118a37105e289c04f85e90dde1b8c50b8a2b0926201c22684671476287c3108529194a1f2c4b488ed92ae23b42b94ca5814a028c39187250f421da45174971846a1b6a417c16f12e2018c033861d105e12342f48ca5146632bc5158b7d8dd22df2657ca330a6228dc2c48467142e32bc65b8a0e995f31444b4895712aa32bc3dc4cb7946632dc051809f043e0d9c1344ca5814a02844078674993b1d643f34c8186020fd2417c48d014a05bc050867518b61234052816f014219d45e3816f1446287c2948621105e25dc4ab88ed12aa15d43dc80fb198120be031806712e205bc30e8a23143e14a43108b65142e1f943ac882f12ae23b4640482f92e228dc2f489690f9e0e644174c818ae61ba42268a2b17531a3c36c4b7d96ca285a417ca1f144618840b7806300ce25c430e8a370bd22df44bb897512ae259c4aa896518a2283c5d48a33105e1ee25e3c80f14652e1e1e983d9199d2df6042808300ca018c04380670fd21f941e983d90eb2284c183838f0722059c00c801b050e12d434887370e312d96052809f16c92d5e2268572961f05045034987930e15324b8c16f091a029405088e9901a19d2472c749014a028c64e48df94160dcc50748d38a6216220b7c48d00c6019c332816f143e30ac2c9859b1466187450b86ef1086289a433c8e516fa0c7a421c0a501462e1a2ecc3d90fcd05be3328a23091a018c03385e90a5205bc51985a90b6e16cc50d861d140e285c4218a270856153446e897311d225c42ec8a3b0c4224a45158ccd10531d646528a0f01ae1da441445d98fe61dc42ec8a2a908b206c3f2484382de28cc2d485b3142e16dc5038a1b144614a433285e9108628ec31084e901ae311446e897311d225c42b9844d08ae28ac3478c810db1210e332816f146616a424687f70b6e) (ReplayFast.packedGroup 6 0x15ca720c111069116e62dc87c29c7f13fc25b4e2f9c5e177a71ec7370d7938ee4a7871e9c7303646224e378a820c2c3da4ca18d1e328271acae70cfa2b62719c3091c631a7c3da4b2f86122cba717c1b90bc938b641d88749c57125c38c4e29847a0d1a713c181017603ca1d2c2f307492f46179831f070a0e0c06881a317a1354639f87dc874b0e946a84e25899620da711c39b070931d617983a518e938861d487cd05260e0a70fc3e107be2bfa70ec383070e0bec0a64e1b941e004c00b8015126523b64bb845711d938663478c049c2f1104612419f98a221843f440af833e02bc0a64e1583d61ed2709cbcf0299384645488b49c1f17e441089029c1b00544864e0b802a251a704c7b913f12bf657e87cc9c0f1d6c5704e058e0a09d2011c0250046000c0904e0388821b12700c10f027937fe2208562874733e41d18dfd83f62c2a6fdc43b0ac537e629380d10a9d2f263148bc889e313c42b9481b8c52206c60844259082109457f4df78cfa29f26fac0d5024937ce3ed87d90eaa18326f8c5a31b6910966358425102937be340867f102937b621086c09bd71a4435f4de983de0a126f3c5390b4a36d26f2c521158d378e184830b128537860878ddf8b46119c2c64ddd848211bc6e64ddb88561542212c525084a15326ecc67d1581375e292868910d937562908574913702a40a6886b11360b9a6e9c52110d9374617983a51b9f036418f4dcd802e004c0204daf8d821af40f38dae82071a3c0814dcb8d1e1afa6e4c61f13cd2f461628bd08e8b1d143ec4dc78a0233f2629cc530f7137163b087e69b8717ac6be4dc1884215426dfc35b07470bcc1d14dbd8a4a149c4094dbb81ae28f2297c52f103136e651489f1162136de37a8a9e8b3314c42cc8db5821e162a6d9c6890a5a23226d8c6c10d7a36be15882229b5b1d243ce4dab821e0d221d1c3a31b53080418e4da78a5e14b40a38b009b4b0d843dc48a7914e25426d1c82d12f93686341875b119225d43f24d9f8a0e11c26cec68f0d79366e1f083df162136663d883489b2f0d6c3dc4d9592be2ca45e1429f84060e74172826d053d364e07d83489b2305245854d8f90a220e249ec93d0ecd36362d687bc9b171ce43eb4a239446005c009801511f53626218800b119d361e17988c8967b22e459e8c470e1d35e66bc814a853f1ca414f4d8586e21efa6c1c3090489360646489749aff0bcc3d688af12bd35f6216854c9af735dc3dc4d79979e2bfa6bbc36106ae295a68ec7b912a22ddc4f3495f8736257a68dc4fb0a0a124a618c2831629280e56e86f114d927fe606807308861b0a4fdc2d705b607da4fbc23f0dc127ce1418d5b0e350a9e39082a7050927be021803f0b1927ae282847693cf0f643f449e395d61c9456e49df805e34724edc02f005a0cc24ebc69f06061ed24e9c5350d3a1ed24e7c1bd0231272e34c86d880a3027c02849c98ad2063c2b149c1860a14dc3da49ad822a0d224c6c2a10e352616017802d0669260602180410dc1253e0f4894e92e708145a7496786e2292a4b0c331065e0abc112495f85e60d4c102831c92af12cc20f42a78e320a9c390494f8546088a4a6c6991861007e4d4801e929726944a54949938225224a3c9bd128d250e4e28942928326e44a0493b934224ea499c9991265249e4c88926922726d4489491193622442486c995121924064ce890091f726b447d4095931a025247bc98d11ed23d64c588f4807b00ac01e4033930600ca45dc021117501460158050809b00ac026404f8056013a024c099006a012204ac9850129005e00b8094802b005404a40138026025200fc9e7003d252e4f1801e929327fc00f494793f6007a4a1ca03003d25064fb801e9277277c00f493393ae007a493c9cf003d244e4f9801e922327bc00f490d93a6007a480c9db003d23ee4f5801e91ef272c00f48f59392007a045c08b003d0226044801e8087010c00f40418082007a01ec03d003d00ce019801e9177260400f408d811a007a01fc03f003d018645d8060801722ec0054081921a020240fc90d103d20ee49d883a904324ec410481d9276207244dc93b113520664a7881891e3253c493487b929e21ea42bc94f10ad21464a7885091b3258449948d592c22402465c96111a922364b0888c90f3258443c483f92be20fa445c95f111521fe4af887e90ab257c42a486d92ae21b2464c9671a35211e4b38846918f259c47b48b392ce22ca426c973109922e64b988f48357231c0d548a3918e22e2431c8c710c505f6488817c816f244405b489f922223ea44ac91111e1102e4a0840a853f250414f47ad929a1eb2437c94b0f5921b64a387ac909b250c3d6484992921eb2346c9130d1913d646c84f48817232c20548479192102a17ec8a305f920fe44f82fc853f225414f41ab90de06aa0bec86d02f902de42680b681032124040483b908e0202030c83f00c120e641c8060904320ec030400b9042002a40fc81f0015207640e800a903320640054b478d3e2d1a414c521105130c600b8c309a5b010c6964c918a823242408c0271021047e1aa811e97bb1a0c5ee4d2b808634aa698c3091a6130e634d8c38968b1a5c5a242e7813a0b9a0e4c09b0391037601280dc841b009c1064209804e0822107c027041d082e013820a820300dc080422f807208ba218c0290861)))) (q (q (ReplayFast.packedGroup 6 0xec44a487491df13c6e78d87231df10aee16382ba83af07840eb831c85770aec1fc4f1b8022003c0068ef90e9225944a44f1988462c2a78bc63f0fe53c5631f80949e27109c2a645c18c7e1702788c5ed0f9d363e6c780da9e1f148c2f6854e9b530eb46d44f0d875a0c7414ac29507f13c2e1408396833f17b4310819e9e130ec41fc4dfd840237f26e7c3af1b9d3c1e40387f297af1ee45eb83fa88a718a422985729da3225c1734565806200b42c985310ac939be3f48bd5109520061d88b2889fb151403580690c2239bc40087db0fe60f2476887f70ce60fa41f584fd0129219e06b886718bd3c16725831e9e0725a46284f019c8e1f3277fc2871dfb1dd416986da9df71d7c4204eed806200bc3758eec98b309ac62c4c958f7232542bb4ef9806200bc36246b190de1eb45c188af0aa21ac41904ef7806200b43038ef58a6615aa779c0310056197c6134d0f801a0044007894b0b5639ba2cbc5970a62343a778c011001e00342ce85b70b6626a449389a11ddf10ac762449f8022003c006894b0b5239ba203c407093d3aae2918eaa98fb14cc63e4eed984a26d2775c04902413aae06b8eaa9dc321344a84edf8a46153a622ce0107f605d40b98c449c0305ec0bb8c44884b1ecc21249df8c6a1fda4cec3a712c910962cf858a8673003400780111dd600340078011133a269419c89c505fe24cc1cd8424933b2674770433b85021c6a19cc80706760044007800d0672251c3d889df13621b8c37889b517fa265219dc33b06a23804008800f001a3b7c4e2875912a22ddc2ec8eea9dbf0044006800f0ee2244c19c89470f62277c37189b08d4f2eac35387ca9db7152c1904ed38ed22fda353cb7b11921a9c2a64e018022003c0068339174f1ee44a3433b8022003c00682ff12660cec4a5899d8022003c0068eeb0022003c0068339128e00c401687b30ad617a41ab839b0f72254c5d587cf174e25224c2c7730db5197e28e849486770044007800d05fe24cc4c2833a8b83190404a433b801e003400882ff12660ce44a3835705e20cec59489268677003c006801105fe24cc21289c50672251c1ab833b0b82167c00f45c186760044007800d0672251c016802b0f7225444ae841d105a170409b80fb1baa187c1a187f68b83070c1fd83d30cbe1fda19dc011001e003419c8947005a00ac09e80fb067626a43dc834312a21fdc20e861f1ba91096183899d07b20044007800d0672251c1ab82f11316260c01087b912a625444ae8b7b17d222cc5bb882d063e0c746e88383070a1f9c3f48bd507f203440ec8295058a068c5e885c108492e9e3d98031005a18442b546818ef23b7a33fc67f0d02204a4c2c39b1dd50cee016802b1c010ce619c8031005626142d084950f7a1f0c19c87b3067619842c549858672309c5d3899486730bc4008800f001a26a419c8949130a3b4c4d282ff12663ba44938edb1362203c3de85b3134210ac1d88ec49dd70c1c4804ee98b6e2d42769c7b30b52343a4c2c33900d601a41a88ed313320c044c24ed386a20d544c88ba58b6e2e9219cc06b00d2202c19c8ed29dcf18844e2433990160044007800d067224ec772c5b30f790ce630889a51352202c0068011001e180447d8ee31db626c429085e90856153446e841d0f7a194c19c8621138a0cdc3fb4ee390161efa19ccc570ae626d422683389dc30bfc4cc43398f620ce436e4edf8eee025276ec2c916213b6e3d889de930b0f3c4c24ed9885a109c5854ed7909a258a76ac5010bc93b4e3ed82ff060e0f22768c1d30cbe06c43fb4e6b8b2639aa3a1c7430e8201ca767c0ef065d3b36037806d0ead3b2e1cc83329d93116422d8b00878b0f141e3807292ff1f643eb86bf032225fa763c577119223aa75fc2af1d7d3b1629080d71d87219c2a84ec1881a11da75fc18307a13af61c882a5072d3aee16081df04e53ae61da81c708013ade3d4831c9d6b06cc0e94eb38d020bd44364b0983fe2c22678c69719e13ac61db87310f993abe34082f511913ab61b583469d4b00ec41b8ea49d570e9c2f68ea9863e2dfc2a74ea78d321a6c4a04ea589de06a457f444f8a56113c2bb4ea384760dbc1324ea1819a0bdc18f4bbd8ace15a40c88bbc854f1ec41534e9f802a005c01f4e9d8c4a304274dc7690db53a6601680310ad93a5e22186bc9d2b18943f24e938c422af2748c40d08893a3e29185ce9d1b20343ed4e8b9d120e0a594c0d718ca2ca418f4e8983b20a3c13a484588a62112743c1dd04153a1629085751d0732543dc4e8182e2383a73fc0d7024139f645a89771cf923ce091886311e539f61c187010fcd39ee4b188b90b9939e6451896e9cef154473acb8310dd31361aa8c4c9ce714cc2fe85669bb7035c6ed484b909618b2738c41509fe11c2736c63d0c7237325d9c753176539a67368e689cdf00b401889a50c2215b2736c0a1014a123433b4e6b8a62159a734c0a1014a19d2733c03b006e15da732c5d50b9a05240a285eb1615398e3478bf69cc3169c2fe85331bfd397e2cd8b0287570eac3e74e29861238a272ec29b0f99396e39687cc9cb30bec1c24e578ac6395620784cf088d394e291854c9ca3113c7224e4f8a66181c2b34e2d9c5a0722702c1e51c093936454831e96af14845ab4e4b98063142724c3591899391e601831e9c8b14ac2b94e438a42) (q (ReplayFast.packedGroup 6 0x346934b15801a2c525d3c00d1ab52d2e0068d209613003462049bd801a30d23a3c00d0e8d1836006860c936b00345a54073801a01ca4d8c0a5014232224d0c191030a0e4a4c8c00d0f62010402189991222264436e8913134216b477849a1801a266402080430f621b7448989110dca24ea4c8c00d128e23dc3a3800d128e1ecc4c8856309ba26642238567008600f40c687db09261e544a349998e92251a4cac6210fc92646006894711ee30fa4c5c4cf0969260e341886c928f1844647490d85460a1247dc18502cd20c631583dd0fd51f4e1d887d28cbf10b42138b08812b15dc277857480d7070c3394069801a010401f82f105e633dc480402183fe0bd41904011822e0d22007ce4b169d003603489b10022003c0068095004226441b8836d00d6251a24fc6970efe0cea19cc51d0f410086008800f001a0254010899906d6251c03489b106ce01ae378890c80631cc4015c3b30f9900860068011001e00844a5811b137a01ac4a4802b17b2127c5d3402d836a0462015c02b073200340078011023600844a5806b129225a4016402f836a059a016cbef1d1900ae0068011001e00844a5811b00d6252424f896911820034008800f0042252c08d806b12920c4477189b5012a26f419c8031005a00ac017837b0476098c170840107f2070c1e9834f17de20342b58e6b0f5e273c36d87d70b2f1e34339406b86223b8c4da809500d6165c4b48b048b2f3b8c4da89bd0022003c0068bd9174e0044007800d1e36243461385ad1de501ae03489b10022003c00687230e4a25043b4869717fa1a5c3b4806b00220dec2cb8cf10db6090c17787a10a3a34b2010c0d700d226c4188811b012a26f4018802b0022003c0068021075a2fa44a988fb121a0dec379893b0b66197a010c0d700d226c4188811b012a26f44c58011001e00840068831048e08141bd899511c6239c59088af06420c943d48399075e0ec44a4898300d226c435a872310121f624cacee3136a035c41880950622046c123837b132a33442a8499580d226c4008800f001a148400f89950de62682668c069136220c404a83110236091c1bd8011001e0034215893b0b6601a44d88011001a003c215893b006200ac32f4995806200ac23385a10921260e2168cd090633b8c4da8095137a0044007800d132a0dbc4a388fb12a6256c5f0883091f70044007800d012a0dbc4a389bd0f7120c64ca80d700d226c4018802b0022003c0068b7b17d220c41908dcf03fe23ec216842b084e24ec4c1801f08ce166c24848fb96f608ec03489b1006200ac008800f001a00bc2a885210dde007c49d846704c6123c3c986de9063035c03489b1131600843d58551085a10ac21388fb106231ac02481c70249260e4c58983004231ac41b8813106603f477543ad875a081c1924ef788e61642771c06913620044007800d012a3b8c1b78ef18dc6251a5f7c011001e00342f4861117dd3b8e03489b10022003c00686e712190f5e0a383d703553a661e987f699a3109c47d8c6a98fb189c3f44c1187b226924edc117069d27161dc80d3064926a63148c108f0314a43c049a58eb61f9a499c2e10f4123ee4c1802105ee0bd4409482585c20fe23e0c51d091d0256007800d002201a44d88095128e00ac01786f1132a099411d86e312251e0631085748d5f145c3ce45c18eb21c6a04ac011001e003404a8ee3129102564078011001e003404a893b0b661f1204ac9bd012a2694007800d0022276c49983b100d226c421587c11de216dc3d589270acb035c2a888e711c222bc4b483250d5e2c1227ec8e11e05025604a880f0b521f0204ac00f001a00444ed8933137a251c04a85650bd218446688948812b0044006800f128e209449380691362276c4998545137a262c01089a90f72254c4a88bab16ee13f44a483b11916250447d83d317ae071c04a89c518a22c147768eb10e5e383a04ac3ef07da02542e087811e0d23ee008800f001a251c4de89a90f72254c5d58951083a2ddc19c88fb138a0d244e788070fed23ee007800d0022276c4998069136231445828eb10bd21cbc74c85a713423bdc63e88fa9def262c4c180210a523bb42f9845307b63b9e1ee8b1089fb0044007800d128e276c4de89a90f72254420e8b77104a0ce477b88fb0a523c541a480fb139e15d427e8ee69e2b0034008800f1dee23ec1e98eed138a0fbc27e83ed1e293bb631087e89a1f17a462848258b56003c006801113b624cc2a289bd1d3217a43dc8d0f12a620944a44bef98a225224deceed17de26f24edc33913b53c7e40787be9e3700ac0178ea29ddb0d4419c802d005e0d5c19889989ae714842bb4c858bbe142438c4c59833606743f44be5821e167c5f249b9904e2c12034c031005e01a43a486c48d030b6412240698d022714006800f0022252477689bd190a24cc19c806b00d200c401786c507a21c8c39b86c1184a2c144dc8679122625ac4b1875b125e2ddc2ec870f0fce316448046819dda26f40358031005e200c3df8c2506de3c6c1f683ef05de02543408d731671321619c802d005e321278ec7cd1df32eac45f4eed8022003c0068ef91dda243278dc339001e1fd43fb86810ef206f4122834e9df3003c00680111e3624cc1ab8ef89e370ce4016802f06ce0cc277cc011001a003c19c802d005e3c6c1cc83331266) (ReplayFast.packedGroup 6 0x19c2bf86910d261a5425b88f70bbe288c6348a1f18da281c63c8a1b01c632a42b5491d923a1ee263cca070a521a4c34a88f7014e1a4451786d314661a3c5158097131217b463c8cb10f72314c4a98b7b175625146438f110f96132470083190e5a363a658c0a1013e0d44083813698f317b43698a330cf202140418087019603847878c531c36237478d8313109931b62bf86d31466028c04f8c790106021404387af03ea019c2bf86910d2612dc2ef8a2318d2287c29486d314661a3c515869511ee01941438a2f0f8e1ec403187b918da254c50d8945195215ac05d80e91c360bcc50983d1072932a63698a330d1e28ac2208ce298d3020c04280870f5e07d4033857f0d221a4c25b85df14461a3c34a88f718d2281c6548c6d0b26286a654c6d31466028c04f8c7986a20d741b28a0f1416087c1344c6d8a4617b43698a330d1e28ac3d887b918a6254c06580d71756283c78883990666087c3758a0a8aff1f1c2bf4c698f5e168c0848ef6826704cc07c497b8be21f2a3f7c5a71e5d175e5f48bab07723564192457f944e1b4c51980a50146027c03386ef0dc6285c5158ca90f421b4424785a71e6907d63e381f50afe32a432e8c688aff1b4c51987ef197a1b4c51980a501460214043868f0d2228ac3c486e9142e15fc3d041f58da628cc0fa8a170dd21bbc65841f598f21b4c51987ef14762c3c50f861f0f8e1ebc042808300ca021c0338631144607d46ff8a270eae1b4c51980a50146027c37187a109261b4451541f58da628cc5178a1b199a148c2f687b1193e281c63685d703ea28ac3ad87e512ea2eac3e78bb7073225ec5094c6d945e1b4c5198b0f143e1f1c3d887af0142027c042808300ca018c0438019050e042409c80e11bbe351470d83d114560e546368da0999b148c2f6895312a22eac4638b770f9632d62e686ff0fc931e63698a330d2e1a4465e47ef8fde1f1c6548a2b18f2285c2bf86b78da632d4519457f814a027c34986b7091e12542bf89ea9953019403386970d1e1d5a63cc6d30dd228ca4d8cbb714251ff60428083010e17b431a8a228fdf029405187a10fde1e9a369c0a5013e021c79986d3144e1a3c34886931362285c2d08477091e1adc3fe49b18da6289c348868f14563ccc58c80a5014602840428083010e239451b87fd0e4616a4407859d0ce6286c3d28a1f0c3e14843c48c57136223ac5118bab18ef17b43e547fd814a028c04280870f421e9c40187888f77167479946d38d463ccc03387bb0b5a285c79786e50da628aa3ddc6a31e66029404f80671e6a1b4c51586e5142e16843fe46d38d463ccc051809f0d2e1a6c63b86d30da232a45058c790f76099a63bc0a5014601940338ccd18ed1ff63fe8419091d3be677c83fa9e6b104c2244f33901e39a2798c1630bc93cbe20984469a431dc46664c7980ca31e41138d209e5b14a46c08eec9e532c3c7948a3a9e57032c6294f29900e39a2673c723137132be051809f04760db41334c938a6a37ea5b7c4210d792c3e5878a171e4a28ac051809f16de3ca46498a1b0a423c9451580850106021c4a98caf16f62eac3108ce69e532c3c50b8f251e5228aa673cce7144617a44aa86010a9a1a3c51b8af988422be43e54c939e46324a793cf270f95324e5878a171e4a28ac6738c93195e3ca63ac86ef0dea289c5058ccb8d1e2ff2649cb0f142e3c9451580a3013e2dbe3dc86f506a2332a5b2c3010f692c3e7928b0f12aa339c5138a2b014a027c0338493092a1134206844916ca1ee44a88b77083a15e407d87e907a62dbc1a7823b19253c9e39187a099cf0294050861f0cdd2d9605180a1013e0214041808706a2339c503813f028202e407788f70482386c133835b14152c3e7928a2b014a028404f8b650926125450d844d0842148479388eb112a2dec4ad85510f72032c1a88ce7161d3c9e2908f2514560294050809f0ae615dc30f80fb0cde17a42a68b7b12a61ee41a8813f19ce281a792c56f0d8e029404f80870dd23b0450b4f238bfa05ba790c0ef0acd3b062498ec109293c6e3e7896911c22f64436854f062e1ee278ac82d07f13c0e1a5868106913bce141871e86ef0cc4196818d06ed3bc6180832d16170eec1de80728a970c0c34a8331065a1afc360818d09ba0dde159807286eb0dd41bb804c83b7108c2a58325063e0a6c0ed82f7161525ee1c7839507a6050c3f68e8f113e25ea775c6950d853b8e26f819100e514be296852e9dab05fc0b34def918e173474787e909da0684054816d059220ec3848aff10d620646f7814b05f223226bcce9f0c2e2fbc3a383c10fb117562ea85cd034205c46bc4e9f8fb61f5c1e187469cdb14742d3866c9c9708e436d4e458fce2f5462c82bf15fd37ce36d86d908c209040214ddd80c224dc3994dcd8d523ada6adc5331daa310a4e7c0c5139d249e5038015002e004c4934d298f660d1c1a581bb0231349e19880bf16953486051809f04c50f162028e44801b00341e24cd1801a39b2644c00d1d3d2ece0068bb28e8700343a14745801a1d124bfc00d12fd2ef60068bbc988300346f94c3f801a377261ac00d1b9927fe00689fe93e700344f94c31801a30c2045c00d011502260068088807f003401f408d801a0232020c00d008127be00689ee808700340214981801a2602613c00d1a5130360068c0c97df))) (q (ReplayFast.packedGroup 6 0x360c1a641db829e39a42db8a330b6a0dfa0a7ca0711ca053c64f8a32829f177451d814f1cd2076c2908a07009228dc05280a1163216cc3398a170c3e1ff448b88eb0aea03ec4d8896911c2317c27449b198a22edc5078a1307ce2ee248bc52102de2dec5d5854d0f9610842158723122d23960248a37029e177451d89531756239430f80a5014226c2353c6a7086123964a98bab0bba28ec0a78049146e029405088e5136319cc2f487f707ce26c2472c8c71756177451d8049146e021404180870c6a1ff45118e8f1e22050c1cc8bfb136117760a780a50146028447286730c3e17743f287590f4917760ed856f0fc2021c04180a50142053c47286730ca2012451b854512ea2eac62a85dd0f9923960a78b19009228dc4728cdf146523962f48cee8bbb05bc031839907620e845078a1306021ed42a0853f0bba03d447b839503d20cca0a7cbc7140e0d8c0ed87b912a21484636880703b6012451b8a070f7225744168951083a2ddc3db8083010a021c0a785ed144617a4290856f0a8a05bc4e3809714762c3c638865d0b7623943dd891515fe1f9c51582bf0eb20fe46f983a10a822c8c50948e5940e012451b87b912a62fa40a785f50bee05bc04b80850106262404388370766259447287310e5a0a6c5138a2f181628ac3758a0b00b2386c639c0d7064931c607f862b0ae931b65e48c5a89e313cc2784bc9883a2ddc5e44af98a822c8a3ddc9c7012e0f6c1ee8afe83570864199414f8f76076c2908a07009228dc0b780971312203c4038a3314760d8c64f8c5312a625444ae80cf01aa2dec5d58b770a9a1f3c3e58bb70842132414e8723104220dc435814f035624545158ca5122f1af45134915938e025c4d48aff10670f6c3b287e6835703fc3158c5907ba06aa3ddcc5b03b618842908a070f76289c5e389c7012e262464f836310651eee0248a37140e076c310852102de203c5198c9f12a633345bd8a2f0a9a1cdc5b741db943e076c3dd8a32908725dc4ba88e117562be42a6436597fe3c3a0edca0703b6289c1b18a1f009228dc4e38097010a020c4c4808706ca187c31d86311476288c2f685230f7220ce629895312a22dec5bb854d0fca109c6f7436587e6287c05280a1191a19ba0edca070a8a210c1b283f3143e012451b89c7014a028404b80850106262404381db0b3619bc30f863b0c6228ec51185ed0a461ee4629895312a203545bd8bab118e2ddc2a68f110f963a3c2e687e50fd212fc48a41db83b6285a246c4b30919076e503854510860d940418085010e20cc50f891718da288c29c83f3009228dc0ed8a0f02de17843da83011991076e3dc895317d22eac5bd89c7012e26241d88c1518a22c1421485f703b531b60248a370a4617b40b787b912a62dec5b7854c922f012451b89c7012e02140418989010e187c31d86311476288c2f685230f72314c4a9895101aa2dec5d588c716ee153478887cb1d1e17343f287e90852245614e81a109da3b72421c399140e0fcc50f8049146e05bc05280a1010a020c0328063010e31c442187b912a62dec5d58be91e221f3c51185f70bea18c429c866f0b36285c48a8a0f16ca0f3a48ac9c7012e26240ed8c1490870e64421483390660e6463888e58e46210e0248965146d20ce2a283650e46287c0248a3702de0214041808712ca1ee41d083b112a6284c5078bab06021f2c2f68d39144520a61d087cc86cb281c1a8835d06ca283c505821f19051c461d983f8809320347348711105228cc0248363140e16d450b8749197101264148a331cd2210c5138049191a287a024c0a5014233ac33988e50fb620a45198a3b0c3e012450783bf1a3a284a024c8291466289c7348b710092286c2d38916809320a451987b9105228cc29080a5014233ac339861f1cd210742ba87db07321bbc4ad8be112a62fa45bd8521138e025c4c48a170b6a281c07e80d718be15441928021084e197c102881502ea20cc024812491cb20a465f8a32905339a42d98a171052348468448299cd216a450d859d143e16dc50385b3142e1c4405280a119d619cc30f88e50e72289c2158a3b0e4602940518a2f18e619f435a86e5122a1e945158b77083a20a2388cceb0fad04be5178085010601944a9895112562ddc3f385d907a62e1c5098ccf02c60e3c13582870e1e1c440f88683092e28ac09785de98d323dc2388cac825f34c429c8347025e0462369c87103911ade05280a10cde18c45878a1e891b0a0c47b41f599820d8c65b416f8d6e28ac0fa8a2700ce123479a86d3146605bc51b80a50146027c3778a17091e1b4440687a48d6f07d435b4c4b866202e45a54c1586ba2ca406b8c1492ab106423947ef852e0fe2246c955143e07d451386d31466019c2468f2f0fde029404f849308ce326a4aac7ef0da628cc0b78a37161e33a451d47ef80ce07d43f7848c8abb0dec1a5448d83ea289c0b78a3719d61ebc2b585630aba1ce464741f58d1e1a440b78a37014a028c04280870e921e843d387ff0f1105be3698a33014a027c04381f50bd20fcc2b78955145631a450d8c6d0d2611dc0b7896911c2321c21086e9189505be63686950d2623dc0fa848d02de019c04386911922284c2f48bb698db1b4c51981f5197a2556363868f12a931a679181f48aff058c1ca41f583ea0284052866f03ea1ebc0428083010e) (q (ReplayFast.packedGroup 6 0x12400a8013002e24026f9c0490e9234d44bf44df809211046ff86bd0d82272426f82b100e537a627f8415096936e600e84af050d36a608a834e9b1f08544fd4d83811e024c6acc4711a73006c08c4c79836a31e23cac6710f2a19ba093c127030f061c0e94d218dc629ea684c2cf0f4133be231858899d70bb41334ce98eb629f2672c3ef07da386a671c63f1655337e17487a28227044c0444cd792d223846434cd59d82334e024825d009904160828088999f0a841774ccd8bb221844144cc98b3a1622660c2430db532fe46489750fd932f666a8cf4997318ac3f481a50af532de4148cb190c2279a657cb7711721fa43f285cd059213b46244ca98bda1532652c4b1096611c264dc4d1096d323676b87ca99132a341028a589907179c2ef818502c931e6060816498db01240098c8898d308dc1a34c5b831a0f4262ac36f072e07bc1224c358092005400b8013129130860dd8b3a9817012c1334bf185b6283a5e3c1170b15283e0248a0e97731c943b58ac096530d7459449ad861626b25c3c5231cc9197e013865e964700ec7644b1985e63aaa400c36310012c3e4d98db8961b0d4c6d44a3b8e963a5a51bc7751c9527de34d89f694671a7c7794a2f85263812515c2d31bd1018e27f8062921b07a44864a278d2e3a9a50fc49109f2125250dc049002a004c00b89129303305c4c0402d818200b24c0c0490026005c00a8980942f29a411d8ae0942701245f84a0f802a30d2505c86311cd281e1b885b8938f108436249b187a61f9a4c4c4110a62111248bc30d0f6924565bd8c8691ef0bfc08783690695239617f8b4b1896006478148df92a62eac3e94835874e3c02418c0ef06e60cc23fec36706591f561d387cc8f770e844b246b786f21f0a322cbab16090a9e20a82a6891b07a411243bf877e1f721f9c2830e350e0629c864483eb08cc1a340f7803203da0b7c3fb08020af417340a58ee21b6a050c01b01e5027e66c87e6812f0a5c14e8400810f2384787408385fe3ab2033c3071a71018e20a847280930e045e380631436012450b85a703ea0284052866f091a021c0418a3b0d6e19440338467161a28aa042c3d319e5019e0318a1b0092285c2d380a5013e124a024c049091a28ea024c3f3146602140248a3700ce284c1d080631436025c4c483d90f7605bc50f47bb80c6286c0338a1307e628cc04281f5014a02842c9866f0c3e34722eec17507f51236403838087e7203c1c0416f961e16ac5eb89650f72281c0e3895312a225745d58b77105a2edc77683f909960a5c70740678702019c62d408580c6286c050809f06a20d8c1ab8a07141e16ac669406787022f1c03381f500c6286c05280a1010a287c2c987d50cde187c097cb730fc902161c08049146e019c0fa80631436271c04b80850106021c58785ab0cba281c1b187b912a625444ad895d17562ddc5f0882d0fca1f9c41883070c5218841e983db0f76210451188d5112e14cc2ef83f3025e05bc3e784cb0bf2016c75c817902ea3084173416f812e26241cc83b507660e3c41b872b091a28ba097c063143607d41c0865d07e614cc2ef8049146e25445bb87e707a616ac503836312ca0e64097848d071d019e1c08bc700ce3ca450f8063143614c42ee40678702316c0318a1b0b26019c517875908f205bc043875b060e28ac3da85370a6a31a2033c06314361d6403385dd82de30aa214c5290c42315a1f9c1631885019e04380670a6614dc29a84b5168e23da1c0c0a5014207d433983810c6a28ec0318a1b0a6639a42d48a330b56281c30f816f06c61ee44a88b770fd20f6466b438180c6286c73485930106021c05280a103ea19cc32885a9070228ca0fac0631e46286a0a7c7e9014706942ba4063809228dc0a780630b3e16d450f8a170a420fcc4a98bab03b62dec03280a283b70ed40a0c5f70f9d028e1f9895d105a053c031859f143e14840ed8a3b009228dc48b8a3312a22f245bb80a30236271c04b8989028207d44108837108221d43dd891503921f9c51582bf0bba0ffa1f9c14f00c616d450b891714661ff467241f58766271c04b895312a22eac5bb8bc90f9a2104398872d07b6289c51787e718161d945154141829e018c2da8a17122e28cc0518049146e046c04b898910e231ac0e4814106c2282c3748caf145505061d987b912ca257414b882d080101962fa84290a99018e0ed8a3b122e28cc0248a37029e151405280a1013e0214041806500c6021c5878a1f07e61adc3378a230c3e17b4291814103ea1fa4087836902720f446a28b8683eb012451b814f03b628ec48b8a33161e0fcc0418085010e1adc51185ed0a4605044bb897517b22eac3fe8c5114561bac46f4141961e287c0fa80a1013e3cac0a044e98842154a051c1db14760f740248a37029e029405180850106021c4728917146613a43f4897712ea205c5ec8bab0ffa28ac41a8a1f07e6167c35b8a230bda3c9a48bc917029d23960a788e51466245e2db8f3291cb1d640ed8a3b07ba012451b814f02de021404180870fce25dc4ba881717b22eac27487fd145620d450f83f30b3e39a435b878b14461bac37185ed1416289c6288059141d20d60a785211e4a315c41a47fd829e1ee42eec361195e282a274c1db1476053c0428083010e18ac3138a1f07e6288c2cf86b683b7201c0ed437f8692) (ReplayFast.packedGroup 6 0x4fa7a3c4630b1d3d163b782eb0f413cfe2908b369df71d8477d4f3d9a2e1fd43bb8c6c9e4703ac1974ed584760d2a75ac5ed0ba538962f085df02b612ac0394d9f876223044b489771e120fec5828c51052e39140ba8e2497d70fe45efcbeb06392ed61b382ff06ed27fe1b18a4e8d4b19dc75a866c8c332c2435287d90fae186400649fb8fb61f5c352c74f001915764af867b17690a4636d8d9f0db900be7918f3f12ba20b44a88b7712a62eac298855d158e0a44562802f151214cc55d8a1d13ca269c1d083d9176e20a41fd83f90be217cc3f788371c891576403855c8c3706f40df8d308abb14c429b8535003e15743fb87f305ba1ddc1f780148abb18fc3208d13002909fe13f8014852314c44a3874f0e8e186c1488a75001a3a32148c53105222af44a38739158219f43a8802f151214dc29a801f0a3e0bcc5ef86f10d4a297c5da855c8d4b2a241cd82f30f66147c3d781f704d60a244fd82d5164a2b1c1ec86a5116a0e0a352c8a905e631bc352886c8abb07e41098c6f14e90a4629885370a6a007c1488217184e0e32148c2910e921ebc3ee855b0d850a4614881910719155e3c387f4871b1d2464742918f5e2ecc361855b191d00be3db85310a662aec50e89e5134e1ebc79f895312a22eac5bb8291157a00bc5638557073215741e9838d0fce2f543f48d790eb2189c56287cd0f9e1c8c26585f30e362b043968761162115763db8f3f12a625445bb853105222af4017855707322eac29b8535003e1ecc3d78f450a620a4455e85330a6e14d400f87b30aba0e5c0b381b513fe079c1a749ff8f5e26d22aec7af13fd155e2988ac70a6e14d400f85330f661ebc2ab855d071e27fe0f4827913fd15761e987e70eb23cf41ca81b702cd155e2988ac70a6e14d400f87b30f5e01b476a83d30fce1fa43ac861f1cca3cf41ca81b702fe155c0f38215043215747a0c3e30029157629885370f66145c33785ab023215722abc7b30f5e07dc16c855700293cf614181ef158226947a04ed58a6214dc29a801f0f661ebc1c7839103e209f414181e9030a054c0bf8ac1002a155c2848ed48aaf145c2ab4ed58c3e14143f286e10eb62afa2abc7af0cde155c360402f8a620a4455e85370a6a007c29987b3005e3cf476a807307ce0e3c1c8827d02a600543bb863f0ff53cf61f383990a620a4455e802f1e7e254c5d585370a6a007c3d987af1e7a3d161e18183158a0e5c3e681e90e461afa79ec01f181a01cc78bc2170d7d00be29885370a6a007c29987b30f5e01bc03889ff03ce07a41f3834f005e0e5a76ac06d04f20e3c1ca83eb02cd2ee61e183c100e523ee24c8b10852314c45dc8ac70a662aec79e8f3f12a22ddc4a9892b175628744f289a70a6e1ecc3d78d79158a3c5c1cc88fb072a0e3c0db83d302ce3b543f38bd50fd205a43ac861f0c4e3d14560867d0e4a33d43b085f10b7e2104389829118d53d1629887af0e361e542d386ef15353c5e64587cd15821c8c38d87691a8f1b8c55f4bb98a622ee456287ff1e862c241e08c2697733cf479f8953175614c429b8535003e14cc3d98f170eee1de45dc80150f9a0fac6a34f178f661ebc78b8ac10e361cec5a384b50a023c1a78bcc8b07320e541c781b707d2201c78b80149e7b3cfc4a9892b0a6214dc29a801f04d609f41418ac10cfa3cf45638f45158a1c943878759100e1fd43f983eb0c7e00527a2c5311e7a2b1c29b8535003e09e46138f438ffe3a7a79ecf3f12a624ac79e87af0eb214c429b8535003e07bc1418ac10eb63d0636d8abe9e7b14c429b8535003e0a0c560867d04d61c3c3928ac51af320346bc4b3f8cfa322c3928b3e97bf14c479e8abf0a6e14d400f87af03ce08d452f86f10dea2af45ef8a9a9e7f3c8c3dc4f3d8a6214dc29a801f0f5e1ba437586e31536297c55e8f3b842a2f7a791c5311e460d5c53a4f2386a214c429b8535003e1ecc79e834b1a5203bc7918f3a9e7b08cc79dc36114bd3ce640686110ada159c33b85350a3a111a624c7e717aa31223f7c29d0fdd0a5614c82949e6f1ebc72f4f339e66298c3758ad49e671b8c3788a649dc72b6c3788a6a80930124771437580920dd21bbc04906ed3bc60248ef09af301246bc4e9f80923a7a2a5c0490a950036024800c99a301246684bb380922eca3a1c0490e851d16024874492ff01244bf4bbd80922ef2620c049188130fe0248c3e93ff01244ff49f3809227ca618c0491861005602480148027012400940178092005a613c049184d30360248c0c9a5701246954bef80922fba58ac04916292e9e0248ba699f7012467d494d80922532584c049161126f602489bc8e8f01243a3460d809218324dac04913690136024804c809f01240274b3b80922cea039c04900e523ee1ca838f036e23ea770c5211dc21ee2795c7731e53119436f4f278092283c0098017002a010c36f4f258092182430280729e471ecc29a85370662084c01f4f1b86da36aa77bc3551d413bce4038d569dbb0ac41994e0b8092005c7054ec9902a20dc17a8b0c9d731fd45f8834e9d5b012410f80590d8213741bb4eab96e63bb2585c04916153a9e1578191079d3a5e15982b10669165e3c585969c1b012400b8e0c984301241a586dd18421b6a6afc1bf1abd39a62b3856b0b4e111a732c0490c1e184c03942858e3e1c6416b82849c0b))))) (q (q (q (ReplayFast.packedGroup 6 0x4c70647dd801a1f724abc69d12ad17764ae882d12a62eac1da85dd0f9d1c461ed87e685cb0b9438850a589921f2a0a0c3b902811236151848c9dcf076c7734e018bee38043e750a389d6101a0d6c1ad214305fc0e9509f8a3a166c33650799d761c5267ac92b175633d483c8b42976b2ed47e587fca13b0d841b18a3c9aa34274110860d1aa14276157873f0d22086400684ab0509426e5c28693201942662ec8a86a12f17645375095812218dc6815093925e25e2848c7490c02323a847c107007d423645a897707061f9c2e0c26b0b8142260d39088a1170e9c1798382a11306740915087838e2c42842c41f011519263248b2aa1070f043065081892e1c527a0c3e51e8115fe187857ea0ff0efc110860ca0fb0c1c1ca48a191421f9a83dc53f0bc2177c0ad84a700e541e62f484970bbd41de0b18af91d7a3fb2705c0131c150cee3b7833a9fdb17fc7f6507589621db438c50738e5a00aa72dc3b71cb541be7b8906ea0e312b400b506fa0ce1642836cbd3072a0b54143506b945a27d44db8d9f15d141a615783d0a0cf1a4c34a803ea0cb14fc00b81610bcd418e3bc87f8a0c30ec453f4cd799ae2eda82fcaef205a2a4a827cfdf06020a8c827505d854a1c7a66fc77919bd416e5d58ff0a0b30c1c75e505795461bcc533505589961f32826c2eb2099408681087e4a0a729cc1028a5ca0a3220c117504f96160e3a826c23705bd412e2908c569c5f13ec28487a2990b14fc7178c852016005a824c8031a2d411e69f8a669a7b0c3469e5043861a410a822ca650eb6299a81cc30d20713f1e186869b1f8e08fe11f80149feb3fd4535504385060e5a820c4431fbd40fe573903d8de2299a81dc1610c6e178a7e3cfc7002940e600a827d047a07da7dcc6351f7140de80c8118a06b090c1a35033a01a3c0a818c66d09ee33f2817c5331ffe356c67e80911f7d2d6e17f836b16b61ed40f6896093bf20144ef4cb199622eda816cbb710c21762815c7cf07423144537502987420ec45375027821631b2812c3d915093c862d58f20a0431fa48108ff6a047283c636834ca0431d6c7fd501f86a20d32808c54120214076060803e972f14e45cb5019837a406280dc2a503ed40660da85e29bcb379455c501781da3d42642c4b1190940561ab8a82a02738144f38f748ffb0bfc3fe50118f660d3c507900f008109d61c48385058609d2807c7b3047a0d3a806c0b9007d402e38c82d70e3d402611881f6a00f2b1455b8a811776294a802c21103ed057e0af80889f2f0c2c7cb5003874e0e224f7c58d017227ba800c69f04ff09fc38d4fff8bbe17940dc8fbe9ffb0f645464ffb87b22a3a7fcc3d915293fde1ec8a909feb08145404ff38bfa30ba7f8cfe30f9e33d468f4dd99bb22af27efc3011fbd3fbe0dd8c6c9cf30e8473c8c509fdb180c0394feb956e14845624fe986ce2d6a7f3c36916b53f960dd81b701120c2c0644e799cf20e0a7f1cbb715193dee16e8f7a9fc31e2404883f09fbf2c2c1994f318a823cc27eec4cf081e11127edc2ff18960d2a7ecc023131d388e1798e229faf2ad45498ae715862b8453f82f30a4236063418d8113492da65b4899a90032ae454b8a8314aa2bbc1798800991332245374fd58b2611a2674cce914f511a62c588d318da045423480429fa710342384fd195d21d6c5714fcf830631e27dfc0bb1f7d3f3654a8a8112be29aa7e5c06f00e20f3a7e4c3b114f13f1e13e81f69f8b0b7416a871a9f870fbc1f680149f83024404983f09f7f06040b24c1985e630627deca890a422a1a703ce0715cd3eee56b875b15a93ee6403866c9f6f1a6c3da4d019a022b5c3418ad48913122426ac4d508893ed64a58b29124d3ece0dd81b5072d3ec657185ed15953ebe18783969f5b16342c5850512a93dd600a8f749f57135426d86769ab714cc6ad8cfd0bc93ea6643854d0a462aea60dc51d18353e9e17d884c9f4b1ec41984fa38d1e3e8610a8b489f3f086c19a4f9d8d1e1b6a6c8c1451b213e6e23386de9f0b0fbc32087fa9abf1a3c26f49f783720c1c1cb8d5f054a0a1a4edc64f0c9a3e6c12189db0f620c247c286e093b7090c1a789db0b0e27da7cdc30b0026090c6d44f9980820d3a7cbc30901113e560658e6a9f27043c2cf858f1aae1fcc1f78b3a964b1de45924cef8b2a33ba7c8c237069d27261f683ef002d03ce2b489c901e53e3e11b834c9f1719747c54f8d88c22c1a7c4c36d1f113e2e32b85629e531e147944f8987de3e1e085834c9f0b11b40214f4b822e3d2a4edc9db069e36a47a58f571efe00fa4edc3ef13b53e0e1d883fa9f030db402881389eef11bc69583e307ca3c9a7b9cf731eed2bce3478af29eff11b43704f7d96b204547ab4f7b859e1e8a7bcc4970b993dde0df850905ba3dd6009801712853dce28481bf05ba00526fac1c71be93dc608a853d0b213dbe3b9877518d93db63d2879d055a0bba7b5c87b10712eb65d68f109ed312cc1424f159e2a25ba7b3c2ff06ce34ca7b2c46d08de004c0214f638312074a00fc0170026005400f4f6185fe0d9c76a4f5f900e1fe27aec243187e16427adc04d09253d6603984430ac53d5e34d8699007d08965a580f500da08927aac6db0486260227cc4f908e13d4e1778d2c9ea316ac73285669e9f08641984f4d84860fb41a34f4b8f0a1e1c6364f4980a2) (ReplayFast.packedGroup 6 0x16d428e8d6c921331ac41c881310f6034418f832306a6082a440c737100e1dac3fc879d0e323f1428e8fdc87ab43bc3fb40af826a2bb409a8a9307362ad4561852105e621344b187cd176e132c39181db10da25dc570831121462b640578aef07b23f5c348908c815f0e6c29082f3109a258c3e68bb7099617a40ed88a5189a294446488eb1092248c3d688a313f228c44dd85bd0fc242fc5528457209615dc0d380fb0dda0f5403f84f30d9e08ac057829b1c4233e41e9901e815f20dc4108061110221ac49b80af0e663e4c138822e87ab18bc484890f106e208c1ea8e20a17f14742da8fb8a14727e451889bb0e4a1cc4573883721462bbc2ec89e70eca18ac40d8afea1471dac40390ef0ff141b606c854e9bdf148c6f74b4b8a722d2a3c3c3ed0f0d27de0df89f69d6b148c75a4da9861636a2287c80d0a1e2fbc4fd4def804a37ba5e8c4f317a1391604e8e449cf30bcc73c481b88b6206a7eac30120d911a6298846893b714c47ea47878f0e276a4fbc08f13ed413e038904ea05f158481750118a7e40427d1c01d1f453e067c0813a906b0bcc41a506f8b56436a801c7af20dd3e4e1799002995b1a6c6564cef8a6233ba7b9c63b1f25363e34a8d8e987f090c61f49f38d3e27ca7a7c69521fd181e30390be897f12fc8514db986063d3a51dc0931b71101e25f8406939f1a3c51d47f18fe23dca2c1c583139d262e207898a80930acc02450e5813602742004deb8e7e37aa83ac7490fad37b639b9074988302a413a460d81ae314a305c6bd1bda1afa09ac1351012439409a84f7a21620243008ca70fae349427b87468913202462087490c161f5c349860d055e0aac36284890f4d439e18f90a1a1922292305c60b0e9225fa09acb5302691ff610f87fc8a9708642a5482b89b61af209ad06b10562a54540839b05e62adc562852115c604d44078cff1dd21ef45358a530b66392471d88a515d21a0c4264285850a38ea77ac5b71de920ae415906b901e2f0260dc0d711c222a45dd8c1b0649260e33990a10bc520ae09a880f105633946c28cff0f7e0d4471d906b13062a3c4d989f114522ac453d8ae5131e2932835caab1512269c50e89e514ea2b1c4c78a469307260c54286ed14b1260e4c190e69c771a4439b86bd0d7e3f7471d49838a420e844c1906b14e21bb452b506b85e6313445288a9109a1a0c5758ff720d5260e51f8a5505e60f644c150e795321bb452e4ef586f21f12686c74d0d79263e1ec8d0c930728fc52a898f139a281452789831b3d33964078ee493930aa43d3482b901e277c4158b39174219243bc85b707de3f0c67289c91dea249c702801f0026252c0348941189a148445290f314350a1634887370d7a1afc7ee821d042a0a127f9c219169137b67ee8cd5a016243438f4c1b83f237b209acb5318363fcc56d8ae3026a1b945534135901e16cc3e2813519a93fce60d88050fe619248734d0d87420bcc8834c1b901e343478f880f06de306c5468a590de63b945424c1b9e3e0dac1d0836f2222306c4d789ed144a259c55e8a7914c614841798e49114a2134680882b15ba3ff48834c1b901e1ef478f836f0b662c5a09ac80f0a3a306c3368135092a124c2068ff299ab203c28e86750cda062c7f681d30122023c66a87a70f4a1cf43c45111955e2ac41b786e714b93a067108e810709441e1aa80d71c9b39346cf4d298a42279c6c3897496970bfc2a0853f1a52441c5a540f585a21e2205dc0bb030203d235bc5a50d6d2c9e17887ab164e0cba887c6ed14c5443653d8a790dca29c227bc1830312340c2f184f70ce539d673a854ca2172024287860d13f53dc62c88f71007d43c68788a52a21340344b050ed85520aac1994bed802643b25adcbed06d62d6c2db85410a7e2394694910783ce01025adc36b13ae0bfc5ad87b51e061a74806510599d22a0a881caa30eb62aa2880cfbb15b91d4e559875b1571182e3a9860b0fad429e17c90a69ba7374c56150ff8eaa085c3614fe9843e3fa287ec363147d43ee0c18072a1f3386c6378e04a1ef29e433d8a7aa1eb074433750f38d064322873d0e70fed43c655b8ac518be2a0283ac69120e93efe26885e69deb386c1d38e049887310c77a81b71f7d3f163488fc50e36243436150ef87de0fb43248e0a9d730c1c75c4f3d86b625ca75cc3e71e7a3ae2876c015002e2442875c95f14b943a617090c4a1cf1de41f78c34a1cb18046c550e38ed61fca642c69d096632124abc53f12ad43861b48960a1bf042401f50dd900e1dac31a87f2833306640e44fff9ffe3bd2462c8c51349436e0768e72a1b30d5c53d50d787b20e6c179908c8bf7018448285faa1ab0a0c0fb50d38d3e07da868ccfb0fad3e9e6de8fa71025433e1f28396a19b0c341ca50cb85aa0e42864c2f31099356e3038b091b161f5c3a38cfb0306356c77a50c791163aea862c39b06ae0fe2861ca8905e629d20fac30903e943064f38a6ea17f14cc2b1431b863615421d5c5f7075531fe2aa854d01b231fa856c73d215942f61dd821b06020cb285dc3990ff942e60eb822ea16f3ac463550b5a16a00527b4c01d0d3a3da285ac76f200142ce5db8a86a1632edc48050af831e01ca856c3bb05da09ec10d82b498631a7c1868c30a0ef0c3c83b50ab92d2367c773c3db1dcd42a61f283e31c15429e17d8b229c1b)) (q (ReplayFast.packedGroup 6 0x4cc71d81f1010515fe2db81ac844b443c56a40838106203c11282d705ba0b6c4ab422581060f8c11244758fd221843e64225844a203c23a865b0f7911d6041809308ea35e4099880f0f4a1e7416582e911ca3b343ab8de709a613741c7857f0f621ecc186908491cb1cec5d3844b02b63ebc4724957860e36141a7802d072d0896112808291cb30c44ab808a844b023c6bc880f060e36141f1907702320d3c16982cd071e0e5c3cf815b1bcd07c61808d8516b60dac5a588e5185607b41124083826638ec04186330c6e38345f686e71435020e4078bc11af204cc71d8ee920f6203c04181f107a6211c28b8f6d0eb2140c4c185e9212a027c51650958762443283dcadb154e419e3798a6a908f38345f686f3127507c60418307101e41dc08c834f108e0914507815b03e2145c6f383d1206f0aac3d3501185de0a84155838e9c77203c67f486f8562089a417cfed20f51a8600e8db088270bb46b841339af2203c6c28cff17821ef43df8e3b082618cc31b86531f320f8c2c1886f0d4220bc09945838b064042350c307185621bc34981630d423cc2209c80f19fe36146bc8083206e024c28b8f6d0a06260c2ff86031fda30343d382a90d8a26d42098444a06f35e4041880f19fe361481b83e31f3140de83b886f023240427ccc93b14361bb470647438d2209ec3a1871e9c4b0c1c1b788d714260d22350c4b71d7a1a82653cd0d0d7a134c0394b119fda3892516cae515521b9456e486f922e0c1c615869320ce3e62293cc5907f507be110833281070584047830707ca211c1cb8ebd20ee0e440858fed20f640dc044852703de425404186a180de0f4226cc80b0c02329c43783c31772136459986730cda40ec2db81d2844b25843da86a104491d4e3a98ab082670c3c0b18013019241fc0c68132936f26dc4fa8a2d162142fe4d789ed144a2c42853c043007e1642848c5a10f85408e1f8902284cf0bac11b8266a1072b8c3728ada922f1a5448b507fa1960e527c7c7a70f3a0b441774f3f8e4a29f2740c11718d938c61868e309c7b0e6c6264c9b8bce326c2f04c69860e0f8c6344ded87c60f94507834a9bcf0acc1e84b8f821e2e3a69ac03f00820d2a2d2c5a50a72379c08780670c8625542c645718a4215c2694c723138d33de3a58d34996701b411089b498ab0c045858ef1065e0884075807297cf1a4439f907f0d7d2c9e5078c6d060e33da514cebd050d246e32583eb0fed235e183891a90df1f5c84187d8908f0c1c1a48c55069d149e259828301110a16142906b14dd0a1683581350c6a18cc31b861f14f629cc70d85270cf61a0c87b828514f9149e09a8635150618dc3198e1b056e29d453d861f14e614845068997218225dc40b904b14e2281c51f881710da15cc63890a68a4b1a4471e44a396f62eac4648cb3164d12261b68f8e815f02bc30f86370c6618d42518489151e381433d8683151a2a445438311050b149414244898a4e180440584891b163402293c7a90c6a18cc31b861f0b7a3a0429389b31452286c5728ae3056e3fec6588cb70fd217d42fb8975175622cc710908b107a224c51745278b7a187c31a8e81062219ec3418527050b211c46b82851fee2b044378aa291af3ff455e8a9f10df1fa45b0904a908f2b741428aea8a4f16f430f86351d0218cc31b85b30d0619ec33c8311101e1f14293884710de1c8c39b8cb715d121be2d9880f0f8a147485187a70d7e005415482590445211e33d8adb144a27b44d7898f12cd149e7ba8add15d6149639b90a2894702bc31a861f09462ac455f8a8f1a522b92251c0af0c6a18cc31b861f0a4a2a247de8e05152e2a1c18885bd0946180440587d70fb60acc1e481890a4e2a1424486e51519149e4058be689470adc508899b13b22a542938a8508ae412c79f881b11d6205c17a82f716f625dc03287e91a7e0f744118aff11ae20542518423108d149e2d98a95101e428c39187c5160a258c5bb902106de1cdc52c86e71519149605786350c3e149440586010fb60c443eb82b30792062417984890e72149c5f3886f15361b9455e486f8a4221bc464889512ea412c554910307b21fb25f3c5b317cd149e55786e719fe2972292c0af0c6a18cc31b861f05e616f47408ded143a2b1c4d389e5158a32c41ec839b0bea17dc4f3897712ea22a44368bab1166149c29285491c420e0c191883903b22062809cc4d14a937b629082f31bda21bc42688c9112a258c4ba904b1052404c39190912147203c5cac51d172942464f38aa8a11b3134525501f85d61e7a740c2f31432268c55c8ab7073632c41ec8cb713ce132c4ba8bab11663a027ebcbff0f953f1600980171f8924ee0098017002a24ea7e2c015129537b65628d2915e135b64048cfe961b0e6c1798c4d12be28f2244c80909121ef2440c3a105e6313223bc2af0d8902be09a8ae1015e11dc33d888088ef02bc09a84771103424456c45c192ea176223bc0af026a2a4c5618ab515c218041cd82f30a422034372884d154a229428e8c4d0cda16d452840af826a2b84057868315ce19ec56c86870d0a19e45768a9307360bcc55a89f9146226ec39b888108ee2bbc86b88a90b8217d42fb89088b830f6481685c11cf111de39b81351526220457790d711522ad451889bb13f2263c5288ded05e60c441458b0d1ed229a423b8285121f) (q (ReplayFast.packedGroup 6 0x14d421d856b00921b0a18cca2102ca28e20bbcbab16f6148c78887cb0a9a0a740bb84c918d620840308853119e24dc75a86a701b60c6486b90dd11911a9e00480ab0d4d3ad65bd85230a9a1324463842b08461ccc86b80db015602a446487031d69435e5bd854d099237e486b8812a26316a4739439d873e0e72897c2410db537a66f48718922b2454475512d9e5631b25f8c7af0a7e2fc41208290a2570c0c7db4de59bca059469bcd371aae2aaa894ca8d152a322c54849e393c62bc2893cac915a21c9456651259e1e1544891caa708562b6a890c51b1f1d447e4148a969a6f355c69b511d8cb630b286dcba90ee6436a88dc63d0b3a162a0e5c10b039603ac09b511987623c0262dcebd18b60e4213cc30d04f144562d48b50a21b079c14850f384762d7a228c45108aa2c027a3c6391e8d0f063ec87d707822fba86ec67f0d121cca86bceaf05ea1ccc34588c89c9b0ec472650878d2e202a2afc481088a11c42af8e6a9f8b04d425b4e2d87f20fec17190869c0b118421a848e9aaf148c2908aba9a0b084c1198264971b0d7417b80cd0641250e29a85371285263617782cb059e0e3a32fc65f0aa1244e1aa83b10bda219a41aca93106a29fa31ac80d1cd90fa68798ab482cb0fa431a910d21ba0592325c73d131a1e7a324c2210d7d0f562898d40870331b450790d682cb18d40b2880707a905ae0cb816b1c5905964038649100e341431a81650a72355c1c08b1682cb201c68281650c9625020b2d115100e0fa46828635171a192c7028fc5002e283c6368015003e286c0b289130f660d2c1a88ee105e6386c1b391178dd638325c6c8071719445640386352221444e395872d107144461f387f69283005c009801512812e3631a8b8ca21f086435f4d058c6a201c1f687f68c97192c682510d9672020a641c41508e105960098c9b1906004c0b284b6a2171d343d043818a7206ec0db8fb907012c5e0098b16a20f05341c451038a3e232287fc69b12c10a8e151828698870bfc0858c429ae700ec01b8d7313c943de34d8235130943ce552842b15b143be4da821d00e50e761ce8836966f19f459b50db8d1e255a86bce1b170a383242cc03710b1432e4148a86a14f392c55090958dde2b52849c68f198135ae55a8ab3155e35ac55b508585c210023cbc79705961c6a83bc233069d3ca611d8f28a0e306dc7dccfb90bcd418e3718c651495415e025826285bf08f416f4fcd86da012c1334fbf80963b0276ec0491db934363478d0c9f7313fc20a8c9a82cb01bc253808902c93bae10c8eea9f5f2ba433e8ada9e63013424743e9a1ba0fa2793c7ab07093c5e72586e90dd61a4439b805914b53bd616587a098870da41a443e98a6618d42fe85df07d2201c77a851719fa310c3fb43e98c6a2e440b085330bfa177c4038ef50a36145c25b907107d2418a77ac807172217f47dc86730b5606b2766c6951e2d392e37186e9153d09a6176826905621e82723c3ef1425390612182de9c4b2fa45d58ff11f9a2b6a057c699015d379e5738ad90e4a2bb267ac6ef0de2296a66cc461091531ee11c86de981f0c047ef83bb05460e5259cc7711671155e1f68556963f0c247db47fb87da1fea588ce410111244e33c86831c6e244a57cc35314791f4e72387d28eff1dfc725491b969236c411180710889202e11d836f184234ca3e1c135082a255a2d2c0410b4a200c48d45a58082020c40190490c920dd63b88f26815f1e1423586d88083020c02080af0d321a6c34b837502c206fc5144375810602bc3478699008218c431985a506ea04cc238877509b3090c36f437581060104057857f09b218cc34786970d361a643d885b30f7a1f0c4058af90da2010c79381631e6241fc6e384b7092a0dd45ae4af98926122c01e83cd1e6128a60478089061e24424fbcc390029186e66c87e48897136c22540af8082020c51380af1872186c00a482f8e46372a057c0830082289c057876919e218dc5b6882f1e4d02be041804113ee289c5b68a291696004c77e80ae9453289c00b87750cb6203c2bf87a4944f141428486d8922328a41cb482f8efe0a0439080af0966010a32dc2d1059a1b6a2bfc65b0cc21ef226cc653163d0106041857f101e1ef42d9859d0f7e136434b868f0d361a643d887af105e2be42388f57144e01044a4894312221b7c3ac8cf512ea235e63d87e6905f203c049808d0ee6145c83b8f6d067a0cfc46b457f810620bc40787730a2e04d43d2879d055a3fb4339866d0afe178a417c083101e20bc588801d187200540b08c9b0a721ef42d9847119552c460418bf1185520be407876919e23324588882f0a72303a664c27b0e7a1c6a607c7bd0b6611c257cc163181e2be25aec06f16b9324628184ff195909e613c8394981f3efc6484bf18a7e15045a54b6d92ae284c59d86da96b71c3484987e69697010402186dc962f005c00a90a6945b2aa453686f315b9277e1b78d7492af1b745f886d8826b140c27f86d88107020c31a813507ce277a2d2c5a512ad260e8818aa092af31b47124955901e3bd22d2c36f18d1020e0418631026a18c429c8cc916da018c2f3880f0b3a019c2d28955035a145c33a48e5974e1c72041cce501050a16341870e815f0c3c60740838f6e020c0578284844b2c5c1128a9e83e3415c56b41338c6618dc4234083901e) (ReplayFast.packedGroup 6 0x21be11d86df1e56004c175826704c2121443787a09eeb3d0c6f1823b16260d9c7b08f6720d630845778f57020e02e452a832f07320d8c2878f5995e2278c4b24f4395ba08ec34c86dd08c22aa471d86ef15dd3cee1b68f869e73007434d82908d43261436e82911fa61a823b7c76d0ede004a1d7c3ad0642008419282f7075e3b62794c53d19853c960d881af069d3c6618083949e171ebc75cc71b0a061c7a29ec53d0a760222639c3b118e53a6e1f18f0a9c372c1c76a464f8c9e004a073c0e7011135166a28c5a9c1b1a3c61286bf09ba0dda705c5231e1e153403280d5019e3c626d1c283219934d63b283df0fcd349e4038ce2974714dc29a80890f5e3cea108c21117464012683c4610866122a679d05f15d932d634c846d1947162431c858d1bde1622636ce651eb130de0d7866e986b1afc35e8221088601ca5f6c0f10c26159a5d9c68f144e255a5bec7b31a4d150678785ed194514fe2a0853f011102360df8d0681171a3c756408981120234045801296d72ae459dc5ed18c52c9e39d851b0f392c4e11d81e494372ae42f68ad2941f2ad42f68ace927f1dd449f49918ce619c428e85ba929733442c8493f8ee6004a346c5930b11131e411893f0dc61d9a0f2c6971d35002e2638385070605c40f28d890016206462b883904da1a324a4caed0c362bba096c12d009d2506326864f08ce31ec009493b86d236aa493c5a71bfd24064a88b7712a6231c65a48ff900e18ec3fc48f58a463232412ceed16c21e02408c1cf0cdd1d161f683ef1e52004a30ccccb169608ec5798b3b03760d2c2368f968c2f3c947ff43c38fca0b243f4438187822ecc30b83c30fb5021626d897e80870fbc00940338fb6185c3a2401786220e6c18e8017161a414a00fca6112be2b2200bd08d155d005614884170db9004e00f8f75002a005c00980430066286c5078b6a807b17d439587ca803f004c5078015002e31b40198a1b007a382c00f8e0d06c20e044a88b77008602143ac86de870300f43dc8e0a810b17643f38085120101a62d38b9c806700f47059117003f005400b80130086283c1c08bed1176286c61b88ff0c3220947ba8017002a004c034803d1c161ee44ae882d12a62fa478688b30622059451182470066007c2948b27120243e41cd8e2311920c7c0548810803f005400b8013124e252c412801f1ee922ee34786dc8c33091c01e91351c150e0647f88251eea05945118247007a382c00b80150026186461a913707022574416895317d22eac47a88bb00660d5c0348f0d18c60ec458285dd0be20c746e6883903fe14bc4644619802a005c0098927129618444128f75002e0054009892712961ffc30c8b091e862c4c692874719f6062401e8e0b0d463ce42d386ef1275249e4128f7502ca288c291803d1c1623fc1238017002a004c0198c6d141e2c9c4808381170a0d5c034839b0f72254c4ae8be9119220b487c831f1e1a2df4068894091ff20947ba8165144600f47058017002a004c4938c35226e254c5d588ff129617b459390b091ff20947ba88ff003f007c6368b9a924f20947ba8b27007a0f4c4128f75048e382c6368017002a283c0098901069a0e041a7836d00d20e6c49348ff848e0e044128f75002a005c00988ff164e240247fc8251eea005c00a801300d200f470588ff12920f4c6368a0f07360d341a7836d124f26447da48ff904a3dd40b28a230a520f4c123803d1c16005c00a8013006631b4507913712a62eac5f488ff12020e84414834d170a0e041a8836d21f201a4493829b11923a845be89419022286a47fc825164e3dd2412c017002a004c6368a0f12822092250c8ff099631ac2fc829b18e5102629486210baa15cc20484a0904b005c00a8013006622ec47a803d1c1634d45ec8825186a2c5c61bc24707012c5e1ab8d9e92830f4c1ec8cf31201209669a895116ee005c00a8013128220943ac8eb892830f648994825901a005c69a895d105a25445bb803d1c16368c50d89a512821ce42878e1b06ae20945118eed0fd2007c30f8b170f5e30da412c80d0c021f7c3cf839910493ae600b8015002617648994da39a6a25445bb8015002e004c0218a0f193b327436f4d35807a44dc7054ba38542098a5bec679002a005c0098043141e1b725a6c7e71b463c2205bc2f30a52052407e80cd1d4202dc456455d85e61572423c7810c422df201ed115002a005c009894b169a34d41b78043007a2e8c86d8b55108d2e8e00a80170026010c01e8f9916ab16cc5ce4b4d98da283c5aa8e1b169a249c1aa8017002a004c0b2837510063ae40348a23143624042918b19073625246268ba3114a007c433884d0bd21a0c6c58940969b0dc45a68d34a04718446c54d35802e00540098d35060e408a89cc6110acd44de3dc8361226b0d5c1c04c37986e1c62899cd79120114ae2958689119143762cd84670b1d37ee2d58dfaa1af0bfc7564109821a04244fb803e9bdf161c0de89569b5337bc3f24d8f809a125219bc33d066e22cc5f483d318de0e6c17981f907060c7c13580cb1fca1a6c0fb4b4b95e611b411d868f130a332c6d48b4b061234c46c78e80a05f3b040488d1b1d6b19b433a818b03a5393e28384928c0f2b4c727902f0c0d1d7624d875d0e19012602481910d3a3ad282ec04903221a743618eb589b6103c82e80728d4f)))) (q (q (ReplayFast.packedGroup 6 0x36d26e8c35f1c592f466e88bd090bb035442e494b8a7a252a65ac30522111ef600e87bc98e70d54639475d8d061d725f8c53917e11e5e1688796971f0c245c74a2982ba28a24f7c53d13dd07de18181f68b970bfc2e5453b8a7632d231ac6110c6924ee1838e9a8a6f0bfc49d430b9f1a03a20b3c535061503a61848166811303a4044415782ae02220a8c151011105760ae8088822b045404440df81be0222071c0e301110386070808882c7058c04440bd817a0222063c0c70111030e0618088817f02fc044430b8a6e02220b3c30b011103160628088814f029c044401b8036059a00cc01902cd046600c81189eb329145248f1114a53d5e0e1866e9e8f144c231848a9e8703b430984410ad92bee0258afa9e2b054c82141f7843207da3c1c8050fee1fd43c18486938327044e980889d473ec45584e379c6e38cc04449ad935a07d4044415982b2022274fcd771d2740a44b24ddb842a402230bc533096610ec30b48a78a42229c3dc4d6d8a422f226adc5f507622574416895317d22f648558841012e21c425081c8930f14844c387b885130c341444cd9886a3362676c0130efa260261ec59b1e8d07ce3d8834b03e63c0a603c0ef1fcd1d9e4a1897480fb01ec03e876697f3301c18e4bc59b3e0ec46b34b6d837e2db25dfc1f91d451ade3d88ced177d16e649f86de844f0dbc11343798a2a124a020cbc506f216e45e28379010605940208c3d0d6e2fe45fe83f10f6234ca35bc09304721b6c36f86990d6e11c261ecbc5010605940208775127e2fe61bc81650476202c0858f3b1c36348c8384bc5810641ac5e2853906de424458f804f044f3a8c1138c3c978b41ac0418ce5009e0dbc11d8ea3187a3ce4113c2a9044d2efe34c869b01112c9623689ca96370fac0094b0d98a2035c1b24b09950a29643798a8c90171ecc3d7880a90bb37d42f78b1b10b92be65848af9147d2c261aa835f14ad27ee2f6800e92cf1bcc56d48fb82a60e5a404cfc308de32b23dec6951f41160e0658fe88aff08d45af44f7893623ea12ccddb147907c6689848682672c2430890d12271002e4048ee5001502de048808f0f11002e6b6800b04b220245168017977e2c946898042801720243de859d10121efc1b88f1510121efc1a88d5b0fb60e644fd8d6d17f21ce412c8bc51d3e07c40998d3709ee26bc4f68a2514f22b245578a8d157a30c44b38a9f05e602dc00b8ec510ce229421188b1083a002c86444f79a6e0d4433e8e9314e22a6454290a1161904ce5e288091ada356c5fc8e9f0e72096427b80830b0604cc2bf82cf18593c565e288090f7e0d443de8d6d1ab61f6c1cc89fb1d3e09648128ffd1b0a1674749ce930de63bbe52c82f314ad3a4e3798a3d14ba297c7778a568b0720246c28bc51ada2fe43a38d5b0fb6060c74f874f0e72096427b8637010604cc2bf86330b0644742f28699096d1f0e34c87c2978b20245e24df787b22a2a064c0c901112e6649f8b9900252c9659284871661378e6fb8a789b4f1fd40df87f29ab72fe439c82590ea226f2088ca9705e62a0a01fc111007d30c67498ac897f320243eb87d903221ef430a80730556135e33187a684b320243a48bf90f7e1f5c3ec8191055601cc26d84d70d8a09647c74085810a1f5a5fcc74910121e9c3de86630fad2c0e16d82cd0f3d299e5468ffd1fc60e8478a49439756231c3e785cf0732050c1c948b794ce1c94531489f88761b0a3f8c62113cd0c3e1c5830f0ba51d56618853c8c83007434a8ff28c7f0aa4177460785de1e82182c303060a02222e5c0eb06d20cba2cac9370e6914b63ec87db0eaa2fba072c0e5011113e63aa864889ab11fc26a44878c7e121a27ac543122d131607d8846890f1904009430f913e22da144c30f011103ce23884f917f1030628281bd002502e656e8b1304762bac33e8f431bc63dd4541810706a20dbc079834f01f613143d78f57022a04440608ac71ede1b7c22680b9152e0bcc1cd82891d8e37942948ad30c0e3ee432e8d5a817308ec7a18de301e60d3c5898f75020e0d441b7836d098a3d5c0888f6f0dbe11345778115158e030405c869b0f5e03ec4888ebd05d6360c1138263090e120c2b48de5192913166f1834f01f62bbc36e86db089a24fc08b81b5037a2b1c64a851f0a5213d2144cf5915dd03ce7a18de31eea041c1b78aef06da0d4456e8a8316262bac33e823b07a60cfc2ca86dd0db6261451b8b6d0eb234ac3f881b7152e0bcc1cd833712862c0c2628c6f063e404c0fc80cb15723f9406481f7051208440278487090603ca262c44d15d619f451c8a01138622ac452892f11620e141c1827104da09bc26284f59f722b4a262cda70a5a171c2e584f51b2213143864b0387360bcc1e9886d109a22d4452838318de0c7c13581f9019607dc7f2494387360bcc28f886d109a22d4452838318de404c13581f9157207dc4a1433785e60d4488183368b2b3d0c6f18f75020e0dbc577835115ba2a0c5898aeb0cfa08ec3d7869b1f0e3cac2ca893f00260bac1f18a970a3a30b43d0880d0e46267457845959fca0f940db81bf01962a5c64d82f307362b4c18f88a5219214a42918ac7157216545814f879e86378c7ba810706de2bbc437cadd04cb1bbc5544107847634cc76a81bb18423dbc7ab869b0dbe0454083886f09f2013c134822704c9) (q (ReplayFast.packedGroup 6 0x3aac893853f19350f3665580e9011a0f3407090e0879b0cdc1e68cab01d21f1c04688db0daa0d241a783710486379c009851d0b6a073c2498131171240a43e38bab1c4a17a433786370372449c0648f1102ce440a458c93f14261b7a1e6c0e9079a37b41a443cd995603a41e6834f048628a400943cd867a0f942dc41b381d22a7c19b811f22121f1c04688db116e1c8c0d9851d140e379c1e683691e7e1b54698834f014e090c36b80130f3a1e8440382e105de278c15082ab116205741c948b18de20ec456b89ed135e28945468ffd14ce1cac6cf82f31e1222a45f588bf074a14ac6fe46d58f8e281c6f385b50a3a0234391884707ca1b52423c93f1a12004a36ac3d31e7e0ec43e388b7039e06fc1f7866f13c617a4815809f12c61bc44588ad7151a1c0484543cd8f8e03a45038de70b6a147419b808d11b622dc391834906961b5c36a8a131c8e1e845b681cf07ca278c170866f0bd21bc453341b3953e023402680e90e461f1c28e83cd108e379c85185b3101e4454009849503663eac22448478c3e14742268337023e44243e3808d11b61c8c423879d100e1ee44f1895116ee10743f4857307a614a41a79127048618dc00943cd8a3a023402690f9089a03a419b811f22121f1c46d8723079a379c423879d0f42201c17087b913c625744168b752206169c69983d31a620d241a7837b0486022487682ee9a673aac1ff9127038617f43374b758f7225744168521192a229c7e180ff0c523ec488e83db07fe0fe408e87c918a5211e19b87c7011a236c3ac87710dae278c1a7848f87a62dd21e6c51d0b66203c88a8846866f047c88487c7011a236c3918337089a1194230848f009a0f346f390a30b66147440791150182211e24a8c2f0cd90f3607d87b9192a254420e85790c3e0f32247c10b13ee423a1e6c51d0f8e14842949103224e169c2fe866f035e27dc8068e72866f047c3e3808d11b632ac19b810b007e01344e587590ee21f1c4f180fb22122d5403487c11bce440c1e68421130e211c2f49019224d0cde655808d0e4624fc36c86df1396090c8478013009a145424787a105de01c40348f34823f119c655811f022e44d208fc467195614f42cd858c811b1c8c11d830b1a66047c884811721e6119c1a787af0119047e19b87710f8e278c3ac87231a660654242836f1bce0d9c79f836d21f20d443dc8c6312a2256c2658b7717c21f9c3f283d307b618a47ff911d01f6047a19bc7c70e4634cc24283671e7e0ec41b78de706a20c2c11d8bfd0cf21a6c34c803f0f720d3c4a983e517560cdc8944d3384763cac009893f05d60ce2242c23b1e560c2c6998ed50376004c49f82cf04ce31ec24287a09a071f1c23c8d030f72236c89c810b1ec20d5c79f513986c643e2681c7b712a22ddc3f387e507a6187c6188ffd060e058475e891117223fb4698903b1a06042c0d784cd0b7619ba84ace4b21292ce63cf8d710f111c9656a872515bd155e34788b70ade203c83591151dd23b9479f910321f22a7c379886686eb200c2ab877116722ec43ce83ef09f60dd289bc759108d05de2f681769cfb1bfc2e64867916e1f1c46d91090a422b5c395872d144a26bc4f68b19074e0bcc8938e4910ce059445288a90bee278c41b8bc91c3e39f289ac93f164a0452644c46d08de3222899c36d22652bde3d78af70a790426236846f021144ce0878e1b1daa11b4074511da22e2b5c39889b6a22f1cb439290be829f18ac0a7510995821c9455e510395661c945574a9f95461c9454f48dba2064424535836106a6379c46d8a80a21322dc881836106a6379c79f88db901e236a881d103116e0d7c87c4f3f9e7e29e2881ca6b06be294a87cca4f0e4a292a86ec4870ff1436e28a879c836b436c0da8018a1b740740da801aa1a3164c2378588a19b0bb43d350b189b6111a811c80d20454296610834695eb167c57a505f8c4e0f743f44edb87623c42355c6ab1db52fc61e98b4a977f2d442d985b700162a5488a8a8717e24294520804f20d616745378a8918be239c457905f177e2c2282fd0a520d629bc5f88a41222a2a1c2ce8a8918be23844b488e7115e002c54a902918e61f440fc882e89bf2e8c26f4e378d2e38da08cc1bb0231275e4eb808897e32fc488a8a869ed3079c1114bf1a0d62fc2505c0fd019e1544505812091b716dc46d4bf197e22d4c5444c89822a045c4fb4bf196a216dc672905f148229bc1aa804f150a1484852899b142227642f685f70bea2a2c0b28a9717e232244b489771b3e2c146978f691dce20f46358629179224d43f288dd1df62eec21587329ed32c14391828b0062396c5468a910d1e3da471b4c8994de42944548c89177f2efc6394c8994de23844548bbb18e610840fc8c251911429688a808315162a1c0058a950bda203c5a98ee917822a245208a6f09fa317a850c0fb0af5424686b8fe90a9641c63498088810f035c043505f80162a52804ccd50d7d40163778a849fff08ec185834e89e713cc15f88409fe714f447b8e2d046e33427f3c63d021a43727e1c5f71f6b03546294fb18f72254c5d585f5214a261a7d0c1db007a31ac7738efb0fcd34be1ee8d2e82ef2dec0bb8f0e9f330bdc06883209f2f121c3fb4f8d8d321a6c8064f87915231327bacc6d1d9a038a7b7c03f02a2032274dc5ab0ace324c0714e2d8b3e) (ReplayFast.packedGroup 6 0x20140b287bf06d60dbc52b8a6b1dde298452e89131479123e2ce85a90b6e20140b28abb1556291c24787bf06a216845df8b19178229d22d0c80520923e5a247c59d00162b121f5c8051761097634c8114844b2c6c3fb408d8f8e089454f82571bce023450390f8811b1f1c12b8de7011a440c40787c704ae379c1128d8d153d023608d8225153e1f1c12b8de7011a1c8c12e83eb0b42203c28e90a30f8a1e9c3ce8cd31c9e1e221f5c7c704ae379c40787c704ae379c046811b044a2a7c391851d0b661e9c3e2837599a640ba12ec7c704ae379c04685450106449c2f68b0d0f8e095c6f3880317823cfa12bc08d1e66089454f87c706ea278c0b29127011a3404391851d100e3454866879d090e1ddc3928013220617b42918c631e7e095c2cd85b5221243e41b18c9f18a63b844a980cb05e22eac3e78ff107320fac1c788770665095e3e3837513c6089454f88070a3a345424387230f3a1ddc00990cd0d5e19d40e681cf036206bc0398847092a095c12e834c86eb0234799848f181625445bb883312b2248c4a9892b011a34044cf83750dc62b5c5128fbb0e5a269469f85d907ba299c635911d1d4a222c275907917b9299e1128a9f091e1b8c56b8c0b12a22ddc4a98bab1a7e147430f87c7076a076c3e791030bd217cc2d3866f224e2e4453381ac9817327c87c8225153e02343dc8f3306a20d5c79f8bcd8096341428e85b5121e125420680e1211e04f25e3c5e90cdd2e5e17a820a96f318e46774b758c7a2f1a533c225153e14740258495086610f41b68a6701da038c039823305da302a533c225153e243c025851d0fc202346b481d100e609a47e685070f11149e1ee8526844b11e404687c7044a42546f348b786d23b3a433cef90f9d211e037851b09b61a92112ce3b08f20234112464f81c604f2326c64d0c9d1c967328e6c8d5f14743d345578be63552247c08d0e4911c64038cda879b3cdc5fb437182ea308a046c7c7011a06cc45b837110cd0dd6397872b15ad0dc63e381b311b622dc1ba89e3079a4424247808d08f21c8c8358f3f07621abc23886991982004c2ab8bbf07b20bcc40791150f3e440c17085211e122fac1b888c1040a21b437e8ad68aaf1abc247808d08f20f3488481b308e21a644e58417185511c62388cad0db21b7c2ab8243177e2de400946af891e1c8c40786ae83670dd41e69109091e023423c872317fa13643d886991a5a11c40d9906b06de041a1bac48f011a1c8c3e3884707de0fb400983751bce299c26c85051e0d299e37a88b6908f201c5d843cd879a299c23680e9108e30fc644834e908f0f3408b8d310a7a446c3e38de714ce11b407483cd022e0d3c11d88b70dea02321e6ca6708de211c009808d079a08ec12088b70a7a045c3e3911b10cd0f3653387c708de211c00981b7037e045c23680e9091e0d2c36d83510f5e1a6c7dc858b1fca449c0658b530b260f346f3484794ce123c391808f04860b3c5ba846f0db63224423879f0f5e19ac2c54b7594ce1f1c1f689e304860f4c23680e90c3e161c1a5835116a62f346f346e1995a04541a286990dc12d561678012961318e431e801294cf123c26c88b7011a1f1c5a988678dea379a19bccad164a045419b44d984761b7a247c86709b2442423680e9091d219e49f84d9221218f43e388671bce045c5cb85910b1e449c298853d0b3e440c69891390f7217b41f2905b12a5123e3e3877113c6219c6f3893f09b2442408b87590dae0d2c1a78351091d219e26c8b5322111366433906b1e7e1f1c3b889e30ade24fc3ac808d101e44541d88cff06e311e402884d9021616dc1b881cf027d219e3e3877113c615bc49f87750ee61d640468de70dde340a26cd103116e11e43e390f90de6219c58485a5224e30c42f6861a879b440c29185ed18a50cde36f8243129506ce3e38de703661dcc04989e30f7225445bb8d2f066e2ff44c286d9116e09042358a6701d20f3219bc7c71bce06cc3dc895d105a254420e8b7705c2024c3d8869b0d320cdc45b83cd14cd0cde34c869b0f621ebc3b987c704761b7c282833701f640743c08fb9224d0cde11d8f61069e3cfc1e98f0883671dcc3e388db06c60d5c87b8bfd21f23cfc34c908f1ec1023639187c7153e023446d811f221206cc049877321b6305c2328515195a272c3d083371bce201c5b987c713c61ec446d88b71a5e0f3453387b8879b0bbc15582a120220e541e981631dda449a19bc1b3153e119404683cc83672a7c04681b308c20cdc1e6cb55140e013219bc7c708c21a644ab811f2212023446d8de7066e43e428e85b5079a122c683842119fa440c4c385e90bda40ec89343cd8f8e023446d8b750f710cde3e3846113961dc44f18de7023e44243ba87590d32255c04688db02361b543dc804d224e25445bb87e50c3e1f0467e906516e906ce54f81b3066e24fc26c8012866f02341e6804d21f21f1c19b8f3f19362d546f38b7518c9326e6558b7987ca28a236ac7b916f2265219bccab0f8e023446d906b1bce0cdc3dc895116ee1b545148b75832a047c88487c7011a236c45b8a6713c61dc47c24a6792a62eac7f884cb0f922574416895116ee1f1c89489e707b218a42ee83f905c6447236ac3d307de0cf464e89e2866f1f1c8358de7195603a419b811f2212023446d834907a606fc1f781b713c6))) (q (ReplayFast.packedGroup 6 0x1aba093c12717560e9c3e787d50996201c12b88b317d20bcc1ab8c6f11922d9c18f83a5153e37340ee8679107237744a286890e0a0e0c1c483d3015220644f88771091d3216345872d1909049e5d583a70f9e1f54265816512e6095c4598be905e6049c507835718de2d9c18f83a505361524707883913c2342a093cbab074e1f3c2f488070a8a36ec31d8593173619c40d781271cd536ee0b289731b762eac1d387cf0faa132c12b88b317d20bcc1ab8c6f16ce0e9414d8e0f107214a44f28d0a9b772b3c2948ac29a1f2abc2f68ac898eb31d45674b0193f226ec5804c75958631d45704c85916636cc3828c849a17170c29781d91f2532166c8838898eb14a44a2497386d625ca513c29b1ed631d24afc95f003e2eac1d3836b15a63c4455c4973803e16da4afc01f1c1524165138b6c912301ec0a643fd874e0bcc18f8b4f062225cc6dd9052803f22cc5d582f3160a0f6462887232116306413583fd0d46023400f8881222a2ac4041867b11222ab200fcbe917560e9c1798545189a3c4400f808311031a5c58d401f97d22eac1d387c7003e25547ac43fd9756314445983d9183205c458284cb0e460bcc710825717d20e9c3e383fd16ce2d3c18f883d03f224d439986fb011a372c44085450a92020c6c08ea291032eac58282f311660f647108c510996095c60c817117d20ff45b3883d126a1ccc845870500c224142d8cbab18a222cc1ec8c1902e22c1426582f31192170c2fc43fd9c760c447748af884af095c51883fd06d628e21fec8811432095c518809d01362fa45d583a705e62c141ec8c510e460ff42f488bd16ee257c5048c8501960c7c1aa8a050b623022642cd0b143a3bb48988a2092bf0f6403c807700ea015c04d805300aa0e9c4af8353144a2d3c0fc847d1b9626dc4628b0e84af2fa41d382f304ae032c1ab831e9123170c46442579756095c39187d484af0d5c5d5825714422fa402b805300ee01e402a8075112242fc4408a1905e62d3c64288c90a5228746878e6a990b1aa43ea425780ae014c03b807900aa01d444890bf110228645d583a70faa1f3c12b85e9190a14cc03c807700ea015c02980551c6e2e963718b0e91232eac1d38ba50f9e17a43ea872311022864510853311220d7450285ab1bf641bc7ba8e729123220450c8ba51442398450a8bab0faa1c8c03c807700ea015c029805511221a3c3748b0e974b2e942948a1d110228645f48bab074e0bcc1ab8c51063e17a47ca4ba597561f5417988c90cf21c8c1ab889197d22d3c0fc86be91032eac6288be9112228c444080d71dd22812440c3a705e60c7c1a88881174a2812448c5ed14420e9c1798b29140a22442908be51439224644882f3074e17b45d587d50e462fa45bd88c91c2e034419181f90d5228946e086c49c2f0bcc4648bab0faa01dc03a80531166385c434888f029a28bc7c94e1785e6232402a8be910f631bc63ac6a91d0d22465d585ed06321f5403b807500a622cc5f483a705e60d6c1ec831f211630640688549029a23244358891145d0e8e1ac83a705e62d3c0fc8e491d4225cc63a83a313c227b437a86eb13ba385c4f84e0b82ca16de71d85b69bdb0db40164ddf843e42ea6b1c369017535562f48c629a671bac5364d2d8b6e29b41ad8aee9a130d8c52a4d038d260382677c2f91099333e087834f1a62090c667801299a740d48138348999f167c29e8b74995b038c2b44c9d81d21ed2430c86118ed326e28c843f092931066b18aaa921b1a446f5873f19aa1af44c5843f086a024c4868c40945b14cc6154a0b940e1c6a431c21700e50cc607783308b6f44545a88ce5155229b42db86ed15c916de5368ce5155216dc52a80470b3a37945638ab900162bc451c89c3140241ac5418a2d06b21a3c3508c9b1b5e239c470842110c622bc4b48a0b0482246c1d88df518e6100c0fc8dfd1b9617d439187d099372b1c54186a1177610846d74c898eb2272a286c3070a19310638d871f0a0612d261fc38f07ca30c61f180129847024c0478650981703fc07e8b00919b233421845ad8b5a3e723a2c7451ecd245648a8e428b5b16b46af844102ce079c612423f8f5e14f436c86db08de08fa4a0c94119752ef620e8780976734bc5b08c7097431a6434d808897230f740e28f82969b11346a748f391e61e02595c0fb07a620921ebc0ff07ad11fe23f856c96371da438d4b0d8d46280c3718b1315c92a7e1db8e5d1d6d299e1a982e307b61d845a646a7a0be210477d8e94866b389c62d4331866208845de8569065e10ec182433186621a9c19a400781ba001c620450d8a1a1692503cefd199e1e82353c7b10d4e0c124f1c69520e1267e6ef85a3021a2ecc2c44225890e0892423cb8f1fe520162f9883890071de4243478385ba3fba357c7f31a22121a1b5c36b174116a67e98c2486d70dac1f683ef0026121c4028b2a86d716841b5448f998243721f5c5ed1c150dae5df87830b6e16a4402816500160dac5748acd1566293c3df835116322f0453e436b86d60fac40285a90b6e123c5df816515961abc5e08a7a8d5f002c1798ae31562244c526436b80162efc24787e10b3a16a46f285b30b6e059434186af1e3e0d441b5880305e643241cd88a5063e21dc3768847154d21de52480d71559211e54c89131485200e3768a708d5f002c24785b70b52) (q (ReplayFast.packedGroup 6 0x14fc3da409d813a02643f28977110e0d8412843a5822e252a052c0a519ca28c218ccd8d0b5a1e2c70c40a5874a3864606868f0882119c50e8461089a049412384f914720c64052852903ce36c407281670ad60d840c28c9501f6032227cc5a71abe14cc0b38a210432079c5068f9d06b61d6436a43a59432119c50e85210d1e049467b8461089a07e404e8099074a2834110821900e603941b087b912b225444448b77083a09442bb822b01f6119c50e84610d1e3e740528759127e28e40a88995019214fc51043a588ce2874290844d0d1e04940fc809d01320d6c6cb895912a222245bb841d04a215dc11580fb1f3a02943ac88d7147104961d28a310de228941d28a31024a28341ad84f90a9328d46738dca89f30e9451883bf80aa01e402b807700a601d465082a4874b0e940058a34874b0a4c0928a0d00aa01e402b807700a601d44db832307470ec41a98f1d21c90c8e03c807700ea015c02987231b96445a092c125056341ac518412580aa015c03a807700f2014c09282a58de242fa092c2a50196026404d868f1c1a0d443dc895b17c226d409280eb14090a961b087b912ba20b476590e485270a941588a350d2e0c8c51883610526289439b85251b96108410c86f5142a02d421a8c05143a28644c385ed144214fc71b429385260c8e83582b185620c8c0818a24864728341528a3503ca08ac19183b11112230c1a990e48647081404e809906a60942158c697048e253c191822905622c6a1c4c73711010c8e123894f0a4a1aec44042a5854a289434b873f064613e41c48bef077d0e266f5838909f21cfc35e8cd5121a133c7ee8c270fb90e265f38d508647091c1528a250d2e1cfc6f5894f16350a9600582938de228c2148c2a517dd095e4f4899513c9068631486251575049e3488648816b1a5c76940ad815a17cc2f8883c815b1f3c3e583b50e5e20f203dc0731cca2f6a003cc0d0e9a405a002c973024e01ec577800517d20e9c1798d2d063e001c53681fb1b7e3cf4500802704ae2eac3ea87cf099605e44108ddd12062d9c05a85f90d122422002c12712e601ec5778311048e02b480a8004826f10842b640ad824e01ec4b98aef17d22eac1d383110f9e40541d2407b80f606845d583a70f9e2fa41888d77015a04da03dc1a117560e9c3e78be9048e01ec1ab83a480f72eac3ea83a70f9e132c003802704ae0bcc51388c907b22eac1d387cf000e22cc8458c1903b2170c03d41a1975625cc3ea83a70f9e132c003829b004e095c45982f313f20f648458c1903b205c441e882118d624d448181a1119236f42d841a185361aa43828732816b001c0138bab0faa0e9c3e784cb0536095c63582f316ce23246de8e0e80f7001c5d587d505360e9c3e784cb04ae009c41e8893107221ec410886b11660bcc1058c8b04ea02d40a6807b0342321209bc3a5000b0bcc12b8007004e2eac1d387cf0faa132c51388c90a3e0a6c41e889311662fa418f85491c1e04dc2e1800513c20e8c13a40ad800e2eac3ea829b074e1f3c265802704ae22cc5f482f31e7a0f641ad8c19063e0e946ee82930a9202b209bc00717561f5414d83a70f9e132c013825718ea201206ec137027616d402840ad8b86383a003cbe905e60e9c191802519f2095c4598bab0faa1f3c2658179000e1a8c05680dd10423774435885305220d74464870507060e240d080a911220532148c12712e62bbc4fc825717560e9c3e787d509962fa41798323004a001c351817901ba377463580ad0e4633e41a888b307b20d4c8458c191b0229a413880a915c2285c40984850c321a3c201829085272eac3ea88b305e623241ec8705211503765f48c6f05e622cc5d58e21024e25cc1ec8aee815b001c5f482f3074e0c8c5d587cf02f21f5467c897304ae22cc1be851f0a9202b433f828b0e5a0a4c71083890342170c0a6886910a203741ae8ae7156a2b3c3488617193919fe056854902f2132c012882110a62072003cbe905e60e9c1918bab0f9e05e40128cf9000e1524056867f103b0d5406e467f97560e9c3e787d50996049c12b88b305e6213c429886510423ac41498e2115ba0e241f085c30299001e5f482f3074e0c8c5d587cf02f21f54265802519f225cc12b88c9000e0d7406689f915b219fc85b400785e623245d587d5011a1bec5f483a706461f3c0bc84cb004a33e4093897304ae22cc188800715b227b456e8ddd052638846bb8b1307122b5405486870d0a207440f886b10a6224c51788919e220372003cbab074e1f3c0bc87d50996009412b88b305e63ac47578821107a21ac4298893000e09d42f68bab02820e9c3e787d511660bcc2a480d1119205340d08890945f0f7c1f08a2f220d22468458c19112228ba63acbab074e1f3c2f987d50996095c45982f31a1631d2642ce89211531d651388c896cf095c5d583a70faa1f3c2f98c7522252d3e78889e087472eac3ea85450e5a0e9c64587cf0bd2132c12b8be905e62d9c5a7831f074a383c06591131b66159c43d85ab18ea00144e683a3041531d6265825711660e9c1798c851a162322093c80702ca25cc17981270ed62b9c63a83551b9a29443b88dba98eb2eac1d387cf02ca25cc0938a0f0faa1dac0468ae70bd21c8c5f482f3169e0c7c0fc80cb1b9639ac63a4dcd900e1aba6ddcf7318e91dae403848f8ed6) (ReplayFast.packedGroup 6 0xdc4f0812513a2160c4e683630f7225444ad841d17c235cc09085a30196275411d8fe91ec227b408b85ad13ba24fc7cd425d995609722c1c583024a27444f0803913e2254420e91331ae516b603386ef13f1160e09289d100ce27e401c89f10b0627743dc83510dde27b4347835721ae27522c1c12513a2019c4fc87b9007227c403389f906ae275411d8f611f9a3cac813412580ce27e42c18b710b5a019c4fc86f113da1bd44ee89e1007227c420e8d7308ce32ac09245ad80ce27e437a89dd048e278401c89f1139a013464f89510a3a10746b984670b36124a2d1c035006e39fa2c1c06706c227e21bac46715ee397a033d11500ce3ba44e6406780ce41ac1aa89d480cf2d4c4f289e100ce148401a803701ae048442d841d1ccd019e83589d480730dd44f2803900ce2e7c4ee86ed19fe274201cc583139a27e41ba89e5007228040338f728b070dd44f289f90072280477989f900ce00e45008363023605944f4837513ca0fbc1f383ed13b219340098b2d13fa0e8428b8eb50b261ee45d689e089f318e471640398b060dd44f28039021e168c61e86eb13a22bec0e784f9002515261b68b8e89f31bac7e689d0807313e44e6854913aa0d7401c8035006e00ec3718c6513da25644ad892317c22f7409089f501ae1a4439b89e1180a160e37489dc8a93327c4ad8be106c600d401b86e30242160c4f644fb8d821b143d886950d263034072833289231d2c6b044718d2623a2033c80f13f21b8c4f6847100ce275417f837513ca203c4fc86e90dd627744e8859b043e0d9c423854b1fb62df4625823719a2162a238c80f00ce27541ba89e50922203c4fc86e313da11c44ad8be100ce275425484f98dd62742254c2ff006a00dc10f8fe91062032c09089cc892327e41a8836306c2273442389d080cf019c4038a0080cf203c4fc803900760d5c406806713ea24745ee4067901e27e41ab86e313da1a441ba89e513fa0ec42388953175600144ec8067185627a42988b4e88e3203c7044377887603a21bac37706ea11c21bbc49113d214a473389f90dc627b424889e906ea280437589d1100e12a439b89f50d061d2c29488eb112a25144ad82f106ee13ec4ea437793f2087c64b8376895312a44fe86e313da1bac4e886e913ba12444f484f913c230147018679043e275427d85291ccd13ee25489fd06ea280401c803b11d623bc002892313b21b3c3ac8cda89f315bc6b985ed11d62dec5d58c8708421b1410f8c5113a912a637189ed0dd6274437489dd06ea28042b7803900761ffc3a487d71be619e425489e11ae623bc49186cf0eb21fcc6d687f50f3e369c27d8b548953380c10e8c2686eb12444f48529007200dc01d86210af623bc44a892312b62f744fa837513f21bac37189d113da1a4439b84a886eb00ec24889e90a5200dc310857b102e25dc2b78257007600e424889e90a5200dc310857b11de248c5ee89f50ade1b1c3ac880f09f227b437286e713ba27442d9851d12aa1f141ba87a489f3203c34887370a4a1e7428b898b0e3112a602c8bc313a9124624889f902ca28042b78039006e00ec37489dd09f227842908d73192a1bac37188ef13a227b44918bdd13ea1cdc3488059095113e624889f91cc21b8c4f644a986ae2752248c6c7222a020a238c36b0b6d0efe34a869319590e9661682cf17610e8e17f823b1ece0d9c7b08c211f1a0cba1adc28304f605740a984a900e50a960488c3e844b002c56741eb8d8210345a4409d8bea35f2029c0531462027471d8a08824b14f4233899e81371ebc29e81e70d7d00563d780148133201c2388d170eee089203ccba31bfd01de0028b8880eb055c039405380a6283415287b912ba20b4872839b142204946bc8a3480af0d1c6f6834e80a70274504836703d6014a02ac46318961624109853c80a7281404e8a09054a026404d8053144a3fa40658bf480a7281415280990136014c07d8bf30245014e04e8a0900f201dc03a805700a601547b08ba485630d9c84840a586460292152c2a506c62812153c2a701d10a961a881eb06ae28320f5c09d14120ac43d782a503d616d40258d0501c2104420b849083d7027450481eb21ae2892191c8310426059a158c09d14120bfc05282a5056207ac51286411a06435a158c09d179a2822152c09d141201e403b807500ae014c02a8fe9217e2f340f54293889a2e720f5c6ef14290296077883104363d4204ec07500ee015403c805300ae027458780a50dd628c2092c3b121c9029603a807700aa01e40298057013a2c3c67286ed1429027603c807700ea015c0298055052626dc04e82f1014a0a9450681251462002c51a83b10746439419188c103f2359a092c2a5141a029409281eb077e15220f5c2a5141a029404e82f103f207ac51a83b117be43920f5c2a5048e02740f581250f6236c435d880d01090a9617f809c84a310cc2b140a5813a0d4c50682b106b60bfc506409d813a0294518812580aa015c03a807700f2014c15240a58526015402b807500ee01e4029809d136e002c51a9117001628d483583a31419027604e8a310d1e002c8358a35141a0294774911516a6281450c8a1d0762306c46090e4814b41ac1a98a0c813b027437a8a14813b02940928ce50d1e1b7436c8759127e1dd40f3877114720e9450e822b146207e404e86211442)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x34bc4a98bab03b614845e48bd918c621a458283db112904a64068ad102522ab46728acf0a3a16d41b6804b121e3f3457d8bcd092a07440e78a770842004c1ab850708c611941348abb159601cc4c38c9b0dc6343a094cce5159e03ec0878abb1a6e04a4530836d121e2f342268a7706ae3252094cce5159e2ab455d8d3701f614742da83610f723a1464a89530c3e11345bd848b092610840948bc70a99006e3b883a51ed90066180832f065a123478c82a50176060400c801b01c1019671d8a6100ca2b243798ce5153907ce34a868f03e506865008c9c80cb203c3db822506d616dc67f8a6113561efc6c28bc106a2292453b83b119ca44545a98a9d155a34dc55d8047176621045df81a112d2238442f88a9177601946fa8ea118e6108c44341a186d616dc55d8d37155a29dc53089ab160a31440ed84cb09ea299c48a88450342186227ac6a313562b340bb847d051613d4111484594ce245440e88450c3108961128ad0946341443244105839e041409c4a2f8d1e443435f4a2d97ee32ec5ac87731bdd289e3a787de89ef09bc13684f6944b0184467411986120462510c0e9022a3c0a50ec3e31c5107660ec820c83e71a4c84781f2943333dc0394a15843e1b1245bc2ff116d28461b98f9e941b02242b34a098d2e2822198c0ef066236e40b34a098efa1c82502c46f0b710c8e3d983229403059c29889fd848200524eac9fd02cd110e22189d493fb08d479c434181d20d0406449f980da442c15489b493eb437c09c49f1889a2ea2021c3ed008527b659a893f13d3330400949e581d20d2a4f0d0c1150527762d7856c93b31a4c34a80e0933f0c1c4cf80128923087c1b384911de127563a586c493a32c2c83f417b82f61cfa4e6c08f060e267e1f28910931f17a44c5c82712e702343e5493587ca3af248ec28321a52456396872b0951243686f858a921300c40ed84a892071aa425448ff923e248c5d5897903b6417c056c6190951014e02980ac91df014c580417780a6377201ac03500a605da46bc03500a6302a461c03500a639ba353c03500a61a9a44ac053006a356a27bc053006a13da279c053006a13ca448c053006a2f12444c03500a63e821cec0530739221e02980351bf9114601a805308a10ebe0298035075d131e01a8053098d0fae01a805307d5220601a80531b5121a60298035162d102602980350811219601a80531db1197e02980350cbd216e01a80531c99128602984a090b300d40298dd082d700d4029816a90a7014c889484f80a62162425c0351b11210601a8053131d20f601a8fa68bf7014c2fd483b806a014c855483980a600d44254837806a014c773483180a600d463f482380a600d46244821806a014c6c8481f80a600d46cf481d806a014c77d4819806a014c657481580a600d476445d5806a014c2ea4813806a014c59e452f806a14ba402c0351c891fee01a8053170d1fd60298b228fd7014c75247dd806a36f23eac053006a2f423e2c03500a6387a3aac053006a366a39fc0531c1d1c2601a88148d7700d440c46a9806a204a33fc03500a62bfa324c03500a61c2230cc053006a210230bc03500a6208a2d9c03500a620ea040c03500a602022d8c053104116b6029883c80c3014c03045a380a620e22c1c053106d12a60298c6a88ff00d40298c4684bb1d643f5425780a600d431085ed132a1b2c2b88e43122a23ac2138da88327115c2b8415194ae25cc2e0412599ea36dc53141238ef223fa090c5b51e6104661a58119068d02be7328e6a80cf1d545b240399e4601ca01bc0e702a2064a01ac12500ce27e401a87b3006e0d841ab836313a2275419189cc806f00d403389f90a3e0494090802e806b00d4500803913e2049403389f90246273401b835106c20d5c4e889d504760bfc6038b851f123d341098013015e423a01bc03713ca00d4500816513d214a4033812113f1048e01a8a0102ca27a401b89e50a52019c4fc836302433a0c7334037806a280401c89f1024a18ec5cd90d11e96045c3fd8012806b049403389f9006a274401b89e5005e09740928593007227c403389f91abe048201bc06713f200d44e88121024a00e44f880370d1e095c4ee85a70882398436089e9226e048a12ec6f513b9095e03386f513f1048e092803913e2357c7ce81e702cd048637889ec806b00e44f8803519961d6409089cd226604941b6909113aa019c4fc83570d1e1ee40918950824300d403389f906c60484092806713f2254442d8c6509522752090c035024215bc01c89f119961d64347812502472ddc2ec8257145a2762090c06713f200e44f8868f0476261409289e5005e18645a5833f16da164c2c5403580ce27e44f680350dde277201dcb05162606ca01ac03913e208ec185825d0b0611942308123006a27341b68cd3211e1a6c610403593ca019c4fc8125006a00dc01d83630f72169c4a8895b083a2f846a7812113d2032c739412384ba279401c89f10616019c4fc8125006a00dc01d8f611ffe3b544ea83d306a20db44e68c651d5625444ad89e90b4e10745f085fd0af20484091861f0196070c23f866e8b0700e44f8823b00ce27e436e8cab0dbe1a643ac85831ec23ffc70d89d507a60db43f38d6f1399160e01c89f1007e24fa12ec03913e208ec0928b5908ce09745af412580ce27e401c89f1006a) (ReplayFast.packedGroup 6 0x29241a8836106ae29844238a76879b019456785f5161e019456785f5176e2a2c25e83cd06a20d8c5248c55162e2b221e6c065159e17d45db8a8b0f72254c5bd8b170f9600f456484c9079a2b3246fc5f506ae261c3dc84c911bd2c5e0328acf0e5e10b42fa87cb12d223845ec86e3193e1bc45658a4914c23ea411d8065159e23dc587cc6314ed2bfe3dc895117923ec40564319861a4352184c68f06120c6418587b486131a3c2208aff05fe0c246d84aff8d1e0c643da4559927e3e7218cc559174611046868aff0f662c3c18c8b171cca15b258bc5af06f515665d184411a1a309457f8f691f3a1a3c6028559088230343c680ed1b1d2c3e34790a508823434612823b04823da4580c16719890d161a28c2095ff11040b382191849286e3b487a0941f06f461b4a0d82ce158c2b3843d01ce01ca297c167141913b66288c0307622fe400783250f560bd42e785cd0c3605b4276852e88630bfc58e43bf8b5e0efa122cb831e1d00261b382448003002400084308c97192c2f885ed1346160a325c9ab155a17d42c1440187f2066c20042bd8c96186415b895d105a25445bb8953175615bc265872d0bda26ac2fb85b110ea020c50789070f9217a44448a1b0c5e201c2438e8503320fec15e84008333070c0cc811b1321192e32585ed0bee26ac48a464b9346192c5564af98d1e0e243b48a06946b27647d24a2b8882169c28e8a25092a08740264a258882169c28e8e6500f2363a4b3c3ff1f9a004a4afc0eb13b226d248dc4990bd6173244ac5490a79213e8238a648a5f31444b188b90fd20f741e183b1025a19245e7852f0b9e259c78282f7029520265b08d4e8b8344542e047bf838a0f744624787876225a44bb8c510f9a1674325c5f3122917060418ab11c76020c52e8ce50dda2a622ced05f1d3a186227ecce5153104d609a8c8287fb1a6c34c80e121fd09663d78fac810741ac041419380e244820a8c0130c723ad209fc1cf021604fa041cce50f8e0544774808300ca148c2f6819304b2292c06b84fd224909660c9808300ca148c4078cff1dd233941fe896911c222a412c82050de631cc52143fd9db601920c9c80f19fe054467285c08107203c67f8ee902a233942a280830b4a2d443df8bbf0b3a0d440c99029011a20a44b488a907fa170653c8a570de629c21fec54505e60ff484641938d2e1da40f28cf10c9628ac6528b4482a32d4c7748e3b02a201942f6852319ca0dac2db8af90b8229c452b8a75147e011c3108bb310ba32c40c980cf0ae223744b18c870f9610843918d9d0dda29ea2b8c62116ee22e45e4812d0b9e2f3c0a541938c42148c0c985710a9e29ec2268a348b830194672836b0b6e17b42918edb12d2258c470881716ee417c62e85ed0a46291c521819f08a61e046fc83db109d0546672854506d616dc04185a5112a1a3c5df8e3b20523ba45a986a1048236bc48d840d17521d640a8878712be17023c3c99714e229f453a8a3f07b217648168ccd0a422ecc4bb897d0bea1cb440b882d08a62162370c2f310820d540148ec5134d10c651284308c9b1e1c326446f901211bc29e86e10b212bee02187f68c171a4439b860a912b020c34785a51129259e054816d029505360a68bcf0cfd255606b8034923b23ac72148958e6e22547ee8d9c9103002c020425984b2296a405c49d093209b4481404199ca0102286c8eb102e2dec4bb8c870a9e109c440436f82ba0e42096d05f078619fa020cee900821434553804f20d641ec0969082844f08cc48e412da10e0c2411340418a1a2a9c56d906700822a54183850d06de41ac4aa8c0910163b547db812d044d25562869083154d01068359115156e2d4c020896714d614347d780650a46448c54090c911ba25548034967954e14344b34041954e44542868adb20ce020c5898040947328e40e44af7903a12a251cc5b310e9277e0df8a128a1b44546728b53158a28e4347836b15e241ac7748af707a63fe44ef850d0d4201941208daf123610842068a35200d2bde51c8ee920d6203c6728b5306d61a3c5788cff0d4209046d7891b084210348038ba911ba1d645c94a3995c63394553880f19fe1bb45354a35975223743ac8b771329287e7f48f029213079c12243038d26103c35e41ab860606aa415c74b1055225639b900890bf223433f41b5830606d2068c0d101b2240a093c73d024d1ede49d80128d03437c09e464f8bd2032c09b43bf888230143d783be8a230db4847834a89eb0f64796437988ca0de21ffc04b06da0ffc0398a1f086633ac119908f0c9d0ffe21e85110929093e1b68d6880cf019c00cc065159e0d843dc895d105a2b4c1ee89ab12a22ddc6978c5907f60e84545839907fe1fa430f8bd9103e29dc55d895b17c215141238019049e292200cc3010b3e043c29b836911ee163c7bb832d0d02086400c424f849e42221e6c54d0d22147c615406780ca2b3c1b087b915a625445bb8abb00ce187c41c883307b62b2c3f38759079a131e37a8a9c80cf019456783610f72254c5d58ad312a22ddc4d589e70fd21f941e18a8b07a61d6430c84f514ee019c25e803d16162b342638d3d159214f4640406787a62b4c0328acf0f72254c5d589ab106e24241d98ac912ca1cb4566869100cd13d63dc89531756076c6318895160908961d9809712c906063dc895116ee)) (q (ReplayFast.packedGroup 6 0x53400c8be9092231cc53b424d912a38b2094c067159209345658129068325a45ec84cc8253019c564824d15961cdc34886fb04a2083c03280790a8a030456789ab03b60d0402c8a77076206046288b05157617a42fa817705361ba454e851d0b3619b4094887717150d060328acf00ce2b241268acb0dd629820a6c95d105a25445bb825100f2076c1078545151637dc1d0814c849b1cdc348876916262ea457c851b1bd1019e128820f00ca2b3c03c89ab0f72254c4a88bab16ee09341a08ad3006235b4697888900ce2b321a0c065159e094410787b912a62eac35180c1100e02648718a8b058b0234414424d80ca2b3c55d824d1596047c162424d80ca1b8c56741b58a3a166c75a414d87f61f341fc87cf0fde192c402407981822ab4126807915a606d453b814d1516201c88841b5955a09340328acf0f722ab4126807915a6201c06081b522222a2a0dac95317562ab4126807915a6143c5688807018226ac1d08bb71d3206d2126c065159e0d5c1264079955a0d045648065159e0f3453082b114ee05345458d7915a201e454e89ab07da29241b681d917b2207c1e98d7509bd0fb6556834115920f3453082b114ee0194567814d151635e456883b100f22a744d587b918c625944a9895d09962eac5f4882d07da1cfc72d8acd1626137a1f6c3b100b6071c4e28d5302de0bd444c887904150f360328acf00f2131a198c5ab06d20cc21a0c079153a01943778ace84a3200c56841b592a625740da8bab105a1fbc3e641b592a617745d590550e7d05b60b38251141901e655685a70a3a05b45648441092a0f3453080790096399451581b38e9a380a0b6c065159e05b43718aca82db2ab40608065159e0c24564863515a2083c0b68b13159a449c4138c8b160a0e641d18a7682db2ab41e68a6080371474403801a81830194567820f0f72187c1fa81b50b0e2b4c25281b302da2b2c3308ac90a3a01946118abb07da254c4a88bab16ee00c44f38d2f07862a2c1838847155a169c68387ff0a0a03040098d31069e0d247ff81b91136059c1a0489b81c602241bd4847841e01945678abb1356355c0ed8afe8cc3083c0328acf15760c2455689f1114d05b60328acf0dd605b2316c16704a214ba266c065099a2b3a0b6c16d14ee06cc530820f00ca2b3c2c38ad30c3e1ee44a88b7713ce2a2c24886e3159105b653081b3094a083c0328acf0b0e2b4c0da8abb0c3e26ac0c08aad0b4e1b8c56481d902da25445668b771a7d06ce0328acf153a06cc26f41d783ae28c20d9c4a500ca2b3c1078a9d0f72254c5d5862d14ee2c141fa866114c22c4c66581b28c5b01945678a9d07da18b47b386f514c1198603286f5159d18b654e8065159e137e3748aca894b01945678ad1094a2b442c38ad30c3e211c4a88b7713ce137a2c3c807090e0fd4688458185021a4458a424d849a29da19bc79f0cc21e820dac20f00ca2b3c31d8ad30c3e06d468e8a8a836b2c241f68307036a01945678f91069e29841218298836b18e458483ed07ea019456785870b0206d4316833704fa2b2456581150dd22a7428e8435091506d61838c3f036a0e5a401c50f14ee053426fcd7915150fb626f83ed09be0b6404981bf0c3e01945678ad30ca2200c545814d13ce29dc4bb88f717b2327c524480387c6137e0df83d307ea187c2438a2315a6141426f87ff959218b60328acf0de21b8c53084d91595137e5e581d887eb0fd40328acf0eb2187c107812e899b1b8c0ec8ac8894b0d5c2878a76886f01c403785ab1cca19bc2668c6d1466059a1fac80315a50d6e28e879c80eb0a0413d835b0026129451d8074879b019456786f50dd61bc454e8acb06122b22163c72f0b050ae60b384370a5d09360328acf06c20d8c5308a4905fe0292107c20f06a2019456782b9049a2b2410f8363149228d486b424d80ca2b3c126820f05720d440328acf179a0b163778a9c85730194567836114c109361b18a48841f0194567835714ed08362d7896683bb0b1c51841d980ca2b3c0ec8da514c107660328acf0f720194567835706c629dc524821f12be3fa20d1ccb31f1d05b634884de829b0e6c1be8065159e0d5c0ec8ad31bee065c2ec89e717aa02a41fd83f918b20afc2d9890b041e077431640a987360bcc46088bf115222cc18f83831c460b140d180a902da05320cbc39b05e60d5c4bb897512fa22a4459882d18de0c7c1c18e2307f63c341fc824d02e60ae40cb889a83b30df40ec861f04190a663758aca841f01945e18ace83b3019456783570f72254c00281d915a107765458953000a2b440ee861f03b20194567835715160bcc1cd895317d20c7c4ae882d12a22ddc4598ad31bee18ac1fc83fb1c4605cc40280a91c2508360328acf06ae1ee40eeca8b12a625440028b7715a2279c56980178ffe005a0eccb31165a010a033c065159e1bc43718a6116262b2a00cc065159e292464f895317562dec0fc801907622c146948c1480331a8c1e6856f00ca2b3c5248c9f12a62eac0ed895116ee24ac1b1854503f226ac53b8b0f07320a641d084a90b5a2a2c43e8301041e08340ec833303aa077405d853d17f60fd4569806700322b3440e87e509d61c52587c6a303f2019456789ab12ca1c8c14d8dcb0b5a2b2c43e86eb041d211e03287b9159d0f360328acf079a25a45ec8c9f0f72) (q (ReplayFast.packedGroup 6 0x128614c84a08d431a3c35046e18e6e2be2311c39b0dc116be00e8a2e875f148c42e402980520eba1ffc5af07fd0f5e31183d682672034099455f881a157a06fc53d01bd01ee2d3807a868b148c48d434386860d12068c02501a11446074851091af03a47b741218242122a001c00311ad26ee1b48bcc910f1a5c6764027804e221a432c02910c90f562da83d4909701c4607430d8052212a182cb0913b504a61828128844f0c3411349ab8a6227524c8c6991efd259e1838c3e92bf14c486849498ee6436a485c5491fe5240e2d78f4291e71a546ed48ef8b363d1a466c773182d227e1b390d68a6b14d46fd477f8d2e1dfa44dcb0d04a107de34a81f68aff1a6c2bf4899a1b213da44ad01504a122064ff85b690ef3b8c2d247219406094226ac40d09a906c60d88f6287fb152429e8af4827f012c2da813f07f9179e49f810687fb08ec02583fc8bc73c6c4ef88768913178c00c43fd86163b54133912c869b179c00c42d584660d32149c10f0a9214f47168af5161208dc244887705aa0b743d880e9082a1c820bfc87906c628fc86c8d7706a229f40bf80190526043c2a4853d1c5a187c31d8b09202a441411b848918d21f9443b83d314de40a44ba82f1205a22cc1fe8d80852705fc86c8363147e35dc149888122090a4e53a90d91aee00641b18a3f05262a0c440c6e914e205967e6880702c90a4e4ca89770dd2205c538804b0b6a0a4c6a7417f86c628fc86c8d7706a22f940bf84198dd229c20bfc04b121e14742da8ec1092a18cc27f850704d23fb42f1866f02fe01cc21f86e314f1041e11d84d91f3a2ff420c87b1020d21e654083570b4921de087836d0695217e3d8869b04861a6442f48738d261a5408a485f822a0d3a06fd0df01bd211e167834e8017002c70348458016226a41ac00b11dd20560058e34901f002c679480980162642401c00b12912006005883487d3002c1f447ff801635aa3fcc00b1bcd1d3600590a88d73002c6e946af80164182330c00b207d192e00588008b87002c50b437b80160dea2e0c00b14d116ee00589ba8b6f002c57345a580162bb22d0c00b1549161e0058ac28aeb002c2dd452f80162ad2282c00b14fd13f60058a5089ef002c57044df80162b62266c7b90dc60d5c53c44c782ce022429790b10ad112960058aed152a2b6c6ca8a6a826b04d436c44998a523232247c04b0b6a3b02227c14509510ff62e1838487ef02344b243f580162bb45738b3f15b10dbe144836e80eb1c6c03a871881bf037c064420d85020f8c826418b99c6010a0b2c04b06da059428e85b5090e04fc33a866d092a062c26d820d0c39083e3b886ae8293002c4dd8a9315ce05240a2820e87e708ec185868f21490fb61ab90fc87cf29bc54a8c6305190dae4758c5683f7059400c41718e1e13dc386411d8f620ff2041c72f0e6225dc4ba873f102e22cc0b88f2718ad007e0a38386801738ec4408083222a002c7748a4480172204041911500162efc52e906b14e60dac2db801f117e339454c83d907420d4c1fc82e307f625d447582f313462e445a98aab17aa224442d864903f6033408e844f0d750a8e11e8b0883d307a415143a990be09ca1acd0c717b90c660ff820e833706441e840ff8d3e0c6207ec531060e274c718811480830c1c58e400ba22a002c07e85c1008103f600580410b4a03f45a983a9010638ec52e869720d61da4664822308fa2abc37984fc81fb03f41f385a081fb2d4c0058041010603f48358a7281fb169400c8e3b0016010469b85b7010631041f68aab1566169400c800b008217cc71d808314ba268c4078ee51b0a2a64522804706b203f447988250f02066c4758bab108a2c1207ec5a5003201042f985f11c76020c52e89a301fa03fc4228b0512d2258c454881716ee2f24728881502590fb60418aab0b6e2acc52e89a3101e3b946c28a99148a0d7c8358a7314ce31444b48963102e2ddc45c8bc91ca215d427681fb11ad0f360fd87088753150c719434190123bb215ec0c5069d0a66012802706490a365df8a9284a316dc577420f893a126448141d98d3e0fca0d2c30718562c7434d8699145204547ae834e833b0f6440283f7179e160c1468e1c833309044b0853d175e03820a6c9e30d724102094c6950d1e27648478369143d0306466867e812b1a4c44f407985ee1aea035c72d07522592033c53d05063c2a032c1a50352375200cc065159e01e42a280c104a2083c0338ac900322b4c4038099091e2a2c56683a103b2254c4ae8965175620b439681db176e192c44c806b02de0fec1e987f90ee20a62035c25100ca01e40338ac900d607644a98bab03b6151400c8ad301322a2c5678bb7100e123c566820f07422aec4b2872d0c9621cc2f48951083a355c0608199012a37540ce82bc80d7094400c8ad301322a2c1d08807041e019456780c11ee6292464f895312ba2eac4168bb70bd204a41e9804307f6145c035412980322b4c40380c10fed006609480671592083c0328acf00322b2c08f8a9d0f721bd44a98a6117562d2c5798f77029904a60948acd00ce2b24128807913562aec0ec895312a22eac5bb8d6d1a5e060683988888033019c5648251041e019403c8acf13561ba43758a9d14c20d0400c8abb03b206040a6849114ed00660338ac904a2019403c80c1159e09345248c9f12a6) (ReplayFast.packedGroup 6 0x21c07481850246004c49f82e90f3d06163d7853d0fb20904157901a8247047c2d08b750cc61bcc86685c0810f007434c846d0a7a107a006c0950e46021c0068123023e36744a68c328247004c08b8bef101a005c3c4835b02461e8c3318b7502fb163c20b847282470aac296400d802e09444068bef0b6e1c8c04782e9014213dc005868309ae005c04780a109ee0adc128861517de180440685e90e460034716810f0f6614f41f7858f1e9e13547bd400d901a0e0414683d9051614bc29187c70d4616ec75a851d0b4200343f686250c4e185c49b87350986132473a854d05f60be44718451081620d2006c52f12ee25d4470886d1b0e153c1788505019600340f74087812a14bc2f485b70e4616943468a61030a004c05082b7024613dc128800b101e0c1c3a683ef021e21cc27e84db068e172404382d7059605f42c4844d038e199c3cf417d8cca198c3ce40878b7605f422685890b361684043850506ce1d9e37685c0810f021c3c346c383ee23cc1bd45c9802614f413e90391342259c0fb9068838f0adc29785bb0e4605f416b8ef482fb40b434185230e561cb43618bdd02fa1d9c3f2417d8e5a189431380810c32224c48a8ebb076a076c06a81c712d625b40be892f0b921c52361c523123e23fc312894289b70b6c1668b0308df199c3d043ef869e08f416d82cd0a7a162c33286630f45061639180950d1a29842d285e90b6e023c08b846f030a179426d8a7f09ee16942db82510016203c183874d069e0d2411583ef0f9e25a44908bdd089a026c2c843ef87321abc6a1836712121b0a0c2c1950bd216ec0b481cd030a24540e0874d07de0a34128881d205911be08b8195012a1c8c2d285e90b6e16ec4158169039a061448a81c107a61d34237828d04a20e8440e809e90571a3c3468a6110561792346c5e900e201b461d85e51c5a13f4346811716ea164433286630b36276c23687a718660aa436249db83f6271e05b879c8d1b07ec12880710b4a14bc00980a10016203c183874d04ee0e3c1cc82af16161f3c282896901ae0d5447088a9063e1eac4e3855281431a3c4f640958bd21c8c2fe86110c26183c73287f90366276c2cc8c3b0b26162c3468b7510e627b42398c13012a15a411080a08247010c09149db836629dc4ed461b8c42186a4edc5870b42169453f82510c421f944bb8975102e2eac2148c5109ee276c2824a7f900e2bea53bc75914d2002c12880431ebd29a66ce8fd317511a3630786130c2230ec3464a618bfe180c0394a518926141c7604a498a2e14243ce4a3b9fba329a51ac5170c6619ca383c1610c6e0e443d985e08e070fac2d045d381b23aa20aac1550911105620a8e3e8b2b187c2f041458a4616542f78145061e22d447c838b0e0e174a187c5231bae21b434587050e0620841874147916a25dc0a34a2f8c021f5a0a3c3850706051c0a2870104de12a43f686250c3121160748845206528ae01f834e93b708846e544d1869a17842688fc4933f0a2400989f71dfa276a323c94d0c8e27b23bacb1909f916167948cc31956161469846438c86178211cc68f0eea08e417586df0f42135435e45db8a720c1c61589170bb641fc4cf864320060d342318062944b08ac1a788730f69288e34a8d1887530b0c1d44a1f8d2610ec35e4a178a6630aa506c8371349053610f8059029a1b12502c163019127fe0b1801893bf14f46da49db82c60e5a4ecc09905191656030859488e333142388a2093ab1c544e2c4970bbd264645c8e7c8bb7058c2ed86930f69257e78c907f03d1246e04781e90549240e1838a3707c6090c1bd83468f0b20743f347839ece3d8411d8fc1022e1e0c4fb89910229190e32386430025066617f83690a6e0b6447b810f1a4606622e8c50506a20d4c08385c0815b1d7c3b086ff0ba2051c0a280ac803f1c0400f881c8c9b231c326849d0b99193646388c91d1e0be4410446f80861e14326846e8eaf0464062834a823b1a6c34c82ff06d2423c76a811c8e9f2b142d288a7156d05960b2820f900e083a1dfc7b90a0905960b28a791a4214120b2ca7b0a0a026400b816514e610640d9c1b3120630341df41b3945606cc5124165950240a428281fb1e2225a437586e917b2295c5388c9f02ca28fa2acc5231dae3c42242ca130ab10f1e17990e6823b1a3c08e432f85fe0fcc1a583471e560cfc0dd868f0d323e340098cb5065e0f8c24283c70e9e3f2a1f9c69b048242921e3c36716260fcc2428e9700e61d5c1e383a290bb08ec50240558b362c2402a801285b323dc16c85368f530744301866e8e8716ac29981328d572c24126450d8c4214321ebc7a90d550d0e2919124838b07141eb407583b201d219fc33f0685072e1b481ca82531a4c09446518c72257a30ec06d0e8516f62de86508bcb16f430e45438b7a150a25dc5bd097512e62de84b8896b16f425a40198bca00622efc5df003117862f0801882bf057c00c416382c600620acc159003112b625680188c0b181400c46098c1200620aac1550031056e0ad801882c3058400c45db8bb60062253c4a70031191e32380188c6f18dc00c46338c660062318c6310031180e30180188c03180400c45ff8bfe00622fec5fd003112c625880188c87190c00c44b389660062255c4ab003114fe29f80188a7314e400c45338a660062286c5290a19)))) (q (q (ReplayFast.packedGroup 6 0x29a44c48b74889f24fc5fe8cc10026145c31f87a0882f02b441787f887d705142c341a1815a1fe439181a11b950e7620684d50dae11141a78481141d0dae347893f175233044c08e90834302b43fc8723055e0dac0d0824f1b39068639180ad0ff20dac2c382af034214bc2d28091011e07a41ca8cc50432083c29f8251028b17b40a2439581220f2c1e8830707290dae0d0868f023e2cd4050863d06d636721cac74d11f50dae08b836b088a26245d7436b9f962d7421c874d0c8228a213bc3270691093e347893f17fa2ea466089811fa611ac7a941a18d1e06cc50f81a0815b1c8c647800d8e46003428b824f101a2fbc0568773073a25243d184df0b420bb40e2c6f30b8106d62878504815b093c5f7880d001a145c3919037001a093c27b85b7015a071412886010bd22fbc308852f001609dc3108587101a06d4150852d09bd0a8637285a084ef1a0c14585bb028e35e414641478a460f643f68975118e0d1432640ad8b6e13dc34181c504a2002c12786010c2214bc2918bef0516203400685e90e46187c7178639028e0a8415580ad05e2137c393827712ea1fb41e983d9071e0a3213bc5230b76231c3268e8f051a050c1ca424f838a094400685170e461fe41ce84f700160dac32c86530c6618e41278276873b024c3b9868f19961e844fc82ee86d707143fc8251001a024c04885b709ee002c1b586650cd2093c1ce85fd0c26183c13b8c3b165e0c121cec5b7001a07143fc84f704a2002c1b586650cd2093c2d086830b4a1cac39684e3012617a42dd852f070e238440b8921082e148c436839d083e161c22583eb09fa1aac1b4810f1e91112e0ea81e10a7a35245ee441f8c42412a20bc5bb0b6e003427181c504a21694396872b09ee14bc1c388e10bd2002c40787f90bfe298420f85a504a216ec28286af1006027c1ed83dd1072186471c8914849f16dc27b8683038a094400585a50e561cb43fc800d0a2e138c2f485bb0e4606cc297880f070e0c1c47084170bfe298420f85050d5e200c04f83d307ba351422583db1072093c62f84fc8897138c04985bb0e4617045339011107218643d08521122a141c06c84e90915107e2f482210776176c27d8fdf0b0e108406585210aa5105e2f4880f0a5e138c049801f0a4621b41ce849105de1e8428384930916013421f841386d231521cec5a504a240b428286af18a20bdc17a8803013e25ac31383db125e0ea441a849d0e290dae2d2872b0e5a094428b84e3012602442f485bb0e460dac297880f060e0e1c40b839d0b0e104c2d0835b1ae2141c20b801f0c363e3c24886ae882f17a453090cd05420aac8088121072a0f4c21a8163013e1a5465986ae88271bb421485c1082629821cec5e90122145c128836b101e06d42d0839d0a72102c34986952006058c27f834c8817203c1f7c539185506d60488c3d021e06d21cec5bb09c61694396872b0a5e0e1c2f4839d12ea0e0401a439d8b761694396872b0a5e0e1c2f4905f134a0f4c1ed8619122a23842dd83811e1e13f406c85370a090e1e4b4897714190e06291868311c2248443683eb0a9a078423d8bdc86d717f40d982770b32164c75a42778b42161c0f7c529132a188447641c5801a145c39188070eee1e72006c723001a195c32a81c50bfa184473287f904ee0dac0f78cdf090d0dae4e48dca84ef0dac58441c5801a195432b861f0bd21c8c29781c50c6218ec584863d0a4609dc5f7836b85d21e9a13bc7231ef609442db87f90b4a028427b800b1a7e203c4ba894305ae1e720e2c00d04ee071400b84870ee2424c3fc41c58b6e003430f81c50a5e161c29086550cae17a42dd872304a205145f780ad0516137c40a87271af20a341ec864d12ea1fb43ac879c861f39442d041458b6e14bc0a285a4838b17a40e24277801a195432b861f0bd209dc0e2c1fb0c0229840e2825084ef13dc2c38723038e07be4e385bc838f16dc341852f0a42187c2dd8723002e026424385a5051a1de4396872b06b619341b585a0801b003453f8250812b33bc41e401f80e201b42f2400d812a003400f80ad0b4a161c29785e90b6e05142ff8a61038e31443e78bb70a0a0e6417f828d04421d347ef832d1ac63af20e3c5b70b4a05140e286290c561f84290896912c623840e3828d101e1bf400590c90d1e32cc28241c78b760c1c3a68ebd02c2004c15b82770c32259c48a8b0b1c7214120e2c5a50fc232c414683070e9a3af40b0801304ee0ba44b3839910061d64720800a828b14842dd862119620a343a681450a0a036c1cc83b5122a06144ba88c70b9e050c5e9418587861a9a06dc6210c36036c3e741458c420ec4628861b01b726444b140ad8d4614bc2c385210bd216dc2dd87c7002e20343008bef07020944145828d0c420f64287850507360bcc0a28147068a1c1447e88a30705007e04a852f001a161c29085e90b6e16ec3fc84df102a005c3008bef0e4e1ca41288621028e35e414683d90c9a0bcc17d82f912ea1fb438087610ebe02b447c88fd11c2228c06d8387003e113a06dc521073e0e742d188650cfe21442a981c501b5051e43688f90b9e17340a186ff197e0f4c1ec90590519003604a852f0bd216dc2dd8723001a1fe426f8017101a1804393872904a235e428787d9051a14141cc83d905e60c3c0a3412397de203426f811f0896) (q (ReplayFast.packedGroup 6 0x92e29081d519520682115c28d04a21694395872d0b760f6c1ee88370c32258c48a8b77045626540ea81a0845b16ec27b85a50e5a1cac2c3825104a614843418bdd045a09dc1c3824b0d7109de12885bb0b4a1cb4395825317ba08b429086291b42092e12581ee84a7248c490897913520e1a125c25107ba0f6c29085a50e5a1a0c2dd822b122a206c30c422b84a20f742d285f7076a076c30d880312d618a449785df075242020f7c72b0e5a26944bb897512fa23844908bab105a2f740ed8249049608b448a8f0907f220fc3e480ab0002154a0f4c58709ee1a0c2dd83a107b217644bb897512fa24845d5882d0dda16840d9852f0d72076c17d82f9122a1aa422c8bdd0492092c1fc419384a2161c2d285bb0e46064c0d9852f0a4207a4146880f07b201c42fb8d8108b2245417d82f90d5107a62c384910d5e06c42ef8a23060606820c9c5870b4a168422b8071051a161c2d28a2303261abc0d18a1f060614bc0d885de834716842c381ef0341064e511805905621ff4349852f073206c40d040718bb225dc4ba8921000a2f74282822b00b23fa4511909a801300dc391800d01b602b464785a5001201c41468193031609420c9c4f70fc2002c2ec8975000a14143fe85c10dda168428e835b028a19cc7c780b7025201b40e940718012161c64785a509ee0264128800b00e2168422b819303d218844ca8977102e412c0d1852e83d3177c0f485ab2062158a0f4c5e102b6177c2d08fdd0dda1b142e0821d042a01cc25381a08327161c2d08457060e068c4048575035a19b428b874d072101c6128800b036614741ad852f0ce619b43d380b70b6a0b440d681d3002601b42818f8f0912124435781b08013161c64784f700120a3404c8251001601c422b85a10a3a0d6c339866d016e16d47b14071851a0e642c385a5034614bc0d885df0bc2060c0f481a10d2a01c403983d100b2064a038c071055635c425b41e9894e103c23b8072836317b430d41a38b0e06cc50f85a10dda170451181a10c4235944ca41a182c61782004cc8f09ee0df41e580090a5e06cc158819f8ece16820c5c18b0fed0026647837d0796151447482ff0d2a04a44048f630362023c0d78f25001236620a2c0590a3a068a095ce2d16ea3d8c33840ad815a1fe206dc00d0e46323c3fc80db0e4600342db8c8f0b4a1cac39680370a2e138c0498043191e1694128800b0b6e1ebc27b85bb0d7e1af40fc81e9082204ac0628ecd1446086417785c10a0a1e8437685090b4206cc67b852f00e60e1c4548c7309fa16d487a412b8f5e1afc049804304a21ecc27b812b013624240f3858704aa01640b3853f0692141429783d3033d04ae3d786bd08221afc28b804304a21ecc1a7834b07a63f043f38975175604ac2e086ed0b4206cc67b8c3d0a5e05142a18ecd043218cc039837b0b6a1ea20a2c7b30a7e031c66e8f1082571ebc02c82150a0a059c29f8edb0a5d036e01b804304a2002c27b872301b620342d2812b00261e240d085a5008609443d987af0d7e07a40a2828d12363ecc1578277072905163d781450bb1068602182510f5e0f4c3a687e7051a05164ba8145000a1684282851d00b232cc303412b901a1694021825109ee04ac1f182cf05ba0a340a283390b4104ae40685a50086094427b812b0b420514146880d0f661ebc35f825305ae0b6c0d0896684a71ebc35e8411101a094c28d879b088a059c13e82de84a71ebc35f87b30f4227e417582cb059a26340d0c397068e0c9c75f412b8f661ebc28e86bd082206843d082cb059a0d3c1a380c50d8616d4087812b1d8106863d982d705b60d3c1a380c50d8616d4087812b14a1036e01b84f7001a1c8c06d81a104a62e542d042538f661ebc37685c10d7e1af4581821508220af210bc7b30a7a09f4807823d1c52043c36141458f5e05142ec41a1859e0b743cf40db80861f5c2d2825100161ebc27b80130f120d6c2d080db07a61d343f3828d028b25d4002850500b21d9a06dc0430f661ebc59c86bf0d7a0aa4177841104a608545154043900e349c68980431f2d00de2db8723015a1fe42d2868f082e00dc0388cb3043a085c35781450a3e059c29f853d1b3a14bc2c384110bda036c222801b04a1051605687f90e460514347840d1b39051605687f9082e1a3c391844f011e02442d28ba90ee209440a2852f03422c241f5863683431c8c00680ad0ff2105c347844f006e32cc10e85a50342023c0f480911b3a33f40a2852f0b8214141a981f912ce177c4fd828c828b1a3c50f8c9c806f105c39180ad0ff21a3c22781a1001a36740a281b3139e2804039840d039a32ac01b41458e4602b43fc868f082e113c22887711b3a05141288091001a135c3d984db0dae3c942748fd319ee12041ce89050cdd13a631e857d0cdd136e2978723015a1fe43478417089e02442d286dd1956026c1f5853e89af1c8c05687f90d1e105c6ce840d15e61b746628f68881b103464e4145815a1c8c3fc84170d1e113c0d0800d0a3601cc0e68145047622ec10a8037091713546ce41458e4602b43fc868f082e113c28d8073039a11443c7851d0ee2094404881a10b4a00346ce847b0b0e16bc11185cb006e14bc40481450c6d00de50f803688f7024408b863d131216442af867088a31a3c227808f01222ff4177879f0f42147428d866b1b3a) (ReplayFast.packedGroup 6 0x37641cd83d92192171c1c244ad94ea18844f044a79af2184428780191d1a251c0c1875107911266308856b0c223a3467d8946863f141406584fd1c4e0d5418f88a516ee3bb42ca87e889030f940e0447f8c6211de2998e570bbd11ce28e86a50cee062474641338a62164c099445b8a6606340c18455881a15aa225c5330bc210347c5441799222822207c6e315b9103600c8dc70bc1021e043846d09721404469440b97421ed21f5c4d3097507be25681ee859f03bc16742b9857201ca1e0c9d313ae0cca0fac2ff042607d21cfc36314850e761b08a6c859f10f44ee41198a62059c1918233023107d611981f50696097c0dd82cf07e106a637284f6814706a40514171848204620a4c6fb001216ec386880b0e1d051e29785230df600242dd884910da32fc49788f907c21c3c0b885ef08fd048e1ec87ed028e25d4136892b050903d637d839f102a0e74146814909ee1804308852f0a462fbc3a886150bd2203400485bb01ea147428b83c107d212e42e0812305da161c3cf86210eb2204c46e854c81eb1bec1cf8815073a0a340a484f717de1d4414586110a5e185430085e9101a1e743ac87730972048c2dd80f50b0d0f0628e8380873f052427b8bef0ea21854406868f12fd0e765f78751101a0f02138c4f90e9a333a0a4c75b0d061804308852f0a462fbc14585e90df600242dd839d10da22d4496870d050a12746bc828d07b2051c138862702910e765f78751101a35e45f7828d05e6139c2824385a1860e1454442b38fae1f6c15985df0bc22ccc87d43958962177a1c0c5a10de6137a137c01d13e62d1c03784b482930a342db80090e1e09bc38685bb02e2126c0a4839f1cb220d21a1c5ed1fae0d0a19cc4ab0e3d0c0e2f688f485bf056c16e89f302c50b76259869d0e310b5e34d897085a7085411a80fe8597167c58482ca85a3187c31085870b3e0b2e29e81e912190b068058a33002614fc31b85de857b12c430e8a330455094e34b877d04a50aae30f85de85531c6466484ab00e50a8e2998a1f1446068213ec4990b0d09de02585130b6a35a468d8d4c84e71ef429f425389621c62124c68f166908ae530853f03e312c40f7c6330bbd07a62cf853a838f056c00c41938bfa14cc493418b81322a520c3c4590d5103d6310814681b71a3c5798fd30d7903566c98780816317a476f8600806f40d401b40598b1a0d3c2c782a30a7900de7408348801b288c29e858d10e634ec08a40098e46003401b80db015a002405880710a5e0164403818a80e338b40d985931cd62dd46498589030e11cc28b866e80b300dc128800b0e46003406d80ad191e00242db85a50e5a02c471684fd0e561a8c27b85bb01aa03d44548921032601c45ee844d20061624205859b0f9217dc2d088530dda21ec2e080590a0a31cc5cb8c4c80e316ec0f4892f038e0e841ec85d9108225f4282882d00e2113480180590b820d7c3df885883d325ac4bc88370fcd071e2ef84970d0616ec0e387151126223c16081df0b5a220c040822f076a0d7c3df41938b6e003401b84f701b602b43918c8f0b4a002439680b11c5a13f4128800b01aa03d449086830b76064c4ba897d175624ac41681db122a222c0f48bdd00e2071a0f4c44d08aa16242cd85a0838f3aec4ea407187420f6403881c70b81075603f868309de13ac5ee87151d76077c1d083d9045e071e1af824907f1064e2db85d90fce1f9414683d309de0c1c5128bdc81eb1cac39686830b7624b44b48977070e076c2ec87e70fca138c03f84eb122a0a343f58715111609ac75d82730bc2259c5ee81d503c60e6448f816317d21a4c6268b650a0903561288e2d09fa1694395872d0b76035407a89771d3a0e1a07ac5231c5a13f434185bb11c2248443680f516ea1624225801308c61c0a07ac5ed0b76166c1c085a081ab1694128872b0e5a16ec15b80f50c4e18941c3861911c2245406a8f0e81eb16942f6880f07c60c1c29182511a7e25d44a182d3069e21cc42140b1991e169427b85b70c3e18ec584863104a2002c69f8975004e14bc29185ed101e0f8c4a182cb05ae0cda013c6390366164c73585631926304c59789ee80131c8c006803701b602b400480270a5e02c4128880703e102c62c384f70366168422b861f191e16942db800b1a7e25dc40b86ed0b820ac45118071143e0a3407484290af218cc0b180fb0e9a316c06440278162009c12840b18a8a002401b85870e46003464785a509ee07ec40385ed038d009e2c38723001a00dc0568c8f0b4a002430f85b70d4613dc2dd87e1001634fc4bb8975102e2eac82581db0b42214c28e80b1004e19741ad87a7149203d2058c8f10df1009e2c384f71a7e25dc40b904b0b4214740f48b57051a091c69f8977102e412c2d089751756076c45485211b421cac39686a30b760484249843f009a046c058845908261414357835305ea034417b8027064902c669f89751756076c48a885512ee205c82585211b4215ec0f780b107ba0402004c0370b6e1c8c00680db015a323c27b8009100e094400581930b82092c115852e849706cc116422b8b8213dc115822d8dda1682115c5a504a217040f4828d0b0e1cac39686a309ee1a0c2dd872308f21474116844d08b2116c0908387084210d447086b9045626944ba8bab03b6214c12586bb05ee029c2828695221d))) (q (ReplayFast.packedGroup 6 0x47c0a384df0e9232846ce836b0fbe0abc23d81cd0791051e08f85a107360bcc138842b0b8244cc29640d1810a0e6c17981330a5e148c12883d901ea20342c386210566137c3a48ca11b3a1f7c157842108a21d640a387ed0d161a244bb897511c222cc463855107060d1413680d085670bcc12883d90cfa09c459b8cbf09ae17020dac085036903ce042828d04a216dc07a880d0c9a021440682510b6e03d483a84df102a143c28281330a5e161c07985211afe1702138c67d1afd04b6183827081632f8c5bd88c906361ad2042c085016200cc44d8adc8257180429c863102561f7a05bc6e3149502c6042812d1af202dc019850f0df60acc4a9895112ba2fa44598b77105a18d482f835b10663a7433f888d01620f6431d82f307363a2c63740b18a462dec287880d151a29bc6c58eaf0a1202c21adcffb151e29ec41187e7057e43120c4c0d71dee197c5c5412d8522021205bc0b700671ce44068032816f04cc2878a7306ae1ee44a98be9155e1984099850f14e618ac58990eb150d021609980b7157220340968749145e148c6bc8a9715d6143c44a811115060e6c0428ae50d061bac42683c714da22940658a2318de404c37481f906da2aa4362851d06b610d42da804b0d022942042c085025b02dc56e812d0dc62b92096c0b701721c8205bc80d025a1d2451780851af2143c0c480b70f7235ec1ab889907fa106205bc95112ba2ddc41690210c3e02dc1ec85d90eb24414874879e816f2a3c37486eb150a296428e835b0b36093405b8eb4831319644bb8bd90f7235ec1f683570c521262096cd79031204b4099850f0cc6199431d4669957e2934333cfcd0d5519962918d010566254c6c38a8d0dc62a3a331caaf0cc31b8c5584659a04218845608a8918222afa329cd471579185e3fa8d4e899b2af488089948973148c2f7906c816317a45f780b10a9a0a2c21380d0831335e4287812d03120ace3dc84cd1131062640686010a1e18fc4a88b772042187c159853f191e3a3400e8747030606242448a35096d04b60998d79097204b4287811f0bc6049489983ed0f72254c5f48617151a29e4525839b189d185e291900507b21ee44a88b7712a61f9c3ac8bfd0cf2361c23945e3955e05ae3778a98825b143c25c8d790bc6185c6bb816b1ffa0f640968a6e8c2f08ec30b816b07a63fdc7fe83d90cfa2a243108e851dc203ec178834e8c2f0d441f68357027e12c20b5c5231d5629d46ec90c315120e6c6c38b2910da22fc4ba88b5218a0fec2ec8bd51c460afc0b545e382662a1c53983d906ae194a2d1caaf0de2297225cc80d0c0219346bc80f30972143c6bb86011d1a0e642d186171ff9168e2f186170b462a3230bc6170cfa40f230bc6f114be3bbc77045e394f21bc452b40f38476180440687d70c2e14743c6879917fa1b7c34c80f28973143c4068133155e2a1c53983d9032e279c37890990c3e29743ac85e2825b1984378867d07b6148c52f89931dc218843dc82f712a625445bb8d6d097204b232bc35107da35dc76a810b0bcd13165fe823b0eb213141a746539d562aaa019c7d70066180231cc621083e1fb42d0875906b500ce2878739101a35e43488b630fae00cc692863917dd0a4639c87690d2e1c6c019c80d1b160a44019464d8a7218c4159463f9a4a289a31dcd2114f118e61578eb90e3e417425a4635901a18046c5462b8d2e1da439c880d19922fbc3ef8b27177118a628e835b009616d452840858e92203434780851b39185e40686010fb61f5c3a38189146a19cc31b8b988c2b058431b85e08bc7180415982d70a7d1526318824c87fb166c1a883ed021e152402583fd049a04f461e845f017a178a308cab114f62ca452645fb809627d22e5c3071e360f8c35545c98a7218c461588730b15171e2338cab1e51168e3dc8519832e254c3f485d917d222cc3ea44e18a3210fc270459986aa0d4c27e82930b8116561f682931aed163629c86310b1115f60e4809689cf14bc2c3852109cd15ee6e78b7f1889138625584e083c3078411745798a72397a2bac46718f62c241ba455f96e617622a9c4a90bf618840c24065884e0bdc03c88650c920194622452d89fa035c1aa8ec28a2718dc009436f87ca0dba284c5231b85140e2f78fb489f318c430084f58a72177a211c42300f113a61c88f410c66324424444e798e213f226dc4ff0911068629f81a089af1d6422684d884bb0f641cd82f3063a2fac45282e116ee09743d0407985ea01e2269c531185512e64638eaf0972175225dc08112790a9e71982a70f690696615869b1856069434c83e307ca04547b285908973127438444a78956006416fc2df02c21dba18fc40d0ac504ce00b8133063d0e1611b8262863f0c7c25389990709129e3a185ab101a184431a851d0cee07440e787470b7a14241ad43858a1e408c6bc831f0e86129c437850f09620d5c18f83850e8512c653c84738dde29c218fc47313320c7a24cca710dd229ea239c80d0c22169c239431f8a1e35e4811831f0a661264253c2510a0a161c146881505e613d224cc31f0a66143c1f684b0863f143c6bc90230c22126412885050b0e0a3440a82f307360f6418f8f2d0ad6395425344998a1e0fb424c8e55094e12c643783858a1e1ee44a88b7712a622cc6bc9023095a0e143f490250dde3ff21c2c6211512) (q (ReplayFast.packedGroup 6 0x16d428e8021010a3ccc025890f1f7e12545288d1b08ba112461787b909ba19bc4ae87a10762070c4169084810b005c01080b0808b00a401080850b3604fc79986e3149a035c632895312b62dec0028be11e1e2a3c29c858d07fa2dd4615845f08c603ec08a8013052607b417580450709021609f86e3149a2afc1ae87b90a42254c5bd8bab010a2eec758834a827f005c058c6e315c500a631d8021802e008401485a50a0a14bc05881fb0ed602640b585ed0a46002414683e9074e33843e840b18052137c01080b1047e168489981c4816300a426f80b1027e2c4c2e082298de6168209fc017016200a42c382510a5e137c2d28365081617b428640b1805214bc2c3852104a2141426f80210012205411480b106a204fc1a985c0845300a440a85b7001214bc2c3852104a2141426f8021045202c61f480b112ea0e042e0836d0476179c0838f3b0eb226c2114c2710b0e1704128822911d625d400b82050a4216940a78a67160a25a44b1891911523acc5e486b51f32109c41a4229802e19142d24029804200a40b585e3004200a40b58229002e0dbc56d422982ca2cec0fd416b900e1dc43b585b50a3a0e943d2879d090e0ab44de866c8053005c0148ab7157229cc1ab8aaf078e1ee44a98005150e05ac1148aaa82d729cc1ab87b912a21074205816a834b1ee44a8841d16ee053c57f4029834a0f2401441a588a206940148b3b06c911460148017162621da205c7690d2e0d945a686d8834b29e40148021034a102c4a9442b8c6214e4716440b802e2a044cb811b006a11cc1b2c7690d2e1b640f28461048203a429f8b1c805300a41ab836487fb18c429c858a86cb0d9401483d7811a26e21b2c021002e2b6c122836f04e30db409f4245802e21da014c029150508fe7f38de1127e08fa014c021034a254c5d5824514ea04cc01441a594f21ee437886ef06a2295c09f8a708053005c5408a7d14f2265c4a9895117562ddc20e8d6d029e00c44444021802e00840fd81650ed6026401485a50a5e13f4004828d0bda035c1d383650fa100a6010876b02ca00a413883c6805307ec29180990ed6059459d801715b63ebc5298a9506ba035c17986b0804300a401081a5016a168426f8b1303890696010800903490d0e4fb8162834b008427e852f0a0a00a41aa811f0a0a035c00b85a506862004318853903490f1e00b83c6848b005c540808d048a31dc53883458c6215e2010c029023e0d142f1811f00420f26589812484531da434b8b130082332429e8229048203fa010c017023e008456d8a4b011a0d741c6cfc912c900861c58021036b1bbc5214021811a0d74632896512a6256c1db83b917562f840da803d12e63f6401084a88717005c1b7c6ef154d0d16014811f096109163778a7880431ee44a98be916f6035c01087dd0aa20f5c1a24029802e00a42dd85a509be141429784fd04a2161c1d8884106aa035c146836f0e4600245898769008217040ec877b0a7e0914456436f81ae0d541d88b051e0225a417a82f711c222a462f8bbb075a06262fb886480530e2c58985a307160dbc58983ed0f72254c5f48bab16f600a40a0838d15ba379452a83b103110e361f687b912a62dec5f48b1300520dec4ad8be11fb22f6409287690d2e1b640f28cc108c2090444380e9007e0d241e988688053005c0148ada86df005c3b4869716260fb43dc895b17c23f644ae882d12a62eac4a88a8114f22a0c5398a3f14ea04cc52b81250062076c5d98d6d1f622bfc36c8837056e07942308859110e09041cc836f20510e2e00b83ed07160e3403283c7956e0ec43ff438d8172280a032c3ed0f72254c5d5838d002e0fb43dc895317560e544ad8be11fb225744168951083a2ddc5f48b7b158a2ba47d78a531fd643c48038d6d1192035c75783ad085a01942a983db18890e5600b8adb071b02345824029802e294c7fa900701ae00a21c5c01707da1ee44ad8be11fb225445bb895317562a0453c8a7d150629cc51f8a75026600c45d983839ada22221a2c34506973f0c17a82f710c90d1606b86b08637169c24a400180020c32159c5391be10a4e1ae8e7e852310540e34271948a0d74539426d8a62102a0ffc3950bc2058400941b595ae1bbc5514149a00a2a320a3c2f30c422dec5f488b3118e361c29584b91b7e0d1434587fb0b06208424d870b0f8a0e2a099ca730a4229d2095c5231ab9048e26784b481eb1ba454c403383fe0c7200bc0170065022e17f8367011503ce11b834a81a31d644f8408597d22dec66380d718cd00ce099880d010a094429780d10e7200cc28784df0a0a0a4427b867b1af20a34179839b01e603d4291855d0f5a17044578293189a13f207ac601025613e431885390fbe166c03185e11f9e1642079c50f0a0a0a3417983d909ee19ec39c880d0b0e1ae429089771b0e23ac31c863481a3021412885b701ea04cc297880d1af20a3406884f7001603cc091861f0c42161c84f85a10dca0e3426f41238a4616dc34183d9001216ec0918cbf0fda17bc17c82fb12ea24ac0a440f38b6e13dc341800b01ea0024287850505e60e6c07984f90c6214e424b8e2d0e1a13f47c3892c81e70bcc27b868307b2161c35c8521116a24b465f8e230e1a187c0a18497091103460428d79051a09442db80f5026614bc40680f30a4606d4188863f01a2) (ReplayFast.packedGroup 6 0x2b6c01d8165011a005c56d8099133a2a3205ac03b016a1dac04c817a816b005c01d816503f600043b8876b1f5e02d43778aa712822b1429487b912a243240c540b58076059400b8099094900ee05a8add04ca005c01d80b515e204c458982df02f7023474940b5826200ec17380010a6605ec2fe83130c2a24fc16f83d70d2e02d41008ba7026a071a16fc2df00010c4e8148b1307ed08062c9820085d7360c48842e782f600ec098824700be097600085330bfa185449f82df04ba095a16fcb130b4e147468385330bfa185449f82d702c60c7a02fc017137e2a547fc82f30736065c2ec89e717aa02a4862852707f60afc279889705ce016c02f8f0d1c22067212bcbfd09b20b5c34c8e7113fd01f6299851d1a0e010414485fd0a66095c03e4131807604c2164cc651479097631885930bfa11da098c17b048a04c44dc4257881a05840b1893f0d3644ba098c0010a661c8c04686970ed20b7464e40b58ed2094c16e849f03b2144c0d0407d8b4e147468382ad0ada013409883f301c500ee0bd807d00761ee44a98bab16260e5201dc07d01721ee405a807d02f600ec4a942018a761da4678877f05ae3d9458481130b1500ee5d5803a83db10745bb85290c4226545e4814f078612ea05ac07d00021ee400b895103da2b1437780b5154d07b600b841d16ee14a431089951dda1d641e98ff9060e08ec26c834f089a428205ac5a70a3a341c2bf82570ae9028e4a885290c42240440c407d802e05ec0f68adb15ba01f41c64045883a2ddc294804501463bb203ec01715b626bc3638723011a1bec09280b5157a14a4310851d1f92080403e84cb098639ec62842019436298c145820105de097424f8a8c80fb188429481770e66155c2f9893112c6186c49c807d103107b6390817b03da26e412241378516081c1d68e651d6e032c09b86b48567417c15941ed82f6091404686f1024a33c423080e90f72264c3b486970e46254c5ec8005103e29641e981ed16290ace40e87110d4d0ab628e831a84af2d64089893e82f72a0c53c86f10dde295c5388257002e2a04589808d1bc629f411d8f2b132e00042a287b912ca254c1cc83b320522eac495897312ce05ec13584c10e25095e08f8a750a5218843dc8eab12a20f4c20e8c291ffd01165bb8045103a26520f6c51d140d06263b4869701b314745054045883a2ddc2948eed132a053c22982c90975008600b85a515fa1ad2000c00109be008427b82a1002e000426f802109ee19ec29785050b4a01140fd876b100e17b4004805d01320a341d385410fa2035c4b484fd1ee61ae202ec2f313b10116010800109ee14bc28284df008a017406c851f0a42148c2c3859b0c6236d409ec35509f903661a8852f0a0a005c33d884d12c6169437385c101b239dc3568b0481b3032c06b84fd0b6a012c4878667027a11342c380fb1d8d017600b851d09ee19ec29785a50f560bcc17a82f7062a0c5c189828d0dce170402e8731170210841aa84fd0b6a199c1ea8fbe80bb005c27b86e70b82094428e867b0b4a16ec02e872300121cbc35685990aa2161c46e88e110360d545bb8969106e13f412b8c510fd216d44878fbf05be17a430f84da80bb01744b487d10bee21945c0405d9232238435a81890a9d011600b80210002137c27b867b0a5e14142d2804500ba1cc41db8207063a22ac45288a9164221344b486b50a8e1f4202ec0450002008426f801709ee1b9c2e0852f0a0a169402e86af01b206b478240d981ae199c27e405d802e169412884f70cf616ec2c386b90a42206c42688dd013a20ea022c0170002008427b84df0a5e1b9c2e0851d0cf614142d280450e620edc1038eb112d2246445486b5064a108406b84fd0b6a3502022c0170002141417b82f50f56008427b84df0a5e1b9c2e085a50b76011443286af00ba199c2b284fc80bb005c2dd85a509be14bc02287ab04a213dc2c3881b0559011617a87ab00ba05042fb80d9008a07b2156c01705ee0bd43d585c104a2137c29785a50b762194156855111c225a441d85f518a10ab600b85870f56094428e852f0b4a16ec06580d709fa16d4025890f1f7e0db409e8495089a117407d84490aee12f440b883a85270ee42fb80d91e0901161dc85f7008a153a0f6cbff106106b62f485ed0c620acc042416b877217dc2e9404591ce23844578969064a1acc3e8400180022abc01086608003005c010800103f61dac680804515b60234181816505e602645464065802e21e2000c0210002429a014c15b174e0b7a000c0170002166c0108029008a3ccc28e8adb15aa26bc032811b06ae012c48787b9092a117c4a98c2f08922eac002803509ba2a3429c84a70729019600b8adb1496418c06b895316f63c3c6aa80848003005c0108029008a2b74799851d08f22b6c56a89af0002046c2da83570096243c7df87b9092a13fc68d845d12a630bc2248bab000a00d41ca848909ba0b7c5464001802e2af42908adb1496418c1ae8fc312a625447d88b7b17562fa420e8bbb00ca1a14343800080cb005c56d8005151a292c55e8b7b17760d7429080d718a617b42f48be91f62232417a82f7061a100c1e2861f03420194113813f83f231ca042c5390c62166c28e866f035a1782000ca9f0001011601090a70042011404286e30de215bc08d866914c90216014804506ae))))) (q (q (q (ReplayFast.packedGroup 6 0x81629c863106260b7c05a82f307362ca471682e683af166c28e86312052075c53d8a6f07b208146748a7d205a23142f48f56840b0814103c6eb14ad075e81485390c6215bc0eb82bb05920a8c00282a7117e25d456f8a651ff6299c10342c992a6001415142bb83ae166c29c86310cce02142c6858b0bfe180c20a8c790699075e81485390c62034c37d81d7040a0a8c00288bf12ea0a9c293835a854f1bac71682c885472a3c3758a58840b007c29c8204840f149c46142058a3a1cdc7a286910b3600345ba876f054d075e4a98bab006e06b481541798a7218c40f885df00c612cc2c88117216a0452069c01f0366034c18a850504a213dc2d086af02f2081c1e585870b6e002422b87cd12d2258c4b788a912422ddc4168bdd0dda149c4d482bb03ad05e618a801f0a0a16ec14682f307b20014448897503f2176423e800a81a7007c0d980d3025b040c57240d3803e06cc069816d09320f2c0d9812d0f72256c5f08953175617f42998545040a3f640bc825d8dd61ba452d417995422b7c5268a651cb6314458284cb0e7e05e41b8405b80b6254a102c9171d3504b62fe85330c2a1ee44a88b77079604b4606815b08b617843198013060e41fa096c5fd0a6618541518a23143e187c31981630fca004c2258759203d034e00f81b3025a1ee44a9895112ba2eac4598b77105a034c4cb831314de29d4814902b0f9a34bc1ec8bd7099617740cec19d07f1034e069816d858e05763748280826f001c5118e9a825b17f400f85330c6201c2081c6e91551034e4a98005019b2a3c3748a848163265c01a8a7280fb24544bd84a880bb05844e6801d09a1015e1c4894f020500de16f8005150d00ce5bd85ed18be00d2017c3070a6230ac48b869310e62114502401f803e083c01783150d5e007c3b580ad0b6e141402e880703f6137c2dd800109ee1b9c2e086e50b4214742d38d15090e19b433a87250bd20a2c17687a5183a1d6400980b1039e13f200fc033005e094428284df062a16ec00086af00ae0a3401b801f0b0e170410286f30b42169c03e8621019a002440a8b0512d2258c48c88a916ee22e435a877b0c9e13b2066c5a70d2e1da40f28cc9048239940b6401f805e16ec18a84df0a0a1abc02b828d00022c4c01b825d001216dc2c38b050c42258c23a8b7707a61f940c28759124a007a058c7d10fa625a44b580cd01a622a4497831d06322d0a019c001005e137c27b86e50b42169c37382510a0a0c5409686af016200242db800b078a2c145a0896912c625bc48c88a916ee20b409b85270fca269427583a905ea00ca058c3150d5e141412885c10b4e04b414684f70cf616ec05883cb0b0e14a43108335079e13f40ae8b0508ea25a41ed83dd1152205c7598ef70c2d04b618a85bb074e015a01bc3070a62164c328812d16ea1d3401b801310be28dc1bd4335851a094418a85e91cca1f3c1d2873d04f625a44b187590ec61d9438e886d16ee22e424b82f70baa1fa20aec51d07960c1c39183d501220f9450783350ada10cc21e84b51466059c0ae80c887ab1474391876f03b21e84176816c87a31e3c33743cf8a3a012c7df83ff1a3643d21e5c5330bfa0bae30a802903e21eda058c5930a622dd43b780b1161211a400988d309fe2d1a103c5930a6217f4318858d1c5a177c042806280af0bcc00283d9117e25d43f48f090fce224429384f3057e08141038ed0803f0c1c363824717fa08ec26c82d70dee1a6402b834f0a2211e41754017802e007a1e4c0170bc90f1e00b874e82ff005c0bf43c5802e0fd21e1c01707cd066e00b819a866b005c19a43b9802e236a1dbc0171d4d0eb600b880e874b005c4014395802e316a1c6c0171fd50e1600b90f086df005c5da435d802e3f421a5c017200d0c9600b8ff8863f005c7e5431b802e26fa18bc01715d10c5600b85a48627005c54042e7802e294a16fc017156d0b1e00b8ae28557005c5784281802e2a9a132c0171589083600b83ca8403005c1e8418b802e0f3a0c1c01715b504c600b8a6a816b005c54a403b8e620b1a017c017005e2b6c01d876b011a0e3201dc017007600bc56a8a7915b6000456e80b5026244046808ad7011a0e544b58963125e2ddc38684cd1a7e125c29985fd055504c60988b8882f714cc2fe85de8263005c37d802f016a2af456d8add00762b5453c89af000215143dc805b9756314458284cb000a231c5f4895112ba2f645bb841d105a21a44d48d2f106619fc30c88cb11aa2364438873300b6025c14d85f903922e3420440b5802e00bc56d8fc915ba00ec56a8a79135e15bc05a91011a022b5c046839512d6258c4b7892f16ee20b438688331a7e149c2758649107212742e28079109902d65c48017000214c4017803b15aa29e456d8005151a02d472540fd8c0a1cec253402f807600bc0b286e3002e2b8c3b583d6805f1b8c01740b18ede0832017c0b100762b945c4803b14f60ec44d980010a8a2eac0028c8b1d622c146288a8f15be1c8c39785e9005e14cc39f86150052129c0b4876f0bc20aa403986330f6230c475e402f807629ec1d88bab19162b7c0028a8f000203f455f802f016a429a07ecbab0762322c3dc81ed12a102c600b803b016102d600b8593060e2dd45bc876f002624ec1f18281071e03f44e98b5d03060ff425a88e4807700ec3b58017016a) (q (ReplayFast.packedGroup 6 0x24fc34781ef009a381467b805713f201cc0ad81c7027e17820f7c309127e07bc009823918f61cdc606874b052107be795863303de08d40d040d382661a3c0ba80d30c6e05840ff81970c2a0d34100c603147507fe0e781610c6e14742da8cd90cde0a2449a8a6081a705d449f80d303aa075a0f0c2e908de1e7a0efc9f70a7d075e49f868f13d10756099868f0a2e18cc0cb8141039327e4530419793fa14fa0a0c68f0bc2177c0ad8a3a81a714742da8cd901a504fe31984b681a71a3c46680d282671a3c3188539166a191c06981610c2a134430187690e6e0aa2069c68f090a267a02fc05f01530c64155405f8102007c351805f132e0c4c53780a920520f6403585450f7225944a9895d0bba2eac416902b0fde132c39f406b87b229d4189899714e63ec43dc896512a625444ae85dd16f62eac416806b0fde05da035c41d16ee0c4c0358a75132e29cc0998fb11ada38040a78aff0eaa3712054c31314de007c2b787b912a225745bb882d01420654814909707b20fe415f88c280bf0204363801f01a604fc18d8265016a0c9402f839b032e279c2ec8d2f05e62f5405490c507f60b8c2798805104621c40a082e70f72254c5f4852b19f23a841e6414184ca046c0ba81c90af60b7a09fc0d30102007c8148141027e1ee44b2895312a22f643918bab17d200145bb841d20562da45448a85148221a46e58d2f07b607e42eb831d09421eac2298618827f40a400f83090f72254c0028365027d05060a081750f72254c002860b027d05d64e785330bfa16ac00385671b963a6c07688628283147418485b502821cdc1298189143608e4176801314c218dc408414180ee04fe4cd8a871512050454840d381020d14069805f0dea0a02069c081003e1a3c08485390c620d140508b75022e164c2c887b901a611b44a98be9000a290409f8b48821314e42cf8ca302120ff2069c0371711020600f80d303ae0df404083150a0a094427b852f02ea161c18381ad0b6e00240058683160a25a44b589630d7224bc5bb82f5050a34bc4d487e7075209ac1e9828b071e0e5c0ad8200835b0c1c348873700520af419d874d00263af48218a610a7e18520bac081062a1abc27b82510a0a075c00f856f0c6214e41ad85b70012002c3418b05020225ac45f8975125e149c3f387e50e1a0f6c14b4101975624ac3e5870d0bd22712040c1d701a6007c351808115ca2ae415589c315060ec40ba8ac71bca237c3dc8c6312ca254c4ae85e90bee2fa441681ad15d61cb4429894510ae21ec17a82f700f211644538c95034e040463986eb041506b639186a30df61a4415e82c1067605dc25584b300260a2c3f7863700e60f4c78a81a082eb2e241558a83175631440b7c1ad020502060eb80d30102265c539831314f605bc53a81330f72254c4a8895d16f62eac5bb841d105a38040a7883315fe0a2c1d98a6112ca1cb43f78a7d07a600a41a582ea82df020453d80d314e6075c00f835b19d229f43dc86830ade0c4c4cb895312b225445d5892b12462ddc0ed88330fce1f941ee88390dd613ac277870d0e2a2f7442981df20a10206069801f03fe0d6404089b3058e2b7c5588abf076205067d887b912ca254c4a88bd90e5a2eac6b6883710d102060a0831b05be09941c683170f72206c341895912a23b844918b7705ea0bdc4198d2f0fea02043758bdd110a07820a0c6a302ea1ee41d8895312b225444ae8bd916f62eac5f4892b12462ddc41688d102822c1462888330a4e132c112875b1cb634fc4298915070e16b42d886eb1106222c44e887503aa07240b74225958205dc14d8d6d044a046c51c417593462aac55987b90762254c4a8895d17562ddc4168b0518a2396c4d488331a5e132c040873f113a05d4375816e86b307fc06986310a720d644d982c715be2ac41d8838915421ee44a98c6312ca2dec2fb88531c5a2934308842318290e263dc82c712a62eac0d68c5086b3075c1ac815d0712007a1acc1ff03ae0df4069801f0d460f2c3dc85390c62254c4ac895112b62f645d58be91256248c5bb8be11c5a05047ec8c63160a20cc43485e90bea177c24b829b0d061d6c72d8d3f122a1c543f583588537293c0bb829b18e50f2e07a83898b3617220ffc1d7003e1a4439b8029057a0cec00981ff13660b1c3dc8c6317b217a4434861507a60d2e821853e83ff007c0eb835b01a607fc3dc895316f6007c39b82bd0d2200a41c48b6f069507fe35186fb0e6e0f2c348833b03fe1ee21e5c9a31556016c3dc41ff8e6e0af4009863703fd0e2649d80130c6e073c085848083ff00a44a98bd916f62eac468886918a20f4c2f490430a7e07fa1b8c51d091d0d6e39b80290d2218c429c85e1069a180c53084b3055209ec14490cf0edd075e0eb83358556094418cca83059301dc54b41d781a6075c28284f70a5e0814146429789d620e2102c315000a25d445f83a705e616ec149884107b2176429383fb17aa1d9451c41d783ae034c0d2831305be02d419287b9073614620d2d029040a265c5398a7b14de29d409983d90f7217744b2895112ba2ddc4168d350fde0692102c07720523ef4547899b15122a1c7d887b90786206c4b2895312a225745ec85f710760a6c14b8be916ee20b41128c73080220cc51c41d781a608140eb849901a608140eb82bb80ee0332153c5e902f1) (ReplayFast.packedGroup 6 0x73c08684250cde163c00b819b004e0a94241894f0a4a1b0434a82868207166c06fc30716ea045c1f290770a79009e64d90af027100360068ae502060aac541805d003e06cc5b5400d801a1264006802701be04fe55086f514c9037e013800d04b90166348876f1991009e006805d003e0164013809e80b30034007805d02ba172c02c87b912a6256c5f08fd900d603d202cc01f004f164c013860f0c2643bc4398258801b003453d820700ba007c0d9800d14e6148c53d8313132e037c53e8667147e3f0c64f895312a22eac5bb8c771066167448a400d8b36007c0d9851d001e017402c809f001a0dec026849308c6117c0098a1d1441027e163809796762ac2006c0df048e06cc23c86a3001a0b7c1738317193e148c06b868312a625644a8860d109a2dec4918b770bd60bd417b855110663a7482f830d146210145ee400d81be091c2cd80970bda148c3068a4f07623b6c3ad896912c6027c454892116ee0f4c1ed83dd001a085c09f40978a3a06cc2cd80970f7104fe74e8d3f0c92187c4418589089a42e45ee400d8b3614740098b0902a2118c477800d086a1e2c1f5850a81bf166c28e86910e6e11f43b78f450e321e8400984ff04b6124a04bc9a312a625444ae8bab16ee20b42ab8c51160a20cc2ce85e90be21c8c48a84a91566025c7a281c3161219ba02cc59b003e06cc007805d027e0b1c55885ed0a463b6c4b188b9060e043c61e801307c6085c02c834f1b6a117c16d823d059a187c19b85cf181a050c06f413f8cce04fc0a0c6eb026104fe00f805d0cce166c0d9800f027e1bac76d896316ee0c1c0878c3d00260f8c10b834f1b6a0b6c30f8581109d04fe3758a5c8213269c0358aaa815326cc5588033157d01ae5bd89551e1d003e02e801f001e01ac18a850504a213dc146800512ea08141ec852f1dda06cc2c38593026501ae054813f058e057409f831300d60e6c17982c7001e017400f81b305be2ca408482e70c7a1bac1268130827f01ac02e9029027e29ec20c83d9003e14740d98a730bda3c44816896f0eb233a4416873712660fe209fc07700d504ce048863d16ea045c0be406b80ba01ac06641118a62164c5ba410984ca0f64755400f80ba007c00783150b76141412884f7051a0bcc00283a7117e25d4106820507b2279c82f85d90a5e3bb442d88911f060fe414a800b0b0e032c0fc817305c213cc2548737015e0ad42f8826b1cf1017e29787750629003e007816d00be17a4413902a80e3184c4da400f80ba003c0388133055501c602e801f0366003c095847900be17a43518071150629ec5378a7514e618847d88eab130e229c1ef83e10183206c22c80c080e3034c007801f03660692007c01f0366017c2f4805d00e22b941558a83152e044455c83a7001e15640fc868308fa2baa038c59b003e06cc02f805d00e20c4c16380b505be0bcc2918325073604241fd83f91652070c17082e70dd604c4487804b08c6117c64d80130792063c2fd8231042a415a038c05f0bd201740388a7b205625a43758bd914ae327c3338a3e80e301dc035c01f0366020202fc05f0932017c0b6805f0575009e298802700e1017e00f86a30366017c09f8a83062629bc814806a827f017c00f81b300ba034c0d2813384ca0c9475540d385920aaa02fc01f0366147402e859b00be2a0c1898a6f14e640a42f683d91962034c433405f803e166c0d9805d00be04cc09ac64b055504ce00f81b3010201dc0994081816a2a1c2f683c280bf017c57286eb0cce29b202fc01f0b3606cc02e805f05e604cc8148005010225d433c86910ab21d4c84c413385e606cc28e82c7064a0b7c1cd8523021243141fd82e1038619bc30f8da1062e1cdc3b783368213230445e886d16ee1b242ec4081803e017c00289751b92166c28e866f03a230344ef8ecd1431017e54786eb0cce296202ec01f01021a3c02f8109026604fc048863702c20c1c0d6874d00ba3af40cb8a6102810426040805f062a1414146800504a2042427e813502d6007c0e3809112ea0bcc2dd868f07b21764448875903f216a436c416b862a141414685bb02d6164c420852e82d714e45ba410980be007c0408505026a065418a828d000a25d445f82f304a21a3c08d810902ea161c297852102d60f6478489e703aa17620e3c315051a001445f82510a3a071c2f48a61075a0f64784875905c2442a0e3c3090a5e0d141288315038e188c27e413580be0c54282828d000a25d445f83a705e609442dd801f0102072409a85e90bfa14bc1d6829307b2149c78489e7108207567c184f30da504d6040893f003e1a3c6608013003e1a3c28b8b350c661b6c66581350db20904244846b02b227e411189b4839324fc3478f54838f147418a800512ea22fc12885b507b2279c7c180d38c3e3d5a02fc01f01021a3c02f813301a604fc31b8161038e065c30a834d0bfa08020e3c1610c6e024400f81330a3a0c243dc895316f62eac0a085e90bfe180c53083850f9e30341cc82790a7e0d340e3804d0312381425b41c785da087450d8cfd0d8905060b086370d1e1854244853f083633dc7e2873705a6062209fc0d3026624fc09f8197028217f43018a61181a07540f08012828304fc49f81d70d1e145c31981410bc2273c0ad89f900e504fe49f868f0a3a071c0e4813e838f23340ef413f8a3a))) (q (ReplayFast.packedGroup 6 0xfc00f8a7b000e35dc02b804b0831015e01f863a808f16ac1b883ff0c260f3a01fc357000d007e003801f062a141412883530d5e16642e08355008a152427e401f800e16541ab817e802f1cdc3b787a080231a3c007c8070ee22ec448287f2800f010c003400d981a35840394007800e0044006805d003e003c1be8307002e016402d837b009a017c02b812b007e018c18a85050b4217042978bb3008e3b6c2f68913075e258c17b857080c735ec755895107a6107406a405f860e0fcc347851d006e38141f28b1080b70c1c095868f17fa08ec5798d2b069e113407d84c5192a094202cc12b0b0e099453a8a47155617b43064017801e00340038011003e017408d8017007e015e155825116d62a0a01fc01f007e0c5428286af0a5e161c76d81b112d21d6440b8b4d175100fe363801f1af6254c4a88b77083a00fc020c265132a03446a7403f81622ddc5f48bab076204245828557053218840f68185122900de49f8f54802f1a3c5fe8af306da34ac6ba400f800e004402e8037001e25dc5ec87b900bd003e19a84ad00ae003c00b40378022001c19a800d00ba007c0208059006e00fc2564057864a3bb4132403f803e1a3c02b86a1048236c4210803f051a0b444f3403f825600fc3dc831b016a099416f83170262051c4a940598d1e2ff411d87590ee624fc0e78f3b07a606fc3f380db12ee165c5ec85e90f720eb2020c05d0022001c0068271006e007c2da851d19b203a43478cf70f6a150c05f80c5018e36c41b581cf020a04ec24186dd0db20cf43ac81c10c3e27843f280d304a100de4bb897517b22eac01b80411af60c52020c5ed205500de01b8a72802f005c146403f801e29cc53a85ed130d005e28284fd163214ba003c01f002200343478007002e0c1c02083e500b20dec1f983491b6210ec01f405981220c244e7868f21de2ff411d80db0c2607341a781bd0b2d010600f800d0d1e0044003801712060c245008041060e273c02e893f00261b6c6658ba90a2e090423589f91b623bfc039824f02ae039c39180c901f60cfc1c9839900b20aac4b2825080b3016418a85870f9a352c3c040599af625944a88bbd04c9005e00f800d0612004450089cf0d1e005c8778bfd15e6184c3ac8773127e036c7e981cd0f6a1c8c2cb856b184a0bc430f80cb03f201644bb89e10fca4464155405991522f6419083be800f0c24500868f0b56001c50f8dcb0b5e423c22780e3039e3e0200bc3090d1e280459787b506ee36c2008c01f001a005c02c863d00b6018c035894d06f60a241f2801080d7018c00f800d002e01641f28b4a80c7007c006805d002e016402d863d00c6017c04087b900d6254c4a6837b17d201bc03687231d3e0c4c16f82e705e638f2037c11713c901b6035837b0136045c12080e906923f9407c806f00da111411186c480bf141402f828c80d704d434787b912a22ddc5fe875917e21f9a031c51d0b36119c1ba8f5a80b718f4047868f047e167c0e7810d0596163c7d181eb00a2079c09c8f9d01ee063c1e8867080b3007c124868f127e004c4ab89f71cc62c9451b865b003e1a3c02c874b088a36c202cc01f09161e8200bc68f0a62164c29d80170c7a162c0d781131c2a1a3c6e580710f29005e12489f71e5209244fb893f0b2614ec298868f017a030c0578e6b0b1619544fc400f80ee1ee44cd8017150d003602e801f001e003418a850504a213dc35780450d221cdc02d85870c4214a402c852f0bda06c476d875912c61c6445c8f7880b30c5428282510b0e14a431087370d221abc1be81b30b42115c02c806309fa10a440d834111d6205c1ed8be9118e25dc77b89950baa1d64715406387ca02441838691062a1abc2d581cf02163e040768395037201d421b875900e60e9430e85e90a6a12d202cc5870366168422b85290c421a4439b833b06fa01643b780131cca076438c84e302ce125c2578501014e068c21483410eca23ac46385d480b71a4439b833b062a2c24269852f1db625a4470805b00c604cc2cf8f0f01ae13f2031c33b0ede004c0ec871900ce018c2578f7080b71a4439b852519ee30ac21a853d00ce12d4519404589ee16ec18a85b70012002c3418b0512d6258c4978b77050a1d74386905f1a7e2694161849d0b7e192403c8c1e804721843f2400d80ba007c351800d00d605b424c80450f72318c4a985ed0152008c55c4045825a0ec402d89b3157e2a843dc8c6312ca25442f981ed008a245202dc5450d46008e3dc895112b62f6404b8b7717c2008c419878700b61ba454d40978762254c4a8895d17562fa45bb882d0aae3144582829920be20cc2ce85f110e215f4254406b801a017400f86a308f206cc095806b15060c4c53d8a7314ea17b43108fb11d56261c45383db07ba0302035c1b300d62dac155406b836604ac035831b058e099416f86211d56206c1e3812f07b60f7422c86cd0c9201e4770406b8366025c59d81b30d462aac4d187b90daa1d6c02d404b8a3a16d41b8890f00960db42838c9b04d201cc0e88276802f01ac4a9400d802e1264081805d013e005c006800f02ba09740478091003e1ee44a98bab060e045c1f28b0506920d3c391823304aa252c60986c482070444006402789920ecc0bb4017803e0034007805d0206005c1bd808f022e0f941bf40178b3606cc28e863d011e) (q (ReplayFast.packedGroup 6 0x1c107808700fe00040088281000e022c049c6f5026101fe0008007010e0044155832500fe3aac13282ff0b8d01fe0088087000e0aac05a809f0d1e33dc03980af006e1ee44a88b77012a176420a807e810f00440c1838b0022001c044824480df12a43aa87848023001c0438011017e03143dc8953175601bc04d87ca80df001c04387231b3a1084000800700de021c06280bf0c821a3c17f806b1e52147c04940c381860002063c08b00010316000808700de02fc00380c38c8214fc060c68f00d502fe0008087000e027c4e7807301e202fc41380010f9a0e640d58b00817f000400380870e46372c10c8b00814729b437a8aa8812f028c5554087812e023403787bb0291018e00085312256164c2b184c70c1e021a019c5f30be212a40318032817b000429887690d2e164c3288bed16ea2e9c4ab846d04fe131a04bc06f012e0492058c0010a6e23dc1208a1301c23f92054c5330151025e589800681271ee4049895116ee025a057c0010d1e02a429f824104323e7438b81f6815310c400040a7800214fc1098b7c80df0004003806f0e8a006a04fc0010d1e32ca049c7b912a62dec5d5854d2165023e049808f0b79026e2f690ca80f3000473282cf00e501be000851d000e047c044806900f201343dc895312a22dec5d58b7700de1a3c3708cb319ee381401b88cd00e612dc04782ef012a04ac04b87cb0e4636743d084210eb2153484c8ab8812f17b455c8a870fe22aaa04aca610c6e0552037c00700d21ee44a98bab023e025404689651a3e447c3dc895316f601bc4a88bab10522ddc5438a89151a34bc0188382812b01a404486970ed20d9404a87cb0e46036204ac5ed0b4501e6000800701120bfc28e811d0b6a0da401b83f3011e073c621810b07a6348c09d866f01c217a42308cd919e2272c046875911421c82034c00101120bfc28e85a700f20134156806906f20244732855b0ac243b476e87b50da21e82048c0010b4e0bfc28e805b0d3609044fb8f25141e19bc4828d308113000411d8367065d0206000851d0b4e341c17f869703ca00dc120805b02ce022446b8e65174e43b450d407980020c2417f827100f101fe3ac8ba880f303bc1b483f312c101de1d1800080eb3df4516405f800216ac07788b71e4215b418f8411088d001e021800680773ab4000401f80021a4417f851d0a4a049c35f87a1086a086417782cd022a211a003c007016a00ec15582c702820004272835d0abd001e00f803b000e2b9454b83a100ea017c55c407580020ac46994007803e00ec0038a8f07420174558805f8bda318202ec001056206cc0364007803e017c02e80070f710176000803b003e017454382a30bda01da02ec00100760ac40d9825c800f0f644a9895112ba01745d58b77105a20a45db8e9d134a001c69a87ef099626da02fc001003e00ec35186fb09ca01d415187b907b20e844a9895d00ba2eac4168f1110522edc4d1805e80eb000401d87370d22301478b401f807601d400f8a9707422ae44e18ae500f22bac34180811bca2b1c3dc8ee112a625644a8896505f22eac491841d0756245443f8907012a11644538c95034e18bc03f84f10d9e1bac11740818856295464f8953175605bc5db407980022b94272801704b9007e03a803b003e26cc5478ffb15620e8403c8abf0f723ec45eb895312a2257402e88b316ee20b4697819c80f30e844d9842b00e2293456f8c9f12ca25444ae805d16ee20b448a87e70a4e207200fc0010dd2007c0668f1700f1007e37580750076005c00f8a59208a157a00fc001002e087c1b389bb0ffa3fa45be836f0d8a0e6405d8c610bd2103200bc0010a3a1a4439b801f0a4a049c0a286bf086a01cc10c80e50a7e08ac46b80130f2e005a03cc9830abd01de6ef8c6080eb000401d8193056201b2038c5390d2201aa037c8d1134501b612e813e80d723a4000403b8076015a032c0010a6617f40bd84b30956275c734403b8076011a031c2fb0d5100ee01d8ad50f723ff44d78a8d12a625444ae805d17562ddc4168fe31052269402fc7ef099605da01dc6e313662a3c7fd83a10f722f5c4b2895112ba017401d8b77105a20141fc405d87b2177202dc0010b4e18b202cc42b00b202143018ba680b314e42cd8b750b1a0ff43b7846308be400408a4057858e1b8c0c1404b8002086c1098e650571011e2078ae4808b0c4400040338be217cc2548821006500fe235908e8067222c13a401f8bfe1d04270400787c231f2002c61503e2004a000c00700021b1c03280050a0a17441a983550eb21da43b8893f0b82170c27e800904a23cec1f28ccd05190016003806500020d441ab86571aee0fb40b287b106160c1c11d8b13020e44cc44a8a6f160e26143ac8ccd1fa61c8c6ce808c8003001c00081fb0ed6059404c880700ca0d5c44c85b700120a341aa868309fa3dcc2c385292192258c5824001800e00fc282813d003e00fc2c384f704a2141418a800706a61abc2e080010096168422b80450a5e148440d80050b6e00243418b0512d2258c40b89210d722ddc65c8bdd05ea07744d240058a5e168400288eb083e06b430540058b760c540028033035a0a32022c047008a14cc2fe8136808f1cdc3488a1f14461afc0b380e3043a3d42000c03f0a0a001c1a985c1003e13dc00084df008e0a8201fc00707da) (ReplayFast.packedGroup 6 0x342405789a5110103d607a8ab081f3011c0b9800681e3011c02e80f0801b001c0848107001903c6045800702a2050c3d7802b8d2602ec01540eb9a662b92071c175021a058c07c8134810f1a4c69d405d80ba011a042c5330325015e078816b181a051a023c05701d6198c043804703f61dac2f6898a808f021c02b80eb0cc6429c04580470f72254c4a8895b17562ddc20e8be11fb200d4046897318ee25942f480850ca614846b6814f01c61b8c56b83b31111038e02b80870f7225445bb804701d6198c4a98bab006a25cc2f490a70116023463b80850ca6148420e814f12b62f847ec80e2806b022c3dc895b17c23f644a98bab16f6001c37d80290bda00d47298f1118ee060426486ad053a05da02ac0550025021e045808681d7429c799800701b604dc0d1404192a22ddc20e82ab000e044402080a1821602841f28584805706440838c0d02fe03aa013c02b004e2aca03ec153072100ae159807d122a00aa088c68f0216030429f80f70482051465589b5034a1b6c0838d2b07210396063868f0ed21b8429284d50db1009e2f68f1118ee009c72940c9821614e41f789170d2621cc0b180c901ca3034075818f0222176c83f864281d705cc0cb8c330819007639b801c80cf03ac0a68443181a03c4096401d8d2201c4615853d00ce00740cc81231465064e0ce856a8303148c2814001800239aa0b8c10b09d10576085907f00fe1782081c53301b6069c615815d0c0a046a07fc0070216064c34b808b03020a0c1208171082e03fc0818966835b101c38641ab8a7218c405b86150f8624fc16b81a0834f14cc0358b1f02fa1a640b18454830b26ac2c9853b0292061402582350d360b5c61c821104c62c2473287910f2619b207ec6970ed2332473285a700b60de41374005800e001407e41a582c23cac2dc8fc708c2058a0c9c6970a622c7c0c040d3810a11fa014c02901a62984084827b20f903f6085853301fa00a408d907d091a064a0d1ce6500f500160028006833b1814304812d01f201ca000c26d0001066e4af800083333bac000414d829a00020cbca150001064e1e0800083231ff4000418f88e200020c6c1f50001062e0cc8000823b04740004185898e00020c0c9c1000105fe272800082fb2e84000417b942200020bac1ab000105ce2488000814b0294000416f89f60002093c127000105b6191800082d7278c000416592160002072c0e50001057635b800082ab14dc0004151913e00020a4cbed0001051e61a8000828b190400041439fd200020a0d0ed000104fe76e8000827b212c000413b8946000209cd0ad000104de85e8000826b3f540004133a09e0002097cf21000104b67ef800082573d8400041299ece000208dcb0b000104667788000808b011441f4115808a0bf2078c0f1000103be077800082270bfc000411186520002087c04504110436199800082170c04000410987760002083c3bd00010416195800082070c9c00040f98442000207bc219000103b610d800081d7087c00040e78426000206dc367000103361b480008117000406d80070602022c05f806d00021a3c1808369082638343a580cd089d00fe01f800081c72ddc55f8ab115be14845e48180807f00fc29f8c80817f00041b980be81c3000439b86910676049c30340dd94ba1bac55840db8116001c06cc001025233dc20940d7800217f42998f208117022c06b812480f3000460388b7055e0ef403c40d7800e022c0688f3281ab1c8c0c4808c81a3034400040d3807e14fc17540d1823a00dc066c3e5188503164dd80008033146c337400580020c048568029007e298429f8019000a12ac4e840b78c6213d2045c0011376022a05ac00106e635d47b0811d067d023e30a893f04ad00fe0008029007d022e0008373000e0c048538d750476047461040518002084c113403f8506368c34f8b0b0e760ce2003c043000d00e605a8000800f000401c800706a20bfc04780b1213a0474045809f0a9602dc028803f19a6121419f81cf03960374606807301c210e46ce403f8002152c17f87731f822ea401f8348816f00042a5811d0a3a16d401b8cd9039e02d608580e10275022e00383510072023c058909d01160e740928001023a0bfc1a8851d0b6a233401b83f319a6073c08581bf07a604ec33780e10bd2118436c8cf10eb20ee445040b180020bfc044823b1ece3d847e08c21037622c408e8d58811f000417f8039000e0d4401d909d1b560b6447b8fc11a46090429e810f175e02c201dc783000100e6003803b073a022c0008007011e427417f83511e6607cc03686eb0a9632cc28e85b519ee2964039803901d607440c880dd0cde423c30f8d3b0e4632da047c36114c9017e00082ff01de22dc60385ab0662258418f82af076e079c7a8807300be14cc0e8851d068e19bc0478d228077000417f800706a202dc06280af0dc61ba41cf851d016a00ec3fe84e5043e3fa418f8c4b1fb606340398d99046e0bb47f0910a818b000400383511376429c00082ff017f04a401d40b780020bfc00380a50562021a05ac363149502be1b18a4c80f7000408c85a70c5a2fb4119821300f60bb4130409b8002046417f859316ea2fb4025832d03160bb41308233046e0c12045c3610261021e1b180b7149901fe319851280ab000402a8c3c802314543b687a0800f)))) (q (q (ReplayFast.packedGroup 6 0x125c2f4810109121ebc29f815b01ee26d2017c11b1802056c05d813300e500b628e874b0bfe10fc0438199024227ac0d04025800a005c00884f700ce1704116844100ae021200bc005002213dc146802702fe170400b822c80430014146801109ee009c00286910e6e05fc602819e8033004400c80290192004400c8067005d0066002828d004e01c4008c00509ee137c0198007001a001400884df0032161c12880210c4214bc2f684f712521684016837d0cf600940d8899500460ecc1da897712ea1cbc2d888170d72231c4358e8f0166052c06284e6804b001400384df0032161c1288021002214bc2f684f70a1a1b2c6a74011800a001c00680190b0e094401086210a5200b427b84df0cf6151401285b70012002c0088d3f1b4217cc2f8897712ea24645d5892b035200c4029870f0e1a018443e81e3093a233c21786e7021e1ad2012c00509be00cc00281391cca1b942d0805100b5008600284f709be00cc002800709ee094426f8019004a00b401485b70012002c2c3852f0a42042c33d803f09fa2ecc40d80210cfe0adc1ed804100fe26944508b5b0a7e25d42f4849701ce2eac24487cd01760e640864021800a001c2978521103600242db84df0cf6232c010804712e625a44b588e1125e06b46434047800e00342fa85f70b0500860038005001216dc26f867b00620ecc4b58963078a24bc5bb828f0e1a34fc25f80208083001c15b83db00fe0102012c00509ee137c019800509ee137c2fe800501b601ec1504019800a137c27b8033000a011c01684f7004a164c29881490096036c06f813718d204640e98e6516120062012c0250b36042c06d80df18d20152012c005004a137a023c00509ee137c0b28032808326940808974805b001427b84df005a00ce37385c0805b001400384f709be00cc01f80410a5e0a3401380db014e011c2c380490c3e01741f4804f005a17a466b402d81b607c42ef85e1096600b402c826700250176002851d00ba17a453083ad0e7a0bb464c405d81b6029c08981f10bbe1784259802d00b203cc009405981b606dc16a815e8093001c002800d0b0e13dc33d825113ce32dc65889770e621cbc2fb88170d7212a472182fb05f2061a023c00501b600fc01984f709be0104053828d004e09442b78059009e063402380490bd229841d6873d01da0bb43ac87630eca097c16e8839046e26b40ca83f08093016431880b702f217842598159174d011e002800709ee137c0198041051a009c02c8251196e32c439182a68083001c002852f04a20a341d0867b0ab217b42918f1105f60be41d68cb112d21d8c3b2862711c23c4c41a403f800a13dc00284df018a0a82019c00d000e001414680270df609441ec83a109ee137c33d803f0082161c3108f2d1dda32dc65882f912ee25d439885e901b6205c459807b061e00ca020c0db013500fe002828d004e00d412884f70bfa00fc06d807a807f001401f85870a8a137c2d080410c3e0192020c007001a0f641d089e7196e020c658403f8bfa164c069403581de05b405285ab025e3d440748569009205ea013c005000e0944004800b1999009600282a08023001400382510b6e002c65e400d800a16ea003c315000b001c04c808b000a0b9c1b1800d0022009402087b8804b001400680070612019c049828080230034002824503061bbc0448280800b0014006809f004a022c00886c7000e0394088909d01321ee44a98b7b175600d405180a1004e1f2c3918d9d049e10840ca8e53012d009e0458011213a00143dc895b17c23f644a88b7712a62eac5bd80250d4617cc0134035800a0034003809f0d1e042c67b8037023601cc1f2807c804b001c085800d000a273c08d805702ea059c6614005802204940458005011a00942d1909d12ca262c1cc85e90bda003400380350d3605c40b08036806b0034003853f0c2a057401b869902c50096008808b213a0014092804d001a169c1bc898f01210016008808b000a168c84e8034800b0044092800d0116013400380fd0009004600880c7001900460038099001a0044012805d0112178c01f85ed008d009602e8025007e0d8c4c585e9000e00340d5808b021604ac06d81290476023c0dd8d390ead0176589800c808f0d8c4c5403f811606d4525401180220094003810b001a022c0278185007e023405c812b025201dc07d83d3073220944b28363148d00fe07f800c804b02240064011801a001c0028102801b001c04c8047000e003416386eb0dd204c40b98280801b017402386a3011602bc84e806d01ba003429185ed002203ac3dc8c5318c2254c4a88025076a2dec5d58b77004d00460038691024e1cdc67b8d3b06761afc177811b00e603dc008815700260f94600400d815e0174045909d008e003401f800701ba01b4023810b0f72254c5bd8bab0f9e1f2c1cc8723010e038c04580070216032c05d8555033610840b7403f807e001a006c00701ba01b4045909d008e042c2f480290f72254c5bd80f1001a04340ba819b02b6058c6068086801b1474045804d000e046c084800d0e96326c07b80871f1e19740d040f18116001c014810b019602ec078815d0336147c6e0816e81e3041400640af81e2017407c80f50bda148c02381450116013c0bf8007021605440a180db04ce19e406580bb02762444629897507a6) (q (ReplayFast.packedGroup 5 0x1f8c00181e30e1d00860028007001a00040fd8251003200742c384fd0a5e14845d980150b820d7c00b801f102a00242db84df0042008c012896912de23844168c45013a0b942544025800e003401881db007a12a2011c0050a5e20743f389771232238443686b50aa202ac0fe80448043001400b88150012006400e80150b8213f40fd8251000214bc2c385211766137c1ed801312d2258c48c88e117921ad4643867f0406011a009c005000e00341e9800103f609440058019003a161c27e852f0a422ecc00a85c106be005c00f828d001216dc26f80310f9a25cc01e8837073217a4271896718021c1c24681a50486004a00fc005000e003400485b70a5e148426f82c507b233344b4896b12c625bc3af88e1053e2ddc4168c45013a01ba00bc0050032007400a85c10016137c1b28228802b07ec00580890476005c06d8015009e33ac530808e803b001400583450b4207ec26f81c5000a002c09581290076045c42e874c8033001400c85a103f6137c0e2800b016a005a00cc007000a07ec128800b04e20354008c005000e002c08985b5019a047406883f3006e0a340e78039199a11846444001801600043478309140201aa000c043000a002c26f80110b42094400e80010b0e07140958b2b02510006008800b003a006408580bd000100460028007003a006408582510022137c005808900ea14742d38081009a161c1bc84950b6e188404885e91cca158465e8141027e326200ec019003a002a000c53100c600043da860f1e5d007629980a9142e2c7c0d3817d0d3218143048163027a01ca00cc00509be005c2e0800b00d208a200bc00b01b600ec05840118086001426f80110b82005c00280790451005e008800b019a062c02f4011800a001c005816d01ae00d4052812f0012205417880e90bd207a413e400b8086001400384f704a2004400b8019003e14bc00585870c420084002817f0b8208b4003800d02fe1a4437d86210bda148c351851d19ee049c07080730eb205a40d8899500460ecc4ba8177118e130c2e6400b800a001c00b801f0a5e17b400c837d04a213dc00e85b70012002c341802318ee228418186270c4a25a44b583d307b6238449781550b661c3c27e81e3022a033c787401d8032007400840218012002c011401f800a006400884f700ce092c2e04019800a001c00b801104a213dc14680210a5e17b41d6802719621d6439b817f0c4217042c3801f0459005e002801109ee005c01280190b421d9c08580bf028609cc01581508033001400380110032005c01280290b6e0024128800b09ee1a0c0b980d9005a00bc1e983e30fce2d6c450807f12ea) (ReplayFast.packedGroup 3 0x321c210851d003604845a682508027047c005400d800e001400580ad1626170406a83808007001400e8019002a17041c08005000e003400b85b7003213f400e80150b820d7c0fd8251000214bc2c385211766137c010842d0006004c4b4896312de23845bb882d188a1f9c1728af680270014003800103f609440058019003a161c27e852f0a422ecc00a85c106be005c00f828d0a3a0084210812108ca1d3423080090f9a25cc1cc85e918021c1c1a14003800a006400e80150a3a00842108121089a137c000852f084e005c40a80090b6e161c29081fb09fa09441ed801312d225ac4b1881710da24bc5e485730aee))) (q (ReplayFast.packedGroup 2 0x4e001800b0e6e05fc0c44011800a000c005809f0d1e33dc03982510002031c0728037119a002404a8011082a33f402687c0801b000400580030026051429e80c08007001c00280010a5e000c2f6800d002e0fa47eb8e52802f00340018013002b001c002858700160224000852f0bda1f2c4b488e1102e) (q (ReplayFast.packedGroup 1 0x148400885ed0c4232c41468009028a210c3f4899507a61d640728eff1752250c226891c80130014008800d0026002400a40118002004400180c30015) (ReplayFast.packedGroup 0 0x580030d1e003c00280070006002c04f868f000214bc128800d0b0e)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1.H3 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z342 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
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
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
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
  have Z605 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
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
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z871 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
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
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z960 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z970 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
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
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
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
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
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
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1588 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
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
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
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
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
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
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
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
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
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
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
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
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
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
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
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
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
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
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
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
  intro h32 h44 h48 h52 h58 h59 h61 h64 h91 h112 h120 h122 h123 h125
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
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
  have u116 := (R u52 Z2647 52)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2458782 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R u112 Z3293 112),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z856,Z3977,Z856,Z856⟩,(R (R u32 Z1613 32) u64 64),(R u112 Z2358 112)⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3500,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1045,Z4061,Z1045,Z1045⟩,Z1827,(R u57 Z2497 57)⟩,⟨⟨(R Z495 u27 27),Z3743,(R Z495 u27 27),(R Z495 u27 27)⟩,(R u121 Z1249 121),(R u71 Z1999 71),Z2704⟩,⟨⟨(R u70 Z664 70),Z3896,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1440,Z2203,Z2846⟩⟩,⟨⟨⟨Z35,Z3327,Z35,Z35⟩,⟨Z889,Z3997,Z889,Z889⟩,Z1693,Z2394⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3555,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u70 Z1086 70),Z4107,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R Z1875 u5 5),Z2537⟩,⟨⟨(R Z551 u44 44),Z3787,(R Z551 u44 44),(R Z551 u44 44)⟩,(R Z1293 u58 58),(R u57 Z2067 57),(R Z2752 u125 125)⟩,⟨⟨(R u7 Z700 7),Z3916,(R u7 Z700 7),(R u7 Z700 7)⟩,(R u32 Z1485 32),Z2257,(R u120 (R Z2908 u116 116) 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3382,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u91 Z939 91),Z4018,(R u91 Z939 91),(R u91 Z939 91)⟩,Z1733,(R u112 Z2418 112)⟩,⟨⟨(R u65 Z405 65),Z3616,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u7 Z1122 7),Z4127,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R u6 Z1914 6),(R (R Z2591 u116 116) u122 122)⟩,⟨⟨Z579,Z3830,Z579,Z579⟩,(R u91 Z1356 91),(R u121 Z2109 121),Z2785⟩,⟨⟨Z735,Z3936,Z735,Z735⟩,Z1516,Z2280,(R (R Z3101 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3437,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R Z999 u116 116),Z4039,(R Z999 u116 116),(R Z999 u116 116)⟩,Z1775,(R u112 Z2469 112)⟩,⟨⟨Z450,Z3710,Z450,Z450⟩,⟨Z1163,Z4155,Z1163,Z1163⟩,Z1952,(R Z2646 u123 123)⟩,⟨⟨Z622,Z3868,Z622,Z622⟩,(R u32 Z1393 32),Z2161,Z2821⟩,⟨⟨(R u1 Z806 1),Z3957,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1550,(R Z2325 u125 125),Z3211⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u120 Z3301 120),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z866,Z3981,Z866,Z866⟩,(R u1 Z1653 1),Z2362⟩,⟨⟨(R u71 Z308 71),Z3512,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R Z1054 u69 69),Z4080,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1836,(R u57 Z2505 57)⟩,⟨⟨Z504,Z3752,Z504,Z504⟩,(R u121 (R u91 Z1257 91) 121),(R u71 Z2004 71),Z2712⟩,⟨⟨(R u70 Z673 70),Z3900,(R u70 Z673 70),(R u70 Z673 70)⟩,(R Z1453 u61 61),(R Z2217 u123 123),Z2858⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3335,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z897,Z4003,Z897,Z897⟩,Z1704,Z2399⟩,⟨⟨(R u1 Z373 1),Z3566,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u70 Z1095 70),Z4112,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1884,Z2548⟩,⟨⟨Z558,Z3801,Z558,Z558⟩,Z1307,(R u57 Z2076 57),Z2760⟩,⟨⟨(R u7 Z706 7),Z3920,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1490,(R u112 Z2261 112),(R u57 Z2927 57)⟩⟩,⟨⟨⟨Z164,Z3388,Z164,Z164⟩,⟨(R u52 Z958 52),Z4023,(R u52 Z958 52),(R u52 Z958 52)⟩,Z1744,Z2422⟩,⟨⟨Z417,Z3623,Z417,Z417⟩,⟨(R u7 Z1130 7),Z4133,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R u6 Z1924 6),(R u52 Z2595 52)⟩,⟨⟨Z599,Z3839,Z599,Z599⟩,(R (R u91 Z1371 91) u123 123),Z2124,(R u120 Z2790 120)⟩,⟨⟨(R Z761 u48 48),Z3941,(R Z761 u48 48),(R Z761 u48 48)⟩,(R Z1528 u96 96),Z2291,Z3178⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3445,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R Z1003 u116 116),Z4045,(R Z1003 u116 116),(R Z1003 u116 116)⟩,Z1783,(R u112 Z2477 112)⟩,⟨⟨Z457,Z3716,Z457,Z457⟩,⟨(R u120 Z1193 120),Z4160,(R u120 Z1193 120),(R u120 Z1193 120)⟩,(R u7 Z1971 7),(R u52 Z2655 52)⟩,⟨⟨Z633,Z3876,Z633,Z633⟩,(R u91 Z1404 91),(R Z2167 u122 122),(R u120 Z2833 120)⟩,⟨⟨(R u65 Z824 65),Z3961,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1575,Z2329,(R (R (R Z3234 u59 59) u61 61) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3317,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z872,Z3987,Z872,Z872⟩,(R u65 Z1675 65),(R u112 Z2367 112)⟩,⟨⟨(R u71 Z312 71),Z3522,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u6 Z1065 6),Z4085,(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R Z1849 u116 116),(R u121 Z2519 121)⟩,⟨⟨(R u91 Z512 91),Z3763,(R u91 Z512 91),(R u91 Z512 91)⟩,Z1269,Z2038,(R Z2724 u61 61)⟩,⟨⟨(R u70 Z679 70),Z3904,(R u70 Z679 70),(R u70 Z679 70)⟩,(R Z1477 u125 125),(R Z2222 u123 123),(R u120 Z2894 120)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3351,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z925,Z4009,Z925,Z925⟩,Z1716,(R u112 Z2409 112)⟩,⟨⟨(R u1 Z382 1),Z3589,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u70 Z1102 70),Z4117,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1892,(R u52 Z2557 52)⟩,⟨⟨Z567,Z3810,Z567,Z567⟩,(R Z1319 u122 122),(R u121 Z2093 121),Z2771⟩,⟨⟨(R u71 Z720 71),Z3926,(R u71 Z720 71),(R u71 Z720 71)⟩,(R u32 Z1494 32),Z2265,(R u121 Z2943 121)⟩⟩,⟨⟨⟨Z190,Z3415,Z190,Z190⟩,⟨Z972,Z4029,Z972,Z972⟩,Z1749,Z2434⟩,⟨⟨Z431,Z3656,Z431,Z431⟩,⟨(R u71 Z1146 71),Z4138,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R u70 Z1940 70),Z2632⟩,⟨⟨Z607,Z3858,Z607,Z607⟩,Z1375,(R (R Z2141 u44 44) u58 58),(R u120 Z2794 120)⟩,⟨⟨(R u112 Z778 112),Z3945,(R u112 Z778 112),(R u112 Z778 112)⟩,(R Z1533 u96 96),(R Z2300 u61 61),(R (R Z3183 u58 58) u61 61)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3469,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1022,Z4051,Z1022,Z1022⟩,Z1794,(R u112 Z2484 112)⟩,⟨⟨Z466,Z3722,Z466,Z466⟩,⟨Z1216,Z4167,Z1216,Z1216⟩,(R u7 Z1977 7),(R u52 Z2662 52)⟩,⟨⟨(R u6 Z642 6),Z3880,(R u6 Z642 6),(R u6 Z642 6)⟩,(R u91 Z1411 91),Z2183,(R u120 Z2837 120)⟩,⟨⟨(R u65 Z832 65),Z3967,(R u65 Z832 65),(R u65 Z832 65)⟩,(R Z1584 u96 96),Z2337,Z3257⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3321,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z880,Z3993,Z880,Z880⟩,(R u65 Z1682 65),Z2372⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3546,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u6 Z1074 6),Z4102,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1860,(R u121 Z2528 121)⟩,⟨⟨Z522,Z3778,Z522,Z522⟩,Z1275,(R u112 Z2048 112),(R Z2747 u125 125)⟩,⟨⟨(R u7 Z691 7),Z3908,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1481,Z2253,(R u120 Z2901 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3375,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z931,Z4013,Z931,Z931⟩,Z1725,(R u112 Z2413 112)⟩,⟨⟨(R u65 Z396 65),Z3596,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u7 Z1113 7),Z4122,(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R Z1902 u69 69),Z2577⟩,⟨⟨Z575,Z3818,Z575,Z575⟩,(R u91 Z1350 91),(R u121 Z2102 121),(R u120 Z2781 120)⟩,⟨⟨(R u71 Z727 71),Z3930,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1500,Z2269,(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u6 Z260 6),Z3427,(R u6 Z260 6),(R u6 Z260 6)⟩,⟨Z988,Z4034,Z988,Z988⟩,Z1760,(R u112 Z2465 112)⟩,⟨⟨Z440,Z3682,Z440,Z440⟩,⟨(R u71 Z1153 71),Z4150,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u70 Z1947 70),(R (R Z2641 u116 116) u123 123)⟩,⟨⟨Z613,Z3862,Z613,Z613⟩,Z1389,Z2147,Z2806⟩,⟨⟨(R u1 Z798 1),Z3951,(R u1 Z798 1),(R u1 Z798 1)⟩,(R u32 Z1538 32),Z2307,(R (R Z3206 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3489,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1035,Z4056,Z1035,Z1035⟩,Z1799,Z2488⟩,⟨⟨Z473,Z3737,Z473,Z473⟩,(R u57 Z1234 57),(R u71 Z1991 71),(R (R u52 Z2673 52) u56 56)⟩,⟨⟨(R u6 Z651 6),Z3884,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1421,(R (R Z2195 u44 44) u59 59),(R u120 Z2841 120)⟩,⟨⟨Z845,Z3973,Z845,Z845⟩,(R (R u32 Z1609 32) u64 64),(R Z2351 u48 48),(R Z3261 u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u120 Z3295 120),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z858,Z3978,Z858,Z858⟩,Z1640,(R u112 Z2359 112)⟩,⟨⟨(R u71 Z301 71),Z3501,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1048,Z4062,Z1048,Z1048⟩,Z1829,(R u57 Z2499 57)⟩,⟨⟨(R Z500 u27 27),Z3746,(R Z500 u27 27),(R Z500 u27 27)⟩,(R u121 Z1251 121),(R u71 Z2000 71),Z2706⟩,⟨⟨(R u70 Z667 70),Z3897,(R u70 Z667 70),(R u70 Z667 70)⟩,(R Z1450 u61 61),Z2209,Z2847⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3328,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z892,Z3998,Z892,Z892⟩,Z1695,Z2395⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3559,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u70 Z1089 70),Z4108,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R Z1876 u5 5),Z2541⟩,⟨⟨(R Z552 u44 44),Z3789,(R Z552 u44 44),(R Z552 u44 44)⟩,(R Z1294 u58 58),(R u57 Z2070 57),Z2753⟩,⟨⟨(R u7 Z701 7),Z3917,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1486,Z2258,(R u120 Z2909 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3384,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u91 Z942 91),Z4020,(R u91 Z942 91),(R u91 Z942 91)⟩,Z1736,Z2419⟩,⟨⟨(R u65 Z408 65),Z3617,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u7 Z1124 7),Z4129,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R u6 Z1915 6),(R Z2592 u122 122)⟩,⟨⟨Z580,Z3833,Z580,Z580⟩,(R u91 Z1360 91),Z2112,Z2786⟩,⟨⟨Z739,Z3937,Z739,Z739⟩,Z1517,Z2283,(R (R (R Z3102 u116 116) u122 122) u123 123)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3439,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R Z1000 u116 116),Z4041,(R Z1000 u116 116),(R Z1000 u116 116)⟩,Z1777,(R u112 Z2472 112)⟩,⟨⟨Z451,Z3712,Z451,Z451⟩,⟨(R u32 Z1168 32),Z4156,(R u32 Z1168 32),(R u32 Z1168 32)⟩,Z1958,(R u52 Z2649 52)⟩,⟨⟨Z625,Z3873,Z625,Z625⟩,(R u32 Z1394 32),(R Z2164 u122 122),Z2823⟩,⟨⟨(R u1 Z809 1),Z3958,(R u1 Z809 1),(R u1 Z809 1)⟩,(R u91 Z1571 91),(R Z2326 u125 125),Z3231⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u112 Z3302 112),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z868,Z3982,Z868,Z868⟩,Z1661,Z2363⟩,⟨⟨(R u71 Z309 71),Z3517,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1057,Z4081,Z1057,Z1057⟩,(R Z1846 u116 116),(R u57 Z2506 57)⟩,⟨⟨(R u91 Z506 91),Z3754,(R u91 Z506 91),(R u91 Z506 91)⟩,(R u121 (R u91 Z1258 91) 121),Z2005,Z2719⟩,⟨⟨(R u70 Z674 70),Z3901,(R u70 Z674 70),(R u70 Z674 70)⟩,(R Z1454 u61 61),(R Z2219 u123 123),(R u120 Z2887 120)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3337,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z898,Z4004,Z898,Z898⟩,Z1707,Z2401⟩,⟨⟨(R u1 Z376 1),Z3568,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u70 Z1097 70),Z4113,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1886,Z2551⟩,⟨⟨Z561,Z3803,Z561,Z561⟩,Z1312,(R u57 Z2078 57),Z2761⟩,⟨⟨Z709,Z3921,Z709,Z709⟩,Z1491,(R u112 Z2262 112),(R u57 Z2928 57)⟩⟩,⟨⟨⟨Z187,Z3390,Z187,Z187⟩,⟨(R u52 Z960 52),Z4025,(R u52 Z960 52),(R u52 Z960 52)⟩,Z1745,Z2424⟩,⟨⟨Z421,Z3627,Z421,Z421⟩,⟨(R u71 Z1139 71),Z4134,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R u6 Z1925 6),(R u52 Z2600 52)⟩,⟨⟨(R Z601 u5 5),Z3840,(R Z601 u5 5),(R Z601 u5 5)⟩,(R (R u91 Z1372 91) u123 123),Z2135,(R u120 Z2791 120)⟩,⟨⟨Z766,Z3942,Z766,Z766⟩,(R Z1529 u96 96),Z2294,(R (R (R Z3179 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3446,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z1004,Z4046,Z1004,Z1004⟩,Z1784,(R u112 Z2478 112)⟩,⟨⟨Z459,Z3718,Z459,Z459⟩,⟨(R u120 Z1196 120),Z4161,(R u120 Z1196 120),(R u120 Z1196 120)⟩,(R u7 Z1973 7),(R u52 Z2656 52)⟩,⟨⟨(R u6 Z635 6),Z3877,(R u6 Z635 6),(R u6 Z635 6)⟩,(R u91 Z1405 91),(R Z2168 u122 122),(R u120 Z2834 120)⟩,⟨⟨(R u65 Z826 65),Z3962,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1576,Z2334,(R (R Z3236 u59 59) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3318,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z873,Z3988,Z873,Z873⟩,(R u65 Z1676 65),(R u112 Z2368 112)⟩,⟨⟨(R u71 Z313 71),Z3524,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u6 Z1067 6),Z4087,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R Z1850 u116 116),(R u121 Z2522 121)⟩,⟨⟨Z513,Z3774,Z513,Z513⟩,Z1270,(R u112 Z2042 112),(R Z2725 u61 61)⟩,⟨⟨Z682,Z3905,Z682,Z682⟩,(R Z1478 u125 125),(R u112 Z2250 112),(R u120 Z2895 120)⟩⟩,⟨⟨⟨Z88,Z3352,Z88,Z88⟩,⟨(R u91 Z926 91),Z4010,(R u91 Z926 91),(R u91 Z926 91)⟩,Z1721,(R u112 Z2410 112)⟩,⟨⟨(R u1 Z385 1),Z3591,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u70 Z1103 70),Z4118,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1895,Z2560⟩,⟨⟨Z569,Z3811,Z569,Z569⟩,(R Z1320 u122 122),(R u121 Z2096 121),(R Z2776 u56 56)⟩,⟨⟨(R u71 Z721 71),Z3927,(R u71 Z721 71),(R u71 Z721 71)⟩,(R u32 Z1496 32),(R u112 Z2266 112),(R u121 Z2944 121)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3417,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z978,Z4030,Z978,Z978⟩,Z1751,(R u112 Z2462 112)⟩,⟨⟨Z433,Z3661,Z433,Z433⟩,⟨(R u71 Z1148 71),Z4139,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R u70 Z1941 70),Z2633⟩,⟨⟨Z609,Z3859,Z609,Z609⟩,(R u32 Z1386 32),(R Z2142 u58 58),Z2796⟩,⟨⟨(R Z786 u96 96),Z3946,(R Z786 u96 96),(R Z786 u96 96)⟩,Z1534,(R Z2301 u61 61),(R (R Z3184 u58 58) u64 64)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3470,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R Z1025 u5 5),Z4052,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1795,(R u112 Z2485 112)⟩,⟨⟨Z468,Z3724,Z468,Z468⟩,(R u57 Z1223 57),(R u7 Z1978 7),(R u52 Z2663 52)⟩,⟨⟨(R u6 Z644 6),Z3881,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1415,(R (R Z2191 u44 44) u59 59),(R u120 Z2838 120)⟩,⟨⟨(R u65 Z834 65),Z3968,(R u65 Z834 65),(R u65 Z834 65)⟩,(R u32 Z1588 32),Z2339,(R (R Z3258 u123 123) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3322,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z882,Z3994,Z882,Z882⟩,(R u65 Z1684 65),Z2374⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3548,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u6 Z1076 6),Z4103,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1866,(R u121 Z2529 121)⟩,⟨⟨Z527,Z3780,Z527,Z527⟩,Z1277,(R u120 (R u112 Z2051 112) 120),(R Z2748 u125 125)⟩,⟨⟨(R u7 Z694 7),Z3911,(R u7 Z694 7),(R u7 Z694 7)⟩,(R u32 Z1482 32),(R u112 Z2254 112),(R u120 Z2905 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3376,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u91 Z933 91),Z4014,(R u91 Z933 91),(R u91 Z933 91)⟩,Z1727,(R u112 Z2414 112)⟩,⟨⟨(R u65 Z399 65),Z3613,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u7 Z1116 7),Z4123,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R Z1903 u69 69),Z2586⟩,⟨⟨Z576,Z3823,Z576,Z576⟩,(R u91 Z1351 91),(R u121 Z2104 121),(R u120 Z2782 120)⟩,⟨⟨(R u71 Z729 71),Z3933,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1512,Z2273,Z3097⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3432,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z989,Z4036,Z989,Z989⟩,Z1763,(R u112 Z2466 112)⟩,⟨⟨Z442,Z3689,Z442,Z442⟩,⟨(R u71 Z1155 71),Z4151,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u70 Z1949 70),(R (R Z2642 u116 116) u123 123)⟩,⟨⟨Z616,Z3863,Z616,Z616⟩,Z1390,Z2148,Z2817⟩,⟨⟨(R u1 Z800 1),Z3952,(R u1 Z800 1),(R u1 Z800 1)⟩,(R u32 Z1543 32),Z2309,(R (R Z3207 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3491,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1039,Z4057,Z1039,Z1039⟩,(R u52 Z1802 52),(R u57 Z2490 57)⟩,⟨⟨Z474,Z3739,Z474,Z474⟩,(R u57 Z1235 57),(R u71 Z1993 71),Z2700⟩,⟨⟨(R u6 Z653 6),Z3885,(R u6 Z653 6),(R u6 Z653 6)⟩,(R Z1427 u96 96),(R Z2196 u59 59),Z2843⟩,⟨⟨Z847,Z3974,Z847,Z847⟩,(R (R u32 Z1610 32) u64 64),(R Z2353 u48 48),(R (R Z3263 u123 123) u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R u112 Z3296 112),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z860,Z3979,Z860,Z860⟩,(R u1 Z1644 1),Z2360⟩,⟨⟨(R u71 Z302 71),Z3505,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R Z1051 u69 69),Z4078,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1832,(R u57 Z2502 57)⟩,⟨⟨Z501,Z3749,Z501,Z501⟩,(R u121 Z1252 121),(R u71 Z2002 71),Z2707⟩,⟨⟨(R u70 Z668 70),Z3898,(R u70 Z668 70),(R u70 Z668 70)⟩,(R Z1451 u61 61),Z2211,Z2849⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3331,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z894,Z4001,Z894,Z894⟩,Z1698,Z2396⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3563,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u70 Z1091 70),Z4110,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1881,(R u52 Z2545 52)⟩,⟨⟨(R Z553 u44 44),Z3793,(R Z553 u44 44),(R Z553 u44 44)⟩,(R Z1295 u58 58),(R u57 Z2072 57),Z2758⟩,⟨⟨(R u7 Z703 7),Z3918,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1487,Z2259,(R u120 (R Z2910 u116 116) 120)⟩⟩,⟨⟨⟨Z141,Z3385,Z141,Z141⟩,⟨Z947,Z4021,Z947,Z947⟩,Z1741,Z2420⟩,⟨⟨(R u65 Z409 65),Z3619,(R u65 Z409 65),(R u65 Z409 65)⟩,⟨(R u7 Z1126 7),Z4130,(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R u6 Z1921 6),(R (R Z2593 u116 116) u122 122)⟩,⟨⟨Z590,Z3835,Z590,Z590⟩,(R u91 Z1365 91),Z2117,Z2787⟩,⟨⟨(R u32 Z745 32),Z3938,(R u32 Z745 32),(R u32 Z745 32)⟩,Z1525,Z2287,(R (R Z3104 u116 116) u122 122)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3441,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R Z1001 u116 116),Z4042,(R Z1001 u116 116),(R Z1001 u116 116)⟩,Z1778,(R u112 Z2473 112)⟩,⟨⟨Z453,Z3713,Z453,Z453⟩,⟨(R u32 Z1174 32),Z4157,(R u32 Z1174 32),(R u32 Z1174 32)⟩,(R u7 Z1967 7),(R u52 Z2650 52)⟩,⟨⟨(R Z627 u69 69),Z3874,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1395,Z2165,Z2824⟩,⟨⟨(R u1 Z811 1),Z3959,(R u1 Z811 1),(R u1 Z811 1)⟩,(R u91 Z1572 91),(R Z2327 u125 125),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u120 (R u112 Z3304 112) 120),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z870,Z3983,Z870,Z870⟩,(R u65 Z1670 65),Z2365⟩,⟨⟨(R u71 Z310 71),Z3519,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u6 Z1060 6),Z4083,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1847,Z2511⟩,⟨⟨Z507,Z3756,Z507,Z507⟩,(R u121 Z1260 121),Z2011,(R Z2721 u61 61)⟩,⟨⟨(R u70 Z676 70),Z3902,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1456,(R Z2220 u123 123),(R u120 Z2888 120)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3339,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z902,Z4005,Z902,Z902⟩,Z1710,(R Z2404 u48 48)⟩,⟨⟨(R u1 Z377 1),Z3569,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u70 Z1099 70),Z4114,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1889,(R u52 Z2553 52)⟩,⟨⟨Z562,Z3805,Z562,Z562⟩,(R Z1317 u122 122),(R u57 Z2081 57),Z2762⟩,⟨⟨(R u71 Z714 71),Z3922,(R u71 Z714 71),(R u71 Z714 71)⟩,(R u32 Z1492 32),Z2263,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩⟩,⟨⟨⟨Z188,Z3408,Z188,Z188⟩,⟨(R u52 Z964 52),Z4026,(R u52 Z964 52),(R u52 Z964 52)⟩,Z1746,Z2425⟩,⟨⟨Z424,Z3633,Z424,Z424⟩,⟨(R u71 Z1142 71),Z4135,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R u70 Z1935 70),Z2606⟩,⟨⟨(R Z602 u5 5),Z3841,(R Z602 u5 5),(R Z602 u5 5)⟩,(R (R u91 Z1373 91) u123 123),(R (R Z2138 u44 44) u58 58),(R u120 Z2792 120)⟩,⟨⟨(R u112 Z769 112),Z3943,(R u112 Z769 112),(R u112 Z769 112)⟩,(R Z1530 u96 96),(R Z2297 u61 61),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3456,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1013,Z4047,Z1013,Z1013⟩,Z1786,(R u112 Z2482 112)⟩,⟨⟨Z460,Z3719,Z460,Z460⟩,⟨(R u120 Z1202 120),Z4165,(R u120 Z1202 120),(R u120 Z1202 120)⟩,(R u7 Z1974 7),(R u52 Z2657 52)⟩,⟨⟨(R u6 Z638 6),Z3878,(R u6 Z638 6),(R u6 Z638 6)⟩,(R u91 Z1409 91),(R Z2169 u122 122),(R u120 Z2835 120)⟩,⟨⟨(R u65 Z828 65),Z3965,(R u65 Z828 65),(R u65 Z828 65)⟩,(R u91 Z1578 91),Z2335,(R (R Z3237 u59 59) u61 61)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3319,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z875,Z3991,Z875,Z875⟩,(R u65 Z1679 65),(R u112 Z2369 112)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3531,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u6 Z1069 6),Z4088,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R Z1851 u116 116),(R u121 Z2523 121)⟩,⟨⟨(R u91 Z516 91),Z3775,(R u91 Z516 91),(R u91 Z516 91)⟩,Z1271,(R u120 Z2043 120),(R Z2726 u61 61)⟩,⟨⟨Z686,Z3906,Z686,Z686⟩,(R Z1479 u125 125),Z2251,(R u120 Z2899 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3372,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z928,Z4011,Z928,Z928⟩,Z1722,(R u112 Z2411 112)⟩,⟨⟨(R u1 Z386 1),Z3593,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨Z1105,Z4120,Z1105,Z1105⟩,(R Z1900 u69 69),(R Z2566 u58 58)⟩,⟨⟨Z570,Z3816,Z570,Z570⟩,(R Z1321 u122 122),(R u121 Z2098 121),(R Z2779 u56 56)⟩,⟨⟨(R u71 Z723 71),Z3928,(R u71 Z723 71),(R u71 Z723 71)⟩,(R u32 Z1497 32),(R u112 Z2267 112),(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3422,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z979,Z4031,Z979,Z979⟩,Z1752,(R u112 Z2463 112)⟩,⟨⟨Z434,Z3663,Z434,Z434⟩,⟨(R u71 Z1150 71),Z4147,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R u70 Z1944 70),Z2636⟩,⟨⟨Z610,Z3860,Z610,Z610⟩,(R u32 Z1387 32),(R (R Z2143 u44 44) u58 58),Z2797⟩,⟨⟨Z792,Z3947,Z792,Z792⟩,(R u32 Z1536 32),(R Z2302 u61 61),Z3204⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3472,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R Z1027 u5 5),Z4053,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1797,(R u112 Z2486 112)⟩,⟨⟨Z469,Z3733,Z469,Z469⟩,(R u57 Z1225 57),Z1979,(R u52 Z2667 52)⟩,⟨⟨(R u6 Z648 6),Z3882,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1416,(R (R Z2193 u44 44) u59 59),(R u120 Z2839 120)⟩,⟨⟨(R u65 Z837 65),Z3969,(R u65 Z837 65),(R u65 Z837 65)⟩,(R u32 Z1590 32),Z2346,(R (R Z3259 u123 123) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3323,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z884,Z3995,Z884,Z884⟩,(R u65 Z1685 65),Z2380⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3550,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u6 Z1077 6),Z4104,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1869,(R u121 Z2531 121)⟩,⟨⟨Z528,Z3784,Z528,Z528⟩,(R Z1291 u58 58),(R u120 (R u112 Z2054 112) 120),(R Z2750 u125 125)⟩,⟨⟨(R u7 Z695 7),Z3912,(R u7 Z695 7),(R u7 Z695 7)⟩,(R u32 Z1483 32),(R u112 Z2255 112),(R u120 (R Z2906 u116 116) 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3378,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u91 Z935 91),Z4015,(R u91 Z935 91),(R u91 Z935 91)⟩,Z1730,(R u112 Z2415 112)⟩,⟨⟨(R u65 Z402 65),Z3614,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u7 Z1118 7),Z4125,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1905,(R (R Z2588 u116 116) u122 122)⟩,⟨⟨Z577,Z3824,Z577,Z577⟩,(R u91 Z1353 91),(R u121 Z2106 121),(R u120 Z2783 120)⟩,⟨⟨(R u71 Z730 71),Z3934,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1513,Z2276,(R (R (R Z3099 u116 116) u122 122) u123 123)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3433,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z994,Z4037,Z994,Z994⟩,Z1773,(R u112 Z2467 112)⟩,⟨⟨Z443,Z3707,Z443,Z443⟩,⟨(R u71 Z1156 71),Z4152,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u70 Z1950 70),(R (R Z2644 u116 116) u123 123)⟩,⟨⟨Z618,Z3864,Z618,Z618⟩,Z1391,Z2156,Z2818⟩,⟨⟨(R u1 Z802 1),Z3955,(R u1 Z802 1),(R u1 Z802 1)⟩,(R u32 Z1544 32),Z2315,(R (R Z3209 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3495,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1041,Z4058,Z1041,Z1041⟩,(R Z1821 u44 44),(R u57 Z2493 57)⟩,⟨⟨Z478,Z3741,Z478,Z478⟩,(R Z1237 u27 27),(R u71 Z1994 71),Z2701⟩,⟨⟨Z656,Z3886,Z656,Z656⟩,Z1428,Z2198,Z2844⟩,⟨⟨Z849,Z3975,Z849,Z849⟩,(R (R u32 Z1611 32) u64 64),(R u112 Z2356 112),Z3291⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R u120 (R u112 Z3298 112) 120),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z863,Z3980,Z863,Z863⟩,(R u1 Z1647 1),Z2361⟩,⟨⟨(R u71 Z303 71),Z3510,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R Z1053 u69 69),Z4079,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1834,(R u57 Z2503 57)⟩,⟨⟨(R u91 Z503 91),Z3750,(R u91 Z503 91),(R u91 Z503 91)⟩,(R u121 (R u91 Z1255 91) 121),(R u71 Z2003 71),Z2710⟩,⟨⟨(R u70 Z670 70),Z3899,(R u70 Z670 70),(R u70 Z670 70)⟩,(R Z1452 u61 61),Z2214,Z2850⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3333,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z896,Z4002,Z896,Z896⟩,Z1701,Z2398⟩,⟨⟨Z368,Z3564,Z368,Z368⟩,⟨(R u70 Z1093 70),Z4111,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1883,Z2547⟩,⟨⟨Z554,Z3795,Z554,Z554⟩,Z1306,(R u57 Z2074 57),Z2759⟩,⟨⟨(R u7 Z704 7),Z3919,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1488,(R u112 Z2260 112),(R u120 (R Z2911 u116 116) 120)⟩⟩,⟨⟨⟨Z161,Z3386,Z161,Z161⟩,⟨Z951,Z4022,Z951,Z951⟩,Z1742,Z2421⟩,⟨⟨(R u65 Z412 65),Z3620,(R u65 Z412 65),(R u65 Z412 65)⟩,⟨(R u7 Z1127 7),Z4131,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R u6 Z1923 6),Z2594⟩,⟨⟨Z596,Z3837,Z596,Z596⟩,(R (R u91 Z1370 91) u123 123),Z2122,Z2788⟩,⟨⟨(R u32 Z751 32),Z3940,(R u32 Z751 32),(R u32 Z751 32)⟩,Z1526,Z2289,Z3158⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3443,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R Z1002 u116 116),Z4043,(R Z1002 u116 116),(R Z1002 u116 116)⟩,Z1780,(R u112 Z2475 112)⟩,⟨⟨Z454,Z3715,Z454,Z454⟩,⟨(R Z1186 u56 56),Z4159,(R Z1186 u56 56),(R Z1186 u56 56)⟩,(R u7 Z1968 7),(R u52 Z2651 52)⟩,⟨⟨(R Z628 u69 69),Z3875,(R Z628 u69 69),(R Z628 u69 69)⟩,(R u91 Z1403 91),(R Z2166 u122 122),(R Z2829 u56 56)⟩,⟨⟨(R u65 Z821 65),Z3960,(R u65 Z821 65),(R u65 Z821 65)⟩,(R u91 Z1573 91),(R Z2328 u125 125),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u120 (R u112 Z3307 112) 120),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z871,Z3984,Z871,Z871⟩,(R u65 Z1673 65),(R u112 Z2366 112)⟩,⟨⟨(R u71 Z311 71),Z3521,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u6 Z1063 6),Z4084,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R Z1848 u116 116),(R u121 Z2516 121)⟩,⟨⟨(R u91 Z510 91),Z3757,(R u91 Z510 91),(R u91 Z510 91)⟩,(R u121 Z1261 121),(R (R Z2035 u48 48) u56 56),(R Z2722 u61 61)⟩,⟨⟨(R u70 Z677 70),Z3903,(R u70 Z677 70),(R u70 Z677 70)⟩,(R Z1476 u125 125),(R Z2221 u123 123),(R u120 Z2893 120)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3341,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R Z919 u27 27),Z4006,(R Z919 u27 27),(R Z919 u27 27)⟩,Z1715,(R Z2406 u48 48)⟩,⟨⟨(R u1 Z379 1),Z3570,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u70 Z1100 70),Z4116,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1890,(R u52 Z2554 52)⟩,⟨⟨Z563,Z3806,Z563,Z563⟩,(R Z1318 u122 122),(R u57 Z2083 57),Z2770⟩,⟨⟨(R u71 Z717 71),Z3925,(R u71 Z717 71),(R u71 Z717 71)⟩,(R u32 Z1493 32),Z2264,(R u121 Z2942 121)⟩⟩,⟨⟨⟨Z189,Z3412,Z189,Z189⟩,⟨(R u52 Z970 52),Z4027,(R u52 Z970 52),(R u52 Z970 52)⟩,Z1748,Z2427⟩,⟨⟨Z425,Z3641,Z425,Z425⟩,⟨(R u71 Z1144 71),Z4137,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R u70 Z1938 70),(R Z2620 u59 59)⟩,⟨⟨(R Z605 u5 5),Z3854,(R Z605 u5 5),(R Z605 u5 5)⟩,(R (R u91 Z1374 91) u123 123),(R (R Z2140 u44 44) u58 58),(R u120 Z2793 120)⟩,⟨⟨(R u112 Z772 112),Z3944,(R u112 Z772 112),(R u112 Z772 112)⟩,(R Z1531 u96 96),(R Z2299 u61 61),(R (R (R Z3181 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3467,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1019,Z4049,Z1019,Z1019⟩,Z1789,(R u112 Z2483 112)⟩,⟨⟨Z463,Z3721,Z463,Z463⟩,⟨(R Z1210 u96 96),Z4166,(R Z1210 u96 96),(R Z1210 u96 96)⟩,(R u7 Z1976 7),(R u52 Z2661 52)⟩,⟨⟨(R u6 Z641 6),Z3879,(R u6 Z641 6),(R u6 Z641 6)⟩,(R u91 Z1410 91),Z2170,(R u120 Z2836 120)⟩,⟨⟨(R u65 Z830 65),Z3966,(R u65 Z830 65),(R u65 Z830 65)⟩,(R u91 Z1579 91),Z2336,Z3245⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3320,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z878,Z3992,Z878,Z878⟩,(R u65 Z1681 65),(R u112 Z2371 112)⟩,⟨⟨Z315,Z3545,Z315,Z315⟩,⟨(R u6 Z1073 6),Z4089,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1852,(R u121 Z2525 121)⟩,⟨⟨(R u91 Z519 91),Z3776,(R u91 Z519 91),(R u91 Z519 91)⟩,Z1272,(R u120 (R u112 Z2045 112) 120),Z2730⟩,⟨⟨(R u7 Z688 7),Z3907,(R u7 Z688 7),(R u7 Z688 7)⟩,(R Z1480 u125 125),Z2252,(R u120 Z2900 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3373,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u91 Z929 91),Z4012,(R u91 Z929 91),(R u91 Z929 91)⟩,Z1724,(R u112 Z2412 112)⟩,⟨⟨Z391,Z3595,Z391,Z391⟩,⟨Z1110,Z4121,Z1110,Z1110⟩,(R Z1901 u69 69),Z2573⟩,⟨⟨Z574,Z3817,Z574,Z574⟩,(R u91 Z1349 91),(R u121 Z2100 121),(R u120 Z2780 120)⟩,⟨⟨(R u71 Z726 71),Z3929,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1499,(R u112 Z2268 112),Z3052⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3425,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z983,Z4032,Z983,Z983⟩,Z1754,(R u112 Z2464 112)⟩,⟨⟨Z437,Z3670,Z437,Z437⟩,⟨(R u71 Z1152 71),Z4148,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R u70 Z1946 70),Z2639⟩,⟨⟨Z612,Z3861,Z612,Z612⟩,(R u32 Z1388 32),Z2145,Z2804⟩,⟨⟨(R u1 Z795 1),Z3948,(R u1 Z795 1),(R u1 Z795 1)⟩,(R u32 Z1537 32),Z2303,(R (R Z3205 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3488,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1032,Z4054,Z1032,Z1032⟩,Z1798,(R u112 Z2487 112)⟩,⟨⟨Z472,Z3735,Z472,Z472⟩,(R u57 Z1226 57),(R u71 Z1988 71),(R (R u52 Z2672 52) u56 56)⟩,⟨⟨(R u6 Z650 6),Z3883,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1417,(R (R Z2194 u44 44) u59 59),(R u120 Z2840 120)⟩,⟨⟨Z840,Z3970,Z840,Z840⟩,(R u32 Z1601 32),Z2348,(R (R Z3260 u123 123) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3325,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z886,Z3996,Z886,Z886⟩,Z1687,Z2382⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3553,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1079,Z4106,Z1079,Z1079⟩,(R Z1874 u5 5),(R u121 Z2532 121)⟩,⟨⟨(R Z550 u44 44),Z3786,(R Z550 u44 44),(R Z550 u44 44)⟩,(R Z1292 u58 58),Z2064,(R Z2751 u125 125)⟩,⟨⟨(R u7 Z697 7),Z3915,(R u7 Z697 7),(R u7 Z697 7)⟩,(R u32 Z1484 32),(R u112 Z2256 112),(R u120 (R Z2907 u116 116) 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3380,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z937,Z4016,Z937,Z937⟩,Z1731,(R u112 Z2416 112)⟩,⟨⟨(R u65 Z403 65),Z3615,(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R u7 Z1120 7),Z4126,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R u6 Z1912 6),(R (R Z2589 u116 116) u122 122)⟩,⟨⟨Z578,Z3825,Z578,Z578⟩,(R u91 Z1354 91),(R u121 Z2107 121),Z2784⟩,⟨⟨(R u71 Z732 71),Z3935,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1514,Z2278,(R (R (R Z3100 u116 116) u122 122) u123 123)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3434,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z998,Z4038,Z998,Z998⟩,Z1774,(R u112 Z2468 112)⟩,⟨⟨Z448,Z3708,Z448,Z448⟩,⟨Z1158,Z4153,Z1158,Z1158⟩,(R u70 Z1951 70),(R (R Z2645 u116 116) u123 123)⟩,⟨⟨Z619,Z3866,Z619,Z619⟩,(R u32 Z1392 32),Z2158,Z2820⟩,⟨⟨(R u1 Z804 1),Z3956,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1549,(R Z2323 u125 125),(R Z3210 u122 122)⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3498,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1043,Z4060,Z1043,Z1043⟩,Z1826,(R u57 Z2496 57)⟩,⟨⟨Z481,Z3742,Z481,Z481⟩,(R u121 (R u91 Z1246 91) 121),(R u71 Z1997 71),Z2703⟩,⟨⟨(R u70 Z661 70),Z3895,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1434,Z2201,Z2845⟩,⟨⟨Z854,Z3976,Z854,Z854⟩,(R (R u32 Z1612 32) u64 64),(R u112 Z2357 112),(R u120 Z3292 120)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2458782 ok2458782)
