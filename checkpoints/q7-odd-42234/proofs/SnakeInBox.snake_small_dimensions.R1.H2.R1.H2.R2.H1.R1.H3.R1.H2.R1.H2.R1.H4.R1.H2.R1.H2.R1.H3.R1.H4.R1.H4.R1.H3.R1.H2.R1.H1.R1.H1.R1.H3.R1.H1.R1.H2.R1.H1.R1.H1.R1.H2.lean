import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s2475890 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1144045712696983758) (lf 155653) (lf 155653)) (node (lf 2886000675) (lf 3473785) (lf 2886000675) (lf 2886000675)) (lf 105016045559987) (lf 1744981)) (node (node (lf 385055) (lf 3260675) (lf 385055) (lf 385055)) (node (lf 58827026571307) (lf 10201653272) (lf 58827026571307) (lf 58827026571307)) (lf 69823350956087) (lf 53332555816989)) (node (node (lf 47832446984211) (lf 3522857) (lf 47832446984211) (lf 47832446984211)) (node (lf 8781505959783715651750) (lf 98966247473176) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 15235326147) (lf 12986944728738600452128)) (node (node (lf 1286173) (lf 3391829) (lf 1286173) (lf 1286173)) (node (lf 105015777091763) (lf 116561118134336) (lf 105015777091763) (lf 105015777091763)) (lf 981897982156300482) (lf 13355938164705535475754))) (node (node (node (lf 1335443) (lf 811091) (lf 1335443) (lf 1335443)) (node (lf 1351717) (lf 3473791) (lf 1351717) (lf 1351717)) (lf 35738222026805) (lf 5839151175)) (node (node (lf 663569) (lf 3260685) (lf 663569) (lf 663569)) (node (lf 129205167022243) (lf 14630838362) (lf 129205167022243) (lf 129205167022243)) (lf 140200686117051) (lf 139103053766869)) (node (node (lf 6715326495144419672198) (lf 3359031) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 3691421747) (lf 12482723880) (lf 3691421747) (lf 3691421747)) (lf 1630279) (lf 15772442787)) (node (node (lf 12684894365) (lf 3178845) (lf 12684894365) (lf 12684894365)) (node (lf 31339772813353) (lf 136353669906516) (lf 31339772813353) (lf 31339772813353)) (lf 13758980293) (lf 1062978719843958954))) (node (node (node (lf 319495) (lf 16980484317) (lf 319495) (lf 319495)) (node (lf 1368103) (lf 12080685108) (lf 1368103) (lf 1368103)) (lf 95507501207548606221221916) (lf 6510272537)) (node (node (lf 12013707411) (lf 3277077) (lf 12013707411) (lf 12013707411)) (node (lf 11879686315) (lf 10201735192) (lf 11879686315) (lf 11879686315)) (lf 9371810785588751483038) (lf 69825498701911)) (node (node (lf 88520954912905) (lf 3309887) (lf 88520954912905) (lf 88520954912905)) (node (lf 12282388627) (lf 117659824472116) (lf 12282388627) (lf 12282388627)) (lf 8486466157489704943750) (lf 13208337187768711561254)) (node (node (lf 6375858207) (lf 3539301) (lf 6375858207) (lf 6375858207)) (node (lf 66524816023593) (lf 138553095848026) (lf 66524816023593) (lf 66524816023593)) (lf 7449731147) (lf 68726792429645))) (node (node (node (lf 9887797121271134814212) (lf 140203706269886) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 819750800901554310) (lf 1089636) (lf 819750800901554310) (lf 819750800901554310)) (lf 139101174472861) (lf 12765570287955624935450)) (node (node (lf 117108257235091) (lf 3391779) (lf 117108257235091) (lf 117108257235091)) (node (lf 3154468903) (lf 14630920282) (lf 3154468903) (lf 3154468903)) (lf 106115691323553) (lf 140202699579551)) (node (node (lf 50031738707987) (lf 3227975) (lf 50031738707987) (lf 50031738707987)) (node (lf 103916265447573) (lf 126456051843126) (lf 103916265447573) (lf 103916265447573)) (lf 58829040083011) (lf 7047274597)) (node (node (lf 53330676293663) (lf 3408241) (lf 53330676293663) (lf 53330676293663)) (node (lf 1116998273120780468) (lf 139653412798566) (lf 1116998273120780468) (lf 1116998273120780468)) (lf 1712209) (lf 7449927727)))) (node (node (node (node (lf 286727) (lf 1144045712428351662) (lf 286727) (lf 286727)) (node (lf 6644129827) (lf 3219847) (lf 6644129827) (lf 6644129827)) (lf 103916399648923) (lf 6241820741)) (node (node (lf 1695889) (lf 3416479) (lf 1695889) (lf 1695889)) (node (lf 58827831861283) (lf 12080701492) (lf 58827831861283) (lf 58827831861283)) (lf 34638576148511) (lf 68725718605901)) (node (node (lf 84023517546404981246148614) (lf 3260715) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 3288719401) (lf 116558433779736) (lf 3288719401) (lf 3288719401)) (lf 1017924579749298371) (lf 6778806339)) (node (node (lf 2214830101) (lf 3359063) (lf 2214830101) (lf 2214830101)) (node (lf 105015777091735) (lf 12885721152) (lf 105015777091735) (lf 105015777091735)) (lf 5436448843) (lf 131407546245323))) (node (node (node (lf 1089541) (lf 1859763) (lf 1089541) (lf 1089541)) (node (lf 55528894275619) (lf 1105925) (lf 55528894275619) (lf 55528894275619)) (lf 33539064504365) (lf 52232641372183)) (node (node (lf 1712273) (lf 3211535) (lf 1712273) (lf 1712273)) (node (lf 1417261) (lf 1106020) (lf 1417261) (lf 1417261)) (lf 140200686117039) (lf 139103053717709)) (node (node (lf 1253401) (lf 3522871) (lf 1253401) (lf 1253401)) (node (lf 3959873587) (lf 14630469672) (lf 3959873587) (lf 3959873587)) (lf 12027664488512300269574) (lf 13134568226422340206660)) (node (node (lf 14832607389) (lf 3375457) (lf 14832607389) (lf 14832607389)) (node (lf 35737953558553) (lf 14362083414) (lf 35737953558553) (lf 35737953558553)) (lf 14832771277) (lf 8389501035))) (node (node (node (lf 1368199) (lf 2089087) (lf 1368199) (lf 1368199)) (node (lf 56628003282983) (lf 12483338298) (lf 56628003282983) (lf 56628003282983)) (lf 106115557187757) (lf 8120868889)) (node (node (lf 801725406134829203) (lf 3424537) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 11879686309) (lf 12080783412) (lf 11879686309) (lf 11879686309)) (lf 35738356260913) (lf 69825364451415)) (node (node (lf 828750302635278484) (lf 3408193) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 1482805) (lf 126455917625396) (lf 1482805) (lf 1482805)) (lf 15638077637) (lf 128108608643239)) (node (node (lf 12819112095) (lf 3457383) (lf 12819112095) (lf 12819112095)) (node (lf 94300641405253634983526424) (lf 15704342624) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (lf 100949364644900102929465414) (lf 139104127639725))) (node (node (node (lf 1286277) (lf 16980582593) (lf 1286277) (lf 1286277)) (node (lf 26940786663461) (lf 15704563818) (lf 26940786663461) (lf 26940786663461)) (lf 9298023808194401697964) (lf 122610379350171)) (node (node (lf 99516339658901) (lf 3195173) (lf 99516339658901) (lf 99516339658901)) (node (lf 7449468967) (lf 1187940) (lf 7449468967) (lf 7449468967)) (lf 12953559201) (lf 1144036915530023070)) (node (node (lf 120407194837147) (lf 3244363) (lf 120407194837147) (lf 120407194837147)) (node (lf 846776247694688404) (lf 139650191573046) (lf 846776247694688404) (lf 846776247694688404)) (lf 58829979607107) (lf 7047274537)) (node (node (lf 87045020344130017658339344) (lf 3539313) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 34638710399027) (lf 138555109113976) (lf 34638710399027) (lf 34638710399027)) (lf 12396644407632502292496) (lf 61030076833871)))) (node (node (node (node (lf 548899) (lf 7449747505) (lf 548899) (lf 548899)) (node (lf 12013838499) (lf 3441021) (lf 12013838499) (lf 12013838499)) (lf 105015911211163) (lf 121510330671253)) (node (node (lf 1433759) (lf 3547567) (lf 1433759) (lf 1433759)) (node (lf 102816082665643) (lf 12483354682) (lf 102816082665643) (lf 102816082665643)) (lf 69823216672815) (lf 53332555767837)) (node (node (lf 118207768879251) (lf 3211569) (lf 118207768879251) (lf 118207768879251)) (node (lf 4362477613) (lf 10201366552) (lf 4362477613) (lf 4362477613)) (lf 55531042086981) (lf 6913024035)) (node (node (lf 6241361941) (lf 3490135) (lf 6241361941) (lf 6241361941)) (node (lf 105015642742935) (lf 138551351017536) (lf 105015642742935) (lf 105015642742935)) (lf 5436448837) (lf 130307900137643))) (node (node (node (lf 565253) (lf 16712016057) (lf 565253) (lf 565253)) (node (lf 55528894341157) (lf 1187845) (lf 55528894341157) (lf 55528894341157)) (lf 68723570860061) (lf 14899929238)) (node (node (lf 3422724115) (lf 3326223) (lf 3422724115) (lf 3422724115)) (node (lf 7315234859) (lf 15704580202) (lf 7315234859) (lf 7315234859)) (lf 140200551866551) (lf 1135028616763703452)) (node (node (lf 2214797333) (lf 3440955) (lf 2214797333) (lf 2214797333)) (node (lf 3959840787) (lf 15704342568) (lf 3959840787) (lf 3959840787)) (lf 15503777987) (lf 13134568226422339960868)) (node (node (lf 2214846487) (lf 3514795) (lf 2214846487) (lf 2214846487)) (node (lf 66524279136281) (lf 136353804124246) (lf 66524279136281) (lf 66524279136281)) (lf 15906611405) (lf 59930565189709))) (node (node (node (lf 684626317392527492) (lf 210015244501054) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 56628540203047) (lf 14228168788) (lf 56628540203047) (lf 56628540203047)) (lf 103916399665309) (lf 52233044189267)) (node (node (lf 46731190509587) (lf 3244315) (lf 46731190509587) (lf 46731190509587)) (node (lf 15906218149) (lf 12483436602) (lf 15906218149) (lf 15906218149)) (lf 11806208975238779568160) (lf 69825364418639)) (node (node (lf 1269787) (lf 3547567) (lf 1269787) (lf 1269787)) (node (lf 11363464596172608782372) (lf 139650057355316) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 1044949476048404616) (lf 127008828350631)) (node (node (lf 14966579355) (lf 3391851) (lf 14966579355) (lf 14966579355)) (node (lf 106115288719513) (lf 15435874404) (lf 106115288719513) (lf 106115288719513)) (lf 16040730831) (lf 138554371571884))) (node (node (node (lf 1679517) (lf 17047683264) (lf 1679517) (lf 1679517)) (node (lf 57728185999397) (lf 16912523388) (lf 57728185999397) (lf 57728185999397)) (lf 9298023808193998979228) (lf 122060556427418)) (node (node (lf 6641530511650192507012) (lf 3162407) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 12819243183) (lf 15704662122) (lf 12819243183) (lf 12819243183)) (lf 4765294659) (lf 53332690051105)) (node (node (lf 102815008776339) (lf 3440973) (lf 102815008776339) (lf 102815008776339)) (node (lf 34638307680295) (lf 119859250413626) (lf 34638307680295) (lf 34638307680295)) (lf 129206509478091) (lf 66527500738601)) (node (node (lf 725166411895472272) (lf 3473779) (lf 725166411895472272) (lf 725166411895472272)) (lf 33539064487963) (lf 5704933443) (lf 110621361574202983892762670)))) (node (node (node (node (lf 1597573) (lf 13577299093589848621104) (lf 1597573) (lf 1597573)) (node (lf 15235080355) (lf 3359103) (lf 15235080355) (lf 15235080355)) (lf 855787295844155546) (lf 14295793812)) (node (node (lf 1187857) (lf 3227913) (lf 1187857) (lf 1187857)) (node (lf 129205167038635) (lf 14228185172) (lf 129205167038635) (lf 129205167038635)) (lf 96114251522628260181950494) (lf 68725718556701)) (node (node (lf 100615985488019) (lf 3391797) (lf 100615985488019) (lf 100615985488019)) (node (lf 97318457409680) (lf 138548666662936) (lf 97318457409680) (lf 97318457409680)) (lf 14295802051) (lf 15772475619)) (node (node (lf 10537361557) (lf 3391835) (lf 10537361557) (lf 10537361557)) (node (lf 855785096552431766) (lf 14227865684) (lf 855785096552431766) (lf 855785096552431766)) (lf 7315497029) (lf 129207851638955))) (node (node (node (lf 1613957) (lf 208915598770236) (lf 1613957) (lf 1613957)) (node (lf 99517413499043) (lf 10201636888) (lf 99517413499043) (lf 99517413499043)) (lf 68723839311917) (lf 6510272597)) (node (node (lf 3422773267) (lf 3522835) (lf 3422773267) (lf 3422773267)) (node (lf 4094009381) (lf 16912539772) (lf 4094009381) (lf 4094009381)) (lf 140200551833759) (lf 53332690034775)) (node (node (lf 84122774184073) (lf 3277117) (lf 84122774184073) (lf 84122774184073)) (node (lf 12148170915) (lf 100067638165556) (lf 12148170915) (lf 12148170915)) (lf 118211393151171) (lf 61029808365607)) (node (node (lf 4228112411) (lf 3391845) (lf 4228112411) (lf 4228112411)) (node (lf 31339638497305) (lf 14630551642) (lf 31339638497305) (lf 31339638497305)) (lf 5436465223) (lf 7315693645))) (node (node (node (lf 368645) (lf 17114718431) (lf 368645) (lf 368645)) (node (lf 100617059360931) (lf 14630821978) (lf 100617059360931) (lf 100617059360931)) (lf 106115557138605) (lf 50033349713947)) (node (node (lf 46732801187861) (lf 3522847) (lf 46732801187861) (lf 46732801187861)) (node (lf 3288719403) (lf 14228267092) (lf 3288719403) (lf 3288719403)) (lf 106115691421881) (lf 122610245099679)) (node (node (lf 50031738724379) (lf 3293509) (lf 50031738724379) (lf 50031738724379)) (node (lf 11363464596172608667668) (lf 117659958689846) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 1663051) (lf 1044962122311188646)) (node (node (lf 8191210140627843104918) (lf 3342701) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 136902151184565) (lf 17046683748) (lf 136902151184565) (lf 136902151184565)) (lf 14966972615) (lf 7449960527))) (node (node (node (lf 385041) (lf 3195139) (lf 385041) (lf 385041)) (node (lf 89464347826474012186542088) (lf 1187847) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 35738356244511) (lf 1810525)) (node (node (lf 30238650343447) (lf 3375401) (lf 30238650343447) (lf 30238650343447)) (node (lf 16040452267) (lf 16912621692) (lf 16040452267) (lf 16040452267)) (lf 5033746499) (lf 6510321745)) (node (node (lf 837756402579759250) (lf 3244369) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 11437260579666835947542) (lf 128655343566906) (lf 11437260579666835947542) (lf 11437260579666835947542)) (lf 120410416439491) (lf 1925227)) (node (node (lf 2617548835) (lf 3375481) (lf 2617548835) (lf 2617548835)) (lf 11584834534455804051482) (lf 5839151123) (lf 140203773485263))))) (node (node (node (node (node (lf 286725) (lf 1144045712696983726) (lf 286725) (lf 286725)) (node (lf 3422871587) (lf 3506553) (lf 3422871587) (lf 3422871587)) (lf 105016045559979) (lf 5704933445)) (node (node (lf 9961593105864873607174) (lf 3293443) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 32438613270563) (lf 327687) (lf 32438613270563) (lf 32438613270563)) (lf 69823350956079) (lf 51133398294605)) (node (node (lf 47832447049751) (lf 3162411) (lf 47832447049751) (lf 47832447049751)) (node (lf 1450033) (lf 100065759117336) (lf 1450033) (lf 1450033)) (lf 13624729795) (lf 1859683)) (node (node (lf 2214830107) (lf 3424597) (lf 2214830107) (lf 2214830107)) (node (lf 101717107957927) (lf 117660629778496) (lf 101717107957927) (lf 101717107957927)) (lf 1053955576194228418) (lf 13355929156955920744490))) (node (node (node (lf 1597587) (lf 811059) (lf 1597587) (lf 1597587)) (node (lf 29139809902627) (lf 3506559) (lf 29139809902627) (lf 29139809902627)) (lf 35738222026797) (lf 6376054855)) (node (node (lf 1187977) (lf 3293453) (lf 1187977) (lf 1187977)) (node (lf 837765199746654370) (lf 786439) (lf 837765199746654370) (lf 837765199746654370)) (lf 106115691372719) (lf 121510733455517)) (node (node (lf 7895918115861830975622) (lf 3408183) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 3959857203) (lf 12885426216) (lf 3959857203) (lf 3959857203)) (lf 56630151012419) (lf 1053968771877191842)) (node (node (lf 14832378013) (lf 3277149) (lf 14832378013) (lf 14832378013)) (node (lf 31339772813337) (lf 138552693194836) (lf 31339772813337) (lf 31339772813337)) (lf 14832738507) (lf 1071985919098699946))) (node (node (node (lf 581639) (lf 16980484285) (lf 581639) (lf 581639)) (node (lf 30239321546787) (lf 12214255621) (lf 30239321546787) (lf 30239321546787)) (lf 95509714830349899919622172) (lf 8120885273)) (node (node (lf 10403111059) (lf 3162391) (lf 10403111059) (lf 10403111059)) (node (lf 11611234469) (lf 327697) (lf 11611234469) (lf 11611234469)) (lf 9371810785588483047582) (lf 69825498701903)) (node (node (lf 101715094446217) (lf 3326271) (lf 101715094446217) (lf 101715094446217)) (node (lf 12550824099) (lf 119858847760436) (lf 12550824099) (lf 12550824099)) (lf 15637995717) (lf 13208364209916567142438)) (node (node (lf 86441664369572614550798358) (lf 3359079) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 66524816023577) (lf 139652607492186) (lf 66524816023577) (lf 66524816023577)) (lf 6375989319) (lf 68726792429613))) (node (node (node (lf 1286289) (lf 17114833145) (lf 1286289) (lf 1286289)) (node (lf 1035923583015338118) (lf 15435874309) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 139100905971885) (lf 12765561280206010400794)) (node (node (lf 99516339626131) (lf 3457315) (lf 99516339626131) (lf 99516339626131)) (node (lf 4228243499) (lf 786449) (lf 4228243499) (lf 4228243499)) (lf 12953575585) (lf 1144036915530088654)) (node (node (lf 10404224882845128286226) (lf 3342663) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 846777897163571364) (lf 128655075131446) (lf 846777897163571364) (lf 846777897163571364)) (lf 58829979623499) (lf 66527500755045)) (node (node (lf 35736342732825) (lf 3441009) (lf 35736342732825) (lf 35736342732825)) (node (lf 1116994424628740248) (lf 136355146301546) (lf 1116994424628740248) (lf 1116994424628740248)) (lf 5436465229) (lf 8523735119)))) (node (node (node (node (lf 548871) (lf 7449976913) (lf 548871) (lf 548871)) (node (lf 87650737709102135901454371) (lf 3375485) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 103916399583387) (lf 6241820693)) (node (node (lf 1302663) (lf 3449251) (lf 1302663) (lf 1302663)) (node (lf 10994520702001000833058) (lf 12214255623) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 69823216705591) (lf 68725718605853)) (node (node (lf 84023517546408279781031942) (lf 3309867) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 4362477615) (lf 117657945423896) (lf 4362477615) (lf 4362477615)) (lf 1613893) (lf 6778806307)) (node (node (lf 4093911069) (lf 3408215) (lf 4093911069) (lf 4093911069)) (node (lf 101717107859607) (lf 126456722931776) (lf 101717107859607) (lf 101717107859607)) (lf 5167996997) (lf 131407546245291))) (node (node (node (lf 73733) (lf 1851570) (lf 73733) (lf 73733)) (node (lf 29140078370853) (lf 1089543) (lf 29140078370853) (lf 29140078370853)) (lf 33539064504349) (lf 12617996332616565440534)) (node (node (lf 1204243) (lf 3244303) (lf 1204243) (lf 1204243)) (node (lf 3288703019) (lf 15435874311) (lf 3288703019) (lf 3288703019)) (lf 140200686117023) (lf 139103053717661)) (node (node (lf 18143619768341) (lf 3178809) (lf 18143619768341) (lf 18143619768341)) (node (lf 3691405347) (lf 786472) (lf 3691405347) (lf 3691405347)) (lf 12027736546106338197510) (lf 13134568226422340206628)) (node (node (lf 8117414157133615939732) (lf 3408225) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 66524816023607) (lf 14362116182) (lf 66524816023607) (lf 66524816023607)) (lf 15906513101) (lf 7315742797))) (node (node (node (lf 1630343) (lf 69826438225983) (lf 1630343) (lf 1630343)) (node (lf 56628540153895) (lf 12885426181) (lf 56628540153895) (lf 56628540153895)) (lf 106115557187741) (lf 8120967193)) (node (node (lf 1220629) (lf 3490073) (lf 1220629) (lf 1220629)) (node (lf 12685025453) (lf 12214255633) (lf 12685025453) (lf 12685025453)) (lf 35738356162593) (lf 52232909938719)) (node (node (lf 828746454143238280) (lf 3440961) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 33538661834789) (lf 128654940913716) (lf 33538661834789) (lf 33538661834789)) (lf 15637979273) (lf 131407277777095)) (node (node (lf 14966595743) (lf 3506535) (lf 14966595743) (lf 14966595743)) (node (lf 106115288719541) (lf 16643981408) (lf 106115288719541) (lf 106115288719541)) (lf 14027448523) (lf 138554371817676))) (node (node (node (lf 1417349) (lf 17047716088) (lf 1417349) (lf 1417349)) (node (lf 31338833174565) (lf 16643981317) (lf 31338833174565) (lf 31338833174565)) (lf 9298023808194401697948) (lf 121510733373595)) (node (node (lf 117108525703317) (lf 3227941) (lf 117108525703317) (lf 117108525703317)) (node (lf 7449600047) (lf 15435874321) (lf 7449600047) (lf 7449600047)) (lf 12953460897) (lf 1144036915261587614)) (node (node (lf 102814874558611) (lf 3293515) (lf 102814874558611) (lf 102814874558611)) (node (lf 846777897163456660) (lf 105565599039546) (lf 846777897163456660) (lf 846777897163456660)) (lf 12175256455500821782594) (lf 66527500754985)) (node (node (lf 87046200935750735069642768) (lf 3359091) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 34638710399019) (lf 139654620758136) (lf 34638710399019) (lf 34638710399019)) (lf 114912791199888) (lf 61030076833839)))) (node (node (node (node (lf 9518817198302440767492) (lf 7315529777) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 15235063971) (lf 3473789) (lf 15235063971) (lf 15235063971)) (lf 102816351084699) (lf 14765695172)) (node (node (lf 1695903) (lf 3383707) (lf 1695903) (lf 1695903)) (node (lf 129204361732267) (lf 12885426183) (lf 129204361732267) (lf 129204361732267)) (lf 69823216672799) (lf 68725987057741)) (node (node (lf 100615985504407) (lf 3309873) (lf 100615985504407) (lf 100615985504407)) (node (lf 4362477609) (lf 126454038577176) (lf 4362477609) (lf 4362477609)) (lf 11953868503918561476612) (lf 7181459523)) (node (node (lf 6241624093) (lf 3277145) (lf 6241624093) (lf 6241624093)) (node (lf 855785096552530086) (lf 139650862661696) (lf 855785096552530086) (lf 855785096552530086)) (lf 6241787981) (lf 131407411962059))) (node (node (node (lf 1122437) (lf 16712007864) (lf 1122437) (lf 1122437)) (node (lf 88253503491431971867082756) (lf 1089553) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 35738221977645) (lf 14430027926)) (node (node (lf 5570207763) (lf 3358995) (lf 5570207763) (lf 5570207763)) (node (lf 3288703013) (lf 16643981319) (lf 3288703013) (lf 3288703013)) (lf 140200551866543) (lf 1135028616763637916)) (node (node (lf 1677893641) (lf 3522875) (lf 1677893641) (lf 1677893641)) (node (lf 92484965266054652776169490) (lf 16643981352) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (lf 14430101703) (lf 1892455)) (node (node (lf 4228128799) (lf 3539297) (lf 4228128799) (lf 4228128799)) (node (lf 35737953542185) (lf 138552827412566) (lf 35737953542185) (lf 35737953542185)) (lf 8707854109071898132676) (lf 59930565189677))) (node (node (node (lf 237585) (lf 1720444884026638398) (lf 237585) (lf 237585)) (node (lf 88858040197222780681601030) (lf 14362001413) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 139100906021045) (lf 52233044189259)) (node (node (lf 46732801122323) (lf 3277083) (lf 46732801122323) (lf 46732801122323)) (node (lf 15906349229) (lf 12885426193) (lf 15906349229) (lf 15906349229)) (lf 11806208975238779502624) (lf 69825364418591)) (node (node (lf 50029859676187) (lf 3178821) (lf 50029859676187) (lf 50029859676187)) (node (lf 11363464596172608782356) (lf 102266795671606) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 127556637982856) (lf 131407143297191)) (node (node (lf 12819095703) (lf 3441003) (lf 12819095703) (lf 12819095703)) (node (lf 136902151184567) (lf 15704342628) (lf 136902151184567) (lf 136902151184567)) (lf 13893198023) (lf 1957999))) (node (node (node (lf 1679533) (lf 16913465536) (lf 1679533) (lf 1679533)) (node (lf 89462576903014139050622984) (lf 17046683653) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 1564735) (lf 999920078253801626)) (node (node (lf 7822122132367603810436) (lf 3211559) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 16040468655) (lf 16643981329) (lf 16040468655) (lf 16040468655)) (lf 5033730115) (lf 6510338129)) (node (node (lf 120407194820755) (lf 3457359) (lf 120407194820755) (lf 120407194820755)) (node (lf 30239992635415) (lf 12483035194) (lf 30239992635415) (lf 30239992635415)) (lf 120410282221763) (lf 8121032745)) (node (node (lf 864779649745649808) (lf 3506547) (lf 864779649745649808) (lf 864779649745649808)) (lf 34638576115739) (lf 5704933395) (lf 140203773485287)))) (node (node (node (node (lf 1204359) (lf 1657385143260282928) (lf 1204359) (lf 1204359)) (node (lf 12013887651) (lf 3383707) (lf 12013887651) (lf 12013887651)) (lf 846779546229620890) (lf 120960574849172)) (node (node (lf 139273) (lf 3178765) (lf 139273) (lf 139273)) (node (lf 102816082649251) (lf 14362001415) (lf 102816082649251) (lf 102816082649251)) (lf 106115691405495) (lf 105180088500219139439820828)) (node (node (lf 118208171532435) (lf 3424565) (lf 118208171532435) (lf 118208171532435)) (node (lf 105564995960976) (lf 139648178307096) (lf 105564995960976) (lf 105564995960976)) (lf 117111747289283) (lf 15504007363)) (node (node (lf 12684861595) (lf 3440987) (lf 12684861595) (lf 12684861595)) (node (lf 855784546461073558) (lf 14227898452) (lf 855784546461073558) (lf 855784546461073558)) (lf 7315628109) (lf 1071986469458690250))) (node (node (node (lf 1105927) (lf 208915598639164) (lf 1105927) (lf 1105927)) (node (lf 94569074278532) (lf 327685) (lf 94569074278532) (lf 94569074278532)) (lf 68723839311901) (lf 8120885333)) (node (node (lf 82814444134824463330082835) (lf 3178773) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 7315234853) (lf 17046683655) (lf 7315234853) (lf 7315234853)) (lf 7084410014100092207262) (lf 53332690034767)) (node (node (lf 101715094462613) (lf 3309885) (lf 101715094462613) (lf 101715094462613)) (node (lf 12148170899) (lf 102266661453876) (lf 12148170899) (lf 12148170899)) (lf 127007486173379) (lf 13208364209916567371846)) (node (node (lf 6375596059) (lf 3424613) (lf 6375596059) (lf 6375596059)) (node (lf 66524279119913) (lf 126458467762266) (lf 66524279119913) (lf 66524279119913)) (lf 6376005711) (lf 7315693613))) (node (node (node (lf 368669) (lf 17114718399) (lf 368669) (lf 368669)) (node (lf 127005338427555) (lf 786437) (lf 127005338427555) (lf 127005338427555)) (lf 106115557138589) (lf 12765570287955625001034)) (node (node (lf 83417800140907063963435012) (lf 3178785) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 3288719399) (lf 14362001425) (lf 3288719399) (lf 3288719399)) (lf 12953575613) (lf 140202699612367)) (node (node (lf 32437673615379) (lf 3342661) (lf 32437673615379) (lf 32437673615379)) (node (lf 101716973740181) (lf 119858981978166) (lf 101716973740181) (lf 101716973740181)) (lf 43435877294147) (lf 1071984270166769830)) (node (node (lf 1318945) (lf 3285391) (lf 1318945) (lf 1318945)) (node (lf 136901614280857) (lf 128658296356966) (lf 136901614280857) (lf 136901614280857)) (lf 16040714439) (lf 7449960495))) (node (node (node (lf 647185) (lf 3219847) (lf 647185) (lf 647185)) (node (lf 89464347826477860678582280) (lf 1105937) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 69823350956091) (lf 53332555817045)) (node (node (lf 47832447000599) (lf 3408169) (lf 47832447000599) (lf 47832447000599)) (node (lf 12819226791) (lf 17046683665) (lf 12819226791) (lf 12819226791)) (lf 6644392003) (lf 6510321697)) (node (node (lf 981871590655615122) (lf 3342673) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 11437233557518980268054) (lf 136351925076026) (lf 11437233557518980268054) (lf 11437233557518980268054)) (lf 129206509461699) (lf 61030076801099)) (node (node (lf 2885984291) (lf 3408249) (lf 2885984291) (lf 2885984291)) (lf 11584834534455803985946) (lf 6107586627) (lf 140203773485231))))) (node (node (node (node (node (lf 548869) (lf 1076488969238724782) (lf 548869) (lf 548869)) (node (lf 6644097059) (lf 3539321) (lf 6644097059) (lf 6644097059)) (lf 105016045559963) (lf 5704933397)) (node (node (lf 1302673) (lf 3326211) (lf 1302673) (lf 1302673)) (node (lf 58827831877675) (lf 1105960) (lf 58827831877675) (lf 58827831877675)) (lf 69823350956063) (lf 68725718605909)) (node (node (lf 84022336846697872777953286) (lf 3195179) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 3288719405) (lf 102264782405656) (lf 3288719405) (lf 3288719405)) (lf 15235342531) (lf 6913040483)) (node (node (lf 1946378261) (lf 3473749) (lf 1946378261) (lf 1946378261)) (node (lf 101717107957911) (lf 119859653066816) (lf 101717107957911) (lf 101717107957911)) (lf 1053962173398221003) (lf 13355938164155175485482))) (node (node (node (lf 1597603) (lf 679987) (lf 1597603) (lf 1597603)) (node (lf 55528088969251) (lf 3539327) (lf 55528088969251) (lf 55528088969251)) (lf 35738222026781) (lf 5839052823)) (node (node (lf 1319057) (lf 3326221) (lf 1319057) (lf 1319057)) (node (lf 1053937981860438178) (lf 1106016) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 106115691372703) (lf 139103053766861)) (node (node (lf 7896026205551489900678) (lf 3424567) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 3557187619) (lf 14227767336) (lf 3557187619) (lf 3557187619)) (lf 56630687883331) (lf 55531981545509)) (node (node (lf 12684861589) (lf 3342685) (lf 12684861589) (lf 12684861589)) (node (lf 66524279136309) (lf 139652204838996) (lf 66524279136309) (lf 66524279136309)) (lf 15906480331) (lf 1941613))) (node (node (node (lf 1122439) (lf 16980353213) (lf 1122439) (lf 1122439)) (node (lf 56627600613411) (lf 12214902838) (lf 56627600613411) (lf 56627600613411)) (lf 95509714816837451367415836) (lf 8120967253)) (node (node (lf 12013723795) (lf 3211543) (lf 12013723795) (lf 12013723795)) (node (lf 12684992683) (lf 1187880) (lf 12684992683) (lf 12684992683)) (lf 9371806279240076607646) (lf 69825498701855)) (node (node (lf 6789122479188201341064) (lf 3350935) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 12550824083) (lf 12080382004) (lf 12550824083) (lf 12550824083)) (lf 13356277897) (lf 13208364209366475784230)) (node (node (lf 10805829787) (lf 3408231) (lf 10805829787) (lf 10805829787)) (node (lf 66524279021593) (lf 819296) (lf 66524279021593) (lf 66524279021593)) (lf 7449731143) (lf 110016824868412175078228012))) (node (node (node (lf 1417361) (lf 17114833089) (lf 1417361) (lf 1417361)) (node (lf 1035927981061849222) (lf 15436128358) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 139100905971869) (lf 12765570287405265141786)) (node (node (lf 117108525670547) (lf 3522851) (lf 117108525670547) (lf 117108525670547)) (node (lf 7449468971) (lf 1187936) (lf 7449468971) (lf 7449468971)) (lf 12953559225) (lf 1004422578034032798)) (node (node (lf 10404368998033204142098) (lf 3162443) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 846777897163571348) (lf 136351656640566) (lf 846777897163571348) (lf 846777897163571348)) (lf 50033081278531) (lf 57731273498665)) (node (node (lf 53330676293661) (lf 3457393) (lf 53330676293661) (lf 53330676293661)) (node (lf 1116998273120780440) (lf 138554169589866) (lf 1116998273120780440) (lf 1116998273120780440)) (lf 6510223439) (lf 8523735087)))) (node (node (node (node (lf 286739) (lf 7449976881) (lf 286739) (lf 286739)) (node (lf 11208532131) (lf 3391869) (lf 11208532131) (lf 11208532131)) (lf 105015911276715) (lf 5704818709)) (node (node (lf 1433735) (lf 3482023) (lf 1433735) (lf 1433735)) (node (lf 10994736874783114616866) (lf 12214919222) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 69823216705583) (lf 53332555767885)) (node (node (lf 87421443301523) (lf 3326251) (lf 87421443301523) (lf 87421443301523)) (node (lf 35737416605737) (lf 119856968712216) (lf 35737416605737) (lf 35737416605737)) (lf 55530505150531) (lf 7181492323)) (node (node (lf 6241394717) (lf 3424599) (lf 6241394717) (lf 6241394717)) (node (lf 105015642841239) (lf 128655746220096) (lf 105015642841239) (lf 105015642841239)) (lf 6241755211) (lf 130307900334283))) (node (node (node (lf 172037) (lf 2039929) (lf 172037) (lf 172037)) (node (lf 55528357437477) (lf 1106053) (lf 55528357437477) (lf 55528357437477)) (lf 68723570860085) (lf 122609976533143)) (node (node (lf 1543675923) (lf 3260687) (lf 1543675923) (lf 1543675923)) (node (lf 3020251173) (lf 15436144742) (lf 3020251173) (lf 3020251173)) (lf 105015911309487) (lf 1135028616763703500)) (node (node (lf 2214797335) (lf 3359035) (lf 2214797335) (lf 2214797335)) (node (lf 3691405331) (lf 819240) (lf 3691405331) (lf 3691405331)) (lf 13893165251) (lf 13134550210374361710628)) (node (node (lf 1302559) (lf 3440993) (lf 1302559) (lf 1302559)) (node (lf 31339772715033) (lf 126458199326806) (lf 31339772715033) (lf 31339772715033)) (lf 14832738501) (lf 7315742765))) (node (node (node (lf 1122313) (lf 210015244632158) (lf 1122313) (lf 1122313)) (node (lf 56628003266595) (lf 12885991488) (lf 56628003266595) (lf 56628003266595)) (lf 139101174472891) (lf 1549304248285167640)) (node (node (lf 29138736029715) (lf 3162395) (lf 29138736029715) (lf 29138736029715)) (node (lf 15906250925) (lf 12215001142) (lf 15906250925) (lf 15906250925)) (lf 35738221944865) (lf 69825364451407)) (node (node (lf 828750302635278472) (lf 3473729) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 33538661834773) (lf 136351522422836) (lf 33538661834773) (lf 33538661834773)) (lf 127557309087940) (lf 131407277777063)) (node (node (lf 10671579287) (lf 3539303) (lf 10671579287) (lf 10671579287)) (node (lf 101717107974297) (lf 16912449632) (lf 101717107974297) (lf 101717107974297)) (lf 14027448519) (lf 138554371817644))) (node (node (node (lf 1679493) (lf 139654890193088) (lf 1679493) (lf 1679493)) (node (lf 31339370061863) (lf 16644087928) (lf 31339370061863) (lf 31339370061863)) (lf 9298023808194401632412) (lf 122610245001371)) (node (node (lf 117110136316053) (lf 3309861) (lf 117110136316053) (lf 117110136316053)) (node (lf 11879702699) (lf 15436226662) (lf 11879702699) (lf 11879702699)) (lf 7121298999747529801888) (lf 6510338141)) (node (node (lf 120407060603027) (lf 3342667) (lf 120407060603027) (lf 120407060603027)) (node (lf 1499191) (lf 116560715481146) (lf 1499191) (lf 1499191)) (lf 12175328513094859710530) (lf 8121032805)) (node (node (lf 106113677910169) (lf 3391859) (lf 106113677910169) (lf 106113677910169)) (node (lf 34638710399003) (lf 139654889193596) (lf 34638710399003) (lf 34638710399003)) (lf 5839167571) (lf 69826438291535)))) (node (node (node (node (lf 1204357) (lf 1657385143260479568) (lf 1204357) (lf 1204357)) (node (lf 11476983971) (lf 3506557) (lf 11476983971) (lf 11476983971)) (lf 855787295844221098) (lf 120960574849172)) (node (node (lf 1695919) (lf 3178761) (lf 1695919) (lf 1695919)) (node (lf 102815948431523) (lf 12886007872) (lf 102815948431523) (lf 102815948431523)) (lf 96111964126363120197550110) (lf 68725987057693)) (node (node (lf 118208171548823) (lf 3277107) (lf 118208171548823) (lf 118208171548823)) (node (lf 91880723694654925561987088) (lf 128653061865496) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 11953940561512599404548) (lf 7181459491)) (node (node (lf 85837127663781805736280084) (lf 3342681) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 855785096552530070) (lf 117661971955796) (lf 855785096552530070) (lf 855785096552530070)) (lf 7315529805) (lf 131407411962027))) (node (node (node (lf 1220741) (lf 2072701) (lf 1220741) (lf 1220741)) (node (lf 88255274378863047984037892) (lf 1187973) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 35738221977629) (lf 122060220711062)) (node (node (lf 1812127763) (lf 3391763) (lf 1812127763) (lf 1812127763)) (node (lf 4094042157) (lf 16644104312) (lf 4094042157) (lf 4094042157)) (lf 140200551866527) (lf 1135028616360984732)) (node (node (lf 84626873552489231146975240) (lf 3178813) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 12282405043) (lf 16912449576) (lf 12282405043) (lf 12282405043)) (lf 15503843527) (lf 57731273482279)) (node (node (lf 6375612447) (lf 3195235) (lf 6375612447) (lf 6375612447)) (node (lf 35737953542169) (lf 139652339056726) (lf 35737953542169) (lf 35737953542169)) (lf 1695823) (lf 68726792478797))) (node (node (node (lf 368657) (lf 1720444884026638398) (lf 368657) (lf 368657)) (node (lf 88859811084653856798556166) (lf 14362386518) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 139100906021037) (lf 51133398278219)) (node (node (lf 29139004497941) (lf 3490077) (lf 29139004497941) (lf 29139004497941)) (node (lf 8707709976289488486564) (lf 12886089792) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 11806208975238511067168) (lf 122610245099727)) (node (node (lf 32437539397651) (lf 3195205) (lf 32437539397651) (lf 32437539397651)) (node (lf 11363446580124630417428) (lf 105565330604086) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 127557309087880) (lf 1071984270166999238)) (node (node (lf 14966579351) (lf 3457387) (lf 14966579351) (lf 14966579351)) (node (lf 136901614297241) (lf 16643981412) (lf 136901614297241) (lf 136901614297241)) (lf 14966972619) (lf 7449960551))) (node (node (node (lf 918828892453732484) (lf 3162371) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 89464347826477860678582308) (lf 17046741118) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 35738356244535) (lf 120960977551514)) (node (node (lf 7822230220957683957892) (lf 3227943) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 11745452199) (lf 16644186232) (lf 11745452199) (lf 11745452199)) (lf 5570601027) (lf 6510338081)) (node (node (lf 120409073901723) (lf 3178833) (lf 120409073901723) (lf 120409073901723)) (node (lf 34638307581975) (lf 12483067962) (lf 34638307581975) (lf 34638307581975)) (lf 129206375243971) (lf 16712016103)) (node (node (lf 864779649745617040) (lf 3539315) (lf 864779649745617040) (lf 864779649745617040)) (lf 32439015923739) (lf 6107619411) (lf 131407411994831)))) (node (node (node (node (lf 1335431) (lf 1657385142991847472) (lf 1335431) (lf 1335431)) (node (lf 15235113123) (lf 3408255) (lf 15235113123) (lf 15235113123)) (lf 855786745484361882) (lf 120960574849172)) (node (node (lf 270353) (lf 3195149) (lf 270353) (lf 270353)) (node (lf 129204361715875) (lf 14362402902) (lf 129204361715875) (lf 129204361715875)) (lf 106115691405487) (lf 105181121517887267174711324)) (node (node (lf 118209782145171) (lf 3473717) (lf 118209782145171) (lf 118209782145171)) (node (lf 105564995944592) (lf 12080021544) (lf 105564995944592) (lf 105564995944592)) (lf 14295867589) (lf 15504007331)) (node (node (lf 14832345243) (lf 3490139) (lf 14832345243) (lf 14832345243)) (node (lf 1515577) (lf 126458065109076) (lf 1515577) (lf 1515577)) (lf 100344827939109294114947140) (lf 1071986469458690218))) (node (node (node (lf 73735) (lf 1711436585126035516) (lf 73735) (lf 73735)) (node (lf 98967120789636) (lf 1089576) (lf 98967120789636) (lf 98967120789636)) (lf 68723570810925) (lf 5839167513)) (node (node (lf 10134659219) (lf 3195157) (lf 10134659219) (lf 10134659219)) (node (lf 7315365933) (lf 17046757502) (lf 7315365933) (lf 7315365933)) (lf 9371810785588751548590) (lf 69825498701915)) (node (node (lf 88520954929289) (lf 3162431) (lf 88520954929289) (lf 88520954929289)) (node (lf 12550856883) (lf 105565196386356) (lf 12550856883) (lf 12550856883)) (lf 127008023044291) (lf 13208364209916567371814)) (node (node (lf 4228112407) (lf 3457381) (lf 4228112407) (lf 4228112407)) (node (lf 66524279119897) (lf 128657491050586) (lf 66524279119897) (lf 66524279119897)) (lf 7449747535) (lf 8389501005))) (node (node (node (lf 630813) (lf 17114587327) (lf 630813) (lf 630813)) (node (lf 127005875298467) (lf 1089632) (lf 127005875298467) (lf 127005875298467)) (lf 139101174472885) (lf 104575551798932480008470554)) (node (node (lf 83418980732527781374738436) (lf 3211553) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 4228259887) (lf 14362484822) (lf 4228259887) (lf 4228259887)) (lf 106115691389105) (lf 140202699612319)) (node (node (lf 50029859659795) (lf 3162439) (lf 50029859659795) (lf 50029859659795)) (node (lf 103915996995733) (lf 12214599734) (lf 103915996995733) (lf 103915996995733)) (lf 50033081294923) (lf 1071983720075411622)) (node (node (lf 35736342749213) (lf 3342703) (lf 35736342749213) (lf 35736342749213)) (node (lf 136902151184537) (lf 136354877866086) (lf 136902151184537) (lf 136902151184537)) (lf 16040845519) (lf 8523735143))) (node (node (node (lf 253959) (lf 3227907) (lf 253959) (lf 253959)) (node (lf 89464347826477860678565896) (lf 1187975) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 35738356211759) (lf 53332555817037)) (node (node (lf 30238650327059) (lf 3424553) (lf 30238650327059) (lf 30238650327059)) (node (lf 16040452263) (lf 17046839422) (lf 16040452263) (lf 16040452263)) (lf 13356277955) (lf 53332555735073)) (node (node (lf 981886983952629915) (lf 3162451) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 11437260579666835849238) (lf 138550948364346) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 129207314800843) (lf 61030076801067)) (node (node (lf 3422855203) (lf 3424633) (lf 3422855203) (lf 3422855203)) (lf 11584825526706189451290) (lf 6107586579) (lf 140203773452495))))) (node (node (node (node (node (lf 155655) (lf 1144045712696787118) (lf 155655) (lf 155655)) (node (lf 3422904355) (lf 3187075) (lf 3422904355) (lf 3422904355)) (lf 103916399648939) (lf 46734814781461)) (node (node (lf 1433745) (lf 3350935) (lf 1433745) (lf 1433745)) (node (lf 58827831894059) (lf 12080021511) (lf 58827831894059) (lf 58827831894059)) (lf 34638576148527) (lf 51133398294557)) (node (node (lf 84023517438318590189256710) (lf 3244331) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 35737416622121) (lf 105563317338136) (lf 35737416622121) (lf 35737416622121)) (lf 15235375299) (lf 7181475939)) (node (node (lf 4093878299) (lf 3490133) (lf 4093878299) (lf 4093878299)) (node (lf 105015777091751) (lf 12885688384) (lf 105015777091751) (lf 105015777091751)) (lf 1679437) (lf 131407546245347))) (node (node (node (lf 873787397950718084) (lf 203416228479026) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 55528357404707) (lf 57349) (lf 55528357404707) (lf 55528357404707)) (lf 68723839311931) (lf 52232641470487)) (node (node (lf 1450129) (lf 3162383) (lf 1450129) (lf 1450129)) (node (lf 1053944579064422562) (lf 819207) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 140200686117047) (lf 139103053766813)) (node (node (lf 7896026205551422750854) (lf 3473719) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 3557187603) (lf 14362001448) (lf 3557187603) (lf 3557187603)) (lf 56630687948871) (lf 59930162274341)) (node (node (lf 14832345237) (lf 3318163) (lf 14832345237) (lf 14832345237)) (node (lf 35737953558569) (lf 119861129461846) (lf 35737953558569) (lf 35737953558569)) (lf 14027432133) (lf 7315742821))) (node (node (node (lf 1237127) (lf 139104060407996) (lf 1237127) (lf 1237127)) (node (lf 30239724216359) (lf 12482723845) (lf 30239724216359) (lf 30239724216359)) (lf 106115557187765) (lf 6510256153)) (node (node (lf 12013756563) (lf 3227927) (lf 12013756563) (lf 12013756563)) (node (lf 15906218155) (lf 12080021521) (lf 15906218155) (lf 15906218155)) (lf 1581121) (lf 52232909938767)) (node (node (lf 720660063086346376) (lf 3375425) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 6863008549520194945170) (lf 12080414772) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 15637995657) (lf 128108608643271)) (node (node (lf 10805829783) (lf 3424615) (lf 10805829783) (lf 10805829783)) (node (lf 94300641436780481776877592) (lf 15435874400) (lf 94300641436780481776877592) (lf 94300641436780481776877592)) (lf 7449862223) (lf 139104127639757))) (node (node (node (lf 1679505) (lf 17114800321) (lf 1679505) (lf 1679505)) (node (lf 1035927981531652230) (lf 15704342533) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 7084401006900703232156) (lf 122610379350219)) (node (node (lf 117110136283283) (lf 3178789) (lf 117110136283283) (lf 117110136283283)) (node (lf 4228243495) (lf 819217) (lf 4228243495) (lf 4228243495)) (lf 12953559217) (lf 1144036915530088606)) (node (node (lf 102815008792731) (lf 3195211) (lf 102815008792731) (lf 102815008792731)) (node (lf 828761849185206420) (lf 138550679928886) (lf 828761849185206420) (lf 828761849185206420)) (lf 58829979639883) (lf 8121032807)) (node (node (lf 53330676293657) (lf 3482023) (lf 53330676293657) (lf 53330676293657)) (node (lf 1531963) (lf 139653681234026) (lf 1531963) (lf 1531963)) (lf 6510223437) (lf 69826438324327)))) (node (node (node (node (lf 548883) (lf 7449944145) (lf 548883) (lf 548883)) (node (lf 11476967587) (lf 3416479) (lf 11476967587) (lf 11476967587)) (lf 105015911276699) (lf 12544200348022960848916)) (node (node (lf 1695879) (lf 3514795) (lf 1695879) (lf 1695879)) (node (lf 10994736881380318609451) (lf 12482723847) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 69823216705567) (lf 68725987057749)) (node (node (lf 100615582834835) (lf 3457325) (lf 100615582834835) (lf 100615582834835)) (node (lf 3288703017) (lf 10201333784) (lf 3288703017) (lf 3288703017)) (lf 55531042021443) (lf 6913024067)) (node (node (lf 4093878293) (lf 3473751) (lf 4093878293) (lf 4093878293)) (node (lf 100617327796375) (lf 136352327729216) (lf 100617327796375) (lf 100617327796375)) (lf 7315497035) (lf 130307900334251))) (node (node (node (lf 303109) (lf 206716307046456) (lf 303109) (lf 303109)) (node (lf 55528894308389) (lf 139269) (lf 55528894308389) (lf 55528894308389)) (lf 68723570860077) (lf 14899929286)) (node (node (lf 1812111379) (lf 3293455) (lf 1812111379) (lf 1812111379)) (node (lf 4094009387) (lf 15704342535) (lf 4094009387) (lf 4094009387)) (lf 105015911309471) (lf 995415378645057692)) (node (node (lf 3825410071) (lf 3391803) (lf 3825410071) (lf 3825410071)) (node (lf 3959840803) (lf 15435874344) (lf 3959840803) (lf 3959840803)) (lf 14430036163) (lf 13134568224772871192612)) (node (node (lf 2214846491) (lf 3490145) (lf 2214846491) (lf 2214846491)) (node (lf 66524279136297) (lf 128657222615126) (lf 66524279136297) (lf 66524279136297)) (lf 15906480325) (lf 68726792478821))) (node (node (node (lf 9739988966106397196292) (lf 210015244632126) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 56628540137507) (lf 14227767301) (lf 56628540137507) (lf 56628540137507)) (lf 103916399665325) (lf 1794139)) (node (node (lf 29139004465171) (lf 3195163) (lf 29139004465171) (lf 29139004465171)) (node (lf 12684992677) (lf 12482723857) (lf 12684992677) (lf 12684992677)) (lf 11806208975238779568176) (lf 69825364451359)) (node (node (lf 828750302635262088) (lf 3522881) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 33538930286629) (lf 138550545711156) (lf 33538930286629) (lf 33538930286629)) (lf 114362498449544) (lf 131407143526567)) (node (node (lf 12819095707) (lf 3359083) (lf 12819095707) (lf 12819095707)) (node (lf 136901614297269) (lf 17046683744) (lf 136901614297269) (lf 136901614297269)) (lf 14966989007) (lf 130307833036972))) (node (node (node (lf 1417373) (lf 17047716032) (lf 1417373) (lf 1417373)) (node (lf 31339370061861) (lf 16912449541) (lf 31339370061861) (lf 31339370061861)) (lf 9298010295745849426076) (lf 122060556427466)) (node (node (lf 117110136348821) (lf 3326245) (lf 117110136348821) (lf 117110136348821)) (node (lf 11879702695) (lf 15704342545) (lf 11879702695) (lf 11879702695)) (lf 1597507) (lf 53332690051153)) (node (node (lf 120409073885339) (lf 3391821) (lf 120409073885339) (lf 120409073885339)) (node (lf 34638441930775) (lf 117660227125306) (lf 34638441930775) (lf 34638441930775)) (lf 120410416455883) (lf 7047258153)) (node (node (lf 106113677893785) (lf 3424627) (lf 106113677893785) (lf 106113677893785)) (lf 33539064487979) (lf 6107603027) (lf 69826438291503)))) (node (node (node (node (lf 1335429) (lf 1657385143260479536) (lf 1335429) (lf 1335429)) (node (lf 12013854883) (lf 3539325) (lf 12013854883) (lf 12013854883)) (lf 855787295844221082) (lf 14765695124)) (node (node (lf 927837191354318982) (lf 3211529) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 129204227498147) (lf 14227767303) (lf 129204227498147) (lf 129204227498147)) (lf 96114251527134608856825886) (lf 68725718556749)) (node (node (lf 118209782161559) (lf 3375413) (lf 118209782161559) (lf 118209782161559)) (node (lf 106114751783085) (lf 136349643374616) (lf 106114751783085) (lf 106114751783085)) (lf 13758931139) (lf 106993846205060452603936802)) (node (node (lf 10805813403) (lf 3359067) (lf 10805813403) (lf 10805813403)) (node (lf 828762948696850582) (lf 119860995244116) (lf 828762948696850582) (lf 828762948696850582)) (lf 6241755205) (lf 131407411765419))) (node (node (node (lf 1351813) (lf 208915598770268) (lf 1351813) (lf 1351813)) (node (lf 88255274414894044026257412) (lf 10200743941) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 68723839311925) (lf 122060220711062)) (node (node (lf 5570224147) (lf 3424531) (lf 5570224147) (lf 5570224147)) (node (lf 7315267629) (lf 16912449543) (lf 7315267629) (lf 7315267629)) (lf 140200551833775) (lf 1826911)) (node (node (lf 88520954929301) (lf 3244349) (lf 88520954929301) (lf 88520954929301)) (node (lf 12550840499) (lf 17046683688) (lf 12550840499) (lf 12550840499)) (lf 15503909063) (lf 61029942616103)) (node (node (lf 2080595991) (lf 3375461) (lf 2080595991) (lf 2080595991)) (node (lf 66524816023605) (lf 14630518874) (lf 66524816023605) (lf 66524816023605)) (lf 5436465227) (lf 8389501029))) (node (node (node (lf 630801) (lf 1720444884026638398) (lf 630801) (lf 630801)) (node (lf 88859811120685952352403462) (lf 14630469637) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 139100906021021) (lf 51133398278171)) (node (node (lf 46732801155093) (lf 3490079) (lf 46732801155093) (lf 46732801155093)) (node (lf 1433647) (lf 14227767313) (lf 1433647) (lf 1433647)) (lf 11806208974138999439392) (lf 140202699612375)) (node (node (lf 50029725442067) (lf 3227973) (lf 50029725442067) (lf 50029725442067)) (node (lf 11363464594523139899412) (lf 116560447045686) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 127557309071496) (lf 1071984270166999206)) (node (node (lf 14966841503) (lf 3244397) (lf 14966841503) (lf 14966841503)) (node (lf 106115288703129) (lf 16912449636) (lf 106115288703129) (lf 106115288703129)) (lf 16040714443) (lf 8523735147))) (node (node (node (lf 253969) (lf 3187075) (lf 253969) (lf 253969)) (node (lf 89464347790445215167578120) (lf 139271) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 35738356244527) (lf 122060489179290)) (node (node (lf 1237015) (lf 3309863) (lf 1237015) (lf 1237015)) (node (lf 12819226795) (lf 16912449553) (lf 12819226795) (lf 12819226795)) (lf 6644342851) (lf 53332689952801)) (node (node (lf 120409073868947) (lf 3211601) (lf 120409073868947) (lf 120409073868947)) (node (lf 11437260579666835947558) (lf 126456320278586) (lf 11437260579666835947558) (lf 11437260579666835947558)) (lf 129207314784459) (lf 16644907238)) (node (node (lf 1335331) (lf 3252619) (lf 1335331) (lf 1335331)) (lf 11584834534455804051498) (lf 5839151171) (lf 131407411994799)))) (node (node (node (node (lf 1597575) (lf 1657384043480219696) (lf 1597575) (lf 1597575)) (node (lf 8338730055520019054755) (lf 3441023) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 1548349) (lf 1761367)) (node (node (lf 401425) (lf 3244301) (lf 401425) (lf 401425)) (node (lf 129205167055019) (lf 14630469639) (lf 129205167055019) (lf 129205167055019)) (lf 106115691405471) (lf 121510733455565)) (node (node (lf 118209782210711) (lf 3522869) (lf 118209782210711) (lf 118209782210711)) (node (lf 1466419) (lf 12214255656) (lf 1466419) (lf 1466419)) (lf 954875284410613892) (lf 15772442819)) (node (node (lf 10805813397) (lf 3539291) (lf 10805813397) (lf 10805813397)) (node (lf 35737953558581) (lf 128657088397396) (lf 35737953558581) (lf 35737953558581)) (lf 14027432139) (lf 1071986469458493610))) (node (node (node (lf 188423) (lf 1711436585126035516) (lf 188423) (lf 188423)) (node (lf 98967590576260) (lf 12080021509) (lf 98967590576260) (lf 98967590576260)) (lf 68723570810909) (lf 8120967255)) (node (node (lf 10403094675) (lf 3227925) (lf 10403094675) (lf 10403094675)) (node (lf 90673421238059478307651620) (lf 10200743953) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 9371810785588751548574) (lf 53332690034719)) (node (node (lf 101715094462601) (lf 3277119) (lf 101715094462601) (lf 101715094462601)) (node (lf 12282388643) (lf 116560312827956) (lf 12282388643) (lf 12282388643)) (lf 127008023109831) (lf 108202919607636519910162470)) (node (node (lf 6375596055) (lf 3506533) (lf 6375596055) (lf 6375596055)) (node (lf 35737953443865) (lf 136354072559706) (lf 35737953443865) (lf 35737953443865)) (lf 5302214727) (lf 8389500973))) (node (node (node (lf 630829) (lf 140203773386943) (lf 630829) (lf 630829)) (node (lf 127005875364007) (lf 819205) (lf 127005875364007) (lf 127005875364007)) (lf 139101174472877) (lf 12765570287955625000986)) (node (node (lf 99516071190675) (lf 3277089) (lf 99516071190675) (lf 99516071190675)) (node (lf 7449485359) (lf 14630469649) (lf 7449485359) (lf 7449485359)) (lf 12953575609) (lf 140202699579599)) (node (node (lf 50031738740763) (lf 3211591) (lf 50031738740763) (lf 50031738740763)) (node (lf 99517816152213) (lf 12214632502) (lf 99517816152213) (lf 99517816152213)) (lf 50032947060803) (lf 1908841)) (node (node (lf 35736342749209) (lf 3375473) (lf 35736342749209) (lf 35736342749209)) (node (lf 864792845495992472) (lf 138553901154406) (lf 864792845495992472) (lf 864792845495992472)) (lf 8781650092566125297862) (lf 7449927759))) (node (node (node (lf 647175) (lf 3252619) (lf 647175) (lf 647175)) (node (lf 1400875) (lf 10200743943) (lf 1400875) (lf 1400875)) (lf 35738356211743) (lf 68725987057755)) (node (node (lf 47830836371475) (lf 3457321) (lf 47830836371475) (lf 47830836371475)) (node (lf 16040583343) (lf 10200875032) (lf 16040583343) (lf 16040583343)) (lf 13624713411) (lf 6510223393)) (node (node (lf 981886983818403986) (lf 3342675) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 11437260579116744491030) (lf 139650460008506) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 129207314768067) (lf 13355938164705535475786)) (node (node (lf 6644080675) (lf 3449251) (lf 6644080675) (lf 6644080675)) (lf 11584834533905444192282) (lf 102157552558725185994768402) (lf 140203773452463))))))
set_option maxRecDepth 524288 in
private def p2475890 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x22c619b844706c5221e0418887116134ee21683f89a6b1f746b28d338216213267ec5f50d72197a668c8290f39333e0bb8676945f1fb4426496186420d52480c3cf106500166a9800491fb35446b2487f82ee1072002c0051a6504be4488900800b294c09780f7000a292c4338a73197618cc299863114c6148435b87dd109a286450f8893111623e44e3887f148634dc3a18769147521fe1e98cd110660904692474593fe23f2085cce3136d00160028a4314a604bc09680f7005e00b40008a270e8a11cc0de8d1f021628fc463887f115625845398d3514b629bc21b83590c62246c36b888b14ae284466d496188e6347c51f8a2f144e120c23d8083148e16d46678241147625844498a1919fa21343f68d6892c300bc016802b11f2245c13984c906b11d16017802d0e8a29cc69d8d351a3e35b4537474594761d146b448ff83ae0bec26047458e8a28fc017802b1ad60c8c31985330c62291c66786b710a2286444988f904821da413c4745997a0f3c419875f048200bc0158a3b04f223e44498a1919fa2142002c0f914a604bc09680f7145228bc0148005144e23fc1ba8475090211f45238a730e8a32ec0418a63115621fc4b086330a5214bc62e882b0e0635bc51d4d719ac220ea6b7c02f00561da4189827719161d0247fccbb14c623fc51d4d6d947e10dc2688d4906b123fe017802b0ed2092c47f4d6b805e00b431886b710a22864449891706a935a665d8a629acf1b0c42a4d65806200bc66c4d63894e33ea6b0cc151235357e3ee8d5d8e0a1cea6adc7050e81356638287dd0ec21cf2693c49b1a4d355e19e84b1082d355636088509aa7190452d4d519a4623ea6a7c5330c65353629b87549a970bec04b4d499a8625226a3c5bd1099351649a84429a4b00bc015875f1a49350e50789189a47283c4dc48cb9362232a673cc0f0fba339a3a2ca29005234d45378a5b0bca18cc31885210a6e14bc35b86d714c6317452b87df105619fc38187010e8a32c44d448ff84f20c4c47f8d2309a9350628e86129a7f248450d89469a6f32ec69b4d3d911627f239bc737105d233650388cc9a7721743184d3993fa27fc4a54d3794c6092c51d4d3590c634ce52d864b14d534c642885c7109d22a604181651152233e50488ce9a5f0cf422684169a5b1edc3b08cae9a5715fc33a4d2988a6105a693c33d0729349613c8a3a9a4722344a64d21940231e439e4d1f866a0f3c1ca4d1d884e20ea68dc88d11fd34664138917143627aa68bc6d51a2b15f433b4d13919e28244624d119076343e4fd8d0d941e2832685cce3122d342626d83629a0f00bc016832106aa0ddc682cc3b122d340e2508c2c9a0322244e24cff8d7a214267ec6b70c6133ee19a83cb0729335e66b88fe99f31b6431b4cf78fa61d5a67ac35519e7224448f4cf188be01d2677c9fb130f283c48c8354911f223c4c34985937a279c4c24981941e2602676c72d19d731a448e4ce98faa1f12673c84f19cb27e4671ca1b1431338665889f899bf27f44ff89e299bb1b5c31b4cdb8cfe20ea66cc7050e59335e4f38a0099ab0d0419f802691eb27dc47a4cd387ee24b6449892c999f0cf4667839a99a328c451483d3073212942518096999f28c451484af095a025a666c323199700bc0168354999314843194cc78a6e1d62662c8ab198727dc4b04cc18cf2196a640cc81123132fe2f78a4e997b0cd41e78396997714dc3194cb991a624264ed8908996f0c8c2168350996b0c841d0824b06aa32ce3a089171963286c4e14caf8e0a1caa656c1a90d66168c2d887a099571ef43df80609953039c30b4ca788b201d2652c3211432287c449888b122e251c492835309a204ac1bc4ca385b20a2a650c965140e254a64ac5db1929327e3ff85db012d327615087a299371c1c3d3878099331c1c3d7877e992f282c4e7ca1b139d325617f809699271c740134c918b4a0b1c03a4c8f8faa2f1a646c2751917270c50d88f8991310243384c8785221062642c71d1055320e4dc8c81941e27ea63fc1030202307a63ec3770e7a31ee4938c7993ce272263bc4b50dc2218263ac84718e7101c4154c7181960d52637c1a9082d31b620b81d70ce131ae0bb867098d322344de4c6781f60de2632c24b06ed318e38c882a9887004c1188c4298c31a9403a4c5f88ae30ca62ec343068a009a62dc79d0f460b4c2d2807498b3142c30c4c578a5e18ca62ac0cb0c31314e4548c5180c221ee43d889c989f1f5439e4c4d90ee034c625c8750025312638f857f0f41311e38f8721004d31160098c4380c221d4503889a9883281c43a4c3f86ee30f64fc8c3b9436248261cc76d0e5530de4538a0712e930d627f861298671f243e38074986315f4617c6db0cdd30b619b8447082d30ae245884e98531edc613c4371071309629b862e984714b4610c5790a11307e1278251183b004c0418879141222a260dc87b183322a40414c17906e30564458a109827140427f879a9823045c3194c0f8ece20ba606c8410c35302e3b6882e9813039c30c4c0781da1862602c3b716a9300e5aa8c0187822c7a5ffc76717392ff65fd8b55076e2ce25fdc3a507562cf25fccbf717aa1d845ee4bf78eda1d9c5e84bf5975618fc5e24bf197e22fcc5ca863f17312fce322863b17512fc65d08bb10c722f2a5f7c035017e06640bc808500e9) (ReplayFast.packedGroup 6 0x19c36b86b315ca218c57a83851c4f38946e680a9014a028c0a6814f0c5a388e308854e870b018c03386d70d66218c7138e231c5618cc08e83851056324c3bb4e2b8a6e1dda714c7d50e1a1cea713cae51b9a018c03386d70d66218c57a80a9014a028c2ab85550c2218b40a38e249c472b9403180670dae1acc4318af51c4638963258ac09c47373403180670dae1acc4318af5073a1d7c41789fb111226e405480a3011229f451a8e230c66153c088850b0a32009c57485811b222bc4390882b043621043d04e23814a028c316814710ca3852710c7211939387e07b8cc89c3b0c841a84e1b8196316270cc0f70c65385e07383689bb70294051839d07560f0c6ed8acc9c2b0f8407683e49c27079c5604e119baa20aa6fbc22f195d373603380631b9a37dc36b86ae9c1708bc3964e078f2a1072700cad1159a0cf420b4df780ce018c35786671b9a2b946ec8ad91bee2b347008afd0d6e02a40518089010e019c51a8dfb15da20243ee8e0715e22ba43b087051c16147c2a785210e76383e4e3888b1c1b287c4264e0b810e0194012871f0f4620ac19e82a29c0f1f74386884d1432287c449888b13be271c703875f0e7a2ba456287a71a66382613488169c0f02a405185550a421cec3b48ac49bef2bf456c86b71bed38163d287289c0714dc5764cc58a5233140414df79bee38063228af49bef37dc6ffcaed1bf702a405185370eea15526fbc7dd109a287c44589c71bf6191457a8df7106537ee3ee884d1432224c4fc839d1bf62b246ff8c0f15e937fe1ed8dfd8c8e2b026fdc39d0fba213450c889313f20c846078af510d22b546e98df09bf3035c1aa4df78ebe2ba456287051beb092c39e4df38496209c39e8d019a0227b26f8c4811af60ddc6f7ca1f1bdb27fc4924deb943e37a64ff89c69bcf02940518de5822e0f440a64de3814a028c1ce83bd1bb537863ee87d715da2bc46efc7190f353776065860e9bb72b0408b814c9bb3019c03186b49baf219456a4dd58042008c3914dd384962b126e8c5050a021542649ca7d146a1c6c6494dcf814a028c1ce83c3029a2b026e6cad915ba373431d8af49b9b0224042806700c61bac43186b49b9708bc66c4dc9862609ea6e3c5210a9d37162108ad09b870c4c40b4dc1842620aa6dfc7d7109934ce38387a70fae34cc3954dbd82161caa6ddc41f108d36e6641872a9b6f218c57a4db584ba1d726d9c5830ced36c623d8cfe929f1c8c41548919122253a6d7c7e70e7536b6360884c9b5703ec5604da986520de260acc151375369e1e7833506c536963f3873c9b4703ec6d0c47506f1367e33c8d9d8a16186a6cdc7a5108d36663d788389b2f092c3a04d9586720cec01347b18e0e1ec428887289b27107c1b14d918e0e1e9c3b687289b1f004c4798879941221e26c6c1e709ad314e62980829b170ae415984d69b130c841bc4d8783c211fc26a4d8581aa0d4a6c1c42109a135fe1db832308420d4244dc89b00c1306e35b86bd1afd27f660b89fc913b306c44e4d7f8cde2b82625c473082921de43b8c4a9aef10dc41d4d6f81ae0d4a6b6c2850512197c32d815902c215a42b18c4490a711ec4294965940e2592235c4ff0b42147a234c46b00de11a21c5c20d07160d9a678c0c5024111862308cf09ad3096c3ac4d5384b61d5a69ac5ad0a3d31865d58761175926f633b866f0c6e030c353817892571a9c630491f88ba0d9248cc5350ea9189e313891891fb03b40a448c3923e354c417488d8c22155a1e4c48b1aa90f1e240884e84e726dc3ee88931432215a000c27314d600041ce80f7005e00b408483c7149621a453783c91486349c5238323085a0d5c48e888d137a341a1e4c3a114750f1e1d98a3a86df001441b4109873a20ca002cce31415000651f8273073a29ac00080051496219c69a8a5a800b0e74419875f01ee00bc01588fd148632f41208d69147500065358273073a20cc0028001144e0f24525836f02120f1c4618a0712550dbe4338a7306de1dd46838d6d14c50f265358273073a28fc419875f000a03dc017802b0002289c47e8a43021232f4461824110ee24ac1e48d69862609dc47d88891372341e3af87751ad523f61d38a3a84e729ac47e8a5b04e6341c52588671a6b29cc36088330ebe1dd452f8d3514c5341e13988330ebe1dd451d8a5f14c635946a88d6e8c4f283c47d42739aee28fc0028a37005e00b41ea83dd1062290c5258a3b06420d5448b8919112622244f58a1911f625241398a731af612043138d07109e209c120824b0fa61c0c3ab8a6284e700bc015831304e60dd44318d69099d34de3608d7a91fb29ac5298d7f1aee28fc07b88330ebe00bc016877511fa297c53182411a6e359452189bd072e223418f891d06a9360667583589aff001451b8d77147e03dc017802d07aa0f745218a4b06420d5448b891b1126222c50c8a1114b618c435b8d7b14e6218c36b8a6f14ae35f621b8cda9af712044284d7993fe26324c4ca1b131135de0028a3707b603dc419877511fa28ec5318241049632f45214d7587b620ca6b7c02f00561da46b74d73859e0d9a6b7c31304f9349665889b691fb1d7c3ba88fd1a4935ae6b58a629adb1f744de884f111a288247eca6311fa297a6b5cd6514bd12560418495127f22b44ed893e9ad310dc5374d478b76351a6a9c8911409)) (q (ReplayFast.packedGroup 6 0x2114431886915fa2b5435e888d15ba39fc31785211bfe26363b08d5f1bd62142446ce8b1d0a2b94570886315fa1af44348ad5108a02a405280a30cf217d471a8a1f143a28644ff8a0f143626344cc89470cbe05447008e130a4218ac07b8641158205340a388311119384e05480a50146153c2aa8611158a0c4c26a8831029e384a6f0c7d31bc138d657086bd1aaa34dc426847b159a2b4419e8e349d173a145728ae110c62bf435e886915aa3a2c1ce80a9014a028c2a78611029e2b141df8ac09d172ba42908e8915da1d843ee8e0f1abd3a261ce8e878eea20ca742c06300ce1aca741c7dd0e75378e71f8de315993806239848108f63802740cce5105d380e05480a30ebe1d9c70185549cff11cc0428063090211ec5668ad1067a105c0bd80c30c6139f6510881d13cb279c4f24e7b866e20aa73ccc5d054539de19d882a9ce311ec4274e418f4e376e383872a9baf0de463f8376915722ac0414145819603dc0a249b990a237bc1bc49af9bb6375a449c9b1135d222656683ab08e60e1472089f913f6224c4448921137218fc56e863101ee0de418f882306422b24738861906d2142c1108ae90eda1cb2738c08514fa03b407381209cbb019c0318e5d0d6539b63d488369cbb2be46e684b1159a128456a83850cf229f40338063146a1ad472e882b063e317419b840f159219dc21b839f09fe39c441d4e5d9b9a12c456684a108e620a403180670d6a2b9457c8ad5070a19e453e8065146a21cc4458c4702ee2ba433b87b70f32106c20f8471107e38f45068ac111120ea40f3894909a1222e1c286790112019c4458e53804605dc6d9488b8e06324c5768ae915e21f543d480a901461d8441b8a0b1422224c44589c313761cec39485210a16153a6e6c38500ce018c72e8e5310c6219c57c886115aa1acc35a8e6d1cee20a46e684169cef2bc43d4867914fa28d4415831f067a317419b8acd15920e7c21b883f1422222c48d8353019639d628c86189cdb0e1453e806700ca28d4736841518ba39ce3e88e669ce32844445891b18aa0d4a736ca7d146a1e543c5882b1cce3172730c21b1055395e72b8adc9ca739741c28087010a019403188611cc2105420b8dcd02f60084729882a9b9b05dc6e6882a9cc32bd419b8ac9067a2b341d28345068629f451a8c5d10520e1443087d31cba021c042806700ca018c5728e611cda1abc0bd8419054a1e5c3f98aed181e27e444989c315ea2bb43b38ae90e0a1cec2908e6f8a321422736c6a11cd7191456c4e6981ee0de2733c57f1892104c33b4e65941a20da730caf9066e2b2419e8acd074a19e47304e5d8cf20194031884515f2397419e8337159a2b24238886715ea0e94730c9fd15d1397642283850112019c03186b310c220ac6e6802302ee19dc20e87970b053736044808714fa28d46498c471009310631f8adc870b37341c28add1cba2bd46208e3d158219045724e538f2a0a92620ce65159a39847298c4100ce01940318ac908e2399c5688d570cd21aca733cc4115f2398456a84371cca2b3472e8af5070a2b7433c8d1d06462844445891b15ca0294051864115820f540a780cb158a0ecc1a94e659cc22b546e68e5d15ea310457c838515ba19e45728641158238f4564843706420e7c41d8a111116246c1a88ae91cc708bc5624e3d814a028c1ed8e3c9cc3394c72e886715e936ae1ce83dd1b560de272fcac101da0f5c0a74e5d870a396456e4e5b885a20ea72cc63f15c9395e5728e558c7e2bd2620c3851b9a022404286a10dc9236e0098c4111b5394e1c28089010a1baa728c7dd109927f660587b713f938b63db88369b2f1c146cb4e279962282a6f3c08514fa04ec05e812098e720ec1178a1719e60d421c2cde7070a38b435b86790112021437486670cd2389c6398af49c9f2054726ca19193b286c4ef4c73959a2bf457c8e4718e620c464e8e4b9432224c5058e4b106d3276566808714fa21344288dbf0fa61f742458af115da2b4438c8757193a0982639cafd15f2392c41b8a0b112628644288c7308e6122c6168ad09c971edc5744e4990121e6a723cacd15fa021c0428ad5098635ec50c8893141620ec20f8437084e2b245688e45866e105a721cac50ed237fa713c3850112021437486690cce2b946f38acd1c5a2be457e8dcd0d6e19e4416886d1c7e389c26f84e51c8639064178e411589390e043806513f227ec4498889143228344268851106e1f4c24587a515a2105c20c882906861e6c1524e418ee22ba271fc0a501460e741d283b115922b0471ec0ed029d38ee002883a9c6f00144264de79c6e2bd41c28e2d10da2b946f38e249c7327f44174e37870a2bf47168af91b9a1adc33c8089010a29f451a8e3710661ba4333886f1c720cd44158e3b083e136c68f811d188e2bc43d48dbf000a20f271dc75f14fa28d41b2836301ce08846238ae91a662bc271ccaf9014e02945648c731432224c505883b083e10b4276849b15a131ce05380a500ca018c42688511b7e1f4c3ee847315e22bb427687190f4631cc2374e37870a2bf47168af90d6e19e4044808500ca018c1e983cf15aa11c456484371076282c4498a1910a211cc23d8ad1067a1ba433484169c6b36fc3ee8af118c62bb2719c83307a621ba718c0a5014638be08b83d5029938b66e68089010a1a84374438580c6) (ReplayFast.packedGroup 6 0x18c275bc1d709813ad63b1882f19c21d02759c36706c606940794eb1894a044c1ca4eaf96f2109c5c64ea9874e3a861948e9788ea0dda4f6c9ed104d31f63868c7c988f092c623873a9a9701246a54929896224a274ac0350072186273cc32306422d4a723c22f1c8e37da734cab5012d3976382870717b534064138d010e75229e50388a69c8f33ac1a84dfd89fe160a692c73b1a4a1ca26ecc0350072186a6e3c861094221ca445cae507022bd431f888a9b1b0c8c1a8488989620e6a1c0c88b111237f41c04c4798f60dda50cc32118cd26ee3d78836870322246ec8af911160e04576861f070a021c0428065146a29f40338dc71c8e1f4c3ea87dd15e22bf472e886710c22b4456a84730976109c7348a11141a27fc50789bb138e252450c8ae90fa21c1473c8d8d1052311c30c80bd072e36ac12087409d031e94739c313103d39a657c838115da391c3ee8afd1cba2b444338ad50cf23472723c67911160e045768af91bb2187c6e38ae90e0a1edc7238dab0a16305e3948c171375392e50888369c8f2be43db838115da1c1433c888b1bb2187c6e38e3d9d521cea6e3c75f1cd136ae05480a31b8d36362858ae90e0a1edc66ac7610e51317619a836492530cf41cd438191120e043508ae51252222a1c0cae50eea363438c888911160e1451a8a7d0cf22be4415831f1c7a317466a8ad11d1e2b34419838115fa1b041e4848b1c8e287c6f68daa9c7b0194033857f0cee39cc74743819b1a1c644158385010e02143f988611cba219c1c084ba930727fc4c14d8d8eea3632718c6411581379e19e882a9b1b2bc47058af90f52222c33c8ae510660e747188e5d10ce2b4456a8427107a283450789491432379c56683d5158a2b041898d8c9c632b9457c87a915fa1b041b78dbe9c17222c4448dfd8d422b94494c63915b1249660a872a924327fc4dd488b92422bd4445886315ba248457a8889124a222c57286a115b238c46fe48c993fe2322492cafd070a222456e892115ea222c31785210c621a8405280a3010e02140328063146a29f40338acd10d22b542618481108a2494419875f125220ac38187471d2a3a445768dcd9d422882494c0c519e2053c07a833706722fbc01385030ced249657e8acd01ee0e744928379125225445128dfb15da1f744274925959a0c841948ac915a20f6c740488b9c162b3457c8add12422bd41c2806500c619e431880f71bb238f4564888b1b9a2b44237892515fa392c6f3c4751bcd392e7528de790ce2b52492cad11cb628444ff8925159a0c8405380a5010e0214424848b098a3a941bc8ad5073a13b26e6c67911122b341c28add0c6203dc31780a7014a28d453e8c5d0a0613f433b86190812103c6f38dcd09da2bf456a84811d49222e33c888912422bd457c8e0b070a2b743188dd91c7a18bc0428063146a29f404480671c9604444158e97188e222c0bc4e979d5e20aa725cacd15920c8431880f7010e02140328a3514fa02240338ac102420e8c06180bd0c32392c57e8eb106f2248c4948a0f12a228345128e5b106e20ec4278ad10f4a107c3e98e531d2e39e2758c08900ce3ac2725c62f0a86219c1ef88329c7b22246ec892115ea0e1456e86311c16021c0428a7d0112019c33c8e3d024233c40618e4b15fa20ac74f86770f2621844338e5d0975392e31880c3159a02240338e4b1d6311cc2458eb115a1392e725862e9d63394c20e882b1d5b1e6433b4e4b95f23ab4725884e9d5b1f747488aed0a7a3652752c3211aee0e7c7524e4384261c8a705caf915ba248457a838500c628d403386790d6a18c43178e31023a390c56a8ead15fa3ac4078861909fa33544158c930a86382c4194eb191122b741c2862f010a018c51a8a7d0112019c19a8e5d105605e4757cc470a0a36ca756c84910dd382e5768063146a0f3c56480f1158a35dc30c8a110a1627fc4dd8ae90e0a1d947054e439c86219c57e8dfb0a422bb45748eab8f6e357c754ce27106d24864908adc9d4f1c343f38df49d4b28446f683789d4725444944e7990561e6c3ce857f043639e2750cc790e753a7e01180c31b653a7638c8d4c9d372b0408b8acc9d3320b44354e978cee1e6420d4e959d22213a749c79908393a463ee87d715da1c645784e8f810a018c746c0c702f1335651a8a7d19a93a1619a882a92430e144908631022e2b044d7c64b15c924861c28921135d365651a8a7d1b2a20aa4e4c31f18c524865668e8d01ee3a1470183850c5e3a3c57e8e91105e27e44e48a1b0fa62484430847306f20ca472e8ad09d23018c0338e3f0d69272629089c915993a3e2908acd0fba3a3c4e4ca0113ce27246e987429d1f20bc1d78ac49ccb27143db8a0f1cc93a361c286309d0b22243508e6b9cd62b92740c08514fa0484678888d8186105a444c06300ce1abc572888d15ea31041c28889135f30945764889870a2b845748e8515ca223457a8e8115fa18bc2908631135e1db451a8a7d0e0a303c50089e713921cec3e987d510c22bc4422886515aa22241c6811d188e20aa740c76d0d7a3a0457687050fba213431f8a1f15ba27fc4e38e8b8e7614843174e81984a310273fc22f06a939a605480a314fa02242aa85570a32150271acce51099384e74088509c0339a43184dff93ca253250cc39d099e0c4c562488d9d0a2b945748ae1070a))) (q (q (ReplayFast.packedGroup 6 0xc847ad49f78eca391a4fac7611abd009e52a802693e329444f849ef949a27ba4f6ca4513d927ae53889ea93cf29744f349db94da276a4daca75136926c653489b0934f29044d3499d947226724ccca651331265e5308996932328f44c8497f949225fa4beca5912f927ce24d8d2e812f28d404b4973946a25ca4b8ca3312e101160198044807728ac01d494580522512028c03300a1013e04d803d009d025e5168096803f007c04b401d803a025a00dc01b012d009e54e802693e32a6401349ef952a009a4f6ca8d004d27ae55c802693cf2a9401349db956a009a4dacabd004d26c65588026934f2a24013499d9502009a4cccaad004d265e554802693232a14013497f9522009a4becaa1004d25ce53e802692e329ec013408d811a009a045c08b004d012e0258026809301240134045808a009a01dc03b004d25165148026811f023c0134047808e009a030c94500c1004e4a28012928725144a1490d928a2432477c94511dd020e4d380829107269c441496b934e25aa450c9db114122164ed88849103276c440487d93ee21f2475c9f711d5231e4fb88c6917f27dc45f489993ee226238bca090e2d259e5048966920b282448248e9941223a245eca09117917fe50385fe927b281c49e4903940e240a478ca0711e123864ff88e0915f27fc457496f941e27b22ceca0f0b3922de50788b68177283c05d4951941e2662497ca0f125d236650d88d8914b286c45249339436265a45ac9511169070e4a881c2915b2544456491592a224ca459c9b1116506564d88194921f26c44ce48e5936226422e4c9e70b910afe4f382be8417279c105482793ea209a471c9f3104d23864f7882691b327ac41348d793e2209a38bc9b50e2d17fe4be85fe91ab25fc2ff45c992e617222cec96f0b3922e64b8859c8667245419942bf921e0afa105c8e3041522de470820a916b239410541c391b2070a459c8d70385065646a8194817722d405d48af916e02ea456c8b90175229645980ba810722bc04148a1915a020a030c8a500c1227e44f8060910b22840304013910a004a441c88300252206440801290fb21f40094eab8ec23aaa652c3a31949125e3ee84969a4b1c146924c7f807e31fa60fc041183d38460638e1090eb00bc43a4eb58e0a3ad21c5c33f07153b4619f8ed09d630f447584d29866e34a26fbc7651bed35a638e8d68993f012c64f4107807e041a0f4c09d03d107ae04e81ea81bb00b406e4315813e0c5211bc02f046d08ce0178232846b00bc11a4105807e041212ac04104a9094e020825284af010412b4529808614a2295c0430a55145601885148a2700c428945e9814217a2027c02b009d036e01680da9ebb0f644584d35807234d2678c04719e1150602585408bd702a42f540f1806a03c2079c03501e503d601a80f48633029c18c431b814e0c6a18ec0a7063907d605281f480a301140284ca38556328a0f8c0a503e132560258c948243011c0904123808e048a092c0470249099e024826684c301241304127808e049a11fc037047d07ce05281f284cb012413242638092098a28fc0390a3d08ee01b823a847b00dc11e4eed814a3bb26fec5a11bf911ae01c846a90eb1c143878711002608d443a8a0711cd3d6e411832b04661caa7acc1e7076a13427abc1a90d6a3d5603984709ea715f43374f518afa1e827a7c53f0eb93d36726884e9e971d641208f4986ee3d1e6f7884e9e8b15f438c87f50f353d0e2be85de9e8314cc31749d593ce275279fc7910ce9246e4ff891a93a3283c4e84f3d8ebe20ca79dc53717e13ce650689fa9e63074420b4cab8532105244ec7e30fca32ac796889d1e61229e453808299573cb479a8caa9e6f0b1c1524f358d2a3cce21f883a9e6320e441b843f087a1a4c0304f2f85d60ba41bb4f2d89263cae36288509957227465540d581aa10fc1a94f2983220d4a451c061134e228a793cd3d105d3c963d488389e4719fc5cb4f219b7e3c7e0028e6c9e3b1c145cd493f927e020a43cc879002525664d389589e3719fc736487b862a018443d891099a3334420a4f1980c2144c44f895793ee255a78bc7d30fba1f5c5ce8e9d173d3c5614f84149e27032c1a9495594122552788c7a7173d3c3e10b821508293c3672688169e1719fc41b4a0d941e283441c4f0985861052783c61f17e13c1612787110e79125e3ef87e1010624fc24b4f038fce213261bcc3701053c0615084149dff0cdc20a4efd8a161cb2638cc71029d3bee3d48b9e911b0d144464ef98d6e18ba77bc52f0c5d3bd61d28c0a9de71b5c4304ef1902a1be441b4eef8a1632762908c9c9ddb07140cb81f09dd719e47364ee98a1632762f0854e938732744e14ee78c822e62772cb090c962e62771c57b0a113b862fa8b969dbf205c41c8edd9a1a27823e6c41d082a066c62d47cb8f9601cc3e6495d940e257276dc72b0e621c2428949c793fe271c39e4ed98ede370a76bc32909160fe276acc2b109e3b4e23d8b549da309741cd4ecf80e201bc3e74ecd8a6a1d62765c1d3097f075c31844bd897e024425e4e4f9c9e30aa6e6c8231b9a213a764c9c713fe287c4274ec796562f3c5b9831308f6133a762c2f905493b0e64083509d831aac35480749d7f139426d839288cf01c403984669d730f5408b8eb91d7b053475dc5470c653ae60cf81f30396) (ReplayFast.packedGroup 6 0x1c643ce50bf949a30cc85c50bd8fba2e2a65cc16519720a3285dc7d717a542e63eb8b8ca16f1c1c5d750b587ba0f4c5814309902e20541848fe0a16717c438988e0a163035c7ac90af9a920d4a856cc3321571c8414b879c8ab711ec2ad8850a00710840f084d08d1b03ec57f455b943e246c8548a1d125e0c8c23d842120060fe41fb8d8d06a602bc0fd816511a2234c475887d110a08d4287868d0ab61ee42f3859ca1530c8c21590a781b20d4a801ca25112228744978a1f12360c8c23d842107f20fdc1a984cf015e059416c9002a14b007c00d8048a1470d4c0c283f88f0b1e042c78784a143233c482828d07fa02bc0b2509f905e1dc45eb509d8f72179c40a509b83d21c0284cc8bd01b9230e11787711186363284bcd23212b08bc398509392360d4c848c0cb0c2d40d65128891143a24bc50f891b064611ec2109034934b01844d2869c91530b94454508f8baa37f2846c7731655422e3eb8c2aa1131f745e3508786062072842c6910d1a3142841c3bb20970c8c825508186aa41fe41086070e5941f61a0882aa0f71f74615507989ee145283bcceb06a9342e31986310a7a14e4374809104c5162627d8d0b0e0e1c2c43c801311ba25b40f487010b1216dc2b650758be217cc43b507391b607a2838c39d07aa0de458f506f8d6e03dc318506da0ae25bc835c5fd10f941a623d83c11c25419e6a183550196254430b905b0cf2208432f50658c962bfc831c117197541867fe8b1f105e33947cf505f95d62aac629505d845e416e6918d430e5a386c1aa5059822e18c282bc71320ab17ec4b7420b98f20c8c386896f0bfa17ec829873d0fd622ac43e82890446082a829c249048a307271ace35105d41466128cbb1a9a17740ea86e8a09f0c4c267504d822e0e52825c429209308ac1a8504792ba254a822c3131451410e020832319960914134887d1b1a10ac44f504191c2196c32f90310e1e16242db81590ada259444d503f9122289281ecf9f09160e84125903b9bde3fda81cc48b18c940de18983b3099d40d61a983f91eb213440c180af035e059406e88bf11a140ce2458378a0631c343f3902f92de40b650e884ca057123c2468c52a053037444088c0a04f0ca4807502582c23112811c8bf113d40865e28bab0d722ee2570cae1003e006c00e897ca03f0c4c50d501d8a2a004c4ad501b9d460dda80cc7050e0e2eec3f98bbca02f0c8c4b750159266273c6b68780a027231c45550119f3e403e4b78a1ca01b07a444288dea017010c2df852b2013004c4b1500790fa25a2802cb430d722d02685c47b1502342c4285003919e3062800c9670ad93ffe7ff83c1076e2c727ffcb2307762cf27fecffd075e0eec59c4ffd963a0e9458f4a8188422a027fccff91ff62edc3648ba89ff71af43608ba69ff32f3c5da86b917853fde19483769feb0a4c3cf4ff38c3213f43194ff1979619fc5df4fef8dbe1b8400f4fed8b9e17642aa4feb9f8a14143194fe988ea109c2674fe78ede2c8a3e6c2a10f993f965958fe38c7e2c9a7f0c5e70bca314a7efc7d50f013f76077845b06c93f6e7ed8b1f078a2c0a7edc3b1075e2bfa7eccb630f5e2d7a7ebc1d102f53f565e7867f17853f4e0e581f09fa30be417e821e9f9f096c3ae4fcd96ca2dec7cf8bea9f9702542ea8fc98f4628b41514fc78bb217542844fc58096011c3194fc38eee32ec38d871d008d3f060ea81249f7f079c3804fbd9ce62bfa7ddc5d90a8136963868da49f732f2433f8bbc9f4b3b4c7d24fb788f6122c5aa4ed390a23e7c7694fad9f5a3ed65f387af17b13ece7cf8dbf16c53ec63ea877e9f5f07440bc4fad97ce3e845ec4fab8e3a1c6c7ca4fa99cba3e9e3d787289f4b2dac6bd8b529f4726c44cb8fa18e0e1ca27cfc48b10a1365e5ec8b3717c2365c5b44f9d8bba20247cdc0910dd53e6601b803506cd3e5e39086e7867220aa371c6e701261b8a7cac08f01161baa7c9c71f10553e460ea81229f1f14742a74f698a32153a7afcf691ebd3e360ea81269f171c6c3aa4c8f991e2f227c4c76f0ee62f527c3c3391056084c1b14f8586ca0dac19c823a9f07186430b85ad0d66068c7c0c54b029d3dfe7bf8b1f07522bfa7bfc3bf074e2c0a7bec7a90f6e2f4a7bdc1790ce93de65e2864b16213dae7b18f6b0f6e3dde5e2867f17713dd65af8aa116713dce58680fb16b53da67b48ba90c862c3a7b8c025043616043d14a0f9ed6283a7b7ca8d0d66184a546c619034e184a1c2c3850d3e2a327b6c11d07293dae7b18839085a2d1433f8b429ed318fc3258b0a9ecf279c31f80269ecb13fc28d8aac9513008419d8a889ec7396c41b8f618f6e2d1a7afcbcb1762190458b4f5b968a2d0431f8b4c9c8f10b43db8aa11abf358441c4d2f868e011c0248398957b19d45568ab980e205e255ac037006a0daa558c04b00921d72556c79b145a1f42554c773105d2a9658083d516712a861178cb6953b16bc2d8861c95331d845974a9596be0f545884a918c32185c2d68a8d8cce1a8c51680749513039c542c36706ca0b3c11d4a0f941e20da540c323076629f6117835094f720cc08b8eb90c66052c2a2861894b311d41d384ce946b15fc2844a2d8f360b1c3d14a2983ce0efc26b4a1b865211d41d3824b06ee34fc2674a0f96e619fc5b84a09874e092c13d8641009d281e1168cae93ff)) (q (ReplayFast.packedGroup 6 0x18dc1c7875ca20b3f2c29e86e903aa18ca87ec7170e6e2144239884d1f3e0f9c1dd90fd0c961dcc3f187dd10e220bc4fd8a031a86224c666908322e21b8c30f91751d2a44a42159105157e45cc565510588f612342478473227e228446f916d21362d6c5868679220944a61dd8f9f118644a284dcfe1213545d65158a7f151645ce1e8912ca2e30eec3b9882f13f6350c42687dd1f3e0c8c350863f0c2e032c1aa822f225145be5c49167845e1c1482d41e983d2228446f514d9f5e0cfc33a882b0e4237f287ec7370e2e45343258f9f077643f43b9882f13f6280c6a189511126420c8b78abf159641648b3516f999a21343ee87e31b7e1f4c428847b091a123c7cf913f1142237c31f916f184a2d8482c8b12a2df2b745d78bad174e295438c916d03021a040ac8c330cc215643cd516d9fc231440f4867d0e0143f653f8a8b20b243f28b5c259072545a60cc80bf01e1459e31f8adaa29b0eec19183e7229943f687e8a9aa29b1dcc41789fb1a86455239bc7170d6e1b0439b8be9176245648a6884ea2cb066430d5163864610847ac83f922c324bc4a447138d7a2efc3608bb10d6e1c4c1d0915522bf350c870515d84962f728acc6b70d7a2efc35086710d822ec4245871316ca04a431891590c2d456e23088468e6f192c39b5159823a066407847378d821adc38b8737166a2c645d983bb20b230945b38bdf0916455e3b5824b105e30f47fb47378d821af435b832307ce40e4594911b164e2bfc8aa9059184a245c6798b1f165e30ec502848b18561cdc1bb503987762aa435b832307ce27ec4fc8d43187645547fc8b0d20b230945ad9039177545563508dd90c26185c338866f0196066405f817909fe16841a98093010a107c2c18c33108d3ca61918f28a2a32d545838d0ba0b22e0a38bc71717962e648a88f9f10a22134239847b170e1f743248b5d178e2b9452e83e7161e0f445f9811719f20e541cc8ed10682342c4f35151973219248a85153891641645ae5151961e1adc8a88b9891530c8c1a983f907ee034c0dd88a8a2a32fcc82c8b5d18561f746128bc6a29f1af45cb8645177d3ca62158f28a297166c62850cd920a0a3238bc3e7219a1c5c7cf8fcd229319145ab4717a292452c36086c30d8a0c8c8a78ad7152e2e845ab83bb091630ac55489fb13f2350c61d901306f23fdc797800d001e02b405b824b18320d544b787d7045e1c5a8a7c6c10d6e19145b28bb1185645363ee8c2517b94336866914b8c8e192c5d04d85864610ac6c250b1864642c28a4cb332203191459250d1940231e43a150cda20221348668b090fba2e748318bf0a19b214423d847307ce433267cc117072a0e64768834104be34bc868853d19f1451e13f879ca2031adc3609101228b1adc8a1c64517e2416458b50cd8c8a43328a0c5d922650ac6217883905620fda89fc48f091a306289ec329206544ee23d9136a19329048648f5aa2730cfc1ca5137884e44d60f384d0a2672b2400d801f003a269a898cff7167144be31f8bb4a25b045c1cc8395067e0d046858d2e9e471a3c791512b86a6032c8918e5aa2532c445af8bab20c62f42882c3d12209449e33f86bd1cb600144284a778ada25b40308a77002544960db80b502c9448e33c8616a2431c143b2872ca23f06e487d49a3885a230c5ec469b8d3622144d1511d803a264288dcffd077a443457f511981020a3288bc6d90daa128c7345115803a276a389cb650e262c5a849c323085a396c33c911110a2424c50f5113925e0fe2851c323085a428a888c6ed1cb5428e79a8a111416246c49690a299a72b5c527864f064610b46698851143e287448d8ded1a1a24bc1bc8e5b07f206dc34990fa99a72a5c56b8a4f0c9e0c8c3608cd3172a343487040d59e6a358406a510f8d861b14191842d19a62844505891b125a338c1a983f907ee213c06688a899a71b0c3628323085a396c41c869319a6314460c87e5109e287c50e891b125e43ec1fc4cd38646334a811d02301b9443635b86c120b22c9a885c0cb06ad44263f38bdca20f08ac1ab5105822e0e543198399067e0d0430984fd00911c4e35b86c120b22ec22b0c48d091e0c8c21686c3109622ac60c887d18a242842b087b50e261dfa881cb5722032c2482c8b94a1ff045c0a550fd8c7e2aca87dc32320960d4c44280af11a605923bec3231422282c48d88e1125a0fe41fb82090efa0a3402d822b02ca43e6069835699a7412c1588cd3122d43de3be828ca1eb03641ab50f398f2235a866cb17171e0f4486650f18e0e2d2a877c7dd169143b63eb8b4aa1d718c407b81171b522ce2874c70b0e1221e2873c7d7179143962f885f310f140ee125903b109d438e10a82a2a1c3248c50e837920de214286fc8fb04e9437606c80d31136227c43b90db913209140278278a163108485850d98bda2ed286bcb9308ea2da286ac8d9136e1caa869c33f068226d2868d0cf04ba18dc36a90a4a19f097429f90a4a19b29b43008bf12193045c8644cc78e32331a865c09b013e09f2864c3950c660cfc1a0852f1a5d431e16f82e904e913de27b896ea18b107c0a883f8a0270de47979013020d430e8618645171d430e50f891b209642a41918ccb144a224450e892f08f6108480184cf07f20fdc6c68353060e07ec069864502ca2acc46888d310fa2424859828ca183) (ReplayFast.packedGroup 6 0x2d9a105c8bf01b904160828133906a21aa082c105143e34f40998b2b04162f2a099c10502660e3c5998ba10c4a0e741d083b307722d948a28b17171e2e845798ab314d62ccc51089e5143a254450f8de906461c4c5ee87690fba2fc42e48bbf0bde19ec4b790310cb6197c6e587110e1e058402f830f002620744b688db8bca15b2389cba1156629ac5998a23112628744a883230e262efc2f7867b1f8625ba389cb17171e0f9c5f88af514da39fc88b8cf88c4b04cc082838f17422acc5358b331446224c50e8951143e246c19190a90e26453c5df85ef0cf6191c312896e8e27041450f8133071e2e845998ded06461c4c35b86c11762191c58b914316ca236c245915d06ed39fe08b83d115ea29b473f8cf90c6e3ac41cb84a3219d39fe08b8341067e18dc29e89da8e272ccc5d0864f2186287c6f4871317ba40f43ee8b650c8e2c5c5f885c987a22ccc5ee8769022e40cc57a873b0e7a14841208637072e0e6436c86d506820cfc25185c88e272e8450f8ded0646191c58b88db17e1172600f89da871f287c69e820b220104ce0828a1f12360c8c1f381330d6e1af41c78b3317d22efc8ac8713077245521c7c105143e34f481c8105143e04cc35e86b712360c8c1f3838f223645545944133820a0c8c7d5906116662efc09985c917ba40f45b28b17143a287c6f487690fba39fc4b790338e0a2f5273fc8210bea1cec5d885211821372e5118893143a254450f896f0b1a197c82087110e1e05840af90730e0117260998b171666287c6f683230b922ec446d8b330742418c5b248db9976418c81945c9977e2acc5358a23112628744a883230bea25bc381858d0b920e845b2916d0cf2189632f8dcb0cb517265df85f51cfd1636340858c8acb17d45118893143a254450f8ded1442122c1bb8379048e189408081031fc2159433e865b213613ec46d456598a2226c60c88770fc615942e4504397c61c1c5ea4e7f943a0c8c4b78ab314d6288c4498951143e246c73f86791f87197c32d81591b9705840af858917a904ce5df8af314d62ccc5118893143a254450f891b0e8a248419183b920963f0c5ee87691b9619e48ad8355019a04cc098827904fa1c0482085e70bf6410a8adc22f17a93f0e5998a1f07722bd409480511bda0c8c8bb8cbb1f8640ce07b903316c93f0e5368cbb0a6e30940ea811d0dd2173c2ee8fed1ed2276c7e18db4a13f11ec832c4211eb140e681c8b34a0c3041450f8d3d1f56192c84f83e7071e28f44389065165e1d9c6079061073a18fc5939059022e44b431984a522af17643745065a20a418431f9065164d44163b68b2c871f0e3c082509f95fe0eec41787711ef13eae0828a1f1a7a3eac59a8be920730eec84f4fab820a287c48d83230d4240e45998fab16ca0e8473f4fab820a40e45999105162e1a8450f892107ce3eac5ee87691b97184c2858dcb17a939fe30b80cb1cfe2f52841c3b320693eae38b887115ea1a846ec8fab0c2e184c8b6866f2106038428c871d011e37f27d5cdd90c2e45b40708faa934b166c4d25105820a40e45998a1f1bda287419183b922ee44145b2848b207a0de45ee914d81ee32ea882cb3307721a84191910522da1c0c82e8bd4a20b3e245995039943e37b419183e70c960e3c57f863f164e1c5c58f8ffd20c2122c1bc80f719762fe238bc6a10c2e038407586131bb2416436a81170c6613f48a6804a871f287c69e820b87762aa2082c717020a2f345958bcb07760e3c35b820b161e40e47fc905916ba454c8ab503996562f343279038a1071a8433791050aee1e248ad420b8d6e2f2c1dd90831ff2082c5ae848b22af30948ab8bc684171adc8418bb70d9e1b345e583bb14ba2b8c52d8aa3184a2f1c3b5882f13f628041058bc90c5e18c4297811d1f8a45e619f90fd8e4220aa841c1291f9b1a84548c671133f45a430b47378776230c3b8909507db107c6cd438f97962cac1dd8ae514ba2b8c52d8aa30c020f9c7cf8851109a2d74239848f091a11ec3e98b870ee636fc3f187dd105e2f2489f88ab178e27ec4fc8cc31a8625444c49083071e2c3c1e89171225a2edc5d485f507da3ca42c6c1590cbd0fb62fa88bd064631444d6835307da197c2c68664871f2f1c5728a5d07ce04a45488c2522ed041638b832307ce1cdc7cf8851109a11cc247848d08f61f4c87e8be914d629b457a8ab315e63f345c78dbf0fc61f745f1913f17ba1c641c78b1707a245c45df912d176217d44cf810505523b048b6c82b0c260d0419f851913b526b606e800f015a14ac31541058bea228446f88ab1986231c8b68c51135a26ac33e8d7911c2254432d865f09f6058429581050c55267e19181810d0210ac0ac8c330cbe1e744cf827f122a0ff28b8c7190d4233e4882882b06820cfc8b88ab0871f0f9c7e6884d0fba2f746df8be30e322bd453687d302522a448bb882b06820cfc1c78ab0a2ef04a47af51058e321a84415866f06820cfc2bf8ab095231c6454886e310560d0419f910515612a4638c86a110560d0419f8ab10afe19d48b48a90a1fb43f443551738c7e2eca87ec737109a1f4c428847b08e63e7c38b83e721fa2c7c5918dbf0fba2cc4597864b15fe0f448b990591fc545ce51e9173225a1b8a8b9c719147a2b143508cf910560d0419f899122e33f2c2bf86eb2253074433a438f8a7a)))) (q (q (q (ReplayFast.packedGroup 6 0x27d41aa872d09e24372680cc191142421446f909a860f193c19183070d6e1b143608d0108f610841d98313109e133c3f287d71296252448d892f20960d4c6c683f907ee02bc0c28223197134065838b8320b23b543ee8564860f0c8c18388508b9317245128891213e23724aec341067e27ba46ec647170117261dc8323060e21446aa884f0d6e1f742b290b1172a2e743ba8f168acb2e0c6128b8a860f11ec7db8b8114962b4c54988dd0d6e1b0c360884b227e2e0c318862f023a1484297853713de2e2c0fb833f0ed2439441587031a0104c619186010262159455b8a6f17821af42e48b9108f610841d98851143e2874512891b125e22446c6835320960fdc1fc909f099e088c0ac8161060e3ca22e4cd0b1442279450f8de91242287408281310aca2f042e48b1907ba1af41918fab1d0e2f7c3b48bd7045e1c143ee895d20b53eae5e08a7107ce11cc2458b67225a3a1c5d98bdf1f862f5a685c105026215945e085c916320f7435e90411099172635e9051143e28746f683b9064617242458379207a03dc07d8faa8b93172468550518d7a372e7cf884d0b9241025f7c3b91b0a412c6284565820a2fbc6e58a251122159481cc47b1f9b108481b456590d2287c48d8ded06462e1458386bd1f9a3edc5aa83a106f20ddc81e904b01ee090c2b28b8aa0671f4c3eb87570e322e322b2c6bd15262b4c5258a1d12a2287c65d8b830bea23842c685649f9b21a41ea8ad51d0e29ec5c58b8317123f0e2fa870511c12af63ee8abc9e53037445d890310ee415c1464dcb97de0c8c6e5847b08420ecc1898851099e1adc35e8ff912962c343188ded20b203dc1bc8b5a9b9704144348bef07ce2e1458386bd109a3ca47d24d3388f621425f7c10510d22fbc5128891213e28741dc83231a661d7c3ba8fc29a672894448909f143a0ee41918dcb1a663f0e8b78b8a9a672894448909f170a1af45c4822f1a662e3438c90511b7719045c14cd98b9a17aa5f7c3b910d233645f78fb699b30c8c428884f1a621af43628a9f15be2e14210909f22c61f944a588a11236234c6c28353019a05925f7c86908f62e1435e88dd9b7e21345c687d30fba2e2c743871910621d5c1c1882a8263041430083230c9e04c446e8bef143e28745109083124237b46f489e5172236ec58c83dd19b22d9c1d08377049640e266cc3231e7a269466c904120c225765378ab70c023a1c5ef8bd70e0a263484e8d5912de1cb4278826d048a144c40e89530bca257443b85f90a51336679e832319b136ee19183b91b762d9c1bc837701ee03ec1258fab976632ec5ef4dbb87a6342e79e83b919b33a1c5ef916717ad2fbe6aa8bb310a21adc42787dd184a2f7a46ec1310c9e0414300832310d21a8446e884f143e420c490891b1b96185c30980cb0a163f0c1ab841f108e1e9484a8b8891bb1a8408288690c9e180419183e70fa6237466c8bef143e420c48d8ad5160e2d541d08617019603ac1a990bf1b752fbe3508dd910a21adc33786710c2e184c2d084ff22d203ac0708bef02f20194049808b215a37f266cc64f0c020f9c66c90831a163ca63ee8e7f87aa2af266cc6a110a2355435b866f0ce2185c309916901d6038427f83d50e2e05e401381cf039a44e246ec10510d204a446e8d0b0fba0f7c55ece8717152376350864f0c02420c8b1885102a21eae35b867082630414247848b091a11ec55e8a1f1442288c490891b13ca224c098839d07721eac5b38b191e7a410446e89a58d6e1b0473f48dda0c20e7419188dd08560d5c06586190a163a1c5ef8cd917ad23767948a6f15ee2adc4d288dc9e530c3c40b87bb17ad23761dc8a6f15ee2adc84d88dd18a242745eb49a58c9e180433c89a50c2e032c21447ab87720e7423d848f08e60c8c1f388690d42292c7db8ad315262c1c6e5861701961eac2148fc306ae107c21588470f4a0c22214c3230852441a3d5cad5149a1f4c3eb8fcc8263041455e8a23112628844f28a1d125e287c48d847b091640cc5c88b670b923cf409886b70d822ecc7d59059163104c623d8b9115ee2adc246848f08e6193c300813120823ca43d5842b1b1a41861178bd68f57412c1918ccb1fc2426c184881d0e02237418181db18a213b43d5841f06a6363411190a09e53412c1918ccb1e5226964d28308826311ec5c88af7156e412c1918ccb091a123c23986011b0a3f84820881d06120c0c4d2870103b604c4276841f06a541063ee90399d0e2f7a819c47b064621a4350861701960d547e1c22f1711372e3b78b889a171a843eb8dca957b11ec245847307ce3f0c55e86b70d82212c685886916ce2c6473fd0591765342e5838d0b1da92af64268e7f0fa63a548198af917222d9c1ee8abd0d3e1a8c6df87dd00ea2f945ef8719105628b41a0833f0afe34ba819ce95109a1f4c4348fa515aa0f546df8fcd8fba2e348b88b8a9f8711ec24583e7025239fc35b86c11f563f345c84fab825221a42e48b6717663ac6318862f1066047454886a301e2150c30c4e7f909a1f4c73f869f07021a8c3508a7116ce01d46df87dd17ca2f7c38c882b145a0d0419f857f13d539fe4268abd1f4a36fc6e5c7dd171a2e2c38c882b06820cfc4f7857f133e19d255ec7d310d22d9c6df87dd17ca2f7c38c882b06820cfc4f587138afe2af4312d1290cdd17261e9838f90d2) (ReplayFast.packedGroup 6 0x228448588d320a2059402d8185051a088c1ab5051801a02bc214828c8c9b1b0436186c50d6e1804416848b1daa3dac326503d861e1efc40b4995805a00bc1ab464d891a221c4ca864c9ed729fc545905915353b5655f8acb20b22b6a484c6c50d7a10b419183b901aa3b548888a111416246c4968353196e412c1fc83f7019a088c0b288d31212338c42787e50fae0a3276ac3b91c8e0c8c06a842d1daa1bb472d8a111426282c48d89e513aa24b46658353196e412c0668223154e212c24686c50d7a41042b0809f1e7a2072794d13f20562fbc18787bf123a279440d4ed589160c8c1dc80d502521af435b842d07a63a545458a4315962b3454886790d3e1a8c72d80751422284c50582a9123627544968353196e156e06682230ac109b6098855b04da28746868f6a84db0414098855b04da0f9c4288f9f08e63b54021803f153e45d433f8a9b1cb617d45088d790c553b5642687dd0fc62144246848f1b7e0414098855b04da22a42638601085a20b41918a0f1422282c50a891b125a24cc4498f291daa3eac4c9c8a1227e264c4828967207a40cc0f4503d8e02179c32685f511c2196c27d856c9f57028404e87009e5319fc76a4a0f87ce396c79a8a0f0d2619fc3df8a5715be40aa454d0b507ba122c8938b0c84db10b419183b91c8e3ca445483b904d93ca6216832307a622a47cf8b5e84db09b4426455b820a04c4216855b1f56287c50e8a211236343449789e510721edc81e8aa7085a20e43df87a90f4a396c34986791e6a0c8c794909307ee185c065835704e209bc82887dd20c1414633c861701960d5c111802f20a2418637c881ca0a309fc3e987e5051a242c4518aef21822baa794c42d10721efc3d48e5b0cf23cd4246848f085a0c8c30b80cb06a60d5c017826f208209c440e87e30fba3ca2820c0a11fc140f61ce90b50916424a7d5cf9f109a42d47d590358fba3a1c555503380b60c8c0c4818306ae3f0e1fe822305193eae7cf90b50c9e21446df884d0fc61f7476a4f298c9e3b56246848f0c0210b41918e8714c62bac89f88a712aa3cf45e8822f0f6e3b545088a0b1242246c4968edb0e560d5c02f805d0e16428276ac42d1cb63cd441c86930f86226a2adc131085a0c8c1dc855b1153287c50e891b1a1a44aa2adc10502623e7c1dc8e4716be21341dc83d304db3a1c72387dd17a104c6082832302622cd45618a8310d22c8c23d842104da2c942ad86b70d7a1b0c3608b2714e22bfc82c8631163e03dc1cf90e106f2350c4978ea3215222a4512884e94e30ed4858455b90d22c8c210847b150628ec1918851143e28745128ded125e254444883f907ee427c57f855b165217bc33d816102be238432d820909f621e44628b2d0e0a18e4597810720e23a1a2adcb2308f621445128891213e2bfc5418a3b1586193c31c8b270ab60e7c5388b1e9cff052c0a6819f03e5156e191842108f6214450e892f07ee28944488a1f1236363480182ad0ab529c608b90630c662cbc5968521131909b60988b3507ce09b435b86bd0d822ca459386a10c6219c430b81cd018645a4075817884db18040988105166a21a4591847b150628ec1918851143e2874512891b1122427c57f826d165239fc5388b1e9cff0c8c210847b125e0fe40b0815907ee0e7c6f88d8d06a60b8410082ad1e5129c656283d51d0e29ec5978b2d164e1c142c4c5f512dd09b65128891213e2bfc191842108f6287449783f902a2180432786a1206a19d433886170c260e7c27f85d501c237f458f9179132104c6082813104da2e8c2c4886e934b0f54419458994de2adc19189a517821af42f7867b20a2287c50e8a230c8e23844a888930b1a196c32f816102be16245eb49a5934a287c6f48a710d6e1b045d9862f0a4214dc5ef89f517ad29c650e8a1f0c8e2c641ee832314e2372c5ef903d16ce2f5c4c687050a4225bc2f68c111765372e1ee8e8694e337a41f3847309162d9c5388bdf1a16045c5eb839904823562538caf914e233e4685c639176526966e586b70d822ecc3238b19134a2d9c3178c2b0fba14dc5ef4abd8eea35322e4d0a5068204641ca426d864621a413685c908f610841d98313099e252c4a48947123624bc67183531b1a412c1fc8851109e34c40c2822303761af43f287d7153e2b7c8508c188b930c8c5c08b8514962a4c35e85ef0cf6172450f8a1d144623844a888930c8e163432d865f02c2057c2c48b888b931af41f3884d1f4a191c3ee8e7f160d0c1e1ea8e8684db17241838a25112240e450f8ded06462e04583826d0d6e1b045c190590c623edc5aa80f707420de2136ca23112628844f28a1f1bd2246c3a28921143a0c8c76a8d0b073a2af41ce8a93149609b474385e517162e246ac8705131a09144b785ed0be2439478bc95f0a51342e50f8ded1f56287c48d904b144227946f48ded0e8a24841918d0b16aa40f41bc8b8b01ee32ec78b4fab960e1f745c58775206620cc12083d51fee2d5276acb0715262b4c525832307ce11cc247848d1f6e0f5476a8fab04da179460c88330eea2e245c58d590e0a0914872896e84db20cc3af8775103a2e245c5826d1ab13eae5838ad5149a1f745c58cf91e2f18e45c14ed59f6e12342478a9315a6292c191904b215234043f18d0b960e0f545498ad3149620cc3af877517122e2c1178705213a)) (q (ReplayFast.packedGroup 6 0x9b44284131820a020406a8bcd1656122c5ae813117320ac435b8283161e1814508856122a6246c5d48aa314b62b8c5cc913f085a0c8c2ad45618d6e1582302c6b709162d742168ae314b62a8c72d88390d2e1a643df902b0ac341643688ba8856302045cc810501aa2f342168b2b15c6296c5518323056209545088a0b19c621346df87d30fc61f745e4913f178e1c642b08abd175115865cc8a5b1546156e2f688e1178a08bc87c90e884ab10b412a42b1885a245c6798ce3142e213472d88390fc61a5c34c87bf205504c6082808101aa21bc2458b5d07a62f342168b2b064604c41588e5b1422248448d8f3d178a08bc3db90951c360d5a214c7bd10290ac6425842d064619e479e86170196088c41c8edf1422246c1a9826f06ad0a0e1dc82719c8e2f12098c10501020354437848b16ba0f4c5e6842d026209b650e8d0d04ab20e4111c7b7178904c642687dd1d0e2f1a06acb2b15c62a8c19183e710d22e1c23d842107663b1c4a58949128e246c4978ce3209636341fc83f710a234c4427822303760b9460c87d721990206082813101aa0204592868f1cb6282c67182551aaa213c59387d30fae1f745988b2f0e322af212ac48b163e095435b86c1164e41643238afe84ab21346df87d30fba2cc45978719157a082631c8b26810303540988209224e2a0c51d8ac3064602044288d551a62213c35b86c5164e1f943eb87dd0c5e18c44558b31165e14f407b88f50e3220ac062899103ee0cfc12a8b1f06fe227412bcd0d1245020651d8ac3085a0c8c50f8a1d123634344978e5b1e6a20e41fc83f7056219e434987a90f6e227c44288a311d6234c485808102ca0034057823506ad0206040828d0c2e07ec8854209820a0354098842d091611ec58f8b2307a6095c57f910d0411095e06a810508f62c8c2458b1f07a604c409482570d6e1af43608b291d622c9a12bc47b1646122c58f83d3085a08261048e5b1416338c42687dd1d0e2cba104c48b163e11cc41a83e70cf219fc5948209143a343441c87b71659082651e884d1b7e1f4c3ee8b31165e1c644158341067e1c4c69740d5826204141368209224e10b419180d504ae1adc36286c30d8209c43478e5b1422282c6868ded19c6213c214828315b63b541d090e0885300fc0208a7f15360dfc82c8a8a85070c8c505892d07ee0b941fc8a111236265404188a11832242c469877d0be643940b2822321e909c606a82570d821adc8938b9722060e848518cd284af10b44288a1d1a1a242206ad127085a0c8c138885101aa1a3c12b8d611cb503561dc8429064603548938a4f152e443a138c3b908520c8c06a842d143e287448d8d0d125e265465b904b1cb620e41fc83f704461a4c3d488a321f6242c88c4209906a08244374257877235ba104c48b04ae1adc36082830ab6440c76a8f6b064610b472d8a111236282c4968a1313aa2794425880f04e208243df830f0de6206a104c3231cb6282c496842d091e0364361913f119e1af4069816507fa284448d8995142627542b082090c0a2382138c35704e209bc379881c901f0c8c21689950d7a32dc1a9904b2152088c06985608ab71a3c8814283885a0c8c1dc842905062a5c34780d71cb612366b083528853191c56b428386460ee406a86bd085a0a0c72d8a111426282c48d89d5125a265465b83532096156a141c3230772035442586c30d261a3c3778a4f1e51095e245842d115242d45078a0b142a338c449884d17de095c33f90351416338c42683231422246c4ca8a15112624cc496847b091a123c41682830bde1634470865b1a021f8c27d877b00be400489f4283909a246c23d848d091e0c8c6df87e31325095e5078a0b19c6213481a8a0f142a224c5f78a0b19c621344968a111af2246c3a2847b091a122c247842d06462a8402d822b085233e44d680d30fc644fc45581e9119e226447a870102ca013c1fe87dd061e203c141825704ed26b6246848b091e11cc1f38ad914a22d5c58489ad172d33e6246848b091e11cc1f3868f1e462b645288b57161226b63f187dd227e221c5ce88bd12c633e406e8b950bf226b2550ca0f142a224c5f78a0b19c62134191842d1422246c4ca892d12422a846898f8300ba03641ab8223045e3eac3f1913e9f57260c4aa90e511c241e43074f83909a0c8c216891b132a11ec246848f1a031f8c6804d13909a0c8c4ca847b091a123c6df87e3227e2284482895511be426c02e90330e02203c4058b9b045e3b6a550c69515412fbe56b868f1f552a8634987e32055283e21689099cb620e434787b7173522a62168323077222a4508891b15420d4c06b8b9a91530c8c1dc80d5091a10b472d88390d261a3c33f8a4f15ae2a5c3d487bf2056228c3f1890b109a287c50e891b125e32dc88f8fc284db04c441a826d10dd19361d983a122a109b60828131085a20d4191826d0d6e1af43268ff9121222a4586883320b23e0c5ad80cb09160e848af835292131af456f8a9f14ae1b0c362832307720354887848b1096283c89f8b5b1422284c1e9891b13ca3cf45f7904b0f7a0c22326c6c10d8a1af421683231212193483083a12222428c5088a0b123637b4496835306f20fe405781071a264492830c6c10d861b1435e86b7085a0c8c76a8f6b0dda396c5088a0b123624b467183f907ee213c3f287d70106) (ReplayFast.packedGroup 6 0x1f5c39490ad9db2334e69189e092f71c1c6698d6083c710ec0f184d68b2720e441b843b0872164c4bd50a99242246c39590a390460d42850c8531c9a3b6284dc3cf079a3d7a849c4b1082942162c58512a107334c394507395ca007400d89e6a0d31c2c19288e0988708a46214eab8972048a38bc43d0f8620e2377c70b064a25ba311c7b70e0a1d843ee8717109e21340e090690c461cec6928eab138a37a401885971a4634344f18caf107232dc40a81930572226c6a386ef1546229a311c7dd0e2e21343b087050f6e170c83989e313c224846868729106e13c4841895f0c4614a2841c59712aa18242895079879e0e4a839c7dd0e2e21342e18043109e41a40e087610e0a1edc65b8815114e221c4ba896320e61ca46348a13106e164c37785e8a0e7170c27885910a521b042f447178fba1d8438287b7143e287451089211bd234344f28caf0e5235946ac8717106e20e465b8817057207e42cb82db03263144451891111da0c546138232a0e319e430950698fba1d843db82e705ba3564833c9c3102d41861eb88b0a0a31b7c3fe8860a097073409050358e361c744d8503386f20b9c1bd5001819a0c9c1a94ca79fba329a627c70d189d3f264148fc89f871dc44174fab803a007c02348c38776230a7c1c50b0c253dae2f7865e9ec302f40784c8199020d4a79ec1fb055a0a32794c63b16493b563db88149d8f282c499865a922b245450b4eb182c2056406e4e418616133a704c5ed164936363b78d609adf403c42746fb87661bea6b0c22f1c81344e4268dbf0fba2f6a680cd9119f3042c6df4cd398d2235a65bc0a1013e2072626d0cb045e2b9a5f7c9210e552a8644a804e94f71c344b7497b8bd201844bd46838cca196c0b081590d063112507cc4d113526ce28887b9212926b63d387288df711ec37d903f10a1268e1dd83b3171d1bee210904e82b71bec2684155877e44ea099c26b099d03fe09980ff106a09545a88b4510de056c35b86c102aa2d024c9c695086220ea0aac62f0c62148429b85330a5e2d243ee815508e6122c59c83d3023e047489989a712130cfc8b5415b81fe20d4437825502662d445a2815b1639233e21785c98f7e20e20adc15b10a2287c51089211bda37a44f285c91212264c59c88cf06523a1c1ce83dd06f22c0407b80fb19762d024c9c90902b6214450f8ded0b9228844f28de912420f4c74388cf96922d1c38bcd590f6e382465745c98fa61f5c3ee8b4b16921c643ba875704823a1c1ce83d32261056e5638a87147e11cc247848b16720f4c484815b109a28745108d0d13ca40f47b186951ec20c220adcac914821f4c3eb87dd16962d2438c87750eae1d5412e825f0a6214d42e48048826704cc07fc25516a22d145a7871710d22cf423d80ff0d6e1b045a0862f0a4214dc5a487dd02ab213c50f8de913ea2d1a07fcb1d167a2d144678b3d074e2ce41ce8b4508f60c4c4288a25112222a45808a2113ca28744978a1f1bd224845118ac7150e28fc7438f3d16922d1c3ee877d131a1c1484e8d591db2207413582490f76179489084f101fe2cfc0aa81e109a6109444d907510ee0cc447041558bca09247f09053084a055419883f881ff2cf45638a87159228fc5a2860114f6144c5a08953114e21dc0f0815b01fe22ca467c47b10a228944488b1d062613540f084cf084610944548a2113ca287c3a288cf1325265631c8b4093270c4c5638a87147e242440e85e71fc2314444b804f04f6091c1248aa51d0e2d22484c76f168d233e5638a87147e2c743f287e3183241045a38c510ede1ee440f48a9877e079c26a471784aa2d3c5a28b4d0e2e22763228b3e901f092c7fb477d8e22091439e471784aa2d3458e8b470ee20f9c44e8717105e0e74407471784aa2d3458e8b470ee222745a28b5107ce27e467188a916021df435b86bd0d822d0c5a08c250e2e2d2483d8b388efb2c045a883e71f3e2ce41e8877c915309543028b4c913b09545a88b45163a2cf47ff847b20d220bc35b86bd0d8227e45a18b4118761a84338813121d645a2407cffd078a2c043becf5b2192416408b84a50946450431946058c962d1212ac081166e0954216860517d61df41ce8bd90f6e20e450889211bee3a1c5f0477d966e391c5ec473791261c02302c3bb134509560408bcf17da095459b886917260c4c1d9842115f629cc5ec822f15021dbc48e8d4313ca346c4a4827d1452135c0f286ff103e013c3dc87bb1132227a2b0c1e701b9156e44889b284ab02045e78beb04aa19145d2426d8bce166440a425581022fb459b8beb07760c8c3b9882f13f6095435b8bd9045e09b435085611ff109560408beb166e0eec3b9882f13f6350c6918bed0c022aec53983230c0a2f6411788c306aa10ac065855b1786095482d81610e121c2c81447138196186a136c3bb0ee620bc4fd8d43064608bc1aa80cb1a4609b234cc0ad020d181604080d517d51586612905b0e0a2f822adc6a104db367439b42559a8608bc1aa80cb0262419c5e141318d42185a082c0eb0c2d03563258bce8103020408280d5179a2cac098842d15c6296c551832304da1adc138839d07720e845878b5d0ac2416479e8ba90da609545088a0b1242246c4968ce307f20fdc42787e50fae30645e28905045e1edc82890e90e550ac61e988328507246c1a9426d885a))) (q (q (ReplayFast.packedGroup 6 0x3a5452a802922b628e401c811500d200d40198147222e18c201cc019002e005474a8029149a291401c8a75090201a40f9915b14720c841cf80350066051c07b8379124637b450f8851109e1adc6918a75148a0c840368019002e0054415862f13221c0c290896f0fae26c438c8a61133208bc3b2907f196900e6036915b147200a403481f300d620ac01c80350066051c30c80f70c5a294400a8019002e01ac36b916f0e061b7c04b80691fae29141908029149a01b4881897f0966468420e8a690e460be417a91410eb5440e190839f08ea440a89cc29f083901ae0359181227146a62e1873aa273218c536406b805201a40f9834900d6006400b801513d611c489c915b147200d4019814701ee00a45268437148a0c841cf8019002e00544c883791bda252c827513980522934522806d00d6006400b801508e611d44bf8415227221828d3c9491a1a35da80dc8270496406a8d2c2f50f39468e17f84c2a3430a7c259841ca33b10dc2408321073e287c512891b1bda22441a88377233709a48c1c437099d4546152841aa29f0c841cf847f02060de2853c435214d360e1cf84751b0544e617c80970ff20a92524c7d7109d28ae0e381268053006400b8015005229b4524802914da460c5158a7494ab295431c8a5c945728ac5304a338eea453a515d1390c46454212ac48d107100a612a806d006a00dc0148a41088e0da2305c2610eb900a612a8a45230629d400c8017002a264453083e70c1600a449a822f0ee20e9419084c7105e27ec5008d231a86346c1aa8351031e110c02f82b5057a09f465990950e1225f64a98895009e035c2894029802a005c00c89eb045e1dc41d28321146628ac014882f13f627e46a1895119c630ec1aa8351037e467465988210e161c2443b80af01a602b44f8903323362974453897d0d7a21342e08664a33b063c2638a3300520af4221893b0f72228a0dfc49306f206fc428460b8c1646728cfc0af02c546761d289fc8c170e9411783210ee220bc4fd8d430c160d522e4c43d0b9103e624980f906f145668ac8a5ca33700e401a86a10c35466635e88510cbe11cc0a88416a32f110c49cc885127146068b88dd9802e005400c8e94949321a44f546978d2e20da305c019002e005433c860b1bb109568c18a490032005c00a8a5d230209544d3518180da00d400c8017002a00dc8c0836713b60f5c8cac64b1339136626c8368a32717048c8c4f30ad5460e00a8017003221944f58a4510ce276c8c18a5d22b227f4530518f9d460dea8c6cc3b06f511064428939088125ee3b7897aa30301b401a80372301462e7b389daa31323644fc516f8032005c00a85ef0bda45ba690c24b075e34845545187889a10528c2c45d06d1460e036839d074a3e64520518187b20d9a8bfc447082945f63ea870d1be50bce1798318a2f711cc35b8860a00711e48014d678fc6359a896d12d09a145de26a818b099d45d63f186c3109945c63228a5ca2df009c36b897ca2db034c1a9406d80da29728b5c23108660d428b3c9ed08f60cf44bf4f2f89223cbc427406d8032005c00a806ca2bf0a7c3ce51598032005c00a86790d1e37666ec89f080db01b44ed86451d2b3a544f8512d83b603dc01a8033025a051c51c4db989020dda659c771045e2ad66dc882e947b075c0e8841880db006400b8015147a27bc8ac8cb314820cdc5248015002e00648af8ab5147a27bc22e89eb083e3a545288a5d0d1e20ec505892d19c601b403486b5066a29147cf8ed70d6e1af40a8867112f928f652e912d147941d683a916391ce08ca896ccb314820cd4522915f156a0cdc034806b098e11b44318a75149211d420f912d1d2a294430f831f146628ac1d38313099e252c4a489471bda24bc671837907f230ac6988f2d016a191c809515f9d2a29446598a410032005c00a83db133a191c52e4cb3a25a006400b8015196627ac434915b1472457c4189138a2bf01a401a8033029e052c08a81f2a2bb1c243858876a2b7297474a864714a14556189827499670c7c00c8017002a32cc8aa877514c226444cc86230f6e29d44fb8437226145664338a74a2ab0e748969155147243fc52283a1147943fe01a803321fd45561dc8a3c99670424530912d1d2a294418f80390066006400b80150aa620cc290853713321c148aa80d714720f741ea8991149a29141178765086e092c6598350a2ab1c1474a8a51063e006400b8015132208bc3b28355196a246c4f68a11067a292472d868f14b9454e1898a58a2a31dd4532514f8c4626628a2c22f0ede0c4c854894b099d450e0a7814b038e07ca8a0c019002e00543af8a6112f62642896ca551d2a44b452e5139807200cc0368cd98aa633642ab513190ce27ba896c63914a144ae288850f188944a646c8a0aa24f07cc0e291170ce1447e2ea8674a237073c25d5119866e25fa88bc1cb03e544463608fa49bb708c46ed510f87b644360768364a21714942938c1ca20f118c2328074a2070de487dcea3104d43e60b78674a1eb13f42a050eb882e0b1420e449786421d843828df713ee092c4db8437196230ec39e837b06ee06f424b50dd884e407a867c81519be20ba866c2e104020a2a864ce4508360bdc79b50c386261dcc40e50c1886e0ecc11790a8a17f1c0c7c1cf830e5142d641580c10686012a858c76f0e0e) (ReplayFast.packedGroup 6 0x1b0457251f181da185a8f7c72d10460d528f6c55521ea155a8f5c42716a547a62298efea3cf1e9c3bf5161872e29841ca4a5988ea0ca452c916107ed479615087a0a3c70cdc1b191e1889e114403a49dd910e27728efc343068a27b28eec4b30ff621828edc3db00a147664878a22a3af1c648eacb5f0c462d828e9c5b1035201d2835c5fb20d5474619b910ca39f248448d90a30e5947362988758a3972b3400e801b003e27b2376d1cb0dda20ea8e5ca1711221bd426851c986720cec8d841b5909e34c40da82df18313a5e5c88b7d1d2e2d9a8e3c031005e1cc28e2c033065621f28e1cc0b190636428e0c0e701de05ea88fd11f0ce146fe560801d003e006c4ce51bd86420e7c1bb51b7834a03c28b3c7d516954466407837706f2092c07d8b12a20f2c745a48b39167a407c59d480f975a203c5b74ca78622314a00ac015194d42d600a91069f5700547d550a5802a42d27f5c01521491f3600a87cc811b00540464f95802a3e521c2c0150709022e00a808a808f00540234d2f802a34ba047c015011d012600a8048809700540254ab1802a2ac27e2c0151fd53b0600a8ec09d6700547594461802a1182495c0151255324600a8c9080eb005403a4c5b802a316a619c0151865317e00a8c5e9f3306a40ce8418892f0e8424b4f199a1a25bc41b8f3509ea1a4c3478f189c4700544cb91b71c461e9402580450c2e184c2d79167237a15547cc80151f8a009c414808b008e01144348863106227bc0f989b513ce26440a691ad0d82428488c80f0a2cf005471191b70c2616bc2858fc5004e185c4cb87a50096011407580ef133a269c8de8555237e2704448864313b621a443189ef136a279c4c8831322ce22a28dfc75f212a26428dec015011e17aa8ddc6c9109946de4208e239f3246c47118026a36300547e24e23802a46c4355808b0d5221a40f989e7011e17ac35080470096011471181470c8226728d8c8472362218c00a89b512e6185c30981a506ba147403a89a708aa02044bf51b1908e46dc4f791b113b546e62d08580a363005441480490096185c1ae91b9134e350c1db89fb181e46c441751b9883e0c7c065835d134e0edc1a951b7802a117426d84e5089a34ba8dac19b02f1459e24091669f333e644ed4ee98f6e32ba4a2c01510ca21a44ed89e708ba022c0478945108e3ba437489db20db0054023804b20d9388e0d38e230d5d46ce16182a2a35b00548d651b18ebe1d644cc506d8c6e3d9a4a2c865136a21a44ed918112893ba6350864513e125164a289969d8706740bd4c43874a0c84761882e928b26c43eb87a5007625c44a287070eda1f2c7748dbf109e0704621882f219e27ec5008d471a4627444f2872b0e521dfc64d881703f6164427982e3110e020c60c88ab12da242c43c856b19460cc48364c43802a26c43eb884f08e60124023839d073227b42458481074a25fc4f789a7066e11346214ee9802a1db40258045143e288449089e50e523ba440a51af862622a44ce51ad8fa61f745588998a35708ec1b45181802a25cc61987c70f92460400a846500960114047823b06d203bc28f91a58bd6153a8c0d18106b6005442089e71f8a185c013863913e1460600a87c912e630cc23289e71f0a03a4077899d22e3191c4f84f99802a3f147b34dd98e321d72625c4df1a51310e00a808d1e6e312c42746d38da6121442a4a65886e20fa503c5110a1e310a014ccaf140e00a252ec249218e1cf251cc22d005308946224019802a0124023831f06420c8c4f6888912fd005e114832506a9005600c8017002a37645328dd914ba00a400c8017002a191c31c8a39004e0f547cc515f8e321fdc8af516f86263b647398a290b7a17a28adc1cd024545663b790c0a28310cc1188358927f24fc24c41c382be11e40e1430d861a08b413a51359062155a896c421064627da881c11f07351b463688a2ea1ff098c17e91a4a0ff1f9c42750498bc215427ebc6c910a13e6687f80289d2b19bc65ac5dd0f3529d63fc86db10c106d60d981b510a129b61e881171a4d29968b889da94c30bec1314a5585fa098a528c313086e3b7a522c83107252906267883900db34344a4403784820e6a01ac2e705b6133a019c32d0be625ba014c015002e00640198a41148a2944194897f006a27ac8ac8028806b01b401a8037149b114c1b4402994ba005400c801714aa00cc5208029149a01b401a803714ea284450b8d3d11222984536836706d20f6c20f8a6494eb00cc520806d006a00dc41d841f06d129460198a4100522934522806d006a006400b8015006e294423a897f06d2107c22989eb22b220ec0198a41002a006400b8029149a01b401a803706d2297420f836714aa284450b8d3d1122298453683db14cb2644822899c94a3294452ac033148201b41ce8f9894a300cc5208029149a01b401a8019002e005401b8a511bda3a8c4a58a0514c22952528c019002e0054528894b1a7a29944ed8a618032005c00a8991105e1dc45304a65948a0ddc1bc80f70066290403680350032005c00a803706ce0f6c4c8899d049603ec5328cbb004d29a6342883a94ab29b41b3836914ba0f6c20f9135133929465228379006629040148a4d00da00d401b8369083e44b2456c4332091025e259841480d710cc1a880698566133a01cc0d3115900ce00a8019002e)) (q (ReplayFast.packedGroup 6 0x27743f84dfb810e02140448335067a44cc5408ad09b1f363c1294de58c962bd26f1cae5135e2bd46fd8add8c822b723d5ce3115ea2b947128e5f13f6350c0448087010a395c8998e3115ea1eac56a8ae5014a028c322863f11162b6456e8de51bc62b341908ac5045e42441aa4e5f8112021c0428e57226638c457a8ae51cbe191441792298c7e2b646f18adc9cbf38c49104e579c622bd43d58ad51cae2b6457280a50146192c72f4e579c62395c57a5225804603c2718c7ab15aa38c49128aeca44f37ac42a4e318f562b545728dfb1d0e2b741ee8e30a44b188c4348af8a4471a3c41b4af18eea1d523d5c7ab10922bc490e522195ea1dc4562521f8e0a1cf290ec0291055484619a90789b9f2b94417863f1b9d3d363d787071b321cac20f822106c53a6e106823a9d1f0f047e14de1879e3a1a578c33d066a03fc56847ab959a2b141d38af118ea2bb43d58af51f8627e467192109ac31eec44d4c7589021c143b2824b1d921cf23d5caf1159a120457287ab128e338c42a86c11bf62b723d5cac506262bc43d58e0b159a0e9c24084cf083e211c3d28f4c95e32b143ee8aed0ede1eac5728acd158a0e9c5788a1f1a7a3f0c57a8a25112228844f28e0b090229e451883130fca3584454917709aa133c7398ac103c24104219920b15912bc63d58e0b159a021c0428ae5005202249098ae118ea1c1c6bd8af10d6e19bc338857f1d3620aa63ac7dd15da2b343d587d31c163a3c3eb8af11bc21eac70580871092021426384c3005203fc568921d18ea1e7290ec029010e210c8fb921b8eea1d5a747caf5159a2b141d387710f56382c043808501123784899822f19660fb46214de1810a021c0448ae524263a3c57047ab95f21edc5628acd09021eac57889738fae3d323d5c085010e02245728acd15f24854570921b158a0e9c24080290ede222c7a687d31bc21e742bf8973243a1eac6bd521d862628745108a251a1a279444888371ce61bf426a4f4d9e9a3b6290dc06500ce1f42747cd7b0d6e3a3a90cc24b138d485e209882aa42b19fc1b7921292e70214031897300420a840bc4973810e01944b981770545484e35e8d7aa4230f1c56646538ca61dfa907c32106a54836404879ca4170f6c743520787560df2653c30b194d480e3df8311102d47ee65e84c29de31f94248884e9d1f00a4338882b066e3a3a74dc0c71d1e0d0c4b94e91884e20e2735c5bb0b8e2052731c221195d39662bf866e9cab0c4c26b4d9b88a6366a6e7c3ab1b9e0f0c74d8adc99270d9c05e8eb2805300a457a8c931cd538fe28285409ac31e944068847083e133a649cae90112021c0428d6115f2382c30b8e550a02324c390897301ce44cc381802915ea1c6457687630a16038456083bd105e27ec6918e630e59324e5788e550a1600a457a8ae90152028c71f8add19261554290853715da1d8c3ea87a71a49324e71f8add1ac22be470586171caa150c31980bd192600a43bb4e559ac22be470586129c7f2b940148e549ac3222c6b04dd382ee106a6b0c02915ea3584572863f0c8a192c56e8ad915823094317905915d22bb42908acd1c7e374c75a4e038f5e1caa6b0c02915ea358457e8e5915ba1adc8fd8af115ca3a446df8e030f5228745108d0d13ca3bc28fdc71915da358457e862315d147ce21b83529ac335840148af50c2639aa72bc64515c9358604380850112358436b8ae115ca19fc285802915ea1c0c7018ae9182f1edc60b4d618052395a60dc891208900a61c08087010a02240148ad90c2e032c5748c1b0e32324c7438af101ce0e7489991fb158a1dbc6b0822f1b01306e1c0802915b2184c2808ae90c2e032c2858703010e02140448aed0ec2480c390897301c2039c5609133240e2bf460d862315f247cc4348a1f15aa248448d83b51cc647ba903c86710c62b5457c87b70e5231a45098c28a4072ba45768761070200a456c86130a162bc43d387d5240e2bf4433886315aa2be47d48d2313c2480a903c7d515d21e9c1c08c1b0c4636fc57c8a2110d2279456a92039db22b12900c06d09a145be37486309b571a3c73640299b56019c300920915d20e0441480a9014601942ab854f0ebe20c43a385210a0a2b14576920715fa219c4318ad515f22b94347920b129227144f092031ce61f542f38af10e4225cc11d802918d2284c41f8a65240100a60558ac515d220a43818a79013228c439587291bee08942878ac910fa00a454289790876037c8b78ac0a41720a43818d231a1a1cac6fb883f04424802903cc1b240e31e451091f2a413140428f52078152028c2ab854f0e8e14844fa8aeca3e73a444264c1b810e021404480670d6e47cc56e8ae50c5e18c435e8c1b0a0a2b842c186710e42030c4b94dab95d218041c08087010a022403387b70f4e2be4578886910c61c64390871f15aa2b9457e8aed12e6147c7488dab13ea31e45108e7115a2213435b86bd18d62b82902c1770ce9480e38187690e7548066c98ac8a3ff0e844fb51fd92de248c63351fb80ca1c7438c8087054a222c649841f00ce47ec57c87cf108d47ee4148703083e021c0428089086e10b456a8ad1082a106c0bb84730942126c05f8ae115fa2b3419091fb143e23842f7861715b147ee42886bd15c947e62fa900f1fad47de78782608667220419951f5829e053405e8126a3e7) (q (ReplayFast.packedGroup 6 0x491a927cb3b06522ce2926c5a30b0536861cf8da0a4972e2c5c38b8917022e0c382868f0f6e49262f69247a25220da922cb7516422ddc5678b53151e125a921cb75045e2c827bacf75163d49061cf83b3163d48fe59e8b3b084e441a91ec6770cde06740bc523b80de1ad291cc7b716e948de3238b00a46b035c1c05233818605e2918cb3d16722c0459d922f875211d489b522d8052006c7d5522ba4422e7290ec705243948a63828cd4a4432f1c3238b12a2cf459c5a4521d8ec21cea791cf2317321a145db51e7853610528f2c5cb0cee19bc0ce85a90d69172e2e5859f0bd5471623586770cde06742d686b4a367045431850f3a1e638a28c7c647163145f60d28470a2b7107410a8262a28b00a400e801f003627aa896c5530aaa169c28f51118f4a1e6c7be510b97562e0c59384370f6e0ecc4fb50e385fa2b52858c11f0c61424e3238b02a10b191c5854ad580522b5282fc0290dc23fbc00e801b23960124023839aa0a73c8c41b44978f6e125a825c76922f940d63d390b09f53131c8884081869202027b6c7791f5128661d18a189bb71ecc6ed480386823db2400c029033201d2358c801012a200a356c6ad00e21ac2341c5ef0d05402e41191c49fd70ecc8a24fe1909203fa7e7c7b71dbd28e60178a38940f00bc5034d218ed634827e5c04322153dc61a480fe810321240404f658082414a659c3bb196507a604e81e89e7314047b24ef590523dc2774ca6320bd3a0638391e69c3b0ecc89648ad876622b24d9c76f136519361dc864c9c1713e48054dfb8bba3f2a6d7c70d1b5d379638e8fce9b9f1c848f24dc58fe637626dbc4f32109357e19e90929a970bd48714cf7841e46ca649c0c3209531c638c90348b9b154c2e68556988300a400e801b003e266257ec3b31c8d2be6014801d0036007c4f7491992322ba257ac0c322b5223620b839b039a22340914ae98052006c00f801d15612b9607080c895b300a46a54ad5803a3faa568cd0b174500a60148ae8959b0f2c25383929593122c7fb4ac5886e2b061cf8e1c94f30d0c4154a318d8236fa49cc33d09620e4a3f8c335022e0f341cb47ab804203c2237c3351d66324c0109160870310b412a414581ae0e8c1a940a9884e454a052c6c3145d028e2168838811312048de4067842e0982032c24119ed018e8c789cc80534874014838100ca019c1ae80630f4a211c3db8af880c7018c0328ac5066e2b4456687ab15fa00a4431886715f22b54043c4271d2201b48a940858a063f22033c0a9158200a403283db014a028c0a740658f562bf4014886300521eac57e8af910ce2b543db8089010e02148998063159a0c7c1cf8437158a08bc6af835080c700a43d58afd010e02140448867066a2b548998ac51bf6246c50880290f562bf44318c2915f100a603380a915820294051814f0f562bf4031886515aa2bd40448087010a36dc89983b700ca2b349108dcf13f6350c01480cb10560c7c19e8dc506a5019603387ab15fa018c4328ad500ca0514239847515a211bc564845323d20cdc1b185bd841e08ea237c7ab15fa018c4328ad5158a2bd41d580672442373c4fd8d4301522b0405280a3064208bc6384145958a1eac57e806310ca2b5457a83ab00ce48846e789f9187627ec6a180a9158202940518087010a02246db9133064208bc1bc814506a90266229884680cf2bd491087ab15fa018c4328ad51b9e27e461d89fb1a86382c1ce806715a211bc566832908ea0ddc5628acd073a28144488a0113ca2b545728a79013228c48a98313048e107c21184251b0e211c7f08e8088df02a45608087010a02241e6913315022b12033c39d15ea48843d58afd00c6219456a8dcf1402346c0548ac115ca021c042808900ce2b341e6833d096244cc562822f062609d4120839b022e3102033c3e7073a2bd491087ab15fa018c4328ad51b9e28144488a011a36279470580a915ca29e404c806500ce11bc5648453158a211c18987a50f9e207c40b87790b7a179c6c389390fe2229c1258895009e09ea49cc7ab15fa018c4328ad5062628144488a011a3620d49108099146211f412384cf22ee0c34445c939088911be03187ab15fa21941b6834907c1029e820881e80c7488457a80a915822b94043808501122be43db88731b6e44cc031839d07a22b14566822f064211bc4fd888b1a46350c4fe909506aa1a3c28580cb0c2a2b62031c87315f21edc3d58afd014e029403184a109da107c79c846f8112021c0428db722662bd45728c0b0c8a48a2031c089010e02146db913310e62be43db8af50f562bf405380a500ca018c568846f085a13b441c84a714222b3469e8ef49b6f2bd40548db71581378e150879c9b6f2b94322888b23e22b626d4c0ed06d1365621b90c1142220e2576cc69140220ba50dc4751b5102a63d58afd15ca02a44318de4815302a46348a130f562bf45728087010a022457c864b15ea219c56a87b7143630a48994a1b90ce2b540148a1b10552b7642d879c94372b940f38337066a2b445668427075211d49008838935f109c50d40a995ca378c5768761135e2be43db8ee90e0a1ca456e850b005202a4051854f0a5e2b141178d95159126be3d58afd135e36da848c021041a3aca72fc0250a3d395e190837a9c63254432d4e258d1e305a4eec70b03f21caa3f8ca790132) (ReplayFast.packedGroup 6 0x4c3c1b4537d80ea4c04984537b8b46373a9bcc5ad26014dde31f8b58a6eb1fcc430537390520d9a9b8c7190fe635329b7c115245925064a08498a4c3498426a502582b24092827c3c1209d4db62358550a6cf1b849b3536b984a32ec37086df24594da608880c8a6cf1b7c56a535186820cfc71153299b1a1e9c856531583a20cf420e8d45058a0a927d5c7530dc21b7c42e88591e9e417c4148ae89e9f1b8436f8f4f04be3eac414833f26a61d727d5c25f07364d3c3168de49e9f0d0400d825f25111d4e7a7802126761d4c25b84b926591d4e99d834110c21d4c9444f4f9e9e21849a88ed126a618da7a7c4b70972216c7a7932d1f56023c38d931507221d727d5cfab26514d9621680a326c724541fc5361867e022a9afc43509ad4d762808612a6b710b47925359896e12e400f53578c322a340784f37843a3cda98ac01f0a724c52966c7fd25994d5625c811307314d4e29e804aa6a3047c98c534fa2060e6c9449319269b4c8c9a28046a20712e4881534b886e13429a4d0e30eb14d1e82d89faa68b14f43ae53438936105a9a0cc250b9e3da299fc01b003e26d299ec5dd03ae0bfc00e533b823a18da99cc4a515b20cd41e584a3245a0e5a99bd3230eb94cd63fb87f524594cce475889ea6631b8408f87530c6d4cbe1898edea65b14f429f801b00953d3e12e871d003a1ff47a7532b803e006c00e8026a6534b2c57487470c6d4bde213913725ee2522993d22d096e438c43053258ff22182991c71d0e36011a759ceb3264303cc037823aa63f3434785531d85920c6298dc25f096e0e4a98cc7fd0ffe48b298bc50b182d4c567f78636a62714cc31a531189622182987c33b067226d2986c2ef06314c2e1e88d26a61303a41b253078c8a2f12982c6850cc54c0e04a809300ea05ec2be831b0f960b52980c45b08b201d28a5c6170c2606942d78074856f19c4337816f0aee01d20dac4371296284450f918309a2309c6bb82b7036a06348a552ff899e35241a852fd87aa014297dc45519554be625b92829c1f361c8204da58fce383c6d252f79a1a336a97ac31311514bce54087051a314bc64348bb2a5df01442a752ed853a0072975c86501fd4ba64fd882ea5cf21945c151898e1a4622972c41b039e05ea225c44b089201d2971c84725c3115c96fc45500e94b762b18c52a5b70d8c70a8368a5b3126c1c95271964e0f045c14069857201a222fc6130a3a185c40092d10a32269c075812902a22cec0bf923302f23ebc04980910cde37f43908c33052e211c3ce841f08be1f4c59e9271169a218c4048b511d0e39c45528a1d125e3b5a938c82d24e14b5e0bd8075039e115496ac29508294b4e1ce83671ff94b460708616a3a72f5c3b88b34805300a48e951db8052476a8f1c02923c542d601490b49f5700a47d547cd80521f3200ec0290039006e014801a803f00a400f4fef80523fba75cc0291d713b060148ec088c300a4230492b805224aa64fc029193d32460148c9080a300a40284c958052325203ac02900e9316e0148c5a986700a46194c5f8052317a220c2bd08813b0e20d8415039e3b0a61fc76b049630fc41752cf8ec608c465782bd06a14b3629a875aa59700a456a801b003e0074025875aa5931c143b18728a58f00a4351869f00e94b1607692c38346185a960c3b7181d4afe19183b723134624607401581da0052701c7071c0540061da9000a57b0b441b451158052007c88a4e6980521b6c36e8e68a57718b47e052b996ba092c5e351e18052478200ac029221a0d9c00a92b7859e4ad60d4846ca5670b4c168836aa56301b474852af81d20f5c7c252ad8d1e26ea955c71b0e3a2642954c7750a994a9e0148c330f394476014801f22394a9676e8814a547175c950c67719ba19bc94fc19d24654a76318929b817a0482798c4b3082a0be44304d4583ae3cc20dec3a104961d94382822f0e5a26dc4e08cb1187604bc679921f0e820ddc1bd8a5d04ea0d441aa85c5037a0ad4264818f114e351294cc8290eb23e2c94bc2fd04c1402e18988a916320f6c3b784cf083e45dc57b8ab714de1c14125929716fa0cdc8e883631746088413a88fb11f2348c6588c3b195e1cb43a083770f721eec278900b113d4a5e3828d87099e45dc7fb8423124e279463c87410e7a17143f090411832207c3dc8c50a52b21546f5921ea44f1f749138d58a5271a7c33a4ab58eda2ad2948c7a10f360be4151528f8f364a3c3cf4dd78756375a947c72105ee0a8a946c5d30a061602945c0250af60a92944c11d07354a1e1a28343134d4a160118122a5071ffc4305233839a48ca940c1d7039e19c293fc16f083518163028b00a4fb074c31843f187e2197a93dc707231149e62f28814a4ef12e425b9132a4eb19145a2527388720c4426752718c623d6a8cfc6630cb606ec8cf526f8236022a936c1d3019149ae245832906fd49a60b98ed10115499e71b8836a4cb496459f5263830a29da930c1e12081497e13f8780a4bb39c40028e90a4b7122c872c96f143a215a218ce371375065634789bb1426275464d8c99141624cc4f28a11124228543d78707182e1ec43958815102e143c0fd82ad0bca0b648208c19120a259c8728879194615ac0b080d10b1a10c437b8194a4b318e45a25257840e0a3292ac0051a65494e3f38c749f4f1c1c7d352518652)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x214450f8921274218ec5ea89ad17c551c65da863b17d551b637586332466066c42344d988d6137433a866f0d6e11cc285875f10ba51b425184d928df1dd4a25541b8bda25ea26cc6b70eee142c9d78f7d05f60bfc2a184d90eb9370605f941a89b3128c239850b0ebe1c0c414871b2412023403980bf0476370426c8a849b8337044288a1f124234f439493eb17a94cde31980c3266d51b6235866f10ba21ba9fec729210631a49fe8a131d2151ae5eb89ad17c951a67be8838a8cf2db45b994658c8e2c12a30cba30c8a2f32a2ecfad17d9514e9838b9aa85301c4039846c89bb1374940801d28a650a426e9281003a12cc9bf8405108e37f433786b706860f9c256849d08e6142ca2e8c8528be1d7ca305463971210dc5a35461a7ba51844289445143e24849f7546197b22d445b48b3717c22e4c7da8321074210dc4fb545f90623e1aa2ed42926fe101442384dd25020074259849d10d950a626e928128520072a08cb5516a62d8c58f8427282150a6a299428a8b70c4c5c45459894621baa2ad433094650faa14d42901225152a2bc3a523855156010861728364dfaa24cf7d28922f5aa29c721286d514614d821ea89f12cc25a801ca85350a426e84730a161d7c2358dcf0a8619bc0eb933d003a12cc2568de5288e513635b944ba79650fca228851143e24843948f7d28931e9c5f25447908e101433a543197b22f9c5f58707286151165968bd117a62d7ca21d07f1bd63a9aa20cbdb206a2e2aa1fcb3717da2f845f38b691f5a092c4db8cb1189d50f65cf8b5717022e6c5ce9253164950ee5938e8f170550e6428884f0fba4f52a1bc2ff05ee1e72a1ac6d717e150a6012851f08d650ac0389428a8672cdc5f68bd917c22dfc5f38b9306261f542138fcea8631adc39689b719c621449c0d38117494f8e9f18beaa85f26dc6348ce3140221444178beaa85b2174339542b83ae073c339542980423deaa13c4b9096e0072a12d419284703fc5bf8b750c462ddaa10cb6f0c7e2dcaa0fc33f280203bca0ec23900e9506e0cc8178a83303fc5be53f181fe2dea26ed3f109ba024c010911f02f2066430b5417a82e2f5a69dc3231a75505e6c88be4a82b1d7410b882aa8272cbc5bb8b8b1f9a2d22a08c3130faa1ea476f540f829605340cf80f4a81b29c45a6540b8e1a1cf2a04cbc716ee2e2c5a490651625501e5cf870d173950163868d20a5734ae45955403894e21caa00d30127ff0f2c1b153fd96de17b45b653fb8a8618ba9fccbed17ca36945ef53f797d24fce5e6864b16314fc626e80950126009401084730a161d7c28f846b00e201cc0bc93f309824fc43ba86730d6e1b542ee928f279621a49e78f7d278e214450f8a1d124234349fac729106e4ec69d88b9aa7e31374049846b0042009428f807102f24fc29f9c6db0ce54fc69d98672a7df4f2c9f6c72d1eda2d2c1178b30a7d73ff441753e997c62f547d38be8a7cf1c7453c53e587ae44329f1cbe317aa2f745f4907f02163db29f0d3e1109d44268848be2a7c32f4c3f38bd0a76b051c7af4dc19b822fb2981c645173937065f58b3717b23ed46598b5089bb0d0c9da9303223e10140b784110042370436a854b0a3a185c26e8074a7bf092c6d24dc186864ed4981911f080a05bc20880210cde15bc2e980750c5e152c30b84dd9b8213729eecbd7156e2bdc5ef8b3516ce2d3c0dec32103794f6e1259294a7af4f5c9eccbed17661b045e653d789c24f5431193b7a76e2eaa9eacbc70d822eb2270cafb15762cdc5ec8be116a2125c5b444dd812a024c16a831b09ba138424d8f5d23ea03c29e9c14f1dcd4f2681f92f4a787099c10f5303a76a4c0c012851f08d601c42d3854b0a861dd49e493c2a7a32f4c6d28bd0a79f2fb45d98be517ae2f343d38729279b042c51853cb9cba2f4c3868bd0a7931b541a18675080a370401088471dce025404993c909863e347ae83dd01ea052a9e4c49b10dd4f1e5da8bcf0c722e929e1cdcf0d62177a9dad11f082210149da85d30cda15bc0b780750c5e152c2eb83430eee1c747af93c3041a1d729e2cbb10d822f2a9e1c71d012a024c16a821f06361374270825d23e94efe3838cb2a76b4ed488f8405108e05bc2089303012a142c6e7866f0d6e1b542a5851d00ea4ebc1a187771efa1adc239875f1ebe4efc110912f10a2287c490873127832fd45ea512f979e44bc5f553bf8e3a008410f82d504ba0c6c26e84e11f1a05329dec8512777042c39453b9908e113443853b588d64ed29dbc6c117894ed633793b38daa2fc29d8c68f17894ebe5f68be917ca34045eb53ad97362e945cf8d0117414eae5e28bc923862f2a9d4cd8d16494e865d88bab1b222eba981c6db274212841a18021223e1044202816f0cde20ac2b7821326054e96235866e9dcf4e949d48ee716114ea631c93a78c7a2c3a9d2cba9210a2e529d1d2f5112227029d0d3a10ade4b8a9d0c673080a211a9cfcc27106e2e049cec68f170d4e6e22b8074a35b46b43ee87d718e226629ccc33722d14e5e60f8376a72b192c8df5393a28a4e463118996a4ff478493f538f83a6073420e538d85f6130a9c5c1cd0186049a9c4c76d0f4e1c1c841538797be1a145dd5385845e0ecc13c53838ec6487c670882ea70319145e7533f803a4cfa879c70d21e5293619b8a4ca6ff447c6fe8674a61f) (ReplayFast.packedGroup 6 0x13644d6802309fe50aa4d6c2732766136496386a10c221a8c285854b0a8618bc4d693e1235e1dd443384bb03e60c6c9f4945510561c8c6ea8219043a084c09182d5197a11a2a2ac33f0682023a8d7c62f0cf21d7c8d784a728621c0c9e587fd27c550c6a24838d17ea1ca46348a13106e45ce8b98bcca33b51248ce53e3a82a182a8d7d1af09754f869d98dfd003650aa9d9c093039e37f433b51af8972129c0f993e91ebd26b626c82730d421a8c04a8091095237f433b81791c221dd4439438d97aa305c5f4427389b216b4285846b0a8634d4904802315ba09cc33b81d710ba26b41c686eb012a21a4260438d8c6620ac1c68869097926b642e81d70d6e46bc00f84c50daa3a144d651af92561d7c35b93ad05fe0bec3ae93cb05e20bdc23991af097a118416a82212862214450f89210e5a4c1c5ea51af83ae0254375882b071a18ca139c4d90b5a152c9048d350a8611ac33c84730a161d7c8d794b303ae09cc00f93b30daa1dd49e7944923ad09ce35b867908e61d7c9f1877528aa4f2c9f0946b04e62f7a9f0d44927c15106597944117a14f8e17d82ff0d6e11cc3af875d0d6a069c0d193e315720e740a7886d09463f6aa59c4d928e711ac69a9447804650ae56e8676a7c311cc8ebd3cb106e2844505892119c6517439493e0a35f008c56e885d0ced46766918d0d106e51aa56ec19d039e05e226ed1e106d113668ce942b2502511c56e84d92952137428c808f0dd652a48d8519d90ba2b7226ccadd0d6e50aca2383e709b21374239850b05fe127425982f7095a50dc8af9473296620a40bb85770836107c8f0861701ca01d422a93dd09c2214450e8d0d10721edc8eb8b89168e46745964adda8564a04a2384d909ba396463582b70ce202344cb808f05321014423914515ba26d48d7879d0e32188c62051af8096011c31a808d011e52dca5c4add89ba1364a238c6b1cb2023404792810ce2101442391450096011c31a82b7053201bc02284730ebe12c425091cb13de2b74a5d89c118d2224450094bd13b620c44c8907303e647d48d754bd875620baa5dc75f0f6e42faa15d44709b21374235942b240a19bca3994b310be177400f89f1011e52dc88a864520e552de3ba8808a9671e7c2088674a8e70bfc609808c9ea73d4c00d5447a966137426c9473250252d4a5b801b288e447aa5bd4b309ba1364a399281296e1464a428f94a9733d9c88a54b789ba1364a39928110ba52d6a238670a967137426c94732502025417f8c13011a150c30b8dc1017a19c4319885d0dd552c65ea8beb17d2188c5ee547388d650aca5794730cde37ec2ee920900e64a3aa39c46b28e552be17f8ff5251d52b60a58ee6a88727b44da89b11322510c4cc507f9bd641faa55cc6b292619baa54c01b0baa48129adcb7b17c62fa49ad8b4ca94f4c0470bc33b1c2d52965f28b6717be3a9c59a536586464d92a4dcb7f29362fb2684c3d3066a3422a51c80715d152869fd8bf0a1db43b45a8549f8fba2ddaa4ed40107961684a488dc10ce5526e5f3935b16a1203e5ac880f164d52665e38bc916ba51d459554979ffe20baa4ac9f113ce18e40135477864610841fc53e9828e0e240a753bd81fe2dfa666cccd148d301604a84ba89b31374239850b0ebe4a04a3b937f02ee10142078847292619bc26c849d094230149f48f94980b1adc36a93bc89b31364a3b84dd26fe05dca49866f080a211c20792810a165254a4b8c050985525e33784730ebe12cc61786d7003e451457c89e71362265c38387af0e52270463488911426309c8998f671cd2443c8df92f5223952562589494a77b4cfc00f914513624ef44cb549590561404a1754939bfa13fc0475491866a0d9aa47d243167552365bc8b7516de2dec5b986c11a01522e1ce83cb01fe51e242bcbe516ce2d3c5d98bdf16321f9c50c8def10ad52265b483a516a14ef638387af2779521e1e58a84a90b1b5400f801b2361520e318862f245a047429c804aa903511c339547d8186048aa3ccb7916ea470c5bd547789b24dfc0e794479b82185a9d2c14f1ebd136623584d9288e4e92a37c67502ee50be8d88f94a74b50bc26c84dd08e651dca3c93a528fa1adc285875f28dd51f6a3c833d27d251f2a3fca1d10a151f63ba87231bcd28ce4f589b51466265aa3dc40f105551e6a3b846b285611cca3c850b0ebe4e9435b93b3003644548e58ab9075e4472a3cd47708d650ac239849b0a161d7c9d286b72766006c57c911515720f0488e547788d650ac2a1850b0ebe12c461791cb003e006c916914513e226c44cb8cdd0f5e4cac7d189b7196218ec88a8775223a3104a3ac24b189d50be26c846b09ba19d40bb840f180b4fa40464bfb97f62d941cf8b8e97f72fec602542d974a2f3c3228beaa7d314044154ab9a85e51744288a1f1a7a20bc9f444d988d650ac26e850b09b251d4a1684c5098251dc6e08ab90cde1adc36a84df271221a44d6c75f135a4eb29c4c335123d26b623989ad01fe20844118b7916ea4e245bd542d88d650ac6178ab9285951d6235942b0a161d7ca3a84c5098251dc6e08ab90cde1b549d983d30eea4f3ca118335150951de2358674a8eb11ac61794738cea2ae600f801b1572147aa38c0ff16d94f3e5eb8be50e0e4f3aa36d1b5108d1366048846b0cea1364337885d012a150ca3649ada8e2)) (q (ReplayFast.packedGroup 6 0x1b6c36e94b2a747006c0bc53938cde52d48ebc0931bf94546a2a833f0682276c046808b27d13d465f18e43973e19145e44ccf88ea2e2242fc9ad107626ec75744d9a4622d12262c7dd0fae2f6a1f0c3d906c909ce1398ccf10be4ecc28084ff07c213642d6850b0eea1d7c0128e43098a19e42398de71ea250fca2493cb23ae46744e294a49ea3379c434845509860bc4a62882a898b11cc495807502de06a433b84c52899390ea53947a999f390c26c85ad07c209cc1f3867908e6142c3af85430a3e1a8c30886a1258e152c2a4877505323d44a7388290e42333c2be86670cd618bc20d841f23c2454425784ad267e310400d9392a2a34f742708e3b2871333e3cf82ff296e1774667808e9ea311cc25984a1096a3d0c0f98f511882006c839922d228a2be488e8997028e1edc3828729274646fa721c4d90b5a0f8413983e70cf2142c3af85430a3e184435092c70eea5124a4291510962390c9ee8559106e534e9e58a11142624844ea872917a63ec45e85485866e137411c894ea2a34f2ca2483e708e6467450e9151095a5214a1c91d717d945468eb93dc9c8712cc250831b22a25314721882aa98b0cdca775151a9c620ac3918295289e0b5436d84050ced0bc617b82f105a91316256833d22a10f8613983e110be1464262485f8a0213fc3d094371826104433b81d710bd13162a483e10a0213f427f82732766531426286b117e221c424e801f0daa177a262c4b3003e1b6c26254c597e2534c317438d97aa2f8c383838ca94f12cc36d801ea8f751ec33b548d96be0e945a353af85321e829d5c64516550f861f08273294e126c26c94e9258e112424f849d0d4219e4239850b0ebe1ddca7993ab1e8a3d44a4653aba75e44bca1894c520863ff49f593ab13f61b0469193a0a98b0cdca6254f3984a32ec36a922ca767075c9d954f190560d141a191b0a16f42dc5d554a789b20f84a5394e8a9df0d0c11e54c190521c84a6054ed83a6075c31a5485895e18bc36a93a5803a52121f0c4d929d209cc25086a3096a07cc25892c70c2216b42a1854b29d64e9416782c307c20cdc1b2841b07ca4e2c0a353a5a9d613749d24f438db61fe47a153a5894212c41f0c3e1274953ae36b862e89bb0cdc26e54e99a6a1362a73d43705321e743d0857d10115386a708bf0a9cb1f5452854e3881a100416a54e18dae4feaa6fc6670f36177440454dd9a7e4bd2a6dd23f169d30fe1d78c3ea9b320ac7cb833b011550ae011857f2855535e5e78ba529ab191c58d54d383ae1b5456c801f05fe1d72a68ce5b299339b45a554c7834e06a41b454bf812652faa53c6a110d9522e7368b78a8e72dbc07d8b04a8030cd4a004c5d843e023248ac33506d1215e1e69490898b216c2ef427389b209cc26281d70cce52bc42b8c1310bf177400f485784e613642628667295e075c48a92c71ea21a8442b85ad0a161d7c42f86eb09823e547a285dd0f3e33dca53942490bf1a840eb867910be1b6c1c2801b228a1c0c60b8996922b16b469a9209004a37ec00f44c590ae09cc26c85430a961524a3986a30c221a849638519122a522c62e8775098a024c04881d3039e52dc855808b01920ceca1244c5897a4b1c26282ff2156531c1ee84e323e93176a6481d318b9532e3609266a9931314a1b87190eed522ea45886b0eea532417f94b709823d442be945507a6298433b9233072d53267a194590982451499c9422a91745e4a454f51852e00743908f50a98f53242625487866a521aa45c1d3039e022ca23c3410191245626c827328e6146496386a10c2215242a588570a8619e4285875f122a12ac25494c70eea522c3fc801d288d531ea6387f9003a5232a63cf432156523600d918a922b4b1c350948d298e1dd442d92c70d421a8c33c8473215620c4a6581d3039e022c0648a8910520c7c3ce827f122a533e5be8b91169e533621094ba922b48fc922842d1cb624541fb54cb83e612ec0a794c9a86e52bc0468125105219ac06454c78d4221caa61c42d084e2cf2a60c0c90115523633c875f097212dca01877529161fe4a139446a9173d0c8559447a28a006c620899728871c1460b4c5d83924ed24d6cb751a3a2e2242bc27309b2150c9fd81d70cce1b54a57922d0c6509ce26c867908e6142c3af82730c221a844d6885703ae510ca2386eb012a130426283d309b614643ba945506ca3172a23d44310ae075c26c89ad04e61a8430885ad0a8619e4239850b0ebe1b54319922d28b212f428c877518ba47241ec930106c9510e42b86b7135a136413986a10cf211cc285875f275f51249d788371422282c4908ce310a2517242bc9ad09b209cc96386a10c2216b433c84730a161d7c42b85190eea317443783d926022a241b5836504720cd4a214c5d81fe2de45ba8b7d0f5e475a42bc85709b216b42a18273135a18bc308850b225e523407f94c12602511ca458c5ca9834ecc2605447a766131242bc4d9012a37f4a2384d904e6150c4d6862f258e1a842a594c10eea516425e82f105ee024423984db09c6137c16a91f510ae08e4544808c90af508c5e68bb317da1b0442b54c181225304a6184bca98b4f947af54c389be138c8fa8f5ea983128c43654bf812a13124d6c85d135952ee5be8b6717222f7c80f8b34a96739a49f4c01f27c3007400d8f66a35f1c0c3ae93ca935b) (ReplayFast.packedGroup 6 0x142c969861701962bf45ba8b21291e2ddc59d8b6b1a5a10dc1d98d8095fb50b45e88b2f17162bf45a4542d8ebe5634a6d95950e0a1edca165599982a1ca2ac6d58d01820cfc4cb8d2f1322269c1ce8e46ab1b20ac39094b510624582043c08716fa2f5c5e68bdf166a2e44ac686112b262d9c754958f88ea0e9c6f6894b2015563696986171f2e039c4f540878a161d7cac7958d0cf21844ac9944317a22cbc5c58b610f6e021aacbcea904ae3472a21d4432b2b2cb45c490dd16bd564e19a83cf292220acac8c2131509563e3af8b7516422ddc91c8b6b0e0a1ca469189e11db21f545bc88311f2e2a244bf558d8a92150c96986171e863e5c07394b51322023404589ef1332347c86e91caab17199c43091af0ff61e5cac4c31b05a955f65c5847516c154d61c6850b0ebe34d428f846b0a8653ac43395352afa55feabf958796e62db4ac2c63916dd55feabf8b9b1746510c5ce557faafe342c31c8bab28862eb2a9ad5572afa54d45cd8ba3173a560e5928b81167e56063db8e1caa6b54d4abf868f17ae33b659a8b91169e1c141178ced150155fe5e68bc516562d1457e8b86aafb50a4038957300e620aca888369042646aaabcd3cb289254d4abc868f166a2e445f2946b06261f54691957b93c2205aabccbcd178a2cac5c38c8f084e0c4c7e75577aa6a2e72a9dd53b17655336a668b90aa6b54d45ef557586d20d8c1ed80f2aae719d43128e8ca4ab495468e4ea984963aa2ab8c83b29862cec6bb8b6aaa7f530ca9f8b3aaadf044c916556da07e39c29a8d351105534ce69990bd1099538ea528deb29c555ae07d913caad30cd4826846eaacf0e4c09d839aaacb2e74ab1c645178d558656a922d0731557e3d488169f673ecc6df8b78aabb2de40408b4aaab7030c023555981fe2dca86bd0d716fd555e5be8b730d1e2db2aaacb7708f62e2a339c1d50ce5554e2408b6aa78b4f145f54673839a19ca86cd0d9174955469c8884c9d2b15f474a554f862e0b5262ed2ed18b932d62be8cb4aa932dec599954917b955363228b7298bb1e748718c5d1011552e33886750db637f2aa4cb8f203e2d92aa3cb09164a41145c0554597163954597428d87fa0fe4171828caa8705a403a554196de54ec72d553f886e2daa244cccb147d121e1fc83fd08ea121c244828914962a4c60e480f96de2d645c18475101d54f65e48c4f178d54ee5d4868f17294cce9998232a86350c45ab545ba8b62cb2948c32916c937965748de515610e361c694552522024c3128dfd0aee211c2308871071a51549488625012637f42a182732a421dda640cc81105d4a469488776a9ff4b447af54b5817a011aa18c47517014a46a7f838d28aa09cc7a29291296a150ca1895210dd554e61f28a84a9ff53fc1c6553796be2d8c6808b64aa6b1a3c5e355338f360be43d053918fba2ddc7cf8b60a67f006c8a28c41003a4e4499f42a39a6a147c235807100e619d431292331f5e00843198f9d0dd61e7c04a82a2aa6300747b3552f8ff63fd2a96cb5f168e0e941a9552ba6ee2d72a87c66f0afa185ca5a950f2a53024440455278c7e2f32a92c7fb05261e72a91c17301154d861a09360a9fb1edc051438d871a09cc28587770a8650c4a7e9521aa424dd2a7ec7770e321d7ca7e93931cee462aa90c7191e8a1b7442c8dc50f3a0bd457454fda83203fc9f88b751642523c59d92390e620eec641cc83155150c638c8f450c5e32ec36c922d266a1e743ae82931a954a4638c8f451a6a147c23580730f4218949769290a85b1ca49f1cc1501454ed643091af0cdd45463118b5e9f4f042c7d3474981462d12274cb570c8a2d721c6c2730a161d7c2a184e90e924b4c33c838d01fe50645ba8b790e0e305a1c6c75f071a53bc3bb9393276a18bc31991b10d6e04740889150a76b50c48c587031ced4e4e19c8c84a5a74e4c9bf95050c2d46be2eb8dfc95730b141b447498eee142c3af8d350a3e11ac03880730cde19d4a8886250d6e3ebc9198e8d00421d2411d942d29fa4b4c55c51519fb62ae2274c5430a961ddc285875f29d65384a9086790d46184496394310e0620ac27487ff0ffa51346fe867724663a340e293b489d350c4381882b22a250548d793e3156221cc17a82ef0676031411e82d509d24ed2a90d39326fe185c36e8dc0aa3f2dac2408b52aa3b046c7af551baa22185aa8cc633017a46c2a8bc72125da1e72a8ac721052e1e82a86c16902e6543403a55138c6620ac08e8721008d544633795050ce9543e33894b5100202fca86d0ab0115493e6e083689cf339e49275485975e2f24a428d54aa170e541c9804704b248b2a84c48b16ad540e1178b1ea9ff5154a7f854328aa540ca83d37f026254160e88dc0aa07515428f846b00e219d4919863317e1540605f81308e9320ac3a4839aa9ff19bc9c9846aa9fb2dec5ea8be317d22d943d78f9f02163e8255ccab9105e53d44fd8d231f4d53ee1e580fea9f31b5436c8633100648b448491b0a9ef2f2c58b8647174153d65be848b16cd3e9e7ec848b1f4d28ae0a78a891456052aa77cbd917ce2fb4a2e8c15137553a67ad94e7a3e23d7aa71cb7d17be2f945b387e718553e9e7d38b749fb33f645af4fa79f4e2de27eccb631fb23e82a59d41f01ce011aa53cb7508f62e22a42cb7908f62e32a3dc22f169d51563508d34a89b))) (q (q (ReplayFast.packedGroup 6 0x107c84b8f0904e626c46428fa30db60074415821907ce44c4893851ea2634f2ca24841f0a161d7c28e861700ea46dc165956706024f743e99469142224846f487291fb3574c7ec8df51659449e039886708e13e8e1518a330032423c33a8409083e26c464286b70a161d7c9e595d5098a213450f8a1d12423434a34946a99eb379c9e149b1a11e4814285875f136227aca3487a9182a3e8a519c019212e0a8c7848273108e28cca5595cf06864b52519c50b211e48143128a330db633d41a191e7003933d63af89b1134e27ac3d48fa318d2284c6139130946728cc1a1841518bb08744154a33a11e481451949e793820c841d08cf48033425c151827313ce0064635866f0ce20adcae68c8902ea102c1678c5d10c21e4c4154c5d8afa0a8c89387212b7e3172893c57d011a52dc8b8879c8033279c84b82a304e6576c00c845708aa01d443185a128dd006613982a32bb6279c20f8f090a161d7c89395210dae575c4cc89a713d60064a4a89970e0a1edc39489c119e6185c4c880cb045e0d5a893c2730546576c89392052bb245c638c95a2a24f09cc15195db212e17547498775241a20aa4f3d09705463c241398f01108e485c6358671056e011c046808b008a023c025816f05321054668833d0c6e52dc43389e7224e20c48fa80f1133a185c8b8521784e60a8c78083e71e125774a9095d71332269c0248047007625c44f589972bc219d490b88290736577c4f655e388261e82af0c99712e200ec1f3866d082e355c8ef95df892e2642aeec27305463c0484b95dd240a19d4ad18719242f485c3d055dd8cda105c3ba83452b45576e6e7866d23293a4e414866d1d253c061a18f00a41b0d14203808d2419576633a840b0f4146561a19194abaf1b741a28177234252a2aeacbd917ce51445f655d397be4fbc5e855d1843220aa84bd0970eed573e33786710b4205bc03a55c396c612045c65097854609ccae18f4522be425c1a182a1003a57260ba841ca12f570ca90871905463c243af90972b92573615195bd056d425eae1952105461c64784850b0ebe425cae4c6b72b92572e1a2882aab93276c4d389b5132246b41dd8e34a12f31ac4ed89a71322265c4f583bb212e2aa2a90c2730a865482ae3cbe317a62d2c5988b63045e310a576caed0e59570e151827326fe05d40bb95c3277221aa786cdbf0fae3c32ae2c5d90bba1d72ae1d3b50db6150cae1871d003a1ffc6f255c38dae0234a2655c1868656fe38e846704b60072adec455108d56ee41595b9868656b2adbc3212b6b363458f55b3898a38daad8cb3716d2412e190904aa8f751ec59a50978f6e425c4fd55af864225ea9dfcbd7166a2d3c9df8be4ab5b0234047808b294556ae5c5848116c156a65c595a7886e3c92a70cb8d1caa2cc28cac2a108393c261518273066e53848ca85ad0c224b1c8f08f0909b946568ca877529c2185c15182732b4d51165af8b8909025112ad3c0ef066e14748f08075082a20ac14a82990e4555ee19b844727c9465615194e104e647c430b80ef01ce147419b91e100ea105414a89db232a279aa70cd35054609cc23592050132142c3af851f0a8601c4a7087752af6568ca759494aaf7373cabd841f088e56969e5944929f21ca46348d2314262784a348b3517be2f945c887d51db155ee19b8415041e55d2a87c68f173d53e69e5944917a22f5c5968b8917a64ec43ea8313233a55eaa70c2a30132538443554519eda30546cc537393b6011c046808f0116568c66e93e0a4a72eb45938b83175e494c5ac5107973a2c945c08b9f24a62d5a233d45100390e363cd953310110a8e139850b071a021c151883528aa211c4188869083e4dcc23385430a3e04c496987752a220694a8785d500ea53e488380ff151e2b3c5ba8b2116ee06f45a954f9a9f23e7437590ab26c207548b05373854651541c6884708ca42d42d09573106220aca88959126e5529ea539444ab4318e45d642a3871a1dd4151558d81fe55745ba8b2116762dac3eb93289f3702547cd42a3810e5094ad082a30a3a0e3404383d926022a24ac68611258e0dac11c95a3811a023c045933eab1b0a8c30b958d1c915686043886eab3f2f7c5eb8b3517222d9cacec7dd18e9566e3118b74ab1b0a8c28e861701de01d40738543010e543cac68f972a3156367ca8f9d2155562e0408b46aad3097c1c9549d966e2d44ac08b9285470e343ba851f00e2150c2358d35010e19bc33a82a31c223ebaa2ecb5f09165112712cbd917da2f845d28bcf0e0a3892339c3d908d6142c68f833520f219cc74d949d2ad20d8c35b8f9d083e1e6c9e794691422282c4908ce31a265172a9acda11645539658f8fcd16a9510e5bf8be1166e2e4c80f8b68a85b37bc1bf5245963a37d459c4e49aa224dfc6fe8d8181263702676cb8d16c62f6c80f8b3095fb54cc74a8e48810f0e3457e8775010d2bf6431838c810f0e34433808692bb491459d408784e60e34a9a80870a161d7c4ae8b7d17ae33b45ef495d871a09cca9a808708d2142c57e8679258e36044ae8b75291e2ddc91c8b3b16d634b460a8a6492bb55c4508892112362574522cbd1165e2e2c5408b4892bb1d7ca21895d28924fbc5e98b2d171253945a3495daa5e54541318a4512ba0d044cb89911502269a6c0c6672b16218411e91af0f2608444154afd810e) (ReplayFast.packedGroup 6 0x21a423586770d4e152c90481751bce07cc9c58831029a3b9a7d7c03b1f4f03d4a504f43807603d48e24c879f5e098a4b8cfb721ad15265938bad175e2d64125940a8347478419b9574810f2c941258b568077068c0438fa701ea00642d685430c5e068c13988610fa6219c41886a1258e184435186790a161d7c1f390970a96152428c8c8702ee19ac0ba81f3029e00eca3e944912e220ac3918295082a107c1ca93cb27ba20fc50889211bd24fbc7ec4971a98a0d0c2048413011a562201dc17502ee0f9c8ee8f432a2a558488e9145188244cc4cb803b12e2125c4f64c8787ce19cc8759287067a0d148ef93dd132e266401d89712bbd068e0d185190545068e07a80190b5a150c31786a1258e184433c82730a161d7c1f39097190e1ac49e581a329de46742a4851902ee19ac0ba8a1d2b46177c6898343052a4cfc9eb841504b20b2c1804c87a58e321c14c8c48a12f137419b82c3212d3e9e00c86a1258e03d42d682730a8614641518fa7034605dc9b98343052a105422588729f4f1a849638fa710521c84875817726e5445e9f491149f4f1a849638299275e19ac712c91510e5321e35092c7190e20a439090eb02ee568a643d3af053219ac2be867321d6483420c49eb8096011c31a41a38cee19cc87583452925065e9d38ba881eb065c00c86690cce1adc2d682730a161d7c07a86d70daa1b6488b85430eea18cc904922d071a068c4f5886910563e3419a913127961314a5394411362287c4908de90e52487c3d38b3104962d8a4f5c6b51c4a01bc0d381a91f4e50941e78f848347068c643892a834719e43af86b5034606a47cc89eb05da32d2898cbe1166e2f9c5c98b6916fe51d463d8ea8a22f03d436b80190cd209cc9638519054643ac3398345285d2456225841881eb065c07a8863122934065928b9f17362e049948b3e922b03d436e86db04e6065c00c86690cce16b433c850b0ebe245435a806f034e06a4904851f0eea007c433953313d655fc7c283db1dcd27aea7c944927961ca46348a1307ce105c19b833d2b4a4f74a64843713762e3248ac1970eea03d400c92c704e619a448a80878a32021a48ac3e721d60cdc19e8673068a146494389ed007625c44c889eb132e125c4cc40f5832e006433485ad04e6340449586a70d4224547cd8023004a14042a5877529be03d41538869222e0c6c7c690b5106220ac16a835f27a53e8ea53943d0c72494a7c6d58d277903d68758d29067a03d47c68831295934060cb80190d6e16b41398f9b1a02147c90486b5004a1dd40378f9d29be0a947cc93ce9a0300649638519122932d641884ec922b00643348273054619cc87583451f29065e48a8cb50dae065c285875f0d6e4eb46808fa317d5340635b864527022f146808bc8a24f0be417a875c9f5f0bd48934c8788aa321a65acbf1032f14640cb4915832e140400c86672a6652545f881970032199c2809533196a007c36e86a110d5065e00c8273054616b428f8669258e19cc8758345032d19ce1a182950839065e8d8808d289a50ba00cc019004613fc2808673032e19ba339c8470cea189441584092369065e00c84ff0a02049c89880250046142c3af92df0ce6552c36e86d72a223ebc8da806f032e152c28c87750476219c9fa891527965124a7c8729138233ccabf95572af229145928b3f1c3a2e029fad38b287d19ce96f86b7003213fc2808127226213f4012802304e6142c3af93f5012a024496986eb0eea18cc7128fa7022e5094437833507a619cc03780f315093e9ea2594e31f4e344a9fac6b727864b4ca4a93cf8ebe142c9e7802527ea1dd413192112845525636a86d9003d4f0e2ee8806a5bf006427f867502de18942808127226209cc9e1911725be1b6c36b801f0a32008c285875f0a96145c3ba80752b4a0a4420f84151abe0cdc9c580f5287f051c77352dfa786006427f867502de1404093913104e650fc28c850b0ebe145c3ba80752b4a0a4420f8415067a4b7aa1fc6b709fe189400f85dd0a3214046f393f4a78744c4433801909fe19d40b786250a02049c8988273278650fc280882b298a145c74a546f96ba1a3c5ab546daa1e2f22a1fc6b7003e177401293f5067a0f4c1c9877504c54fd628084fd004a142c3af860b287e142c3af8d13143e28744908de91a1a5294a2493cb27e94f0e28c8018a49f493c7d08b4aa5bf50fca20944525ab188cacf524f9f4242545984e9588963a5403a5131803244c427f866ea42f46d49275131803213fc0119217226219d4312946c999f333c5ba5217803213fc33a91310a02211c204882aa36f2cfc1178b249f472f8c5ea87a71f4545c6423851b25bd44c600c886b0dae33d2893c2ef05a9425e8f084149f472f8c5ea8cf91f413c262248e94936336fc4d84e958522553a67ac51917e1300e34792669467300c1d583af164526c65c68d7b16c5049e3128e952a66007a00cc2a307ce3c24139850b0ebe0064519841f024e31ac33786712956573c64485591bfa102c6428455059e025423594490c2e33d48db82192ace4f74a699468824f28cc00c909705463c24139908f240a19d4312816f0812102c4d8886908aa218c418882b285e321410c86b10726049c36a801d063a0c02093c45500ea049c28e80f50a9652b24d8c2a3146600648478675081610240b78625240a)) (q (ReplayFast.packedGroup 6 0x2ddc5bc87d52d432c846e18b6aad3f175c2c1569d97b62e345b18ea916615a6e5e481e716295a665d58e812d2f1f545d6569397365a4c5ce4c0581263012b4ac4b710c115e604980230af205e433b56938faa3a02b47c6312d1e5a4608d922c9973133c26882d9035e32e2b47d20913d55a362bb879aabb7165caed568b968e1c145a45689a852160ab43ceaf19d95a16049809110094a8e2ed92a29d3f030c74f86770b4619c28e4d2090c6220ac30c8a8d239248b408a80c501e15506aa08b40a9a314cca754fb18e1a3ec2a45d4d129155a0e2be8a2ca807500c43056819c4e487ab3fc57d15590b1662d82c508d959f60e481d3029959ee71689ac9227244c18a536fa6de18c2b3cc01b003a1edc4cb567796e619145b65675a45a18c2b39c80510c136ce34f86a30c6253ac919852f1b6559c62d8866ea327464c5ee566f896a580c045566d8b4619dab35cb6d010e3fdc5ab5669963a092c5a4565bacb619c215ccd231a1a274415c563b8afa58ea8ffc329085a47fa8c9cea916c9451e2138d0d125e3a441fb87a5228d3db65ca8ba9255a2eca6ccc01d003e265a15cc9bb1eda36643d78e030062165c20f81930572105444d827f12ca1e048c987829f4719a47d156678e820dcc46c546da8da2f92b32d3a3003e36cab31c85f2aae4ec4a3687af1d222e049568b86acc32cb45c48ea916bd597e25987cd01195976a618838acb7370430d5659817e1862093c71f0afe049a756c1771d5a374a91dc06f2475595e5d9953b1706595668e8b6eaca7044402356518d42562216dcc7913ca1f8490f82db102d07ae0d881ea92d719145cd491392d6244ab27c705195e281c394564d8bda405ab23c6172c8e184ab25c64b1629591e8b4937e9dcb3b943249646ac93192c3248b98ac8f191458756458b9617ac2e8879aa05b0a646e95017a02e40b2b21c177011d59062bb92e0ac7f2744740527f8a161cc279fc16f1e7e49fab1ec33520b21fc482686d50db22b62b1dca2d2bf14da60bb834526d13c66686883906963c62959d2b3258d58e64758232ac6f2f1c31f8bac807747c40768c0700764b1ab1acc0726f214648e45379980e47c49bc93e4ac67147488a5631874a3622b17c2a1043d06860cf81a106c958b677b91c8ac57188c5d156298c462ecab13c0b301b9185633c861480774acc01d56258686106a753c3210e0a08bc1d08ea721022712b11c2f7082d58861488414a0370ca480d561f939e26da839c01f20e542066918d43210225bab0ec02101e5586e6ea95caac3324ac33386692c2f115414c93af1052106ab0acb6f06462d02863cb7306462d12815c33d0936112c86347c38f8640aab09cddb182a1c5a9b4c0e126d11f0634987c1106d1f0e3e1842f107158460478582ac1f1c7c2bf8a2ca4db2ddc68e8b8a9b9f15dc6e75117868a445c936801aa4ff0cdc93f8074ac1b191c58b560b9a8618341aa56099ab6330c294560782ee0d1488b8d17083a581636c829f00351f3639083430f99580e1a29116ac031fb4293873aabff3e5c4f555fd866a0f2c1c955fb83c21c02afcd2c7056d482638f857f241157de96395f581de185aaf9c04f04f957c6af68b72abdf192c55f55ed8c962c12af5c09d013e1352af4c0ff16e9447600d911cabcf16e439d539ba18e4bec9cd55d9a16a211a815c9932055431e20b841502de576216ed0c7109e0b741738274abcb18bca85c3cb066a14cc29793391006542a51ac71f1469578656b864515c5577e36186c51832314434a843b1075577612487ef243d576e2cd8728abb30a6403a55d7808601043a055d592560adaae9cb150c962f22702c75f0a16381401d45bd858616f2ae6c5110f821ca2adfc0d92b1b10d41ac55898032184aabfc95b0a2555e63f389c5143a36bc42685211df1553e1178e02aa97274468689bb23ba3262a90c11d0a5e012aa87d33907290f0e1e083c315fd53e65c08645170d53be073861aa9c71a8430954c993aa2882a56cb3116c637d45ed532f884e4cbaa54c10f008d529e5f88c071ebd4eae9d58b24a94b1c3c39d54a19cd6170c4f18de91b5d48ee077923aa8fb10b419183f6a89b0eec1e28b00a8972d247b88b76a87f0e945b353f590a221343ee95aaa7df131442753e988920b1c20a5343867a4d0a9ebd2c70ce14f4e2c19204a79f52a46354cf599ea30ba9d6c40f0af219da9bec4af095a00729b9c343083a0c0496fc1750039374e1a28dd2a50f15fc284879b0bb60e321b7c36f109d48ee963861aa41b2f2431f8baea41314bc28451df8ce219bc0b7857300e9477633c85590cdd445e0bb8c6b21d6105c33b92c70352168c35a5115a58e184a611cc23011d43661eb937c9fb3006c88a4faf867a477a7d3c43d10753e8e87592c699eb15e404742a78af2007a151c073247509ce722841b05ee0a9207ac3d91509006601d877504e600ec07a82a726ea21848d787fd0e964a0c00c8fa305464a8467a4fa38b5a394c317867702ea445a7a1c01f02ea19da153c01910d61a847d3403b9e863ebc4318f431f5e21a407a803b003216b428f93fb08d619dc353892b004a008c90482730a161d7c7ec923302f2024c048838d06360a9c7c690b51a3e20ac16a831f044246749e5872d136e32c446c94991f4643628ced4a717b13f6607a803b003216b47d793fb1e86) (ReplayFast.packedGroup 6 0x2ddc3af8b2f06b62f6c26287cb265e00645c58c070c26186402886790d3e039caa592a5143a17845188c2b0a9e2eb45b0852f283e46c24d6c64d152a2d244d68bdf16ee1ddcabb8e5b1a0b284448d886714892a563268b9d135a5a2448849ed8c722f1a4d6c64d16ee03fc3268be116ee1ddc4d68bdb098a2f7c3d48b9d0ebe2f1c9118a11141624846718bd11c0630ac518822116c24ab45d649ad8c9a12f44bfcb9d122356845e348f79df65b1a326c97f0eee341447b861f0c6218bc4f6949d1cf24fec7a0852f10ce184c30c8db3296a536c96380cb0e4253348e4895d2a4a1e941c0864d24822c8a47bc77712fe509447b8b7d17ae2cd45a7947b1222219ca66491186462f345eb875f10ce2e4454083b31c3a0c4c21092ff123a350ca2484731a36252453a886104ea28a441887fb04822c649aa914491ef25fc3bb8d05284a23dc5a38bc528662dd42168323165a0db443389ad1712284450b83b30626246c448835309ae28a406581db16222a547c0861891ef25fc68294250e0a1edc47b8e7912ba562c91f965d298628444908e051bee186459180cb2482095247bc77712fe3414a1287b70ebe219c47b8b21167636545b548f78eee219c1b687b70e0a1d7cb2e910b1422284c4908de913ca0b6c6838d2d1c0a575c30c8911064637dc11488e10bee17e444188f704a618843a04911963a2cf46e187d322ce218425c891124ed26b65ba89ad014619e43d295889223370468a431592220c52682c97f0eee27b4ac18d050c6203dc43394db299a47fe8ff919ca99b53345be51ffa9b639e44ae87b72cba28444908ded1bee54d458f4d0592fe560c73c89ed0eee47fc5be8bd7166a2d9c5a783a10496219c5c88e971a0a2a028ffc77723fe50ce433919ca3ff1ddc4ae87b723fe219ca1951ff96da2cfc59291ff16ad562e4338776ab0727b43bb897f10ce5274a2f55298036265aa4ec7770c62047408f862f0a6614bc91689eb106212dc484545f95a25ae43af925d0f6e50ccaab8b2116d62cec8608a1114c950ce3db965d14224b54885cb410646442a96ac7050bda238431c90c6a4bb560c5b6518d8742391a83cd4192b3641e4a4e8bd8a0f3188cac54cb58fba2fb2623c7dd17b12b760499528945716c43e849ed92fe50924cec08b011e0234b32497fa0f2497430087770ebe193c65a968912fe1f2c00c923b180e184c30c80510cf21a7c0738867133a107c4f6945f1dd927b62bc85eb0a9e38fc281882b0cee2b74746968510c12676a2493cb297620f45088a131bda37a44f289d529325a8cb4e919d182e38a47d887d5213a13cc2df8db7194215aa4bfc75f1f2e311c28580190a3a14642a587a50fa20b4c1688a2b1c2e009c4cb8991133a25fc4f687050e520eb407d8329049646344db4c479f2e301c309861900a219e434f80e71dda3e4ca158a35063e218429087d310ce4b545be8bd7166a2c645c88b670e0a0eb423a8c46a5ab419c8ced59516e9419e732921c9ddb012c04791a4996b49743bb90790ebe0d6c77683d919693bb6a1992d5233932d692e877706b61f2c00c861901ce184c34f8c0700a248eca2493cb0ebe21bc9808f872b4615e42f5854f0a42140c33b8eed15ba32d4181835d20ce1cea1aec4c50faa2f9a1adc35b0032147428c87d105a60b4470b8f972b450d6e603861901ce184c9638f972b461c7c7c9942b0afe4a1c1ad835d0cee0b34776935989da21ba83cc3350eee0f3c92e95e52d1220acb5887cb1baa006491d93590e4608641098cbd20f2524425c80ed02454d6619a882b0af2141c9ac929f1a3d579619a83cf2d621f2c00c8c070c261864544869f10de507c8b096872bca048ab43c335012212941319078a8bb2cac5ae90dd170d49aeb438b78a0ff32f468f824108e641fc627525da4ba2f5c38296bd2d122fb43ee8b7d0eee1d7c59a84bd0c62512431780f70a4248744e289cd1a463a8c3958221255a49ac5b352ad879e5aba92ed6bd2d12566c9568bd90fba5a245ec875f097a18c4a24945d0c5e497408f950b17115a263bb86310c5e58b494f85330a5e20ac43388312d1e1c84b44945ead1f52d454252adad7a12f431785210ebe5a3c3118bcf174a2f9c6cb8e2725595a3e25e862f0c621d7c311811f2a1650ca25ec7770c5e14bc299962d0c624fecb588f9710564a7cb478265296a1e4c3cc80f5097a0c0418e82c905960da2952d2a5106d5b1e592932f1701566eacd8b7e9a17342c5e656bdad7a2b465688bccad7b561c3bb96bb278e5af4a24875f10ce5b16b6196c50c722c9c5d78b832d2e4cbab62cb2b170e323c99756c3973e2c945c087d5265d366600d8d98ad7b5af4ac356c18c722dcab5ed6b92d761ddc9e396bd10ce5afc3db96c11d2228446f696c3101e2c9c1d38b58ad871c142f688e1065218e45ae56c1a4960ca45aa56bf964a2d5c86e8b80ad7b5ac43bb4f1f97a62f149d88bab1e3e28c2b5dc6232d732e6cb5bcbc52d6b18e45d556b39a7e3aa2515c0ed07b628aa704ce09164d49ae125926aad630f3c7cb83352b2620ac8b0871f29695abe82c846eaa1354245b647e7976a1f9c5d756ad973e1f9c5d256ab87422d3294fc66f253e19daa91ce592a4619c2b54ccb1128d5a9e23a8a7091df25b44778232ad4b273c4ef52498d1e49229b1c329084e3a4423a9362ad47)))) (q (q (q (ReplayFast.packedGroup 6 0x1d288bc177222d534e7be94d2a5af1dc46ca4edba38e3b6a776c0451dd905fe96b817e88bf47c422f49ffa38e27faa0dc34128350b6e3b082daa0eb00bc83a55b9905256e2139c33704e5541ea8394e2a67f007c99f4f4f8ffe3d3aa0ac71d28294c560489314a0bf1b7c82f52af80de4aba864c33721910936388824cacf3007cb3c55dd8eca577284bc073212d39263088e4888cf0d0c23353418a664d0294cc02525314a8636b92a087030c8c1c04da18642368201cc5f300713ea61f38fa8adab1a8c082563d879a58f2b2fc7fb2cbd0d76399835cabef01bcafb542ba85639628a5c2d3229536d638e8db492e30f9c4b843a9898e0ea25fdc34917f54e261e59388a517025494551918b1646428dcc4ff237100a61698028ada7314444d8c19049a21dab68c3230d1e44a472d56cf8dee1352b66c2b30576362c37b881ead97027404f84d6849b1f84126873c806b1f8401a873cad931f7c60c557189061fbc42a47eb8fd60944a0554bb815e0a32832d1292ae1035e1ad906501ae18c4419929f23b6172c235855681af0d6c06b906510d218c4419929f0b9611ac2ab92fd027e0f7a832c35b29764194956513197c244c43b48b36ad8f3aa459350498a1601342909048ad7b16943e755218c62548431756bba87a2e92832c86301ad34fe8328d3f14315ae64668164ad6759745088a171bda22441bc94e4ad5f2d747548b2aad3353545e7569387b220cab43c76916550ea60aa83a91601530e09789e8a97735d477352d58c725172936c5550aae43d42ed9235980a2182918cb0708ea2c0a89dd43116ae2e0458483a917322e545c08b57161244dc842cd3f1b470ca41d48da282ab0e7c1d18b0681af055443380d68c0f2e6c59f8e471649035e3038b7d17be2e8c5e68b912d0e035c5a783cf07b62d9c59a8b1908ea3956b5992f481af2e445e68b7d0842035c58c83d52975035e2108323073a079c06b83531a86252472a8b348c7b285c448922e8c0f181cb4391db06b647148f285568c0f5a1c842925d06b618f48e291e52276181c8ffcb110c8e2f12303d08524ba0e743038b73218e2d1458787b7246944eeb43908520b218c407b91fe8c0f1a3c1ce855725fa181c59d923100da3d8a303c68f28ca39e438294c31cb628443db876111c209543038c16a10b0e745bb8bd11692391c597463da4ba18f489d8bc48c7b49748428bab0c7a2c441ea919ca10b4974382908507aa39e44ae87b72492442a842c7050d1e421459d8b411ec64b5450850858d1e191c58283232109497692e8b9aa2772e1c8638ba9168a1c142f69129185141e619490fb1d5112f61948b55226e2c0a0aad6872c56055493684bc82ab58ac0aa8bed20f20f3cacf4155ac565934acd9079073a0f3c1ed913b02a959365e68bc5178e188c5e7562b87b25092af2cbed17664f64b265597ad764f1aabbd62b173549b61ce8bdf17c255dcaaa926d2bca343482c83db1cf243845b0513b8d1e44ec5c98b692b2e2cda89dc68f2d2634745088a171bda224489d8b031d522bfab49c647160d0a0e14181b4897b55dc25e5689817e0664079568786b620ca842d571142223842f69084abcb2ddc5ef8be1178e2e2caaa8b1324da01b489b415597462e94a188b2516122e04b358d3f02a912f65bb8bdf17c24f5492a8b8a86b70d6c25e86a10c2e19c43098199003230cc72444bd8eee0d6c43184bca827504c6a48a44ab432dd45908b3b16d64ca45bc559597562d045c18b2726522ebaac5cb470f4e2d2aac1ce11293954d65a38b1d1db22cf2a4ec0232d3e19daa19c3cf08dd506e08e9160897b1ddca0d84bd06b621a4af493bd01fe2c845a98b6b2b3a512a538cb8916ea2d1c5ec8b9b178a2c4423d8a70a83712f41ad92ad0c62047494f862f0a06174c025833f10561c84a1952ada8e203fc91fd6c116dd34168638b2b168a2ea4a0d8bc88c9b4f346c644bd9a0a1ddc1ad864d16ee2e745f08bd116c22cbc2458911097a2f6c43487a712e62e2a682c64d17a22f843bb835b16ee21a45c58b2f247e5ac49ea8bdb098a1e9c850464d8eee0d6c68292ad10d21934318929f0c5e140c2e994338b0601c435292330ce14ab6682877706b6382491fc3350eee0f3c41592ad0c624a7c10985072d1d38261ae88690ebe38247739027278e0cd41e793cb0ebe39c450f8a1d144237a44e889e50e761cf42908241197a48fca198b2504122caaa19c75f0626370c40e87a50bc200642a7813906ca211485a85b30ab21e9cb49969924ef18e45e2523f973e47265d786391791409e5c18b811df718e45c34e0996de2dfc5ba8b2116e62de45b586c11b670c4c3d38f0c99a72f9c3d38ed919a632ba682c77706b612f443496b10c9b19345bf8b7516422d4cace8b6a8c9b19344d6cbc5179e2cac5ae959d170d19363af864d135a2cdc5968e09163e1f747388705204d26b668289ad176a56745ac4d0597b24edc5af832904962a561d38df0935b26b41258ea9124e31e46ac93c6935b18e45ab464d97262e245c18b55164642f47db86c127b50d6e1ad87770c9a2f7c5bb8bd10f6e26b45a48d05014526b63268bdf0eee26b45e3835b16ee2f443db875f165e219c5c5932f1d221f4c50b8861112220c423992f500762c4a1adc64d17c22ddc5e3835b01022d221adc64d17be2f443db8be1135a) (ReplayFast.packedGroup 6 0x20cc2d9875f0bc2569431c8609191e4a945e656bb865a21f2acfd59f10dd59be1ae924aab3f567cac689f10c725aeaacfd59f004e0d5c22989f1066e0f3c1b1820f2cdd567e43789f106ae009c19b84532b3e37540d1816f2aea16f4b37d1e908e659bc5c08b9b174a2e7c4b98b24ad6f338c9f7566f8c724f1c5c395bf978a2f244b98b2aab3f0d5c4f88de72d7618e4ac6c9ad178d51165e88bd9165a1da4a2254c3898a21520d1c33704e6106c039806f0b7a068a943c1771d5a4a1c33b410d81be043406449f186ae40b4a9488632a8247ecb2f90730c7227c28fdd529003a513c9cf502d86ae009ca61871f0e4221bc79fc33708a63cfc81692fb00920234045804723f540468088b9ca9bf567c5f652878aee478257ec57f15fa4a1ca9994df23893cfe49580990f8e3cfaab8c6dd2cdd472e3ea91caa9870d5c73d8026a94b530c13a539b86263c328e5c76928ea270c6e14ad58cd61062444cad5003e48b48e58faf11114d7ea948a75273e2be2834d0eb05493bee21b90449dbb11f418584d49b9f0cf41c94c378a4a5292115c8951136013c115827c92fb2c941d98b57010e0c846dc46d3902e37fc26b46d18f7a179c34988151dba2992104cde716ad009e685935f2d6e4d7c77d86d1175a5b0c5da87dd0ec22ea49af820906ae1b4c4a589e3143e565459383b3062631d4856881d16b21e9419e8f93004e11ccb678854804f4bec9cd892b0aee373c90280268da72eb45da87dd0ec22a6c56d8a5312421d1448d8de92b722c9c1d9822f062626cc3be912104fa143cadf8c511136225c43b804f064e37e2368d35f13da4d7c2f696c30ec255c452d8aa315c62f3c3ee8b2b062642b43dc87bb12fa278c50f881d0da650e436885e9090630da4bec22f07661c14490874512362384834912104fa0c9c2878877113625f4ac655718c724d7eb618b95173a293c56b8a9717322e045cd8ba50ec21b043ee8b25236e0ecc18990ad0f7629744a589e3143e20743699571208207949af4a5d8fba42b43dd87b906260ecc3b0870512421d146f4872d14ba27d4b00877d09e2144c4a9895b114e21dc0308485064e10d497f50ada15a37dab61c86304115b066ea907cad7f2cc41d994e0ab2f0c2c40b42099a160824568553d896a4e7a104d53d04125ada6ccc911273e3664a94d597068a05dc8d0539f82ea4654b2f49118966513c25a801f2a510826a9e89110f6e0824508939eacbf024436e95e52cdd595e25984b515f13bee77d8b8284131edc4908df716561edc4908df7041157962bf8f42aa7b2e745c0953d1735565e3fd829f2cbe1c7cabbc57f0f45550636d8a750afa1fe46178677054628ac208879eaa7b1d843db8c2914224304592545f8c722eba894c32122514ec61518a2aa2b70cf48ad839aa73b246c814526590a2213423987d30f9949664f890730c724caa8a8d629175544968a88b66a02355dc5d24f9d8ed237d275bc62317110d5e1ab8bf092ff0ca4808435792fe0d5c4348ad106ae219cacb4e098c725932685d26516810d5e4bf83572b0d2a563d3924a86af0d5c8928a9501ae342c7cd8eb71f3a03fc1e792111a3e098c0108219042a0e2c7c880e9106621bc9538e08952b0d5c8928d0b01ae1adc54a8bb517062d649fa8a1f1bda5b1a54ac357224a342c06b86b724b22f3c5c38b5d16564ae41948a94a5ab2c8ca3a8b54a4b318e48924d0b90c6342c96a925916822c9c3b48bab2d621edcb62525981ae1b7436d92590c722e1c83984b7242209049ce8a111bd22cac3b496b12a794e769ce8d1d0f6e4ec296acd0b25aa2e0c5ac90dd164d4e76748939d106d449606b8357167e44945cd8f9b1d6e2e045d2847b0d6e489ca2f82412421517e5c08ba508f61adc978c087244d449689296daa4971d8476c89c31be944965cd87b70ec25b0cb5896be86af0d5c5f8501782da06aa1abd01712fe561c7b8886710c63c74ac387110e1e1c3438288230692193c773924b14a62a6c5d48b832cae10845088a0b142e517c48d8ded125a22445ac8ac11b42360c23a839f00d207941ab9124a4971c1493b501792fe5b5c35b83492496219c80b8bb50fba213450e8d0d2a824bc280bd6e52d825b9443386b710d217b4af296e3202e2f3aaf2ccb52bc95b96433834928e15b8e2f696d0adc300147cf49f18036007c4f8545f87aa517a925d24b2b0d5b7e4318b7ca4970d2492580feadbb218c5d9545fa8be20ca925d6d724965b744318d0aadbb1adc5c096dd174a11ec6998a2511223f3459256dda4965b6e4318ba293e300744f85029873e2b041a9822920514ff63ea8b9ea4bb2e042108b252a8e3524540524bab0e4974191924b2db617b45d58c610f6e180c9fe56db86465b4446c8bc5141630a292ec34924b95b664ea88d686af23ac1ab887ca24b23444839125051916ee2e385bb10350d5e069835306ae0ecc11a56d781ae2fc280bc7dd202d56e63dd8231195d3c660178f18a0170e9c8055459896e5162993c11f264d25ce3d3897282ff00840bf541b8042506aa83c3452b714c5635095069e9f12dc7a752af83ae4c5222dc45b255d585e3e49616a8eb1da4a3a54c18e3e5302982c5ef260900e61938038a29700a48a5528986824a229cbc379020604049cb4309996e0c22243c329090d164e0508592a5a74b4c3094f3f9e7e)) (q (ReplayFast.packedGroup 6 0x41340288dcf0482200c6f3821913e23e4c282964d2022548481686b70ebe191c58d8b151b4a2c4a56ac11707aa2b548264fb79bde3e9272acb732d5e2e1a538c33710561f9c0258177250e1b6495d801b01920d8451ad62308352646088863291df047c9164855a362048462b47e7868643f20edc62f0c621f9c29989908347068c53881db2b1a21545bf90d717c22e4c5b48b371caa2c6a42aca7103b6014401381a301ae1b6436a86b710aa4c8450f8a251bda224447787dd18ea3edcb30898d0a4218cc2d38121253633c401088311509169e2aa85530b4e17aa477cbc71716555459792f51625076e53881a3004e076c5bf93bd17c22e4c5b48b37288644c41ed8ea9074e1da4189824b083e3e5c4198bd91246249c3828d231a3631e4702874104ea482429082212a324c3a0edc02714e2068c06b86b726420f6c419875f069221545128891143a274450f8de91bda24840ed87dd18ea3af47db966113ea489c3828043146a5a743d38c9b25aa25cc4778caf13ba0a1483a897e946b3e5c51a4ebdaa124bc45cd41db971655545978b6116ee0e9c189913d09aa03dc0ed8ebc946b1f7463a966113ea1c1451a4c7596d62c845ba8c7516a54c869d295e901fe512c590959d16a549761bc913d2aa54936473823490ab4e44769951f10a93e365c08d89167d28d629086330222011c7028a3494e3068c0138a7124423e3419a83cf08de20aca0d959304264c82910c11707aa20cc75d963d022e0f54a0d940e94e3068cb5895590346009c06b96b10db20dfc9108a71249a49729d2c0ff16d5497659f925d16d9493601381a301ae1b641bf92212d6203fca325221822e0f543199221283614bc12c8048a4430e5c1cc8829067e0d0426082f705fe55dc04641a3834621ba8ffcb87179a2f24ad38b4499a70a9420c499199260c7633b924d0ce108265f28b4f17224ca459a41a38412586c104802703460c744c886b70db20484319852119a5463e2628faf143e28846f489e5243a2e2c896d39b17b5334ea6b8faf143e37a46698fc5973a27d45cd4cd3a3fe27d491049918c621f9c64981210cee19c4049924c863b068c10486b1004e0cf46f3831d06fe12b47e2862d13222f845c98bd9166e2f9c1ae87612652334c5a8822128652646013837f0d6e01446f38991106240b27e2cfc504320e6a816c5530a0244b24c8c4ad067a4f2c4198dcf0ebe090417a91e9082a107c9e889911e8f2e2c6d28b8c932313144c88da516922a569948b2e932313145ed8b4b2d361cf4b5496be863b379c19e862f0a0a46c410c821d0a664df49b9841505960c721bfc6d50db24e920d1c209004e068c5d289912879068e10493cb004e2644a22837f03462f845c98b69166e2f9c1ae8a9483471adc4c8902d10661d7c7a3833708a6463c1b181a3047619a416880989e8f1314a22890d1eda43347a3502d898a51141ce83db121a3d1c7f38f6c9e8f5114262890d1f5e28844f28f47205a4f7e3b0939b965e46b63d38ed8a05b5114262890d27963ebc50e8f470066289444884812bd628844f28a1f123624843d395351db21cac7d08321214e2a0c5034f4797b631d4598437f8c5e14bc8d8902d10661d7c8c7837f1e8d463e2298f8686ff13141bf890d219a2e2c59e8b231d4e2e32866c39f074e2c72816c39d07b60dfc7a3cb5117c22e4c59b8be706ba4ca21bfc4c5121a0dfc5c58b3d16462e347f38ea6921b2ce45b18b5526522c7a1bfc4810c6203dc1bf8d892cd20df21bfc4c51e8d081e40b8815062216dc2b5896d121a4334651820706fd36261cf8d889f5f530cad594c31e06570a7b6cb8b16464f7c5c648ef96c62d549cd8b1e8fcf18bc3188503192619da104c0270fce2e745c08b9b20222e943ee8b2511de31d41044ead859e08fa3f3c7e71c1320d4437499985a611c23f3c0270fce5934a6f918f13230cf482c811707aa413436a937d22c11f9e3f388ef905223bc0bb8e091a2e106cb028eac91df1c8438f91b08fcf23bc4158de72b1a53543f3834506863ebc4c889ef1332265c8d68c7491df23bc4158f930e4246c408881771c1218c468b96051ba5382642292e10aee481256acad9072d27c60238049072d23be1a1834523621f9e2bf87e71866210487c47e7824e5864733435795aa4eba013c02710ce0d5c5d58bb5175a009c43496288c13123441d4357804e219c01388691c12404215cc57d0ce9009e1ab864f004e0d2415c8b95175a2ea45c1860918c22eac38287e7175e218ca2496972a762ecc7b692a51422284c60b85e70bca24844f289d50a1e34b476c92031f62326c2b581fb11dd1f9ea9488632a8247ecb2f932a8c130ae45d68bb522a20ae45d6902d175e1f9c5da8357004e2eac63092530f4e114c3868337079e0d8c110872b136e273cb5b8c9b08e609fc8f442b993e24f2c1ab8027066e193cacf8863289218245ce8ad717022e6c5cf8ba3164a1d843ea924b1db22d5c4f084b1057156965c88be516ce2cd43ea924aa9c301b45145277971a5a6ca7049ed97a22e245968bd717a61da418987d51dbd182630489f12b3e218ca2493cb24ee27b431c8b87191e2d749258b2a8c130d5c013959f066e0f3c49c95d1004e0d5cacf84b11a3e0f3c49c89f110c61f2ca2483372d1e379c13185070a020bf417a93111abe1074334841f23c2) (ReplayFast.packedGroup 6 0x68ca7a80271a561b64a5b54f5804e068c3ba911d28361bac29e94f08ae719b42b98914a9972e442408b66a23b17642ee87549a57009c9f3802710de572ca6581a329ea05d40eb808b1a561dd488e4d2b86ae34aa88ed4cb29ea009cae5911d011553d601381a32b9651b43759353283541a6834841ca9bf0bd417c8756a997068c01380952b8a20ac6f380669ba70a946e94a19976a2d445b48a19163508261048bd6a49f2e247f3924e9fa342ec5ec4e5382ee394c6354f559eae19c2610c0711ea9068e0138c21012a3f4438d871d0e32023c0bb8c6b0cee168c0d194c985461ad415281a91ba5068e6108fd1004e1c7438d808f02ee19dc2e985d7012a024c0d1886909861dd4a62c75b070e20caa5bcdcb1dcd3f467e88343190a009aa51c5d70ba636d29d6c29508353f460d18c212b9620ac9d6808e9843009c61094a30e323f44a6f81771ca759b472954a3804e1dd40d18c21004e512ca4ac49f10dd51b63ba8026a897506c56c8c950ead30860138775004e308438c871d0e36537c3528d35289530860d1802727ce3082a19c2ff100d4d263eb890c9ccf1f5c3d3870718471dfca64884e9843572c4158de7081e19c433b86a7184256b4281949505fe0bec3ae4c21881a21a473392a70116468a15bc04900961d620d1c027184621a4b018fd1056e068caa88c2126921dd47665349804a34d4787844b0b524aa629a92a898433f4401395ad238a14ec6104fd1804e1c6c38e934883470adc0138c23034650cc3ba8343004e21a4151825b100e3f4417c8415088e08faa19c1a3004e308c43496032b5a1dd488ec5312a0d068e15b8027184621a49d8877503450ade611802718d6537c15b94f52a8256b488e866ea3ef2f5c5b38b352b5e2d3a8efcbc9175e2f94a3694caa23b02542eb856f0ba636d422591f70eb90ade6118c6b004e19c40ba82b7294656ec892886923be112420a94c50f963c2215bcc2318d6009c72c82b708923c04024804b15620234a5b87589847009ca198c2310521c6c38e808f02ee580c63590eb1255308ea1980950126009c3ba853512321744aa9911d2c06308c0128d352551308e8e28c22a23b554c0139433012a1dd488e8eccaaa750cc0138775281e19baaa8cf4506ae4ec2aa0c09501260a9c337553b968e0c845af5533a6522f62a7acc6b0fea39643e6808ea69347148f294f48347580c0d1915f003e00740259348a86750cc43755078eb21d5417e8806a6934d246f25433804e50cc38d871d0e32537c35294550bd6394ca7ac04b2551537e01387190e3a1c6c635866f2956012c2e592a8a867009ca1983571bce20aca838775253314c494c5495900e182a873d0e7179d51962408f48a867009c64487752865096e3ab825b042a5724965544b8bd6394c02580450aa1510e635866f2956012c02285cb0aa10d5e35292e112561a9c619829906ad50ce415866f0ce250cca834c8990565754644943d8f92211a733cc331ccd50ce281817528371d648718754a81f175c2e98754a23b1a949708de723ed27de4fb911c924b51249e5883f124a27b29c8d39128c53ade75b8b18878f0f1c9c853db8e1a1e029d2c7691b854e7e1258f48a723188c5c5532197be2f5c5c88b4f215a2cd2807c321201d4c3e5a495a917b521fe1a2887ea5e3092c3ee8f48800b21440028838a4430e6c57a841c9d4f2e2c5918b3d171a3a9c5aa515181f62c1a892cc6b05360a448ef808ca1fb2f9cad88b509ef745445d641458642051275bcb130c462c42741d5ab09023ada732ceb717150f1e26283c695fb2da48928b6093e30c841cf86088347035c0ba9603232a022a06bc09101265792013c02703461b5c06b886729d618c429085330a5e218c8f284e7245a12cca948ef32c061f4c87189eb06863cc48e294492796107c4f889ed15fa2e2c5978bdf17b63b64aa589e095fb48744e28d0d2b4a20fcaa5946c93db51244f649f195aa24e4028913489cf024c63b84b5273e5a120d1c02709ce035c36c86d50d6e068c4f893cb21fa404499f964d28921f2cb1588330ebe006497892212836128c02889092b4614bc2a785cb0bd616a40388f7a93e3009c27380d70db21b5435b81a310d24044b26962b15fa20cc3af942523ce3e5c34789f11f2620ac54295a30e06546406f85211cca554450f86471bd23a0c5894e6597b239946cb51e797be2fb459a8b6717ae32d4a7a93da93e320a419d89f12b45300e5a48b51169e188c5a34afda67e128c40189092b463e4c38f89f18afe2bf49d8957310ab01c403787d089cf009c27386d90daa1adc60190fd13e2068c808964d27965124b0d933f093a4bc43af883309ca0f7442a834323cd4bc6913868f257620dc5f08b3716d228441ae9218a57756cc41b522797be2cd45b3824b27f13a7e2728a3489cf009c87e8c0313e2068c0ed862f0c620454299852f1d3e48b435895a3093a0a6c1a184151056139c10c9372a3635ab45ce4c5394ce2abc5778c52a22f297c5538ae718a5300e01381a321fa445c8d886b713e20f9c3f3942f292a3e4c38f857f24120a7ca9983370f46142c808964d0f4a1f4c9ee8c0309c1445e31786310a6614bc3f389eb296a581c24e9116a3631b6436a9607093a006a87ec869034541d6049809102ea022c7a182a50b4624524f8c1a3093621a419e83d3004e))) (q (q (ReplayFast.packedGroup 6 0x11a430c935722d241f433b87930f1a1e6443082d5096e0c6a4d3c36d096254a43f38a7519a924361d98afe89cf20a4284420780c60cd41e7882b1baa081c10c84e691131b6c36e801e89cf098c17e8a6122c23e444304207879e0cd465e8eab0725018e4318063040e139c4338f948acb190458c44e7aa521f9c70d92872289081e031886310ce081c30f86d70c6218bc27385211112076c7a0852f25664da4916944913d63454259829b06863bcc20a87d3083e30842c1866f0cf220fc5088a131bd2279490e912d0ac92226a9487e7250e48b231ec43713e1123621b8a6506420e7c246420780c6218c433820722662e245c58b5515a62a4c1f38b8d0c7a2cf424b8b228c7b1edc3b0833710564b5485f89c4840f018c4318867040e54a43f38e1b0c7a269c21b92871b3222246209679064243344fb463d90c6018c43382070fce386ca948337256620ac7c9863d20e64cac32091be840f0f9c327944918fe4acc68a820716924c3c59791591421081e9e5820712193456a3189ec840f081c5578aef1662125c5a54207a19a1f549258b2b163a081c21b83211a2924365af890d0faa2d8a63fd61b07ce193c76e8c7f16262f1c8e5c641175931fea2493570a16472c63f94c9978a47fe5888641175531fe9148c69142647fca648207a452348c4f08c69142626dc61d89cf19621d843ea95a728a238a46278fb1102e427464d8cb7168228fc26485250a4e31fc10351cb96722d7c5b184370ec2514276ed449066e20ac7bf91cb14c62aac5898bc717b62d845e88b2f03ce0c4c3b790bf12922784aa28edd1b0e078c40f92c3887241028e5d2c3299e2f4c8e58b2c9387270c9d254cfa796533aaa8c9211a59533ea6795479656550657f8641164d533e9258c8f0faa532658a935f8c822eba961cb5f163e2d8c3b087d5217e27849d250bf9a46343485f8679137544ce3f3935f10ba216c8999656a50f1b6c3fc91338afa58ec33b871f2c85269e70d9529134e44cc38f86db0ff258ea8cec01b003e01120cfc1f3033e4b0a70dc0932cbd345670d8254934f54a4ab889a7226605dc68a4cd5acbe222231ec6db250e023a031c06310ce218c66a40638c7a0d6c431886700c618c441980f719264a7c1ce86710cf246745be8b91179a2d9c58c832908ea0de46f6894b25ea2cd2a3ec437269651f469d81e503f602bc65c502da05a3d8c91c519d8b9620cc02883df0aae58b4285882b0e0646745978bd1298b1dbc60b519da33a51763b08c16a88749b403996852b0648f48d79356a4db4f5c963899e80c718f41ad886310ce0144031926d0b9619bc34f85eb180a29d2a09c641160d4e760118025068e3e4a31ec86310ce18f466ad2b3273a33545b58b55167a2c8c1d08e4717114e7695994ce99ab4acc094860129b6490473c895d084e510c23a9413233a407c38287b7185228ec54193632d66284405a892111c24e7427a8cd4a8872d845af9581163d50460708618a73b0e7c21380a304aa4d8c508818527394ace8f880ed07b64acc1ed8c07003220ca31ec6d710ce218c31e8dbb960e36ec5c3463d8c7a4aae5e68b190c822eca31ed22f141a4aac50684270c7a2c4c58193d3a03e2bfa31ec63d279f19045ac522fa4721edc5e28b11175648bc5af4a0d97522d745b98b0f1b46109c5068922a65b2df45b384751a7d095e5d48b5d16e62c3c8ff82571b454aae5b78641160948be842922e80c751247ca92ab17162dac5838b8d17062c8c5aa832901f60eb496a824b00c53e56a2493cb1f2a2f7a955d3cb24d64cb4955945d16e54cb65898b2f175a2ddc5b0908501514aae8ce87d50ec250449258b2115fe18f631e8e909eab39e45088a17123622447aa84d8a307460c26c4d3f96fa2e445e68b6716322d3c69f8bb2a3e747cc5b58381167947ce8168e791422285c48d889123e61362816d65d14ca2cea7cad5a517ad3e2e5228b769eab10dc1a84d158db63452759c7f52cfd3a7e7598a849b6715fc91e4cd38fee1e8a15bc6770cde06742bc425b804e068c12d86dd096a219c9ba886327ce05d425a86dd012241a419b86711eaa0a8c669425b84b6219c0d1425b804e1dd40d182b70db61b5c013825b1b66008c1a28177003628d4a9488631d3e3d5e9058ee684b71c741a1801d289e1ffc12d4db383460adc36d80271a5621649654d2b8ffe02342988f8a856f068c01385511a561dd415b4d35834207ca695c02703461544010817718d6006c33b857d0ade218ca64455189664a0a15bc2b7003a009c38e81a30ffa246229dd54717310ade0d18027056e1c6c38c804b008a023ca218d350aa216a42f542b7856e14eca259283003d14ee3fe853b0ea9068e01381a31a561c6c38e87191b6605d40eb94f49d3f30847ab93d29ba714dc8168633106604fc0284db3804e1dd46d980271a561c6438e871b1052068c6e986d52a82012c99681771d3e20ca6e9cdb3004e34ac38c871d0e3620a40d18f9b1f2a05dc9e7906910d2136c1518dd29b67009c3ba94c4936b37b46c449978e3a1c6c63892ab136a265c6d989eea98b009c0d194c50bb214dc37554c5804e34ac38c871d0e3620a40d19541012a1774047817720d253142615541aa822b64a19875aaa835504965875b011a0bd443f5541a7860be443f808ca9eb0244045834520d138ee71d884c9a57) (ReplayFast.packedGroup 6 0x18e7f1806295732ae45ef51f38a6214228c6c7770a99460e381882aa2b31db45a34573a5a61b7436d86d70ae6451644493e0a217012436b94e69f931c6c38e808c8ae73f242b9910b2c361b6c36e844b0f1a0234899c5190c25442e03996329f9301247e488728ae73f2425986dd0db6012443985731a82160c225910a8ae71464298871b0eba142417a8572a1eb211c97084552c653f2636e86db1f9243d42c192e1221748143c6808ca1eb1474a714fc98a32538a67bd53d1fb12ae65a48b7729fa2f4215bd0ab012a15f415b808f0f3e3f240738cf71571421677984ab10e540b60b986769f771fe42be8e21250d396e0518e5b0f4a19e43cd8e590ce215dca864f958d421f24ade4f758e0a1ca201bc0370e813d561cd82411ab538961e683948817102c64888469c470cf475f8d5e8f1b0d0c00e829b289e1052153c6d7012a14fc3c6933b054d36ee5eb8b4f19662cd26c7c173063934fe29e8cf59a2a18c266ac7f326ea1c6402492c70d425a0c3ad887309562ba2506c71b0e3a022a4d3c66f012a02446fe965a8eb74a0c3a6c4a910e51d265ea8be916662dec5b2918d16991cbe5ae8ea1170d15163a48b7289b31b6c36e8ae8897b039c53043038686388a12bd2c70d3e1a8433482911c49085ea07871d19e9031e5f18bd50f5e2fa2031cbcb168a32cc595404980c6012436b8c248093018c3ba88631d0e0e74433864f19aa031c3bc87190fe6318c3aa87570a6214d41c182170092030473b80c50c32185c2a28679258e0e14154937508e62b640e481471a7e095c3db922f1711095e6dd91f3141a40b45058a171eaa24b444884d9086e3d64a3e8b04818f33540318e870eea219c39780c70ffa1e34966838710c1031e39780630eea218ca248cd51d0e0e744338d8f0a161464724831d1a2a185c0a8867904ae05cc063801b033e20ac3ff92f925061c0c2398ad90eb615140a38f75060611a65e68b6717662cd45be89a716310c0e42f8a0d1416285c49688910606109c25e83f886072dd4a628b2084af1dd474394491b1e392430b92c70cf2146418e8d151bfa1f2c1ce8dd5247a1c74642821b0e9a084410b81c506721d64234854505aa051c18182571b75386ea098b8284af095c996948b142e224426c9183086e135c0f3923116091cbe031877510c6512466a8e8710ce1b6c36e88592596363c28c872f011a1c7464282170ead1cbe3ba8e872892363c72486170cd219e4285819f073a386c83e890107aa1c0c3978f7597222e247f38c168e5f51243978b3517ca2f5c5be8b4f1dbb2a046758d8c8e5f522c5088a171242224439784272a8e0c4c26b94c51622079c5e24eab8c822bfa397c72f16e9386e30b86790a1651243ba8e87073a386c3818829019203dc7e0920b1d562e445b38b7d08ea321a755d48b1422248448d8ded249e3aac7ba8b529d5739e41bc8475199e1cbea47872e9c3720aca0d8e77018a15140a383de9b1f0e7430986190cf21a7c06585eb0aae476c97e814323e64cb45c84cd580c61dd49f38cd51b1e154470287fd259a4c441304e059ca637566ea8519008a012c2d34dd58c261a7c77685eb1b3314c42a64d8f99aa018c9f387750db61b7442e8859259634ac1a281771f4634ee9bf86129a2b4a7c2c1831d00e248ca66ac06318c61fcc38c87e72a520d149438ab111125792548c1e509a1298619b84dd089e0b0c20d49f1812221840e7831d0cee009438d85030c15269e84292f48f1b1ff491a474d867e3212153c2a72479081e97c820710c212e491e9665054f0a9ca519610840f4be43fe874d26aa5992031c86710c6018c10386d720b218c408e811f1e825484a139327245a45e4779921112120be49e594490fa6510c5489357073a357c99086790a16107c68a883f1422284c50b892113ca224492793ed27be49da103c06310c6219c10389a72d621e341ce83d510624bf44f8850b14aa30c453a857d0cf211cc64386db0cee05445304c8797222cd45eb8b7d169e0c4c63fc22f08420c8c97f4a6193ee29845b58b8914cb391c59149f796922d1c3b089f694c310dc41d8a0b142e24b44488d3b09a22dcc0f38b0494ab43d42d349f180c61e3497e883107aa081cb589179047a4d5c4f8855300463eea3c6c86300c6081cb589179134e219c4198a550db61b7442e8859033e55845308c7f0a32006404687a520fa1c0c3c6951b0cf2321c285875f13ee299460b8b8894cb00643d2843714ca284450b8921112238145e2945b162228a45964c7f8c324d5c1a080bd0729298652285190a960234070814e948b184c30c869f070a038438f8eec840f018c4318867289229141ea83cf040e142c28c8a611c92185c33c8c7f190f2f7c5c88b3517ae2df470e8b4e98ff4f2c68a948b182e28443b08c4192363e2a530c4b11bce0cf4391821d04324882522c8630f9651240318867106600643098a550db61b7442e86672ac2298410392b3148a2f7c5f287d52641081e03196c1040e4d5a522d44910661d7c3e580190c2619e442f8a1313ca5a8c5088de91236248448482d7258e18649e5836d2566038468a823d08d229140468d07190e442c277839310520c7caeb850920ca14842fc873b0e82459c4ee8df71b1d298619e8fa294ab0d6c9888de71272086452a49f7ad16305c5a349f1a4da219c4318063134e)) (q (ReplayFast.packedGroup 6 0x14744ce82171bae085c28e899d068e1a8c2a291af2d0a560c91e43478cde19c44d393b51112384425d9493236a137c7c342178a3a2674024821728060cd48d7882b0cde1a8c2bc4217809214744ce875b0f9600647248519042e1a8c5068dfd068e325a506c6771aa605cc50686e70115354e33b923d2746008464bc2612599085e33793b51bfa4ecc25d82172602137c19d8364933b392435086710cde475c6a945798092500c3ad87fd0e361d3c18e8d150736073c9d1425784ae184c34f804929c60bf4103923b002a1514b429583247a05e44ed862f294d1516024886110e6137c26d84a909563e1cb328579011e1c8c73b42578092081c00a8e4a840f01241038bd5169a2f8c17e8c9704ad081e103850b05fa00540248c970a8a19e44ce93cb17f237546ebd4032d825a148d7923c9bab49dc4fd882f2892375ca469599291526762a286a3192e081c28e851905fa0054024875b1baa500c3fe9665063a34549d981731da226726eac015184a012464b85450cf248ba2a2c2fd192e081ca24850b002a01243378559235e37f4a018f411bae37545fc94d328d215147ad863f085a2dba6eac0150cde081c6fe8f410092325c3e5801929fe085a64bc20705fa160e7248130840f01241038bd5169a2f8c30986a105fa095a103c61305fa0054103835b0b06172c335854d13b7174c281831c8b07005433b965905fa005402482070c261a8433c923d2d0a42142c14207802a276c33b8c250092184c350869f0cf20d1c103949d0b07500c9174347804a160cb4f85d32829081e00a89db0cee172c17e86130d3e1a8cb0885790e3614c441583470c323da49ab8dd50286081a4edd6590c2619ac00a8c2505fa1a8433c8049247a283441591f326c248ba444d685039e218217ec2fd066e0054024918311122f8c5ea8c970a163a345f48f8313b619e45fc8c169d1b0124350866f23e23a346fe4c97809222245f18bd50f4e2f2c00a86010c9e538c5f489db17f22f743ea954b13c220542f29071192d222617e80151112146428e8eed1f064b1c3088a6109ba05dc11c906c9f07147428c80490cde160c2eb8dc69ddb0bf4444851d0a32005402486a10cde47c4746858291130bf419b8613258e113c74a8889009200546038eed1e82529a776d39520e53a562599620812f449404b4e4b984a529a702d475166533be677882e8607007c77642fd802a0124300864f05fa2f8c5e58bd50e0e1e9c1818be913b62fe45ee87d52a96278440a85e5192e19e433785591932274c4908f82992f1c1c7368c17142627540318c9893b701245f485511b8e1f4c3fe8fd902ea19c433b86790ab239b464b8c98860701245ea8b4d17c61e9c3838af314d61a84338886529c619bc6358d4102de142c28c94ab1bfa46bc20592e1060616d47a085d3262210545d8941516ca2fec2398bf917ba0c8439487d5136e349461d8525272d222625a817521d50bf644486a10f964b1c00a804905fa146400c89db1c963812746cf411ebd392e19e882b0e46086443982951c453816024801511121a8417e87cb0032276c5fc93cb0a16512433c8dd727d627ec6918d0d0e5239b45e94dd797ca2f5c5a7945716cd276e02485511b8e46bc3fe867725be381217ec2fd13b6586c9ab49db802a01246128f5e85fb222400a861913b60bf4024801511121a846eb8dc70bb617448c64dd7809222243508015100a371a17ec0151112276c35080490966375ca01833d05fa559a6ebc8890cf21a8c34f86a100922fe49e594490f96375c72589211a7a20bca468bfd0e56088474a4dd7a79651246dd49db8d421a7c96380491b8e1ff42f589db096a05d433b831d10e6140c7b48915089607b40a182c109d9276e2a88c9f003a46742a74889802a19bc0248613235e371c024866f0c2646bca558dfd0ba650545fc834323064c447a085b52b9e0a542858d4110ca4b845fe8415108e20bc23987a513f628044fc8d2318f230ec39493a117a6297c5738aa72a762d7c5e88b891bae1f5461b45738dba1b6c444801d1dd90056024801517c62f5438389db0a16451488585729aa7576476787cf1d1a48824edcd530ae7012400a8be317aa1c1c2b9850b13b6451633c86a117d2531459949db809200545f185730a16146428e908f26fe276c5a68bd5262a095e12b935a93b72f5436e86db240a05bc4ed80750f1a107c97082cf17d257045fc94508ae7012400a8bd5169a2f8c30986790d422fa44dd8257942224846c68b32802b216400a40639b6e32848c840158dba1b6c36b914500c601242b986a10cd21a7c33c86d704ae493c010833b01ce03249438fc1180e0054285839d07ae49dc4fd882f2782423431f943aa4ef512493b5287a90e21ca927c5730d42095c031804928921f2c9638679249e142c28c8e490032023419c823912120d9c5fc839d105e27ec93bcd231a1a20dca0b524f80c6354e02486d7294d018e2b986a10cd219e436b804900c63d7c070922f021e511a031c6dd0db61b5c03188892a61018e2b986a128921f2c33386790dae0124031850b0a320064046890927962fe49e08c171b7524267e48d5280c719e47af9449245e12dc43983d11212023492793cb27823d6c6598062a49f3f248f9522fa78251247fe89fd277d095e02484b304ad4886aec90b525793f8e5f2870717ad) (q (ReplayFast.packedGroup 6 0x1d3405444d989760c0c00a802710c6219ca948b6d17022e8c592890909b22cfc1d98e471735242600a8303004e12ec4338b81164a54a45b688631746109c38c87fb16ae50c419491530e9b451c4a444bb8976219c18147498ffe2424695472f914e10e444d467396da44ec5d1466d9fce2e2225dc4bb0dae472425d80150606096c01386d71eae1ffc77387750cda097c1ea875710524c6a336d23f0cda2d045c18bab164e2d6421087a708ea3faa336c6391a0a2f122b9cd8d171115065af8b391dba2c7a25dc0150606096c01386d7173e2db47ab84ba89b30f3c19a931a89771ffc5cd87a70eea12ac12f875710c620a45d1931b073a181a255cb81167e1084a188feb1649117e00a8bf0868f1cbc5b94303802a50d215bcbc9178a2d146c68b2a84b3024404a93750e32512a103cbf7105d07d6b1c890682f3276c33b411b896a2182087c2f508290436259867281e312dc12c833f073501265638c4d1585005600a8049040e1474078810f02f20cec073811b0a8207d418182b702e60434a8e80c8856f006c7a987f9056e4b1a181c2070a3a03c40bc8015021e046c25d41f586061f4208dc0210d42548c08d4179840e03c428c801502f23e5c0454179840e03c408781f50092005428c8179245a3f6400e804b19ba3d9a0fac0150a3214740fa8179012254a43fd808d2a2e0ce43e882d305a2485c1b486110ce107d602486a110ca576485a91f118664604077833922f20f941b2410f81e2081c28e801500921b5c36d86dd021e008419d80e700361fec08d928703ea4b447e080c90cda05b403a8ff506070b4c1688e1683eb4b1c33389a71fe9046e07386a110ca576485a92d103ea405c619410f8dba1b6c36b82070a32012408795311cd1043e00a82070a3203c47cb808c81e3043c0788015009213641818f410c62046c1a3801a8607136408780f1002a01242b98303280641f43fc8793205a006a181c5730092081c087845f0a16136400a80f10a821d245fc84ab0ff2006c0b986710cf24fac4fd8d231a1a0c0c55c44ab8ae61364024810f01e23d7c00a85410092038443088730956137c271801b029215f494f4573802a1fec26c8049021e0bf22a0d5290e99117e00a8cd526ea1c643f98c312502117a26cc10f01e21a84a80867088bf2b64a2585430eb9043e36b8049021e3d7a1c2c7b71669043e024820708be005436d80f10dba006c3fd95290dae147428596d525a201d43348667070a0a4ca97870310521c643d282cd15ca2fe43a480f7021e39e443984a906020904a1084d9291a1ca46348a131eb6028ca1f44d9905e27ec4fc8d2318761ca41bd8b5e88bf012436b80f10d4253fa10bcbc516222cb4a2d8a29171103c600a821702f203c212bcbd722422cd20bccfbb0af103c60248207042e095c5fc851d0a32142c00a817908be54f404591790ae601bc3a484d901e23d7c31790850c2e14843e986790a824faa26cc015040e146422f808b22f205e4a9e821704ae012426c474997aa2fa43db8a448ae7550c9eb44d997f2147428596d500ea1d249f589fb1a46343455c84d90fa615cc06586170cf20c0e18187050e5a523c7b1947a8ae74fac4fd8d431cf2267c2b98b46933f4fac5008c7913f6348c7fe8e790e0a49143968c81291e10b4a3d44d98e4242ac3d292c9168e2dd472d8bd688bf085c1038519002a117c26c89eb0c6245e409044d988be01247af445f82f2085c1038519002a012422f89eb068e007222fc2070a3a5b5403a804902f2085c12b8bf90a32142c00a845f06b629540228721003a45e43a4952527d61e944fd8d231a1a2ae496493c088bf54a48fd94b882f30124103821704ae146400a86a10ce221940bc817502d2022c6199179108e39e420f899f0d4219c45fc861708be032c5fd8c812a9105e610b86a10ce2081c28e801502f201bcb6a926c82f301d47ca817884af146400a8cd526ea1c643f98c312502512c2a18de4842f012410380150a321b5c10b825723161b7436d8721003a1fec1c2425780920054103850b0a32095c26c8a0d17f21b7436d86d70a3a5b5430b807501962ac452a80450e4200748bc87492a4a4fac7fe87a513f6348c6868ab925922d1c5ba838117ad2ac61038049002a146412b8776948b2d345bd8bd517d22f749f19228941b1b6c36b952923f63d9c73444d980921b5c1038f5f002a146412b86dd0db61b5cb6a8c330032216452a95170089095e36e86db0e321fcc6f284d91562150c484420784ae302410349a780524af2103c257040e00544d392092bfd269e12b8049294d26763db87051c791d6e5eb8d5d17bd15167138d5a84af081c309854504ae1d6c7a096910c611d6e024825728223d7a3a6cfbb2a7a006a12bc25726ad15064fd8a011a1a31e455c873b0e0a0c0e5ba8f6317ad095e10386130a8a005466a86a10d3e4b1c0248619060615e42f585412366095a2bcc0930afa48f22a0cbf906b617ac8f6854d0272050c29085411c7e00942bf942b04c628b41cc87d30e924fac5009637278231e490e457396ea2f5c216952c860700547dd91fb2a7a0c0a2a2c0150d4212ee02483478ff60bf63a6886084af0d6c30c854d0aae038409c8db30c621502103c613040e085e02486d71ebd081e34f80150c3203842b987fb070a1c845224015840e0bf400a804904ae) (ReplayFast.packedGroup 6 0x46743ba86db247905e6431811a82db3b64590411b88be0c0c1538179023605b4339862e8af30e8c304416d802a29d43fc857d1a2e30c42bc816d05461ad4b38928e8ce700e44f58fd90ce614844f58bcb002a2e841538be90d1e117c84287d317ba2f545fc899c8ce714dc22f41798606117c317845f0a66117c181862f13d6117c18180391fb205e4779880508be0c0c08d8d3e854f046c22f82a70ce615f429992a08ce70a9c08d89eb1796117c01c83031fb242c47ec8b7b002a2e845b2867319ba4a8408a81d30afe2c5c77988650f262e3cb538b4c8ce72d945bd8865171e11d47ec8015174219cc8d9852f162e1e4ca0646739fb249f477942a78236005422f83030ce6024c4328bfb054e0d6c2998cdd137a045c02886da8ce727ac181845f00723f645e58015174246ccb06456fa662440a08dc9eb00720c0c08d86730ade33da339c11b08be0c0c6e38ae90606371c01c89db1009046e4f5845f00720c0c317811b17fe14cc3394bff8a7e14f47ec8bfd82ea0c722b7c7f91b8d0a9e049853f054e15bc4de4bfba54630147794ae98bb618ba4f5c9eb29a2117a572cf8d16ad27ae181803908be59d400a91b31dc91e4ea6c8f970f2640b44f54ab9aafa5022558ce55178d29161b68faa82f3074c0e7817919b9281e5ae8a0d06f1276e22f83030072394c5038ef3002a21cc4ed8175063a19c401282a320e9281e25a944f003e27aa4edd22d193e337226cc7e109b1267e10a826090ff4dd43f9871909722ba21abc24b04f5046e43f8fd901ae12d41ab811a90ff1fe44cf435782ea46541ab808b0f2a21fa1abc3571911267e2be8c2f2baa210414c879e92131c7454247ada2ee498236ec2c3054919ce402811b1fb1192618887ad102d1366128921e89571e9c3ed82871b865a9464d4469866a044c71242fd8f5a0c3c40b4259999e2d7a04bcf89220a2cca01cc303002a00e4013825b25061ffc17b8863012e096438c94370f464ec42d287d10c6219c4037923284b300e41818097002a009c04887ff04b64a0c17d84d9012a33d204bc303002a00e401380970eea096204bc095002a00e401387ff06064a0c17d809104b613644319449096e12a4239831d02a237043ba944b0e0620a438e80972b0e0bf4234848997222d541949249170511a604b848908d2598c9b29363142e2c0c59c8891226e0e7454244899d0e482c1ce8c8726ca4d8c59c42fd8ce62e6c90584aa812f12245b94039812202541818015133e025c5e58bb1174200e45f482fd09524a0c4308bdd0ff6438c17c8be31b561ea450989d51f6215643248e23251248f2324c4a910c21fec5f1928317ba00545d08dab142237a47028b6485fb00e443940a78cee276c317403990ca025c01c8303133e2ec4048809505fa5a5425b87fb21c64a2491e80a70a0618ba17ec99f012e2ec4181862f012e267c5d88039171e2dec17e864917f22f542908b3317ba2d948c9824b124e31e46ad46498ff63bcc17d85371b890bf604b80390606267c5d880951dee33d201cc0970606267c5d8801517422f2c0488095096621848718039067a0e6c08b960c8073005404b8ba106061b745a6899f10ca2e3c5d88b6517f60c8417e891d214e15445b2801517422f74a948be30faa02547298af3156602445ea8bf90f4e3bdc317831d011a14840a8878d1c523494318841f139a03dc5608039140d0bf61818551012e2d945ee952917c631e47024097860624243fd809705f912265e68b5d17922e1c5e287af26c5029e04a8d1501e2023204bcae50606025c48488650ff65a545228bf908be3bcc2398ab9014e2ac432486450c62044458740a786061fec77982f708e65a544328091012a1c84a8b92a70f4a06044158f97063e2ff441789f918762ffc72a8bfd105e27ec6a1848913f230ec50089e51a460b5c6008a9315a62d545c48b3d06f230fc91495b92c9e144443d80fd014d300641789fb1a86281444889f91876348caf58e0115162ce45af842122da593a5ffc31f1c022d82572c303012e242443287fb2d2a29145fc845f1de611ccaa68ab9802a2db45c08b5706520eaca5e89f918763802558c0911b660232522c30312121fec00a92830e320bec79d875c9213025c04a83031212117a506cb7316ba11d45c34909a9d618c42978d14812f025c2598091012a00545f88ef321c60be44398e23141a0c0c25980152a5224245f88ef30fa61544322940716ae34845924a0d92120c0c2a8952916ba2f24647870d1a422caa484c303002a1544ab24097860654a40488095148a2ac44849311067a1f4c8718097127221141ce86451792303c33789fb0ab258fc5e249099562291418186dd10ca267c3228bfd06061544a948ba912122f246478c0f0e1a2832558ca4506061544ab14a45802a0c0c36e855110ca54a44cf8b95173a2e7ca038b3f17022ffc96087d5141b280463c8e8a933f005478349098ece2f1a3a6c3ab18011d264328b868dbb0cdc22980968db7172c9b64097812e3a5449546d78846314226cc0230e361d74281923c89770c4caf94303802a1b5c36d86dd24b21b5c00a84bb2a521fec18180270e32219c43184d9121248fc56887750e92537c3ce8e770f4a597450b88910e9a18e45c18b5901522c9a3a6c74d170d242600a80270e321fec12f921a8e9b2d74595832908ea))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x3eee6df884d171a1c6485e4fab99c624cc8cc4f95879e2d527c6c7b71e1507266ba81c9022e151c31a4f119e222e6a7c1c7712a9d1ed63da88369ecf0d541a8818f057a465a73fc82510421dac6fa884b187d2be63ea93a485071f1cb46404b9866211a022c24b109e3d2450f88232431007e19192f2803b12041cf83210505006e7b3801d003e006c02580451f063d9c7438e7f15f2219c434933e9cff39fc8df801d003e006c025922d0c6641cc320932a9cff131c00f801d003601149168e7e9f1337b44a584d49f0720c42d34f679fb2007400f801b009648b43198f669ee701bc14c92a69eaf18642d686169ea71adc4da45d18b4e17442aa4f45974a1a3c5f64e979d2e2df41948b669e7718b40ea941a941f0ecc189822f090235ec1908df1143e4bfc121892112362384219843513660d543848a0e83930f6c19a8e2f209a072469a4f37a5623fa2783d2970eb13bd641491e109ba200420d8a350f1e3cda779c5ad06d2531c30886ae8fd3159c3f4877e9a2334444174eed95be005457d4ee18d821ae45b4801516b53ace0f2818709ad3a7e5b08b690fba1af44264e8d93e24acc60391f10b5a1aca745c06f0d6539a620f8e3a9cb71c6473d4e558c822c5236bc4250dad394e5f686bd1781392e5c38b5d161e368c5b94e499faa2fb271ecba9176619fc5d34e25950a02f474f4e23a8de2d9a708d493285e022ca559480990b190458649ef866e20ac642871b13dd00e6ae18481007138165aa91eb16cd375e20d8415039e468a5ffcdd717fe2e52700d0d712e2547a6fccff728e60df23d7cbb917821ebc5de4de59ee62e9a6eecb5b09022e126ebcbff1dc1375654680749b8f25c47fb4dc1884e20f26d9cbed196a21326ccd0eb22fa105a6b4d1e10a3a301a220c8371076163c0c38440936b35ec24089b5143d35865ae86bd16b5354e5ba89f516ed34fe51a84c29a57075494d4d15968a2e1c5ae84811b1134161a193ac98b319045da43e396360e8c190836d0692246c4908b3707be0f8c1178df906aa2e94065876f10d22fb43db8c59212933de3dc8d6099eb08bc3b787b7215133864348bec99bb32bc40b89dd056609a49994cd5978e39445e74ccf97362ee433d8bc4993f3c8c5e08bcd0cf62e8a377cd4312de1bbc1ac832710ee10d444d4c978e2a25ba141c4370505323688780ed108a322685a8c318a3a1872617c1d50dc9251606f89448a5b14bc29686e58dca00543754c018a663002604cbdd189e2f8a600c6df0c5d2ffe2f785ed174d2fee808964d17eb18e453acf7b176927c607783db258a053a4f5c3a7049632346fa49db8bde2f0a4dec111269926763208b1a92270cdc1b291e301de0b4403a487f843620a477a879d0b4a1e8a42dd67716f51e4e21b8313234e133a0dac437090235dc0da8a17123637b44488351233636e236dc62f0c661b7c37080c5008e48b43fd8ef48d2f1a5c50f86db166e2f84386835d1a411b6e2628c2b16ee50145904697a60637a432294751649164e09c8634876300543c941b1836606c41bc426f84de2f8c00a8beb17aa1adc6df8a1d0e0e2d945598a6b0c9e2f2c1d88ba10066025c3eb8dbf143a274464d8e811442279450f89210f4e1c1c40a86070e561794287919103f6401a1d8cbd517c600545f586b70c9e025c3008bcb0fae36fc50e89d11d0228844f287a7102a1794031860684df164c26386b7002a193c1d88bed17ca2f5c8e9826e8763164c42d83b128a60ec45fc86da87631a845fc86b7002a0ec434b91f11ef10ec61d884c517f24f2c26386b70c9e09bc5b18bdb1a422cc242dc59310b621fc47bc76d28a521fea2986db8db6131c35b864f1ea209be3eb8dbf0c0e1c1c3d38e35143e28745108f0d124227444f2872b1d02326c40a826f056616dc8c882d91225216e350885b0ebe1db45fa86d90a6e53cc3098d6902621464a8c485b8d6e0ec443f885b2a6d21fe35b8593076221fc1ce83a50d421adc00a94e302624c54285937f277216bc40082d111622d1c3038b4a90ff21fc41789f919c63ecc6df8bc92c964da463894e30a3253c243fd52b0d4221fc1d294e890ff20bc4fc8ce31b7e48321d8c6a1002a2da45f38bd910fe52241d891f1163521fe8e1885b8a16538a3c9c6d50a6e541a36dc01527011a5e5ea8bd91fa2523471a46078e0e1e9c9dd8dbe8b27005443845418ff65a5222fcddd06cd0c0e4f0881e85472c8c1e28b0682f31ef434b41738b2639ca08dc73b19c252f201cc7071711005600a811b04b600e4181802702e64dd43f9886702f2117c88d87190eea1d5c15186708913181c5b642a385464ec46a5879c88bf1c6443f857d1e8a59c4759431d97462db45ab8b25054f109c054806d107905ce00a811b004e0c0c612817282db05b45ba417388be216c0bc811b054e005412d8027060647148f2817301261b6c68a9269063905ce08d8303002a05e48f291c508be0a9c433809304b6009c36d831d02a205cc0458c852892122419c8540891312245c045418fa6512410495a126c615045b146db8eea366222fc11b054e0c0c22f4489970e2e345b58b890e0e122235ac8f7174519cea63957488bf218425c8093002a27c401342a7854e05e408d8015004e00e4181885b0eea4b2c8e291e525510a9e08d801504b6009c01c830310c21ff464f801b003a) (ReplayFast.packedGroup 6 0x47ee04991fb0985481620a841b235e073c649801b23f71b7c31851ed817e06640bd86d52d624a726a7c3371eba111c2de841520ea106c24d849d0036324c6a7500fa01e35ea8f5cd2d23cb35448e851e3a3c20d847ab51d78b5a186289cc4ad22714746189876f04e947261ee8832a22b3ce4b079114a38b024c04a84c08ba32d443008775241614dc0288dd30ba21d528dfc67b1785316658d8c59179d46d64348b929adb1c142878511006237a42f78d590fba27d447095d7109a080c50e8a2112a227444f28f6b0cb632dc05c85bf10fa241c4b4856d0f4e3c3464d8d6d194533763b095b90f7633728d7c41b082a073c26151a78fba46ea8d2c5a3251946763238b0ca33712d4259801aa3331af4933519781ca022a8c9c6130c2e14748b4844b082d462e72c8c6b0115460621b93909b6736cc5ef517d97c22e4c5b48b371d522dfa236c33510ae0d94542823908d945b619a83cf22c202440e98263242107c60d081f0a28f0a84b1251458cfe3b1c78550558e1e415289dc531226f14642a64f3b8c663cec317513596361f5c58a4ee59dca53da892c01b04c2571288ec2d10475446e88e941a897b1c643f984bd1b89442e3b68bb8a02f1c642d2928d202d441635e96e0a1af1af45cc50ab97b22f1435e8bb8a10b471c52f507d89ce0d8a83ac49f08291fde3fa87f7003541ce24f801aa0db4d4c3ae94ed15b12516414871b0e3a251448f48078eae3b34403502d96b619ec5ae50238b5e16c430950178f121d520b4c1690ce9402600a8ba69b472ddc5c58b611b462c4a77dcbb31c7a2c2c5a08b2700db35dc0368efaa00f2c443b78afe9fb32f143b78b2a9f932ee43b78b289f7720cc97e8fec86330b0418c4f4baa224e6433a4f3f879a413277ac7d31e953bce10682609cab17bc9234e45a58e47c270bc5ad03521aca6a2c229001a005c1a8818f204529565c98015170912f66a587a2852b1b8436f801a81e700fc0208e571515038e42682eb10a1030e5af876116c1023e25c801a811b114c19b886910c6023401080e30e660a5404780e701860d948d583cf23b620c40398619097a05c452a80bd812a130a047c295011a218c434808f066e114c70b9689017a28d477380f30986351431840f3811e023448980e31c2e0084b4480f30e665ac2079c33708a6106c139806f1c89038e0798337011a20ac4898021011e114c0618e172d12038c20d8e4504e61c649154e4580e60b1c35780989c2f244c0468021066e114c8d5807300de1abc91040c3852a0234489886310d20cdc22980e71c2e3b2cac985bd0986106c04a80c322dd03ce046886310d203cc5c18bb5175a0a545d584731cee1c64694cbaf12e62c9a544c3cf06c92376760861681e7218c489808d10d2023c22988dd052a11cc079899d179d244e04680230042218c43481a31fb231ac90294ef1e7e423a14ac08d00420cdc2298d29017e425c8d540f39ff23b9c0118021066e039c70b836523560f3c03982d10586298430b8dd702a205c433c84c3012a16043cf95bf1caa28c450e8a2512a222440798b290bea197a079c97325ea2c42046c86310d2023c19b8453011a026414a891306ca03ccb448ecf083628d4722878f1bce130c6a281d30c623b9a489c29504b6023404c886310d20cdc22983cf122655d4038806f1dea20aa489c33708a60b442de823b23d2106c6eb8f95004a084c0e780711d9e130c3d180950b010a5614a808d01320cdc2298913151201d43e780ef054246aa544c08f0b5e16aca718051226a2a22761c0ef1865244e14a808d0132114c19b841b0ce7184c30b85af10010a5604680990f4a218c434808f066e114c039806f0f920b1c48991e908363e5446e8051079e20c40ba8c9329c6130c41580950e063f2452a85a7288a18c429086b7231e2da459b966f17c102364318869011e0cdc2298fd91d8619cc76086ab0d520b0c14a805106c63bcc04583cf011a20ac0498505234919ce339820f05863eec07991aa9fb31a840d14fbb80de069c8d5408f866e114c1ed836501d2474412d80df1f2a16f41b1408d866e05ec51a84c31c89022e047808d0116006a7cac33708a63e527b6ced9165532a631c8ba693df16f48f44997822e3aea46ec86310d20cdc2298b8714962a4c5c48b9311ba0f6c8e8836304b62e041108b850cf61af42f7920b171642f43828761109a287c50e89211bd223844a8872d1ab227d41018f6b0cb6143c31c85bf0a5202e480448dd90d22e1c58388dd13de2e147dd8679013219b454483cf16aa57d4654886910c62e4c5c386bd066e30cc7b6899710552a2619b845306c60d9454485bd01de3e5697291e893df21a45c3886317262c1c46e866d1fb22e0c36086a1013221a44318b9308a604c4a7180e701de16bc4f78c3312263db47ca4fd980a21a8404c886910c62e4c22986130c2e16bc0778fd5122630cc1e78b5503b61adc7b64fbb88a621a45c3886317262c1c19b86bd1fb23eec50e89510cbe19040a88b83083628d472285bd1d960d8c1e784c29f7721a44318b93066e3eec4154fd990d2218c5c98b870d7a114c5c48337104217d42fe85fb10560144591866d1f76287c6f48b831526292c19b8fd5171642f44fa8d590efa37d4290824110f22d54317921112be351425685290b6a006a7eac5370eea30947e0cfed0b4d)) (q (ReplayFast.packedGroup 6 0x4bde23a92f69eff3dfc5838b23075a2d5286ecb5917662eb45b78b2721ba2e0a73bce771f26022a979c6c916b212045c152e58ed239ca96fcb7717762cbc5898b8b178e0c4c6d852dd8d7a2eea969d38717393d167a28bcea5a3449c66952cb84821d72072c08b01ca185a962c7f50b4d48361a1920c9f2b006c3fa8918834f069c76086a101ce0b0c7ca44bd8e3228b425e52bd90520e5c10c9160a55b03dc72b51f5883e012a8ccc0ed10ad460633f9198a1eb0c8438283a10eca4172132c20d04c941b641a83b098e70e9c6394f9b866e35a66b4910c988b197c32d818509e6311201dc03b004d3e164248e089deb045c1ea833d18223bd42a388329ea7009ca718ed10a3a4b82313c3b3115a189c1864f3b9b9621ba232c4651f093bd61ca814d029659f407581f29da3042c350813101d6012a6b8c321045e4352639c437064231ca4c8c7751976279c088c11126451d1e6b883508b07160c3a38990992b1dd429b8ef51a99200e1ea9059182214fc40181d7192a20a456a480390063b4264acc110a7e41640eb8ad5192a0cfc1a0906c9da34d4c3168ed09dc3075ca254dd39ba6279a741c95312b6240c453887700c2328c35f85fd0b19384696386130c2e4dfc28e88009b1f19045894c718c823ada002ce83230200120aac15516062ce41da8b5498d72d747708b588347068c33b949326ad279e79d8d4c930f042c1d8c01510dd068e01180931b1d042e08583b103463b9a489c82906770ce419d41a38216009c00a81a324164ab41d8c10b004e1dd46128dd307611bae52494848b071c6c38e808a868b01c476795d88217042c2c194e28217538c434810b171a2e1c00a8b930dd62e0c5188a1f12420d142858b890f4e48a45c593e70a32022a375c6a110d200540858b93171a244c59e86130c2e2c8c375937f019603ac0ba81f31c222e249a4822f13ce3632085c6a110d2244c00a810b16962f9c635861302624dfc06580eb02ea07cc5e98c7116620ecc1178e1116c6570c190898721c1384608b8f5298e3042c350861317a6142c5e4801517ce2ebc3608c712796344c5ed8a1f0ec2248439487a521e931c63508c6b0c2604c4070810b002a4f9c638808b2956379c27e8f9b2786182a635c9130dd71a84b2343458d4200841a2410b8dd61a844348913002a184c098850b26fe05bc0ba916903e631ac7088f53288a1e9c9a49441090248a408593ee9ea70f54419854b0299384600a83e712261bac350861326fe05d4098916910d205bc0f98c6b1c221f5c09d81391ea60c4c9948bd1288a1da47178833276e00643d28f0c9ea704c448986a10c264dfc8b48139027603dc1f386eb02ea21a40b781f31c22142c3eb8f531c5e20cc3af8b2d1656565436086069ea747d44198b1f1ea64fea708c7d7168e2a9458e4c6b8d42184c9bf8177002a4f9c28c8e108dd7244c350801516a2184c9bf817717b22cdc994835d0a322f849f3808a868b00540bb834518d6447c7cd86eb250241a2133c2fb04cd43be3ee9464808b1ccc59e8b1d16a243bc2408044836b0c841d981b4a5630c8424092fea5530ecc614843719ea2842732ce6517214a8e5a58b3d12e62d1a75bceb7163524369518b07121a2c02951d2a307720ed459152a3967a0efc58e504b96ba2cac8258bc8a5431fe43fd801aa37f2f143d38bc8875346fc5d241558752055459e433b866a0cec9a98f06a53f159c96e4f91872a0e4c7c8802104c5353e23a8d4ea1af435c5cb529d977617bc5ce5297977217bc5cd4da5975a36945d7528f976a17d45e15289aa122e92878cb8508f62dc2064c0c9011504668788b46808f046402349db93b62e92943c51f0a9949f65b18b8d1792484c5de5277975a1b245dd4a7d96722d7c53e8b1e9e771dd429b8c250bba3cea902c33708a6293420d80bf03323e52552c76f0f4e370c4f089d1193609fc4f18d3d1d1e27a444889df19c624849948b4d167625cc239848116720cf43bc8313082a0adc20f8a3114522d045808aa520992fbe5f789e29a5f2c741de8aff1ffe3ff41ce8b1d24ee3f9408b904d10064c2c19f92051a5d49de253849b166e02045904e4f8fae393a783cf070ea936c623d8db1115340fc454526d875a4e7a934c769166549869d78f730bae46e292cc051248940165a090050d8200545a8524f9bd637d2922cfc10c5d33b66768b78a47f03dc05d523d86720cec045523b81d20f341b2522f802a1aba916c6bd1b7d48ae29b863f17294866b448364a42f0f6c984520d868a022a904c5d903aa006a8a0d14106aa005c1ac8327086a44aa86dc765113e436c89546ef876608bc3b287051a46350c6fb872d22820d542cc850f104a1bba869c24104962da41ea8117072e434c902c52f182123fe19a83d5209a1fc447f81c89d8f3b1c41b51fb8ec21f7caf38814817b024c05e450d90f2143462851ed866e106a87dcc7b1be9353e19490fb1fed29c63ce85d70f4112fe19b8a7118c612fa538c337053e28d420a84ad05fe324c6a7836914e20d927fac79d0f4616942c04a71812a0cdc3f3882b0c6608ec88e871f14e201cc2c08ff49a9f0cdc51a829f082a12b464984b3017e3e4c31887e7285d12fe19b84bf06c60d942de84150836073c8f6801a897f353c19b83cf240a16f4150836910561c7c04594b5017e105c8fd84bf0035) (ReplayFast.packedGroup 6 0x1352378c95d23b62c145b986f102d92576743816c8d3b0f3c19a8393197a074c942459b879e0cd412e8393197a09260e9812283233e5c045418d96e61a745bf818d049219f45b8895d16da1a4c5be819110863b444d0419182da2dcc34e8b7f031a09243498b7d0cfa2dc40858719105621a45b5859b0b0e19e409388472bb2039c20f8b3b1c022c847f58b74831b19e40b681810d2a1a040c6819303222df45b8886902162dac38c8c331056049c18f80e7247a2d4c7008b3b073e42bc268469d96e6005434e8b70849309245b590db04922dac590895d16da19e40b68e870c2e184c1ce83d307b22dd491c80cb0a162cec73c948f0ede41dc84a424990922dcc263886f049226865b98b0502da0144378cfd5134109260b68e87073a131c424920b07aa2c8459d8e7916a638041898c75049217943f18d671442279440e876f16e909264ae8b21062620d45238acf151e092426a84cf0de210cc6288c19048e37c2124c94b128e37b46718db92426091c1244c75898e05b46c3894b1bda49748a780f719762dba4aec60116e619ecaab8b7102da042c38c9585127f1dd44f346f98fba412234ec67f2dbd05b65b98cc5160a31d45b58b7716ea2c8437c893f10c605b45be869d12ba0f6c7464cc598ea2dac5bb8b7516421d9437c801516e204a41df886302da2df45a98f8d2472092c8f58a13045a0b6c9cb4c7590ce1be65bf893f16ee2dd4382959b0ec21f745be86f916e2042c3508c75198a2dbc30993912a36142ca47857f0e5a4d244db85211962354a662cb770fba31d449f810b22f22dcc4348b6b0d4218045ba8a47159e2a3ca71813116424e4428c919706262ceca4780e100962974582841f129628a263ac86918ea2dda4d0c64116dd1be65bb959b16fa21a45bf8b7716e61af432787dd16ea1d8449f8a47159e2a3c5b589a1143e28745108de912a227946a9909d0a4233145908c752d420c4caee8c110f761e9c40e8b6f0bca1be42fa8c370cb6197c2b6896d00c2054c4434cc596fe2dcc3ee8b750ec22c143208b6f0c5e18cc63a96a100a2047c3d386e916f2173c7b49348927f519c6628b7f16ee2dd48bd8b6b127e5674590493fab0e33145bb917b16a64dfc5b58b7311fe24fc59d4cc590ce009c5b88b6d10c62df43428b7716ea1c145678a8f16d62dcc91c967b0ec2305c5088a13142e143c6f489e511222c84b50938706261f843ef8b53074e092c6c38639198a356a8bdd59b21b721a45be504987660c84240939e927f131c0138b7110c62dfc4d08a1f127e2dd24d0c6bd264d24fe5b6812916ee1d843828a47159e2a3c4908745123644e45909243076626cc9b2872d21b603648a0469d96fa4aa45904249914e268434e416d96ea1d84189893f20922cec1248b7d247205b476f89e3083e248469e8d2d1d1e08846d38b7a84932cec19a8313098e1d845238a8f10c62dcc5bd8e8f07824e0c5008a05048209244f288912d4220743dd87ad08e64e641c9504986262dd43b087050e660ecc92190ad24722df44318b7b0eee3a3c4fd8a011a46279468d8c790e5a207413e90490e7524fe00a8b7110920db45ba8705148e2b3c54787df0fc24e1c5bd8e8f140628144498891127e107c8bd8435086e32cc67b8b7d0f4a202c453884716e619e435f95faa2f71f7c3f0938716ea1c1459d8a8f159e0db44248b7b1d1e2814448893f083e280c44989fb1a1a0f043e98313002a2dc42638a4716e621cc7c693a3156a1e943dc87bb1016211c4458679031645dc8bd8700a7470cd45478acf06da21247478a05112224fc20f822106c64e661e695ec927f0f04189904f09ae06cc49f53878faa2de43998b7510c62df495496b116753a364198b3b270e2dac5ba8b210eca2d4c12583a72b3a2dfc4318b7d247247ac925822d0fc24e5c746854b180d4e5e00a8b7116a60e9c1898a47151e2c145b98f8d1426285c707c9e5112239cc0f18e0ea72b01447ea5391ad62042a9c3c86910ce4dfeacd8b7ca6d31fbc9b4536d8f7610cc11890a318714da6241884ea6cf302c6878c28a6cb0c9c0698354a6c343a43958729045214329adc76f0626361c8bb87ad114e33dc73953578e361c74a5a47158e2a1e029aac1d526694d4eaeb96d2988b00b46224cdd80be3372492c83512494d3638295a48db7005436d4ab995722dda958c39f256147ee38291faa4971c14925534981ce544a934c76724d11e4e1d987929b8f0db46e3488983a22222255c76f09554cfe91e968e897b1fcc25e47e98e1a1fa201cc36d007148ee0b894f4a2731d84adc5019866a48ea26cc76109b13cfe19e91389bbf0cd479f43418fe6377a0bdc0152031039e19f817a8117039c045416b82d6022a0b8c1710115047608e808a81c3038404540df81be022a0bbc17701150306060808a818b031404540bf817e022a0bdc341011502ae055808a8047008c0bd4021804205ea090c0210241048e01081228d6b2e745b693fd0d694cee3d4932ea2ab0efc8aa5331866a3cfc08b87f1096e4d9c318532d960e2bfc7e68b048a83025404886e50a8136ce7298db2a6572d0c0408b70a64f2134699949ea5e32ca49788bbaa647532c5f65315970a17bc5c0530f97222e0c35c8ec69fdf3fbc3175309979a2e440f38b18a6071904580438196860e045b852f98aca2f3218ec31d1701))) (q (q (ReplayFast.packedGroup 6 0x4c3a8c9c647272137066478bdb23262c4c6e091caa327464c6c78d7522cd464e59792b1273d37068c9939f14ce0d7400a87d50f52323c93e8b13165e01b48b39243079e4cf46e092c2a67b2d84533835d191e005493e8b1300da459c50b889101524b0e73d8b76a3274e7c3ea8d8f165e464c6ba916725634aa499e51938faa2cbc9cf8a6706ba323c00a927d1626490c8c9806d22cd464e9cf87a90faa299c1ae801524fa0f3c8c98b61054e05b2921cd8f1065464e533835d0fa631dc9cf87d516260efc18983cf16c2464c31786310a0a04843915193a73e299c1ae8c8f03ce1f545558a630fb6005493e86b72326285450b889311223efc26b8d8703c64b0a8c9c7a90faa299c1ae801524fa490c8c9883c95ab1b7c41480150fa6218c940927d10ce4e7c63b92b11662363c6ba8ad522ce31ce5b18c7326794ac66c787d310c64a04647801524fa20cc36f8c7710ce014458a8fc121761414323939123c61e34391527d991e3ee433f87d51775464e36f82950fa621744148867273e218c9408c77002a107c21b84171d2a1e348b391c1235542ee5a58b8d1aee0ed450a8a17112622443e9843703ce4d2c26b84731022218435b8700a173228494f8aaf91a6058c3314a679092363c5338aaf10660f744374aaf8fae2abc5e44f098e361c740454aaf909244d43eb8aaf09892bbe74384df27ce08f47088f0904c21d5c414919294cf1f5c262884921ce299c89a8aaf80a23f549af4a67821621246c790e710d242e43f187e50fae20cc1ea83db166243b485d83b3045e0c4c5778a67155e131c93e8b632b86288451292b113ca2244219935a9dfb248477e4d8f9b1e1dd4262539f971a1f545c55391a7fa2e720a3c19f01c2051a8fecbb716562f245e28b5d168a17d43d387071ae1462e2fa83a3064247f26c7d18b10c6363a99ecbd10faa2f4a97fc42125fd27c61ed89f086bb0d745f0530fa61e219c1ae530f90ce2f826c7d4490eea4a049e584c50ebe363c5f38bd317b62cc400a8bbd191e3e345088a17124222443958df704422d2c9878867079e52446d3841f16622e341898a29162a46645cf86391d722eba987c77517b62cc45e98015177a3e345088a1313ca37a43a28fb927961d7c60b850b16c6092c3a0852110ce2e341d392e5062609ec2f0804d0a9d363ea248775250213143af87d50fb62f845e88b2f002a2eec6478f8d1422284c50b892113ca2244aa78e0322ce08841168d8f16c2219c5978aab14c62e2c1d383131ce6361c82081e5087655126c7c775002a2eec5e88f8d142e22445978335079e369c1b3841f1b1e2eb44338b8b062628a475c8b129b1f18e45ce91991b1d4a065ef87d517c9462e1ae877517c13a4e19e8f931d2532d665a8bde9aa728044fc8c7919c6365c6158d529d27379c8bc918b02ee3cfc33a911f00364a04749504d867a045c8269161257a0a849be9313267a17543d151eb96ba2f3c8738c2a994332842b6433b8e3220aca36833a98db31b451a86710cea175400d4c6d82ea31b28d3c7d71d013f9e8b48d9894ab1ae43608a549f3b037400694ba9ccb1b1c36588aa9bd7469c6f58d588d9b1f8c3668e349a9700545c98d4b16aa4e447324d4b804e2e2c00a8b9306da352c50f8ded1bd24acc7bf8b230496371c0b6833710561c0c5c590bd1f39352e00a93f5172528b65c48fe716462e4400a8b851f1a282c4998a1112421dd44c88b830bea1ae4987865f0ab205448f587570eaa14d4298920b17123f9c5918b91167a553c5c68a2d0f462ab46a58c21241a595c20b51eb8e061cac905822f16792a2619a8a889f4f19fc7d34e0f9c1e18145a64e0f87be3a1c58e8b3916922c0459e90cd168e1d941258a3f150e0c4cace8b51002a218c5a18b45169e3e348f587b71426285c11682db1c1d4e6663d8c64808b2d2458e88490ed201129cbcbed17262f649548b36a70f48943d59518878f0f1c8d48a1ca6ff3e4c06f536f833239f2022cb3d16922ce48668044a6731f84b6452d392422384adb832116c543ee5c88b6717be2cd438290fb1d514b162fa91fca4bb1edc7485243906a2f6c9698e6c88cf3ab42334e0b9c1618aa7f0cfe102d948e638c8de6a437370c900ce4d23751dee33f85f5228a1dec92351a99a463434394883720e3142c838517b852a3d049b74f2b890a3caa89bc52f226d450e3a082e90e75446e1e6910ca1b7480441d4f338d163cca857c17518590e466da811d07221c6c3ae50779bde0f22824c0ff02d9325e1958c96822318cc31781150222446a251c4a3094a006a7f5c3352a1d3a3699c8dde93e303b44f891429cfb39f40e680209cfb556c0e68022945f08e41b44561816615823f6ca2f0fda46a2719c3a5064206fa6b3c50b0e2533163828d231a1a25bc696834b107131d608f950a90b705b442d4b6d8eea38ca4d0c775100614dc55e80512589063629b925882db26840c6899102d90636ac3818d1341291e3e9921a8de30f4c743418d82da0c1c0b68b210de22cec0c68b531b962dac5238b7d18e62dd2523c16d1b962dac590886316e62dfc700831316ea291c3b785e50fc639f46b34a4796a6120459083130de22cec1d08e79148e2b3c5478b75291e4ac420f84331da22dc490986bd144228946f889e51122091c9ad46f182da482c3784b058fa60dba4aec47f03be) (ReplayFast.packedGroup 6 0x43d44e245d18ba22da2577c0e10c2d28b60e7802093770cdc39091e301160da24cec3371cee0a8462d914692bb1e743d085d70b012466900881c911b10546eb91af05f61d5a42fc415095e12b400d46d3815205b22e8c32111b10f8e8258bc6839331842a44011966e04645a88be7002228444908d8d17b104660088a0b1266284c4ea89e51422248457d8a7315762f9c0368b3717b21e9c64d8e810ede04645f681c91c063eb41ec8221044a08b4279858b1eba05b41438bcf2abe20542f283e30c02018c7418db687c72f3c5f687070f4e2bec5398abb174a3d140ca88330eea009c5e189db0d7e405208cca73011a05b40368be70022284c4ea8bd919360a140858bc31d0215a455d856315f60a248128b370ede0d245058933179e0f8c33d86010bde3dac7fc88690ba2046444641c99b862e4a008cbe703920f8c5f687a9179e2e9457d8a7300da2f643e58f8d13762f0c33c86950d262cdc3b786130a1600647d089b71a46273c4f08c99193640f4aaf88151db2228c03085e51726242c4b6856b0022328c1f3969329350f8e5d283e30da62cdc5f08be700da21a45c98bd90f4e42b49258b5116d20cd464646d387c601b45f38b1b166e217c3698b5110d254cc5c946d397c22cdc3b48bcf17ce01b40468869172644c41df81e717b21e9c40b86d313c6107c4908e631b4d217e18991b487c71dd45f3806d10d22cdc42f8b9312020f8a42fc85f106624648ed8fd4923320cc4c883de90bf2cdc5c98bcf176a3abc1f1d53316a107265f381c907c6180442f8bd910d22f9c3d38be1166e1da44ed806d172622348568b51011a04640b6488d97c244c404690fc90bf01b45f38bd9166e217c5a893292369217e905969887c72f3c6d58bec83932f3c5f38dab232504661e78b37179e0ea44ed8bc30e0e1e9c57d8a7315762e4c76c89e313be248480a872b0d6e3fe411081c908dd01b61ae8a6702322ed4b6e811906ba299c5da8015175201b46c7883510ce2e0c1f18b59060e240477d477b883e41121f1c35d02322ea45338bb5002a2e9c33f8baf0f5201b46c787d317062c9c1f182a702da33b43bd8757259a1c7438d801b096a48ea3bdc36d272609821f1c35d0232078e5c18b2716824aa45d54119911a04641f181e321ce1d464338b8687c7299c7da87a910bd078e533806d111a04640f183e3123220d474383d3079e2db45c48b3d002a36343bd8c6914263c2a1f1c88d023220d41ae806d14ce363c3e98751002a2f9c5b48b9312ba3a1c8e483d90f963f4487693bd07c62bbc5088eea92bb00549e34751911a04640368a670ea21dea48ccbe710bf219c5c6477b9786219c5c24751906a1f4c33f875110ce28b4a094751906a21bc6e5899c83c72cdc4338b22823322340368a6702322cc459b8b2b002a2ca40f18b1f060e3aaa0f1c6b90f52190457f920b163a0c843bd4119911a01b40f1920b02321cbe5a284b9a5522f1208cc4b90ea200540f1888d106a0d740368e8724160e74a24872f25522d0c8028ac7150e2d2c08c85f50cfe45142b4876f062620dc5088a131416285c49089e512662244739865f1c06179c47080b91d6628e2397cbb9204254ec3bd8bd283c712e43a88015098e22347bf80510e5e217c0f1472f911a20d43e98d8f00da30bca248051098e12e47bf8751002a0c4c1ae8ae314b62a8c5e48b5d176e2c3c5e28fd90fb61f642fa870703c63cdc344868b02da1cbc676892111c22464394872b065a0cac60c822d0a1924663d481ad12ba24644a48bc51fb242fa397c94b14222574397883890bf19fc64241e3862622346c7885f07ce078c7dd864116053eee00a8641157e2c5451b8a7f161a1f6c3ec87a91cda17d435c9145142e1dec2b48891065a0cac6c38c1c83c700543e98ae314b62a8c5e48b5d176e2c3c3ed87d91cda17d407d8a111416285c6f68d79126622444ae81e31f7611cc43086b71f8214843154fbb8bea49cc633832d217133b604a80910dca154242fc313098e05b442f84271422285c6f688911c9641147f48b028ea322342638e0889732234263883510de01b46c78751096e12e400d92cd070e3a1a617c35d1dcd1d4603687d31b1e0c1c028835d10c233b43a88fbb185d1d46414839b0ea23f02676c7d30eaa14c4073882a911b01b4533919319da22344318bcd060e1592446ca67232633b45f68a6700da21a45c98b37060e2c6c1df831321ce2f9c1ae8e87079e43b47e88d8d045e3b744e0816d025e224419e91d114524bd4120841f08e622328c9c01502162fb2676c35d14ce33b494785f52177218c5e04ced99da218c0368a6717ce439c5b48fd1166e1c1c3d3876f1ae22d44757d20b13393706906882a99db2f945e6806d1d0e190458c83db23ed31ce5d48b5d176e2d148c58b0e95ab022c1b2490990521c7438d808b12110d760369395132201b6533835d00da218c940406d94ce0d7403688671b8101b656a87d51b1e299c1ae806d1066219c1ea926a95ab1f54533835d191e005493e8d8f10ce4e7c56a916721762c5441983d518e62cc256ac7d51b1e2b546ba8b1495ab0cdc3e98a6706ba1f546478d8f0252464c41980510c822ebc63b882b248a2b548f185331e62006a036c7d52396363c757806d22ce2404676406d8faa2c548e58a6706ba005493e8c8f273e01b459851cb94ce)) (q (ReplayFast.packedGroup 6 0x1c6429b875d0c66047c99a4f3780aa015c03b807900f6014c7e191169a571d7c04f809b009209ec1208d2b1e6e318a69ccc0b1a725b2a79bd23d1e4e2b6c31d8e7515ad3c9e38c853d0eba18bc9aa86329a570db43af80491e422b6caf080ed197634ac6124f218c76190c56b80ed157d3c7e77583bb25d13c4e045861698db31b42bf920c9df7192c5db4eeb9d5e3dc2770c705175530765598a6b18393abe2168d0d107600547578f769d930d241dd8d2e9d5f3434a7e4e499066185c1ce8f129c8b3c9c4a544f789ee020477644f79a1a10b466d8ae289eb13d427b4599912a225c4668c510b1e16648cf860e9b1f146491286189ae73e4c0454d7182ee106a6a7c015002135360088bea99c352ac8478674885710ac1464121984a32ec0ea812099bf0cd49ff483f887e1a5441f43a9980e184c30c8a8d00a2022c03a852f07513166279856c97f7337c40f4aeb89e61452295c52b208e144a2e1c5290b7e170c32d4a678f6e4b5a25dc8a3113e24ec44c84bb088505a60d481a502d215fc06447efaad255bc1ca455d81c21862270c0250e422572241c1770cea590463644418e12058481290e90aba3062218c17910dd0e0e53394491e3e10c48ef40e5909a03944274257abba1fbc2418ec882f30044b49875f0eea009c43490112c9a327c1c184e1179e2fec3bc8257004e131c1a48aeb15ce2ee45e88b2d154e297c94b87dd1c76213420f8a1f143a28841f089831bd234344a889e501961df40bc865f0cb640f4307844109e64092575c0270c461edc94e8b2f1776298c5758aab106e3b1c50589330eb7197c3db88371416338c5088983109a214407187e3037230644b3875b0b16143c2b6475ba98a183c05790e884af29bc59a8bd717822f7c65a8db30bde1c1450f8a1d144224844c18de911c235b44a889e504ae1d6c3be860f0cbe196c84e822d09f216fc058926297f70044b498775004e21a45e78c9f2c9a40443af944925762f5c5f28bc117be36cc3038d6d143d2f3eb2690ab0d7a394c2e8c62317751386b26801110520cd419c8337247a58b457e816d0a5e1adc7cf863323ce28740ea8d0d0dd2488c6fd944887075a4c3ba8bfa82333c845cf40e5a5e63772051cb2316aa2e2c85e903a8023028c5c985d117b20e0c5f08b370eca04645a8822f00224e5c18980e51382448428584e102da1c4c6c78b688e27184c0a3cec108aa051a270c11901fd051e19e82991f26379c20d8721017e1862072cb3717b204645a8838317c217440518b9300224e5c18983b30eca08bc5e7812f19e622448e8827d1502092c026816d16d20cf47c980e51d82211414c92fb1bce106c23984af0e42556c97a814716350396072841f25c20d6428e871281cb0cf47c9804b22f20392051cce102322d442e8801107062f8459b8bd9045e2f3c3db8d2d134231a45e18a13014605b427089dba0561a7c74945d187062f6459b811916a231645f685d1076646d22e8cb3717b204645a88383174a009c4ed85d100222f3ca6a83d513b62f3c5d294d5166e2d442e893bd209a4f1a2e8cbe10e0a1d941178b690ba20c8412590811ae223e413a89c5101a37d262ccbcf004e2f0c5f08bb5845e268679b8f8c87071dd408c80110e3231644d08e8710560e0c07f816d0fce48342988f0687074d441c191cc9343004438c811916a22cdc5da8b9307661dd45ec822f278e14dc4d08d4d0eb23c1c3fa94d70482438c8e8811511f618d46a18ee103a22a048ca816c98b321bc5dac775176a14dc4348f3b24b12ed63ba91c918b11716298920c823304642e28621a4164e522e2c11924163162186c335253248f208ccbd9179e2cdc57d8a7315762f843b2870502322e4c3108335066e2da48be8e0104960e9c4938ded13ca346c63c894b061a1d046fa85c5074e13649ad462182322e4c5ec8be10e0a2f3c59b8eaf16d2092c1d3862116362ed48be8e0129b92ed608c808d10dd18865c9862110de323404689db1a9e05b2310c3db004e39140768d732219046677d8118875316a42a7411987522cdc5e78bd90c4221a45da805117da1edc00883d917c21c143b28e4902323bac8d489c49dd73e5c3828741243e14843e98633222a4cfa724cbed0f6e1c143b28bcf178639247c694c5248e284428589db1bd2184c54687410d6614842d48f8e87532cdc5e78bd90c4221a45f687b700220f645f087050eca3bec77589c51a1a46a441b802707513bee5f08b3704963bea79bd55114213bae18f8bd90e0a2cdc3b287410a4220ac7c986330e424cfa5dac86917da1edc1ec88330c3e2f84382876514e62aec869963500763bac5d289db0752414c65888d9298a28443a0921f0a1e24842e28d2d0a520884112895f1eba21e4198816c8c432f645f08705179e2cdc62c886917da1edc7758bb5063e1884120824b16d23afc88793c68c432f3c5ec8be10e0a31644348bed1dd632c459b87650e82188477dceaf16d118863828bed0f6e18825dacbb5249223645d292b3251d18865f68bb5278e1884abd92b302da39249284eeb8f6e2f844db8a0b24523c2c2858bc3180e009a757d6b1002134261068d089cc7185c30980eb186645c26c7c24b074208bc87a90de990b1c6443494f10fce14f431786331e0e0754418819f224a053c8af80eb18650cee38c94f08233009c19d8118985f) (ReplayFast.packedGroup 6 0x1c7c73d4055867a4b62029c09b00ee01e402a807b00a6015c0328ee900922bcc3b587dd196e278c69e8c0e813f0cd422e93fe813b0cd4566409b826a2bdc04d8211158d026e0248af30692190c0248af3026a2bdc03b807900aa01ec029805700ca3ba43b5809f0136027405083c1181e156c5008a0513ca346c4488e7304f65b2c26a87b7048a092c2138237093224f4473413595f604d44328ad2826b0124579883500ee01e402a807b00a6015c0328ee90ed6027c04d83c1026a0d5c13d827706050d5e0248af3078201dc03c805500f6014c02b80651dd2346c5008c0e84ef2b1c0248af307822b8c41a807700f2015403d805300ae0194774876b013e026c050827b219609141108357046e23ac4eb8277119625344f2881d19d239ca13bcae3066a012413b8af286af0cd40248af3078234e420f827786c60f34af7413580922bcc1e0807700f2015403d805300ae0194774876b013e027405092c1140228142ad89e51a362244117881d1ce604d4b6584d50faa10843e28499128627620cfd0591c5e072c0cf404984ee2bdc56d8ae700ee01e402a807b00a6015c0328ee904ee2bdc3ee8769196e277c67189e31bd21d143828d591bea09045658357158e3cdc0244357a42211cc427427780ee01e402a807b00a6015c0328ee904ee2bec3118ae68607092c565427780ee01e402a807b00a6015c0328ee90ed22b8c4248eed013e028413b881f13c234347c68ae684ef1edc573421195ce01dc03c805500f6014c02b80651dd21da404f80a1045e1edc1818d2c826b01dc03c805500f6014c02b80651dd2027c04d83a106ad0426108823c80cb0424563813500aa01ec02b807900a601dc0328c5309ee3132084c81915ae042419a8acb066e2b3c09a809f013a2fbc13b8ad308ea391426a427797de042419a8acb066e2b3c02a807b00ae01e4029807700ca314c13b8abf15ed09de032813500aa01ec02b807900a601dc13b8c529033042419a8acb066e2b3c02a807b00ae01e4029807700ca314c40c8af717de206c5698abf90ca2bec3eb848b1492393465b481b80ca042419b8acf066a2b2c55f881915ee206c5798135013e027423a84d5129634f47478ae69037027c085886910c62b7c5698afb1b622b8a40cc109066a2b2c19b8acf00aa01ec02b807900a601dc0328c53013e02845fd806d0f52206c4ef881919c62b4c615886715f52fee09a805500f6015c03c805300ee0194629827715e52fbe084875f061920660848337159e0cd45658475157e27a444892f515c504d608481351d122bca09ac3bb075e2b1c19a8aca8213015403d805700f2014c03b806518a6027c05081350442445c383810915e61dc43d38c390607348c181410980ca015402b807700f201ec0299117026a0884084876f00aa01ec02b807900a601dc629809f0142432c3a289e300da1e9c40c410980aa01ec02b807900a601dc0328c53222e1c1c09a8221013e0284084875f00da1e9c5f7881884ef027c05087730f522fea09ac27715e604d456383bb00aa01ec02b807900a601dc0328c530ee6313603d807900ee015c0298055222e31346a88d8c84ef019409a8ac700aa01ec02b807900a601dc62982771a552b6e4318afa84ef278c4908d8d15cd04d6032827715e604d41b38369073a0f6420f8ad32d9625344f28d2a826b09dc57980cb15b62afc09a88c987b23a1a09ac0651a5627a444889e30e8a232404f809b013a2b4c1df81352d9657ac20f8da715960dd427b827a9a57015403d805700f2014c03b8c5300da027c050881b0f4e2b9a56dc27715af482c57948cb883e1174b658ad284ef09dc1e0864395ae2b4a13bc2771e422b6c0658ad715a6190c07695e08c87026c03d807900ee015c04e805300aa2afc88b8cbb1d1e03dc50188cb026909de3b9806504ee2bdc1b4841f08ba2b4c72296ca84ef015403d805700f2014c03b8c53105e27ec6868369083e3c92032c64304ee0194b498af315af2b8c322864b0c7e2b5c7a28abe80cb2b4c032827715ee1c6404f807b00f201dc02b80530142015427b91170f6e207c4f08d0d24ba39ec56744f78ede2b9a13bc06515ee027c03d807900ee015c02980a100aa445c3db876f103e019457b8ac700aa015c03b807900f6014c88b822f0ede1edc3218719013e026c4f189e10e8a430427b8c4d04ee2b4c567839d074209045658ecd0946373a5fdcbfb155101960328ae68ab720bc66b90ca80cb190c7d68af302123eb4579886915a61dbc04f809d1f6a02345678ae300ca1354b65847b083e156c77640658c861c6404f809b129625343a289e500c9156e0468acf013e0274050855b0f4a207c4f189e90e8a224486584d5044211d4695455b811a2b3c04e80a1108e19e443180110d7a11ec380855b2bd53ed63218fad15e621a4569876f0e32027c0508ac7009223ec68d87451a8625344f18a812d96207c65b8acf083e1e943e98f73108e1d543cd892b23493eb638c8fad075e0eec5658e85158d3eb63b786430e32027c04d882f1402279468d8065996e019413d4f37876621a456946438c863cdc7b8cae307820f141dd8ad3157e2b1c322863f15ae3d16b1a8ada8c87190c79bc77515e534ae6d38aca8c871d7c04f809b1e6e280468d804904f6432c695824104422b2c7a28adb0c863c8442b8abe9e8b)))) (q (q (q (ReplayFast.packedGroup 6 0xabc87b4319826e18ca132d62d0c6a04dc1b240f3802a01fe74c803f86ae010c00583d7105a117401f801500fe07b40798141026e32ec3bb84f72c5a4c4c31a83630036148413284e309d616f45fb8eff063113de7e0852f1f0e037a079c45d106a0dac48f8f87247a58b42de911d189209ba03fc83506ae0f5c41680f3123e58b4137807f0d4e0f8a079c35708ba0f5c41680e900fe58b41b180f3108e0f8c33782d12d7903ce22e83d72c5a0d8c49582391dee037a03fc45d106a0f5c137837f07c630cc03f892b0cce0c5ca5784ec807f0d5cb1a88650086002c01f80f308ba0d5c1eb882d123e0d8c0a0813709ee025429993131de63fb42ee8777128a1d7227bc0f307ae247c09b845d06c607b41ab88650086002c374801b0c6a148429b852f09c613ac13280df041e2fdc8f48319860220bc3e98d5281e703cc1eb835710ca117442083e3063220a419b923d2c5a14bc31981150dd23f1ca5f85af09da0b343e7431987ae21041f187a506ae219422e800b105a247c1b182d121b2156c74d85af0b560c642a2853709ee1d722a2c221105a2fdc9e5918d105e14844fd8a0113f2348c63c8ce30e56365c8558d1281e70d5cb1a886508ba010c00583d7105a211c01f891f06c603a435780730b5216b42d183190a8a156c1c680f316562f1c5e490e72809156e109823a81e7117400583d7105a2fe41c6882f140227e44f28c7919c646342908d971a264fbc37980f28a8b11741eb89450a6e3a6c2de875d0f4213de179943309d90c6604a85331de615342a781392626177411d877704261d7201fc82d10520c7c19b8339247a58b401f852f0d6e20bc31989f901ee04546718c3b06f61ba41208dfb2b8a3d4434b8cd485db0bb418c4499905a3f0c9e043e388ba116c0254357905a2fc4004c0ed001201f2186c773164d03ce239884b210e13b203fc49d1dfe0bb4276407d807a4f92021c07d008619e48f88e2280872d7403e8b67001603cc688841f00fe010a079c773163d01f65ae807d00ff00f48a4407d88ba010e5ae93e52291002e021800b075e13a2021c00b075e2d74b1a93768083012400386850bde1edc76388371416338c4998dbf0eb5002e0058b2b007a440201fc75f061a2fda01ed23d01da39d2005d379275500267ab9300800f002455983e31546002c01f803d1526002455980071556192c53f963520c63ff201fc009156600f4549800b000e2aac02089f918762a8c01f8a9b0c9629fcb1a906301e50106541804100122acc3b88aa6808300244178ab2807b00245598a8300862a2c1d58aa919ae2a0c0048ab300862a2c1d58041007a1dcc6e4404395460024559803f1536001c555864b20c629fa01fc00906ad002e54b881b0013002c4c48009153600fc021807d1576005454f85f509ee18aa03ec00715563a1c1ce8aa30016262461d877500122a6c020803f00861b043158641104a29fc1bd89a51515002e0058a9300122a6c551800715561dd48e484988017282c0048a9b000e2aac020803f00162a2c551864114fe482c5438321073e0dec6f68a1f00fa34dc55d407d802a218c54f8d7d156d002e0038aab0eea002454d89a514fe19045514009800e2aac0058009153e042c38c893e8013001c55593950016218c55d8aa30d7a21a45498007155600fc401920b00122a2a005ca83000e2aac0058a9300771dd46e5818c80172a9c3b78ab70f6e2a8c0038aab008200f4263886f002a2a7c7858a110e8a37241df899114fd00264da8a86800f00240038a870a8a2acc01d8a9b154619143258a972c6a29fa004ca930a8a2acc020803d00122a0c3b58dc91a362804554400995262acc1e08a82800f151455987670a8a2acc0208043000e2a4c1db8eb5154d001e40c80490ab62aec00a8a9f10ca2adc551867f00fe002c004807d000e289c4fd8a011a1a25447578c791e163e9c78d8f352bae1ef453b888510422aba40cc54515662064417481b95661914551455b8a8a2acc2ad881987762a0a321c52f01cd156e2a28ab30082010c3b387dd21a2303a2a2c041007a2a9c2a28abb0ab6188c3b08d59156e2734434812f15264e14541455b950e151455d8aa70082188c3ee8d59156e31e4434808d14422a4c7388a8e8a8b2a9c0208043002a218c54f8ab715461d842a28f8c858b316c15082c4807700ec3b48a8281e703cc543403b80762a7c2fa8041007e010c27b862b131e31e46ad8aa689ef1ae4551403b80760d5e1ab8ab28077005455d8aa30d8200ec6bc8a1f1ca112663208a7e8077005455d8aa30d8200ec01f80430c5620943208a7f134a2a2c24c8869156e188c55344999576010401f8a931af61204a16403b9546010c020875f154e356c63c8a211396239424c8a8706ae2acc399803f09ee18ac32086b914fe2a7c1ed803a89ef17d454f801515761f746d6449986ae2acc3af804100862a9c6ad89c5139a348c0978aa70ebe010401e8a83270a37dc54987b710d22ada1f1ca9b06af18fc551430386565aea13bc3e3168909168028b44846f12d420b8f011f2605c20b3c2a1053205c40b3857500e90846048809310be46ba09ad28d155902863208ba681372ecc3208bcc810b1d9c3ea90ce80f71db43d390ce80f33b04423407782d601d2032c2330e5901260248ac280a70214073404980922bcc7b8805280af) (ReplayFast.packedGroup 6 0xf7a571c8a30cbd0bc6178962095b74c0c5a04a99961e2ea45ae80fb1a2926c60b6847b213e4cb2436c71b23e51a8e3b78a988d37484c6f78db8811f12dc04744f783aa33c224fc7210f410b065a191e916e109be38687dd2942213450f8a1d1bd2274439d85bf1f61072e0bb8ce0834701b456d4175867a072c00d416983261a6a06bc49b088e337c2de8efe803b02440ba8169004a035c00e833720d2075c33b85071055007606b8169004a05d400e88350d42042c33892af04dd007606b81a302d200940ba8091002a0b04053801d0d6e075c9579069063e1a8c50e8d0d09ee19e456f8519093d0076048817501ae0b040538015034605a404986710cee19e46fe85071bce20ac18f849f002a2b7c5058ce31efa004430c80cb0d4631ac18c801d1a6e12345a246a3802a26c4008449f80224f645a7932317222d9c5eb8851073e287c30c891b019651ec1aa40a786fe029a160c015034621b206bc16901ae15fc38f8625258e0a649d782d31479072e2579068834705a40128175093e42bc57181cb058207b40d142c1893e42bc0ba81cb0ce21a7c48a93d705822b8c04986771bfa11240b4802503b213b40d1813b0c31072e5718169004a05d40e584f799c2184a0e5c169093e05d485786a1258e1a8c34f8449122a0b040e584ed09ee0f746c74ae797ee38e2571c49f02d205d42bf862525264b1c14c891495bf3df441b416982ea05a433886a127ae0054906949521d505a656f920d03ae07547d181690c492b7e906809317fa075c7d181751a752b6e3eb8be295af0c84a81416982ea105c8758577232a05a403a4a9f872e0e541208a9e95a71f84acb415792c6257c89c822900c2055c4254acf82ee19d2566cbcb17624f1435c8015177d2b2e332866111361a042d54ac79ffa2cccb558b64958707940f096b90ab52afe40d86de951f00447fc93f5143e2ffc4708011008a271c3828a8e9577345431c8b8109022b9255bcda317592ace27d887511a52abe6328546952310d45484aab968217d45a14aa79e3a2e72551cee117592a7e2399294953701045e84a979032156a549c6ad0ab52a3e5ff8a6324ee2e744a2cb8b128a2cba4e3cbd117122cb437c8b46803b294c5d9801d16810df650f8823138d0c0e07d83ad06f9001e00383028093012460e459980921662545c049201912ee02484ba8883001c0248440950f001c0248e649507001c024933894ff001c0248e8294bb0124003929e94ab0124003936094730124003935a892b001c0248494944f001c0248c44836b001c02481b4941f012466e46d780921b5a4ebc04919ed143602480070a19272e0248d448ddf001c02486ee931f012400391409313001c024912a803b001c024801c92e301247b349458092001c507494380924cca3d6c0070f5924fe0039028927b01249a9492b800e407243dc04910f508ae024822a91ef01240038a5c91cb001c0248ca68f87012400387c291970124003964e9157012478c48a78092001caef44878092121a451c00700924092450c00722b906560248007032906f602480070379222e024888a913f001c02490149137001c8354887800e012451c4683800e0124341488580923f2a24bc0070092125a441c00721d10c2600383089103001c024913e8d37012434d41e9800e07a243ec007208121e60038049202521de00388828027001c0094875800e2202425c00710f1206e003887c9033001c43b475b800e012460c46df800e012445546ad8092001c4534697800e01244434667800e01244504083800e012404145c7809222122d7c0491145018602480608b57012444f459f809231422adc049113515360248f648a8f001c43a45458092307a28fc3191a95145e35095d91d8604c21abc3ad06672cbc3118b2c86332e1c52a8b82862f1f2433942f382da21a44b894e516710996024800714a62d045938b83176606d45ac4249888e41d20a7c0070665050687d8bd6827b0e5c124839281e74a445bd407f8f4617547fa404397f22f745ea8b3317d62d943ee824b09164a5201fc03f224e267a01fc7a30baa1ba47fa8091004a0982005c03f06ae002cb1a80f3008623dc20f8c9f1a225182021c35707ae01fc021852f0281010e1eb807f06d6010c1ab8633027204f40a0d23d06c504f628b854f0b3e41f203fc04300e608ec1eb8f8680870d5c079804300fe58d41eb814f0dbe0a54370826503de01d42f5813d0a5e18b491e8e9502fa0bcc0a0851f0aad0bce91e836b0472032209ec633027a3f02132c29509521b7cb1a83d709da0c5c2f5807501d205241b5862d0a9a397c11d414fac6a0f5c31791b31dee18c4299801b0952147c2f58557027a13b418b82f310c1010e07983570086002c1eb882d029e01fc13281ef00ea1d7c41686df052a12a442c882f0bd627e461d8e2b062e0f5c0f7882d063218cc16182d1047203dc09e8e7d0602594c2a78c2d0482142c609837b065251e2132ce2b04c90c6618c836a835739f4319414f807e0d5c1eb882d035614cc2a3814d029e0454074801b00ea0c5c27684a910d506ae079803f06ae58d431786ad07ae20b474c8295095213b442c8317261a01d407481ab266e1dda27bc01510d513ae06f965302910abe0248007125e0ca46158f9f091644f479781bf0b8e404c04180b7016a242c4b78ed707fe)) (q (ReplayFast.packedGroup 6 0x4c47608369134e0b0c1108aed0e061c1c4ae8bc8838b27f45e24009905a3d7c5f88009038a3d6c8f8803d001603b430c86791706142c28e8519175607345d98b27287611b44fd82211a1a1374b2a446d97562d645c183ab0ee212644fd8d230e5a2a8c63190b6839b2eac07686190a1647c485a81311d820da44d3822105862c9ca1d877113f6348c396870312ba42da0e2cb5906920c841d28bab164e07143b8822f0196310c2368bb30262073430b830d1d821aac38190b7186649845b780ff08424b9a236cb5906420e945938bab038a12644fd8d2301961dc43db90950a1618544fe439997662eac53a8f8d20110c369a3882e839b2d6419083a51756186406581c5964e06863b8822f19dd05360e281cd029900265938009170620b45f8830d14a6068430c8cdd17550686593800917060f044168bf11ebe044c7ad8aa913f6350c691830d14a6142c28c93a117563374533822f1502425430b8bb30e5a2dbc3d294551d821c0c9304113a3e2426c01e80ed221a215c5428619035208e428e8074801320b45f88f5f022600247ad4113975620b4089830d164e2fc41dd822f1f8627ec6918d43034219e430b86130196142c8f741a1964e0eec7e189fb1a4636345d78d43045e068428585192242039c6318bac83430d2430c8a8d01960d541ac9615083e27f424d93431e022ecca718023017d044e1868b27105a2fc47af811303420f440f684a5029a23f41cc804d1eb609041dd8aa91402346c13c822f175506865c1882d1ebe044c1868b2717e2294c5d58cdd1a6e3d6c8f8909b007a35a447e910d034221142364d379d1e27ec6a18d2314ce36345408bb3175e2dbc19e84af0c2e4bec7604cdd9d1e280468d89fb1a86348c1e0882d1ebe04a45f880cb01da3d6c533822f15024db41aa8359104610d425d87b91965335e66e852898ff1f547d893db213a205c53f8db697d71af435b8ffb16db2c3482c8b5a8c7718ec5d34a418c8a2eda369ca832185028608290bb020a219c5db80a1172e191c5868bb717721edc0509053142e2244508892116522e149548b4307b63a1c5dd8d2d044229046d3836316b60cdc3694a4196522ee45c292a916860f6c7438bbb083e290419a833716b6407c0b64a41976e2ee43db80a120a628444908b29170a4aa45a183db106a3a1c5dd8d2d04423f2450989e51b861f4c520836701d24dfc162c721058902865948bb9170a4aa45a18a41106a02844f880ed07b620cc01e854b221e0d9c542861d0b7a084c65640a196522ee49548b43062629043db8bb7161a2db420f842702da12fc0504b6da9c220e24ddc3371f26180420f8439087616ac4ab8edb04420d8c1b489bb01de022c4ce8a2d1e0129065dc87b71f922edc5948bbd00da1c1c5208b851b86278468691a920a5290643381048e271edc1898a40836b0cdc1b283630b7a47b410896890332008401180de820b2edc082886f002206d499581b5168600445dc81051782188c5dd8fc916523a1c3ba8b6d0076137c2728ba706fa2ef42e8d3cd2a9d0df638c8f011e0e14c46e041b580222ee40828bc10c4623245dd41098fc61d6a082c869002206d45cb8bb9170a04145ad837d02120f9c0468b430ba201445f58c7f24722eec382871298ff2ca45dc8bbd00da2a92389cb29177202345a1822f07ce3f240088bbb0fba2a944268bbd143e3bf43894beb96522ee435b8ff91bce54847ea872117762ef403687a7215917465c28011036a2e5c1ea8ef5174e3fe45948bb9045e295c7438bbb0fba23dc706437d96520efc1d98b0d18a22d0a084c01121e205b40828b5b16522e141898fc91772295c0848bbb0fba095c7388a21144a279444893a5103a1eec3d64109802243c40b68b29170a0c4c5dc8de118fe2d0a082c01106da2ca45c283a706fa2ee42408973177a1c6418981b5172e041476087c90ba24bd42678b0d083e482c9958f730532457c6eb831b02122faa2e8c48116520e9c4a589471bda338c69b884f174e1f4c66b8f7302d90416008836d16522e141d3837d177212044b98bbd0e3206d45cb81051296251c6f68ce31a6e21445d386b70c26185c66b862f09fa42940b64105970a2ca40088bb912e62ef418981b5172e4bd42678b0d083e041402541b5802206d42e88b5b17722ca44348b852b3a191c5dd8b0d0c7226445d34ca98f5a39ca0dacca900222f043008c9f0ba22d6c5948a571a722e140da8b430c0210c269cc01117822ee4311803b177517466548d39178246740088bb91006174269ccca91a7202348ce886911fd34e6654919d10d22e140088b291772200c1ea8bbb0fba03fc9958aa5209a2ef244cc8990dbd34ae4318ff89a53140c694437d97761f74594876916b6377412592f106fa213a694c5390719139e273920c99ef0cdc8bf46e5812a02443724ce98dbe23d41294ce1961a1ae45874cdd99861b7a66bcf9f20de44f219fc06112b504f619f813c99ab039c08e9160996f022c8b69284994f25942ad4c8da73251d2629c7a71711314601e8c8c947b28f43744c4d81ce0e6a622c7dd2435307e125869a983b01cc7454c19866a446a5fec71917f12fee36b83f897f31fd43d14bef908204146194beb908e0b547604afb975634a45c14af7aad637e451b8b07161a2bfc120824722a60c4c3ab84230fa61eb448c4af390d2) (ReplayFast.packedGroup 6 0x10d427880ad12790afe4188b3502662d9c4338b91074e0c4c3ba8bdf04962f5c382875f179a2c6498481410fa60b1415f8b4f28f6455432388fb21ea2e8a162cb9116ce05b474b84751f110afe25f833718ee107c22884d7058a252c5428de9253633243a0414196322cd45c8831316ce2f7c5eb87051bea05044f589cd16fa51ec448877b097d04ce433877517be2f5c3828b350ebe00540508b91062620c415f8bb30bea0fec5f2806d2892091457c89e313c2277c4f489211bd227444488c4f27b60904908893911b21cac239816d07de04ca1fdc77517be0afc5d98015014217d44188b91166a2f5cb588b4f07f6007c0b643fb8a8224e48bc826287f3083413142bf857e20c45c8877517be2f5c3828b350ebe2f345f29449048a2be419a89e313d22484448872b0442369c1b3841f208a3ae458c42bf8eea5ac415f42e989621f3215fc8310eea2f7c3af8bcd057e1f4c3ef87e105ca2df4258833d0f9a3e4c66a42e597222cd45a783b317ae51ec18983e708422a04643891d1a8611e468d89490d5a09f48228aa0857f2e4459a8b4f07662f5ca3d883106261dd45ef875f179a29bc99087bb057e05b46438421150211e423b891d1a8627944a4881d09ae079443e42bf86261c14826893900a209048e888fb11f21d146918cb113c61cb439f8eef10390916036820882f31b944304135826a05e44338ff882f30054008817302f24eda0b9c13510ce0044122813510ce00447fc825b1fc204d44338172848b4edc122816d10923fe441a86b7057e1c6441587b705ca48f419a857f1cb231ac33c869f09162c1455642e5a76e3f84122c8491ff21adc12d95f90532091415fc62327a9091638c8dc10afe2fe46698f4282f3188c9ea87b710923fe409a86b70b12164c0bc816d04b60afc1228d8d136e31a44e78a13234e477441b42bf87b2242473d41798c464f5442480ff119204d20b9c179026b20d418c906d0142164c09a89e314220afc71e867f0d8e296c8108fd90f6e05ca15fd06d026a28447169020826b41b47fc83190b260c4c35b902125521edc3b7824505d220dc5098a1713ca224476c8e730fa62184239813517521bdc26984d510ae0e9c6354135a0da3fe432986b70b2640843db831901420ba441b8a1313ca3b643e9886108e60c4c2dd8a171122282c49687790d9604d415f805b087645dc26983a7030631ac988816d07f60fe417292570c2b24143ad41358b2641b481087b706320ba441b8a1313ca3b643e9876f1ce6194c49088350b0e164460b92290e06185409a8af0857f41b405086cb0d720c6481087b70b261dbc17488371426279473983130b763b6449091c70bd225d44bb86ad0b3e0b9421c822d057d0ba62c9906d01423fe418c9021255209143b787b71242471c6f688350d6e19e47918e3d0d121a2c4ae87d310c211cc1748713073a0efc67080ed106627c4181c54b0c390ba683680a10d8e1b2c2c98ff90632107c213843910ae05b42ad8c6b066e1ab488782e90605257683680a1106a38f436386cb0d161a2479185931ff20c6495482450ede1edc1898fcf265e107c21c885702da156c63583370d5a443c123847d06070c0c6704653a0da164c050831900da16243d490211db21c1c4f08d0d13a2194c41b48fd833639f246ec9a11751215e20f8427151205b42588d5726de347a3a4c0d301b22a5a30acbc70aee2eb22c9cb2b0aee2c9a2c4cbc9175e15de36086b90022005405044e3978e2cac4e194988087010c5bd4147828e42220d3c45d10ca21a419b84a509c64ee4760829925f6481426f81a7123d138e19b8c331fba03bc26f89ef14991296350804b02de31b487c41478fba4b72098cbef10ca21a409893b9089a3b0435486a1039a0a640a3920d01c2594c20a84e30933137c0a441478a3214bc38f84bb0c32591451e85930a9d04c697581311676051c29784a4828f2fbc0a380eb01c2073424c414790ca2dfc0a38b7116e61af44348b7b17de185c0e6965319762ddc3ee8e3507762c8225dc5391dc51296608939c8933012c6a08460828f1a84b6a951b009615dc230413190d2025a089cbd923862f9a004c0090c7e2f14004863f1fca423441681131eb60eec5f8822f1906051c09891730f6e27f40d087310cf2359a098c147001218fc7f28113105a3d6c1dd822f093227ec6a1835102622dcc210874901fd04c6004863f105a044c7ad8fe5077612644fd814717e206840658131176e16243828bc70e0608bc6a18351031e27e46718a011a3620d47af8c83056e423452d812907ce129443287f3170e3dcc4568ec1097618743dc927e894b002431f882d17e204c45db912f23761f4c7b988dc828f002431f8fe5022620b45f88f5b0776320c117908d14b62fcc4118825218e1cac39687a50f6e1ee42859173094a538c2798bb7093227ec4a881471ff233049dc4147905a2fc4004863f1fca044c7ad83bb19060adc117908d10461cac3db9173218e1cb4285832116ba296c4328b87028e337430e44a590460c94193872d08db004cabf417f8d523b0435092e102fe34120e6c6a91d821a8414b84e083430eec0d041c58fa63572089c0090c7e2cac4168bf11ebe044c4168bf11ebe47c44168f5f17e203b430c8679001218fc4168f5f001628cc5f880ed007a142c28e8519178a1dc40e29173216a))) (q (q (ReplayFast.packedGroup 6 0xf6c0da4265832e09940088601004e028435e88350d1e10c457e8c0306420b14094833307420e0c31187dd0496307c9338a5f1c7621347a487bf0f7a10fc511849109262a2c43e87368707298c54d42c5906a191c75b4265906a11641328775032e004441a86010d1e04d416284310e323f8412d83830a6a14c42b2884d24ca1f4c3ab8ff5053e09822b2c601032e004441a84311fc2096c0508a1d1a1a3e34b5a43838e323c1c3aa8759068608543e987f521c639a483a42658eea18046e98197002220d4300868f086218e413242c5832e1a3c30088350705099e5e38b2b0ed22f2403687a909c5065e3008835178a065c3af87751656009cb268267058a2d744338b8710ae0c4c7e796b1191d0b1630081970eea009c05085ef178a2f1c79188350aca5932133c1970eea2f145e3883504ce59320cbcbc50c0220d40cb8027178e59340508f230bde0b145ae856590ce1d8438287b714b62e1c41b8c17248e2844509850f0a220cac1968007124237a44f2881912f247ec47385e925ca207c18889fe858b2404133c7b7168a099c5088c290ea1099e5a289211bee2caa0cbc2670c023c8c5e28835058a159479d81968acb2f142b28901168a2cac95487508acb2f1430082671e460b145d483ef1fb247f490593a6858b1edc41a845910ce4dc441b8b8700da284c4f28f6c84cf20d400a80110c02099a099c6011dcd04162b48563050a2a5a04dc09b17462f5c0998bed058a2f3422c8bdf004e36cc5e78761020a327c50f8b35086251ec4908d6d2241116601d886e85cb1c146f942c581362b42133c25b08623f82122d1210c1a1bba104c171082d05763f282471e910506450872c8137050404d815d272905065d9815d25f103d683b913c819b033444140a78a261cb204dc15d1632026c0998bed028205740288b35014e2f5c5ef87610e0a32d45e68db3143e37a490e8df51ab214845b382410c6618bc1e98055023e509437483350b9e3afc7b48f8f1512507c08e40a7979a04cc5eb8bdf0ec232d459a80a7169e51eca0c80d716ce0cf407a8de7048a38441e9805509361124087c219021e098a07ac33d003a2f7c099815d163218045eb8bed14de1f9c7498de7258e1a7c38f8299205605dc6b88b911e7e107c00d90451a2e252c47b8bb281af1c146178df4814f2cd40998bed17ae2f7c3b08705196a057458c80a72d623e5c5b3886f075a092c6fa89cd1d462b245be83371f26022c07a40a782662fb45eb8bdf0ec205745f280a7244e1adc0ed93d8814f1f2c1e7890120fe21bc00c95f701ae184c30c835b24664b1c34f941f1fa61164a008cb7014e0b24a2c84ec82bb04cc437815d134a1dd40ae8bcd134a1d7c1ea8bd702662fb45ef8cb504125094959833501da44347298a851d7e0e2c54f420997be26943af83d517ae04cc5f6805514da09045d993d91bd64fe44ed8bc082bb2cd45eb813317da2d9c0ae8bdf04962f346ac89c518f228846d992b321ea2d3a0aec77523920506437813384122f5c0ae8bdf02662f3400a876102821f4c3ef87e104ce0db443382c510664bf41e782e516fa12c419e82e92622417c7f68fc1053e46842978d5f02d630844cc84eb8b021e7a162cbcd02661594133c15d0266219c5c88833058a2c645ef8b6717ae1d841048bcd166a014495583df049649141338521097e356c20f8c1b13990b165eb815d17be1d8409982c482832f5c0ae8bdf0ec204cc275814116320b16419886707b60b120a0c4eb17ae05745ef876104122f34094809b10ce05022c4c6b30c2d13ae0998bcd09d615965d989a50ac913ae099815d10ce2e445eb8bdf0ec208243828833079e2cd4a3d831310664bf41ce8c0122f2023c2d395210a4214bc31680e70736090413a8c8b0e7d117e3b089c513c2357478291fb08a3212c78b43fb8ec21c144b788d721e6238c84189c513c2275416d84f1121e3c148fd864918fd08260ae813310ce51240368bd717be0824480934c82bb0574905886702660c1c12283ef802a1c643f987570eaa14d42988ff5057f0bd44cf415da72a4aaa099c15d28921dd45ef8bd70266219c9a6415d857e4aac00a80a1057e2ecc2fa8831166a04cc5b3886717220e9c189877517be092c5eb87050ebe2f3453782c504ce0cdc1f787df0fc211443a0852507f6252c4a3874523a228241108225112a225c1b3884b0d5a032c07e832d02ba22921fdc77517be2f343af8bd7166a04cc5b3886717220afc16283fb04ce0cdc418900b08e61f3454280ed15a111461d389cd025e22445048d8711310fbe1d383130e0a37d44e68de9025e22444f18a092016361c1f743fb857e2ecc59a886717220c4c0998b670eea2f7c5eb87050ebe2f343e987fb0ff237d400d89cd1bd206b4097889113c6282480583ef903a225423e85e50d590afe4188b3510ce2e44189813316ce1dd45ef8bd70e0a1d7c5e6801501420afc1628267066e3e6c10f8c9f17461f4c2f78df5249627ac4e287270442260422f426796ce2e441d3824b02da563c74b421f802a31dc19b8d3507de009439082a10f9a38847fa879d04ce15c442a941d043d0fbe02b84ea858b2cd45b38b91074e0c4c5ef824b17ae1c145e68a6f169e51eca66832113d647441f386270fbe23ec47c8d1b27ba348c6a18cb1187625346fb8ac106aa1d0472b8d870f72) (ReplayFast.packedGroup 6 0x39fc36f8823065a231cb338629020d13861e0876b049620bc61e9206892b2cfc6ef8b94805700ac017827c84170eac19089fb1a860d4c502889113f230ec03596311eb216ac056820a82b72894448815a885f1fec14a43ef93f230ec67189fb1592090c157435d9fce185c1ae86188723006c37486312536324c30b86191c2e28d21aec5ad0d66067463743058d261ed213dcb871f0a2e4c00a80a1171212541178b2284cb0a847808c2109c1089e40d8968843f02b41bc419795fe33d4588413380da5a0456f4061832e194c30f83910266099400a80a110ce089c0cb868f04ca005405085ef043e20ec508898305be194c43380610c3e0e44099827a85bf00c4016860e84f71a3c41d8a171122284c4f286f50de609ec5af945b165a0e9c26b427b8f6e1a8c7398304843f0fbc0308653032e099400a80a1072204cc41a842702da09ec7c687b70d46284c4f286470de63b5410f8fbc84f70994099839107de194c030842702da107c0cb883516be2cb41d386b72c5a2d7c5e88b2d04961da4433945b0c8e1bcc588821f07b60d8c40e8221294901860cb864700c20e443298133032e099400a80a10c3e28dc5818b1301b62c42030c3ef00c2065c329861f072204cc1328015014220d46ba82df04f63e343db8a11142624844f28d07043e3b64182cb1f01b62cba10fc3db10ce1f4c10f835c84f70b7c1f786531aea1d7c1ed8061066e0994433839102660054050819704f6107c90b83630b7a10548f6885d122239f4989427b96be2f44596824b074e516c52f83e70bde1a3c41a883b13da28445098a0b142e087c4c1874513ca24cc44887d304f6197c40b9203009e3acc2cc42df84ca219c329861f072204cc00a80a1032e089e5c58b551496036c5c441e9945a106a06dc7050c4d01860cb83ef06920e440998265002a0284347816d0c8e219c03087b70f7e1ef40f48d752cf617bc5088a0b1242260c4998d070cb6197c2c681610b8e16ac460895701b62bac30741e996062c4c583842727a501861328867032e191c0b681330d1e01845818b07054e2bfa030c265002a02840b685ef032e1a3c3009053141624cc32f815f02c2163450a88931426279450889831242451432383ef069235d43af8d0705020c1403082271daa1c0440f88e505be07a2182c68f0502162c2f3860f254a207c06d82df117e1b7a140c5b70b824a92030c3ef04ca005405081970c02414c50989d51422260c4338349072204cc2f7868f00c2183c06d88bb11821ab42e383050501089e0cb86ff04ca005405085ef228a16dc2f3816d0d1e18048298a0b1266197c0af81610b1a284449088670c8e471c113855b10fa25944508c1709e615b43ed889e844f099400a80a1032e18048298a111242471c50b88911306194c1f78349072204cc2f7868f085e145445d80db0c1e13cc1138495195e2394abe84d2844f0acc1138edf10360d744b487790ad914568e388a1182e1cac279822710310a065c48bd116be26bc596406189e61454495895312b6259435680610ada1f6c14087bf0e29194e1328015072204cc05081970c722d645d68a5317562a8c313463795fe4bdc59143ef832e099400a80a102660e441f7861f0c6e219c35c865317164aa45974653832e099400a80a102660e441f7861f0c6e219c32986b98bde1a3c5e88a5f16be54ec5c482b1073e18f43238a111416285c0698ded11c224cc448870f0e22212c40d88c511a21ae432f86c7036211fc9a546c7820e36842b246b9918a1aec35f875b020e40ca329c13304ca005405085ef032e1a3c38287b713422b5c923463787de187c1c8813304ca0054050819716722d2451f968b168e189e2f7868f1f1a1edc3b089a11422284c6869247182e07f46f489e505b60cb428785110026212c8fd845f12da1d6c3ea86bf0ada45121f7c3910266099400a80a10bde065c41a863916b22d041cc8aa322510e4630083911dce4e541c8c13304ca065c433920b0eea26441f7806d029718e4aca413382960c1c0a5826502660e442ddcf4f05290e46132814b0ea604ca0abc53f072218da0a5c15704ca052c4338135002a02840cb868f083e0b14a9f94631aae05447b5893314163e32162c41f002a028442b8da7044212520abc197029611bc13280150142052c09a85ef032e1a3c5348a0b1266197c46c80b902ae196c508892106da2654480875f0c722eb45298bab11ba1edc91495cd164e08b411284f31146053a0abc265002a02840a581350bde065c4338a6914160d2423796d111b205b418f84b1058a055a237c6391545055e2f7868f14d2282c499865f0cb628446f489210726090431c8aa3175a294c5d58c611ab657344d084f902ae170a162c3d50589052e13288670296005405081970d1e180416283cf120211bc3af8221092a215cb588924892b2e244d08b8a858b099400a80a1032e0b145c48b8b167a2ed459142c5921a099400a80a1032e1a3c1588a11142e224491b84370c8e085c67a8afe85633c2c41d87b728c5052e13283d51066219c08b8eb91d76052a071cce31266214442680e30cb6197c0dc85c1092909960cb82c50b761dd441a886f056209922ddc83517e90b1630082c5106a10c2162c265106a16ec162886f14da41222ddc83508b10b1616281968acb02bc0c281628a6b01b471b8ade8707)) (q (ReplayFast.packedGroup 6 0x2d0c0508bbf0c8a192c5cb807d16190d3e5c28705176e02845df842d16e20d3c55a80090c960e945868a6d16b50d3e0508bbf0e0a2edc21e834f181e22ac4fd46278c962c32136c81704da21ea270c8fd082901ee2708fc900f513861898b2880f7189c4fd8bb700f611d45ad83e7098e43c45e1847708f202845df8d43076e0c8c2108353140a224450089e5125e295c26b818903ce2ca4456887d103a39cc2708bbb0bc7291400444e1864622b41db842106a61f5427088bd120a19147ce41658c8a2e5a03dc42101422efc1db8627140a2244268832313f6350c1a981891f9a133c0358d7f125e295c1fb947703f606bc05782d91972059446888d311d6171c33382350bc61f6403d462781422efc2e8c3b70b6f2aa459444a5814200245df44838a1e1c9400388d887db02845208bbe87bf2f8400a8bba86870d0cb17438f9422282c6f68ce310a228621bec6130c2e14748cb807486b30a7c00d41278d42049c906848285e7020c4a0418da47a39da061c7051ab6450c674408181862da443380c316d20bcc5b3818d16c22c7c5af87650102189c58142f385e6030e0c68b61163e2d7c1be8b6716ba21241ef8b5b1d3e287c6f495dd144a224451188931ac2030c0408b0314860fb433c8ec105520e3c5aa835925ea41147df808d090a21f421a8b38871f0df41c743ed86fa2d9c434818d06fa2d9c5ae884907be2d6c74f8a25112228844f28b610fba2c7c5af876501022c0c5aa8dc307da41121efc18d16c20df45b387dd16be030c58f808110d2042c5aa94e30a3a145c59c83df215a20cc3d2801886fb06348ea435996aa2da458f808116062d4c70093c91da509ae5798e86831b09ac0408b1f0eea06347438b5d16b20f6427284df10d2219c59c8b6716d241245af837d0ede17445b1434d9e9616da135cb1f16aa0c4c040805116062d741358b671faa3a1c4318b5907be2da40468b531c0222a47d442f390c62da2135c835010209aa093c6a1094a210c093426b8d7221ba061cb5716ba424c040c0811672030c5aa8dcb01022ce40618b5510ce21a457e408184d620c404080ed25662d6c5af920b16c200f4628836716ce08844d08b5c81872c7c1358b5f01864aa45b3426b81020bcc41940c390622c7c5af822f0626218c5b48b5d248202047438b610fba42b43d280c31d3e594405040c38e0a1f743b78a1f144224843a28de913ca1cb413e89f5103a142c0268c9c81032d7c5ab806116ce2d74521886910c62d545b4808116c2009c06187dd0e0a2d6c8168d610bde3a7c50f8a1d1442289458f8921130637a46b6895113ca2244189877d206a48a4396860f1ab227d432f865b213a20743dd80af04d616e427c8eb314ed02067438b5700c22d9c4318b5701022d6c2f7902d07ba2d5458f831307b62ce41ce8a4316d235845af822f0ede1b1c3658359086610d41a683550c1a0f6c0408b5f0de61c2c58f8b39045e1dbc377872c8de70e741ed8b3916d22c7c5ab83dd010235845af822f0d96290c8168b5b0bde1dbc5aa83130d8e0d642198435069a0d549b289890dde26cc39687090e911bbe5ad8b5716ba26dc6718e9f0c7226445ac434da6ca0c941a689890c1e26148f7435996722c7c5ab8b5f045e4d944168b690dea2d7453e8359064a1bbc74f92650e321dd478386390a6e2d62377c76f045e17bc50f8a1d1242473c854895113661eec51346cb96ae01840408b1f07ba0f6c59c839d16ce245c67186ca8d8f2d5459c8b531c0239e497f408187b6020459c42f3963e0f6c59c83dd16aa0bcc5b392a916bd0bce36386a105e51b1e41683db16720f745aa8b1f10c62da45af86f517de1b1c3e987dd16c21c643ab82bf0f391b1e41683db16720f745aa8b1f10c62da45af86f517de1bbc422841f163e1dbc1ed8b39045e218c5b483dd16aa0e7430b86130196142c1ac91cf123a252c50f8c691a3640e4363816c8ddf218c5b48d6116b620b41ed8b3907ba2d5458f8b5f0dea1dbc1178b5d073a211c76081cd047a1bcc37d8b611d3e1bbc3828a1d02da416c14c831f05e246ba37dc71913cd1bce4318b691ac22d6c41683db16720f745aa8b1f16be1bd43b7831316b21bcc48c871901fe1784415816d2276483237acb6303464ca2179c617002a0f6c1ce810b1da22fbc20f812701c21f9c73c82f31a9229f2040c01504b62da40408b528de72d74419886310d20f6c5b48b5516722c7c37d816d0de63d4c05046f396b22d8458f8b6914863a7c50f8b5f045e18e447b46ef9aea218c59c86fb16d11b2e5ad8b5d10923a7c48e8d1b16aa350c4a4903902da1dd463486cb16ae2d7c6c691d10c722d8c1208cc716b11b2e5af86c796aa0c4c5ad8b5d10923a7c3b78d8d23a209f45b18241009a1c6464287570fa6039235ccb0316ba1ae49ca93ce8d732d7c5818b610186189c58f46539f621fa4314c56918fd189e00a8b5b16ba01845ab8f8d142e224450989e5142224843db8b55106a290c9548ed9208a4b9459c87d300da38142f389ba8b6f15fc38c8e590c3637ec27e92d100350f0e19a8c6285470f0c15145999652005459b447d997e226a128c25108fa0dda28acc0f140a22445008c7913f6350c3b38c4306a2428c192803504a61cf2270c80d150606ce26781b309ad041e4fc8ce3090234c46bd8a0118f21dac9b484e1187e) (q (ReplayFast.packedGroup 6 0x13d42894381807e2e140508bbf176e01ec5b8845725c2317c5e18767076e303c4fd8d23108a0e043818bb90e52142c3228613172d0e0601f8b8501422efc03d8b7118b61e6c14f8571003631dc00440ad853a2f0c01f8b8501422efc5db807b16e20edc3b38c0f13f2281461d8891070210b423984b3096a12c47ac8a91099e13445708b5b061607842da83211b121d6c3228c81015a4262216cbc1177a10b45e0803f170a02845df8bb700f62dc497088451a820592216c0a1177e2edc01f8b850f4a01ec5b88847085a334414c8ec102c910b601f8b8501422efc03d8b7110b21fe42e38ef700110e060508bbf176e00fc5c283b7181e27e461d8a0113ca1d9c3d28bbd178201ec5b88a57083e10cc21a838107761f4c42c92a1035a08dc18f833d16b6094443e881d0992362407b863100110eee20f803f170a02845df807b16e2211c668829f05323b045cb8861052a18ea1c0c03f170a02845df807b16e211cc2588b5b064230fc594429d81422efc01f8b8517720edc9b3403f853a2eec01f85b6869f08bc16e42eb89424dd201fc0a1177e00fc17588490dc600fc0ea829d19762eea175cbc30dc2002201fc6b701422efc1c08bc30dd216d45dc876d014200fc5e083c5177e0d3c5a18bb714ae0ebc3928e3513f627e41758d0d1dd6338c38b87c11e6a2dc42cf86c70eb50e06050803f17820d3c5a18bbf17720e0421688c316510e065dc829d1776129414a84a905ae028401f8bc1078a2efc1a78b43098e2edc52b8b712216302c3db89fb1402348c68689d113ca20fc1c08bbd08d23e0cb09826d0fb2165a1c0c719053e457c6e08cd310aa008c2d28914807f2ee414e8bbb0e861d445d38865178602845df834f16862ca499583bb155227ec6918d8d177a1c641c086e90a7e1774ae28de7007d0e0614e8bbb0e861d441c08ba68ea31d0c30f88650dc51d0e14e85b71775171e780920d082e10540b8829f15c10a760508bbf176e05942e38bc1053a02845df834f176e129409886268de71cf43a1870f0a510a7637984a50ea20a745ad475181422efc2e38bc110ca2ef43868bc30fba348459446f396e2171c5e0834f25d5171e1a78b430b8e2dc477589fb0de51b1e79686c68de702845df83af0ec62ee2373cef72ca51b2e2a28e568853179c21445c787ce2ca42e386c796b60a7425245c7869e2d0c24b8bb88aa3111c19b91aa869f02845df834f0011150e33c8613193d0d3e1a7836d176e02845df800b0c4d0ebe0508bbf078a20ba1a7cb5b069e1b1c58690590bb23a320f8c3350796377c67d84ed023e07c21a7cb5b0d8e304458643398d8e2c3214ecbb701422efc536862683af357c988829f052905fe355817e80ff01fc3908025176e02845df864b00122c34600917b0ff60a747fa407f83ae2eec0508bbf17721d8c03f8a1f1a7a20bc1d7917916b501fe0eb807f08e62f0c4288147109d01fe0508bbf1772075c5dd876300fe2f041e2882f13f6343469187b725920d3c41c407fa2f20ce403f89f919c62f0c0eb8bbb16b641ec2a18b7080ff02845df81d717762ee43b1807f176e20bc3258009075e2db22a1c7cd1e02465456e845700410ce6390833910ca2e14390807b14f22dc219cc6e716850a5e0cd802080ff01fc0eb88590bba2b74374407f8e420094730807e83af1c8401285510fe6075c9ba807f042a0a5c6e287570b8e150c1a083390c3a210451541d78aa21fcc390802503ae16da2e3c5510ba64a348dc85a3067218721d7c0a1075e2efa2a8c5510b6d0ebe1d78b288b6f02845df8c25001115463718721004a0e0437485dd0bb2571403f8db5057d0e060ea8cba86731c840508bbf004a1fcc19c937500fe0a7414a800883af01fc0eb82152b8a4bb219cc551070e1fcc19c8c0510fe318a19cc55101962ee44328bc1078a1edc1c0833918c515463f98721176e02845df87cd054212843ce88730c9630cc0758b0c88d32ee45de8f7d1f410e1e0508bbf070e16ec0044387878a16dc59482410aa22dc40508bbf0b8e21945c2807b0ee60c4c5a183350d96280450284691a362244430827508e60e1c1108d93209d171e59480a1177e171c4fd86f5105d171e5e0855116e22edc6868eaf16860cd42e384a70de64dd45cb8dab1779171e5e08b851d22318c3d745b78aa22dc40508bbf0b8e2e14432809d17822d0c1e28eeb13f616da365c0a10b6e2efa2e3c55116e202845df807b16861b1c3658b0c88d32edc0508bbf00f62d0c3fe87ff011e006c23486268aa302845df8551067a4c443fe801b0ade00220f5c5c703d51d2612091028307060c472437da2660df239fd1331e251cde19e885f0e4f23f420e47258142384c5df471587a20cf43f742ff85fe075c2ee801a82cf0c847974077853e0a640b3801b0ae24a2c03b46ff994e15aa37dcce51815127624e90728deb02845df877117711bce26386f30d8f028477d8bbe838f0f2c19a84a309da07c40e38fea8b8f171c46f43c58d8e02845df8bb716520f141e083af16b60594379c0a1177e2e1458680ed2332521c377c20d0d971fc400446c781422efc5a183bb16510fb61f68b968d73277419583768b2f1edc7368e031f421c1c3ed85970ab6240c4b291910f0607ec145434f869e10dc5a1850b176e02845df83ed0c962e5c6038b0c869f2edc20f8b85069e) (ReplayFast.packedGroup 6 0x5b45bd40cf8ad2158c54b40b79d820df2059c3b722d502c63ed9596814310d41a94085845e32cc0d08351031e275a03fc3130ece00d426b81b303ca21f4369407b866a0e5c848916080f31d9c3ef9278807f1c846f1403780fe2d0c04289f919c601e40508bbf176e00fc3258009161a00dc5dd85b720c61adc6ee8850806f3f240508bbf176e192c5868009007e2e1403c807f168602144fc8ce31e56280463c807b16e22ca40838b5b17d60cf460881171bce2144290870308e600da042c0a1177e00fc2e88b8480ff02845df8bb70c4e01ec5b88337069201e442480a1177e2edc01f8b85025201fc5ad808508a60fb496d8bb90b7a2ca474782c11bae08444fc80bd271a338c51e8f2b1af6041c7fc8bbb272626f431840ab8162087a042c0a1177e2edc0b280a1177e2edc01f8b8500f201fc6ee8bc116b60eac094807b16e2295c07691f1180e19e42d684dd04422ca437a83af0e4a34444fd8a0113f21b1421c8d0d1a36338c08382dd1776229c1828e5b177901fe1e6807b16e20cdc03c8849007e01fc229911b036901fe594803f170a02845df8bb717723a3c4fc8ce313f634346918771079a0db4094807b16e20cdc03c8bc107da03b45f58f4d150a49945de407b81422efc01f8b85016601fc5e0803f170a02845df8bb700f62d0c03c86450c9618fc5cb8b0d007a47c459486a9177242d4747911b07de2d6a006cd3106520abc006887880ff00fc5c2807908f62edc1e284270dda21440ad925480f32ee40508bbf176e05940508bbf010a2d0c01f8b8500f22f041e2807f16523f0c3b889fb1a46343419c80ed016e107c2138b71066e02ac1b48bbb044208ec8908c1d1b3902de0428b43067202845df807917820f1459487711a2219e48f840ab80f22f040428b43066e396c4158adf08d23c246cf407f9f9201e403f87af177a02145a18bc1078a02845df83af1c7227ec33c8d231f42142c055861a80f302845df8bc3010a2d0c885803f170a01e438188230e0a1c1c0bd8e8517762ef45ad882b1cb60eaca5e923d16e227e423a8c3b1fee0de412093451b8a379428184fd01da30341a0407981422efc01f8b8500f202ce1e08b2880f302145a1807916b63a1419a8bb701422efc3258b0d233203b41e6959080f302845df8bc3010a2d0c05b831f06522dc403c84730156293484b82211d82366c55a40ab976e02840558bbe80f32d0c0508bbf176e01e455a8221016501e622980a1177e00fc5c28c0b140a22445008c7913ca2edc52b87a50f761e9c03c8099177a2eec760823709b23a5457085b514722ca205bc0a1177e2f0c0428b43007e2e1460589f91876442c5db8a57019e1e943d38bbd00fe02dc5b8833700f202645dd8ec125f611cc6328b28816f302c4fd896f140a22444fc8c3b125e348c30084751d42286c05b82270e5a13d410084d1084a275c31f85fe84031ee43dd81e51586275c1ff82011031089e60589f91876286c05b80f71d4211d44fd892f0c0208840fc822709de1292113d23d01160da486280c8819f02845df8085168600fc5c28c0b13f625bc4fc8c3b1a46442c3008bb714ae2ad4394822109ea033c5b8847514361ae405b84a4819f02845df8bb701672934055c0ed0c4d02165e180a1177e2edc01f8b85076e0a745e0808517760e1c5ad8321177219146058b9713f202cc05588d8816700fc5c28bc300f62dc4381870702f62ef47b98dc11d8244ca055c0a1177e00fc5c28bb700f62dc43228b9700f202845df882119662ca203cc7a50f4e2ef438c87f318c63dcc3ce840700f1021605580850f4e2ee2056c2270ad5021601f8b8501422efc5db83b714ae021419380ac810b00fc5c280a1177e2edc1db8a570ece303c8c487d5010a02b44fd8a010bce179400780b313a227946408fb10c9210d437f40ad8e1a1d9c60787d5010a27ec50085e70bca274463c8fb10f0238a462784f90ad6080411340ab807e2e140508bbf176e01ec5b883b71786295c0568767181e27ec50089f9140a350c4f28c3b11222b4c055847309622a445ad83211b1246f4035824f019e08d45dc896f1a461ca427a84c8846b1c3c39c8819102a179c2ad40cf981e27e43b380b701fa236443e8739219d02ae5e1803f170a02845df8bb700f62dc414e8bc1177a1d9c05683b7181e27ec6918a57046a3c04067842d086a0eec3e387c917721c14394872b0a160d2c4b784f5099217e42f980ab174e2e5c38f84bb18ee0bcc570861b053e200420c44c98e0a1cac11488cb094b004c31f88d4885b033c01f8b8501422efc03d8b71085a0c845ad81d7001110b606780a1177e00fc5c283b7181e27ec6a18d230ece320421684a5172e034c4658bb8894b00fc5c2807b16e20bcc3098bb90a163dd2179c84105e510b601f8b8501422efc03d8b71076e06048538c33172e0e0642382f399a20a6476040cf807e2e140508bbf176e01ec5b88767076e303c50089e515a631e452b87d30ff24a8440a88170b8e06b411b85e70bca2394277875b063e0cf421a8c8116b6033c782884a846b2f0c01f8b8501422efc5db807b16e20a745e08bbd0ece02b41db8c0f140227945698a05112231e44fd8d431a46295c20f92e10b0e0e043e992a11b86205440b81ad0bca0c44472875b0dbe2a44474895511ea0bcc28a83211e0a08d485387050e52)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xf54708806f02921eac19e882b0c2e19e456f8a1313aa1864285821d04324f9c0fb8f7d05521c0c008801d07ce10747d1839b082a2bd4317841f05963d040d9852126e6006c3e982d71c761b14361875b120a0a2c3c08bdb17a62cc43b28d2482b7038c085809b002a043c08c83cf07aa384403781490f56185c33c8adf1416338c97e801108e64df41c48fed0c6204d44284149821e0f3c1ea811901c638440378d8f25fa0cf4415801d0e4605dc3ba90eb095a0e2400d80c9223e18442e6410f81c6042c19e8119105600547438e1100e621bc24d80550896043a071c0e310c605240ad80e30962219c19e8c1d02ca06a40ba92111a3e39f420e82f504c6318c834416589620cf46af8d57033a39f41cd82f504c6318c152414982b6038c258886702320cf40bf8c1d02ca4f9c0a481751aae22240ce802082eb06a4238414981c612c419e92110292347a0b2cf010e420a84656415b81c612c4433833d10c6056c0b282e91e02465415092a103364e3c68f899904c9059608c80e3067a056c7c988630962219c5778c632d620d720adc0e30962046419e815b105605940ba935d023905d60ba935d2ab505d620e90eb20d23b140bc416581c6046419e88630962219c68f839507aa0d720adc0e309620cf49f3815b073603c4787915b03362224010415b81c6218c258886702320cf40a4893924220f547f38616829308543938f0e81c7046419e817b1056056c38d80e315de0592071c0e3013604643558679047a3fe40ad923900da0cf40bd882b0e3621a40468037002256542fa91bb143a254432f815102ea07cc0b283d5295203840a4423d867a05ec415815b0e3648e411e416587ce0044071809b011a21a40ad923900da05940da833d02f620ac38d86412b2a08f608e86310c664abc8ab4165960e2bfc58a8aa51621056e071809b02f6046419e882b10d2023411e80b700de08fc39181651b1e3bd40ad423f88aa1f2414c82d505e20c6a0bdd3e705be046419e80e3013605fc434808d002200dc1f3823f00da06d435e817b17162f441378b2e847f0d0c756943d047d09be0368aa517b505ee16f80e3013621a40468011067228740bd8d231d5a0d0c1378b8916462cf46c68b8c84df0b7c071809b011a004401b833902f63ab41a1834b143a348c51089e513a2254415781f7023218041828b1d165a28ec59587dd22722cc43d38e8104de02c4314860686871c841a1417b9442279450e89d102320cf40bf808d108e05ec3e48721047e0d0a1a5c33d08ae101473e839a86734994689430585be038c04d808d060a1c848a38ead06850c16071809b10d20234008833d1a2628745108a2513a22794448817b083e0c1420e8473206e4a8a182c33d18b905ee9e58119067a05fc43488471d9e05ea16fc33d2ba10b76157801100da344c7a393d11b4a28846f589e522590abe3518bd10ed22cb2071ce0907a6349c1578835006e00445e7964d0cfe038c1608f7d25750b0619e8f930fce0472071c3d31a4e126c263883500220cf41b683e71ef614d42fa8f9301c6282c41d841f1e02556c9a141b3a7963df45e28bc9178e2cac3b281b2855f1bc4704429d9e1620e45a28437170d089e5a28bc5165636545c341b3a35255e20a5ccf92a9d04660d98ee707aa3a1c08c814b0136018480841b38232052c0d941198296026c030825b10ce12c464f8b81053a285c44881190c3e089c59f849510ae14ea113c06117020abc592411984b6052c04d8c9f00c2219c5c0829d023212c459291790a82089c1319211167e0abe9548b9a853b01846bb883b10ae2cfa113c14b013604d4030825b17fe219c64f80371416285c49988910cbe05446ab8307083e14ea08cc14b01360184592825b067a046443384b1193e2e04113813504b62ffc0308b99173e00dc3d48f1b1426282c4f2893315f2197c5ce815119da4f9c834422780c2219c5c08b99173e2c9412d80370f523c6c50989e515f207a60f48b9c8233052c12d80110136018464f90d70022018408c41b3813601840f4901082970234434822700da06d4113806d10d2023468081b3044e01b4434808d029505d6049809102e9089e11389a503663b9a113c7750366379c390871f10624af4a548ee68367187c434808d04b600dc0f4822700da4f2c4318011036a1af414e81f71a0219ec0d985ef109a287c50e8a21144a260c6f488e112a2279444882df1ed6196c05c82af0d4635742df84f908a10abe5a38b8917a62cb4a2d83b30ed20bf475980ce853b07a4113886304b654846f392af0e4614b437485011822173c977422783d2096c6f387e70e3e548408e93490a66089c04884af02e2456a113c8630dd1087e38f878f02d6106a108c71f19a908064ee8652836b2e1c5e28b45036a2f220f4c7751ba506d69948b2a836701b45c58b4917b62a545e841af94be1d846b2418383c21214268417b80da042c19e88470f4a05ec13f8781171a2f6c9d28b3082f707a420a4165a6ba20aa0adc10b10c63fe44168d4d1a26288c4498a2113ca28744e88951143e248443486e30d6200dc036833d011a19e442286ab02fe20ac39185050a0e056c20d8a3504fe05d42da85df0bc2363c4d2875f103a565415b945b0bea1c0484e8c9b0cbe341c5c681af0305056e01b81510046197c10885f504fe2ebc64d8baa820f) (ReplayFast.packedGroup 6 0x3fe409286a91c76026a092d2e10d6504663f38029024e038601480051f261c7c20980e10f4213fc08c8f9922c904660148f9308261c7c07087a109fe15d42ac87e7024a05443098037017e02f43e986790d66218c0088ff90cc2476442640e1800a00a47c9841322663e6461985b10f4a02fc05e87d3013619e40b986b324ce353a014c0bd000a0524070878b08320b4c0148c5f0c26146c3e840e1800a02f40a48f9301c2046430c851b027601d208cc7e7000a02f40a48125006e03847c98337063e13bc05f87d301c60204065922502ca026c0b9811902f60a6414f879700ea161c28d84e70c26148433c81a90fe6219c0bc8b4720ce2d220d4c5db0a421f4c0d491c90e9620220d4c011010217d404d882d109a287c50e92671c7635e44708951057a518c315865f0e1600040808187152d05ee38f84190f4232b461a4125824a312208cc0bf1f260cdc5a0800502ca026c05e80e3010238f408c87f310ce05e20b2ce63108a3b0414c8418823300dc00880bf1ff22ea405e87d30136213450e8d0d1f1a2eaa087cdb906f645445c140e1800a02f40b28148817f02f400287e7017e05940b58148817f03843f380bd000a043c03a8f57017e04640a4d20d1c0e370208cc10f00ea3e4c28d8575029102fe05f8f930e3e15d4af1410f81c21f9c0028299021e184c30b8119027720a490684ff275d043e00280e1026e115414c8073021e43ac9068c490d65043e00280e1026e115414c80730fce102408786b2826f0a6420a8419105248349d78c490a0606aa070c0bd000a1e1c811878b0f12452c4158e7b1b821064070807518660b3409b813b029314bc273413b89fa18bc3348c1c826f184c30b84fd22d218cc317813b026e10bc9ac40e180de3e6433940bd817a0a640708829241a0524811807502cb146454641498f36304c2ba8dd481c300143e680bd05320df40028149082e02f414c81a900ea16b430c80bd000a1f3414c8ec10136052420b8679083e20ac38c8f9301c60204065819101c236644338c031d6e0c842bc4149817a00143e68f93053205ac05f807523ae00143e68f93024f02fc30b4125853e0a6400e95f9258e006c2ea911f159e104c7c940bd800a1f3405e810f105255dc906410f9f2605dc20e40bd800a1f3405e810f02333e4c05f841c821f043c414920d186a1e8a087c0bd000a3e64087811918661aca08cc7cd19a21e748f092e1089620a438f80bf1b3102f630b80bd021f16c42d1879e817b001430b8f99017a37049538f390c3102f6002807510524bec2c4400581c6043c2078411039e3e4c3f38177017e05ac08c81270c2e00144318c330d5202f42754005821e10443f3840f1f2602fc07181cf0232049c30b816b02ee00143598571153a1e7a002c11901c6043c208840f1f261f9c0bb80bf02d6073c093809b10561c64202808123360044092879f0f4a2a7403a82d106d2300c5e78004824b16048dc85a30c350466087840f0fce3e4c0bb816b017e21a430b8f570d65043e3f3810f01c605240928f930e3e103408c8ecb024e1e8c281857b0c5e466c3744119824a3e4c2068401063e1c7c0a48119021e00dc23980e3010205944318ff9002202f44288a1d12a205ec33c8841286e1e743d088090ab2140c32d85f515562ea45c1839f0d3609043ba875882f7012c0bac06f016d05960928f93081a1c7c0a48119021e00dc071809b02ca1e8c3d087d3024e1e9425a801101ca2874686829c82cb0494087857509fe3dba092c1490232043c01b847301c648346e087030e3205943cc841b02f606cc04d8175184212d42c085d5024a19e433f8aef18e506ce20f8dc10e321c0c071808110c64b8442280110b422bbca1c861b02aa31cc50f80cb15b6246c907417ba41a37040b28799083605ec970884502ff1684309417ba41a37040b287990836052408c810f02ea30842598295251a18ba0b2cdc10e321c0c90681490232043c01b847301c6059425a84b30036218c04d885d024a19e433f8aef180231ca092c09b0e06020409280cb296a03840bc863115b631ca092c09b0e06020406480f7180204942ae850b02f62d24a2e8b4682f73a9413d41798c7a09ea0b2c1651b8248340a480e3017a05d4b0b8ec102f2006c0e994c1232e30cc02584030f3d05e617b8a3518be1e7a0bac14901c602f46e087190e06483408c810f08e6026c0ba81791d960e420bcc03702e631cc1c7867f15b635dc13d4175a41a038c0708aef019230740e981751a7d05966e087190292038c09384b515b905260b284db02910596250801110d2026c24e810f006e3e4c38f857b081a1e8c3d08bf90fa61e940add1812c9905260718081094200440878869093a0464239920d1b82106c38187190532052406480f71eae01d40ad8c031d6e2f3c19083a31371056e1ee883303de3e047b74149806e11cca5a80e102921764a8c86e2829318c46018eb7231629d208cc3371f260464223819107c1046619b8f9301c61f9c73d81910192074c08c812702920a6420191aa829347b43cf8a9d23c1049e95091a282331e648f691e10b46168430d410f821e127415c857d0d3e4b1c33b844b05320bfc20d88292d05043e00a87e7024e21ba071c11901c600540878e930d421a7c815886e821f043c0a4883102b50526071810b013600540878119079e)) (q (ReplayFast.packedGroup 6 0x12040358a9101f20b8452e40298052018404d88630052018404d886901c6020401480610136023412d80370bde001402b8b3d171a2c8c190897b1711015e01480610136038c0408011000a01b4046825b006e17bc1f3882d0902213c50f80570cf61af400092a31639015e0148061013602344908005056d00a6002802900ae026c057c08d00da3402044c8630135015e0148b81000a2e7c12d803700762e6403687a91e36284c4f28dc3164900ee592876f173500a601d80e30102022459f832104b62ffc5928005173e25ec5cd4005800a038c04083e70052026c0308b2500ae2e6c0578497167d015e002825b0052026c030805710ce004486b8b99006e2e6c05e80b5007e49943d2931f143902d60028029013601845ce8b9b01c6015c05a809104c252dc38c8057000a00a404d80611732096c01b8867002237049a280bd8fa61edc8c040b58e32001412d87751f2a1c6414f915f202e334a057c00500ae022612d8337088e3d741f085bd23da105412496890332008c51680de80af00a404d8061000a022402b80af017a2e72057c0b5083e02bc19b80050052026c03080571732096c01b8b9b134208841b183db097d02d60028029013601845c080e3010202d41d38b24816b00a404d8061000a038c06e8b9b173a020412d8037193e20ec50989e5142237a43db91fb124248a45cc89a10ec213645c08a4f016a0cac19680e108fe0dc436f8d5b09e2001a070c83b142e224486d806903c20794286875a81bb022402b80bd8e321fcc55e40b5800a096c01b80290136018464f883b142627945088de91bda015c30f8b81149e038c0408251016a2e6c38287b70ec223848fd85fb0bfa1b7c2a29608815f0014014809b00c22e0412d8c9f01c6020459f8321086e0e7c0578746816b06c423f90da815f46dc5cd40a1830a02bc0ff84fb1036206446888bb0aca037423f8f5880af00a404d8061000a2e04527825b006e327c071808107ce2ffc0b98b9500ae2cfc1908d77086e0e7c31e8a1114161d1c6f688e11266453c0ff865f0cb602bc559856480af0014014809b00c22e645ca864116120cdc7cb83db00ae037c54240898052026c030800517022e64527825b006e327c3bc80e301020f9c00890d7242a35ec50f8a1d1af234344a8883b1aee107c21c843b167e0cdc0448bff1f2e2e5432f865b0c8205442c78b09082e28d42ad83db098623344b28365035a037c0b184ef020215b42df862a811300a404d8061000a096c64f8b8101c6020400890d71af628746868d77167e20ec20f800504b60e0c25f4029800a096c05088630022038c04080b50fce00a4434808d01c2046450f81251056370418f808922be02f2044c25b011a37b400880e301020f9c416804501124c545c588e10e0a271a044c037000202242f78087253904966f680370e061c64022832111c217bc98a897d253904669fa884d0e32457c3e981251b81038641680bf0fce02840148869011a001412d803701c6020435e8b45170e2cac37c8bc70e32457c6e080bd84c23c9a05ac0a10c3e00a4434808d000a096c01b80e3010219e405a8847083e115c97088630b0e004424080bd10a2213c3e981470e3220ac20392a6817b02d42408a1f144a246c6f68891017a2e645a28a5b1a2a05143438321073e01ac0f584d0817b28944488a1f1bda246c24086810cf6293c59f8ae506420e7c0358ca506a6060c2cf88c50d3102860148869011a001412d803701c6020405e80a10cf2211c20f8863002202d42408d7b144a224486684cf06262cac33d8b24816b2e0433d8b868143218c07080bd000a096c5ff803701c602041f3882d002200040028869204d0006190839f1af626d48078df1143e287400082051236254432f865b016a06dc27d881b11a21594050816281c300140468d0a817f218c6a640bd800a096c69540298fce317c619813b03021e94046800504b600dc071808110c621a40088149063e483405e8029012a02fc09385390d9e124c30593f5143e28745108a250c6637b44a889e5112203dc0708ae4817b052418f800504b600dc431801101c602044348c330302317c3d2808d0fa61e2c0b28a3d017a309408c862f0d9e14844268a1f143a28845128de912a2279444880e11f8902f6071800504b6023443188690292483418f87e718be30cc09d80bd0a621dd47834165863e17742ed87f50c5e02f20a4c7e718be30cc415813b9052087a014cc3303021e943f3800500520a7c00d81ad1b82049e4348863011a096c07180bf10560c7c08c81258a7a182a08cc0370022020408c86bd028e435c8558b87178e17bc24087051add046604093f5143e28745108a25124237b44a889e5112203845278b99167e2e045cd8b9d073e09443b091390fba21f440a40e19236248401b85ef11c25a2c0708bd114c62512070c0370e2206bc3828b89178a333c24089b5073e37c432f806b016a1cd411a40bf810202fc05e83211a1502fe298860a817b2a3c0404029800a096c01b88630022038c040886918be1f9c0468ff5147a1e8c2ac8503105600a420c81510c5e2ffc7fc866512a228746bd902680530c7c12d80e3010200a404894ed0c162a3a014c31f01022b643ae862f151d001605f80bd0fa600143f3802901c248346e0816b02ee05c43ca92a1082a046433c841f0022) (ReplayFast.packedGroup 6 0x21c2e48039143e37b448d80e301020c849e587cb0666238407c83a10bf217dc75b8ccb01f616ac1bd8243103502be046809b000a006400e8867002204d429a401d81c6021c00e8019000200145c18b8d171609ec5c3809b25aa31e4510886314620042046c005021600dc00e801910d22e0c2fa800117162e3418c80e30102021c190886320620042043c01d0032000400280e3010e2e345c58b3d170e023404d87a90a3e4b540878036810f21a443380870136001400c8001026a219c0088d13143a343401c83d9015e20ca01cc061000a096c5cf8039172d02be07180010032026c09a800510ce1d7c03680111a26287c6f48549293255ec63840a1841e1b72043c00118050076050825b003a131c00080e3000a04645ce8b25010e1d94057809b193e04ca057c005015d046602280a104b600dc00c80050002007472e84c701c602040088481220e494c364885123f2018450f809b05ba37b404683731575043e98f89c481c3185414540bd817e026a050c00500da0284000801d1cba131c071801901021a8c05e94490216023401b95952b1617d41908df3021d02f6000801d0d46001403680e309c6028430080050002007472e80e3003202049258593164e2cc451d80bd0136188c2cc85f51f1a4c7c8a2867f07f6284c50589e10ace15a460b832b13aa0b6c499920318fd02f6002801d01420064071808124962c9c51d8b310c02042c0468037163a17d419083fa81430074000800517b601b43d38bc7017a0f7c597939b265227845a4931f014102f6000801d000a2f6c0718081090225cc597401d80022f44416801d1a9a005401b886301360014071808117a63df45e2931f138a51d4596404580c2022200ec019000200140718081090250e450f8de900da072400e800117a100760718081000a007404d810b006e000400c8481287228742fa84c7008a0c8453d8bd2808b023400080e30089007600e80051ef90076263801d0002038c00c8005026a3eba00eca1d1a1a01840718081090221240008019000a20dc41c81930872007412d91b1172e293c5cf8b95280e308c344856923f2001c2d5401d943a343441c841f184e2d1c19b910f2992006600e8019000a01b400080e3010202f404d82af011a038408c8b8b167a035c591411981c200140368019017a026c04681b5021600dc00080e30102046400886bd008a463c70f89b4823302f404440e1800a006405e809b0002038c4319444817b0064002800101c6020405e8015006e04640708bd3165a00a45e84119800200140718267170d03860028001279600743518f7d2352278405e8015006e20d400c806d01c6020433f8f0b14222484394850b0c26186460e80cb02f230048cd9535002a0cdc41583a9043a038205ec0051efa007400c80012796038c0408011288a1a8c1e3401d84b600dc00c800500da00040718081017a17bc030809b011a007205ecb9d164a2e6c5c08f112495007613b886304b600dc2f78001055e023400c80052796038c0408011288a011435e900f1d4d006643480010136018400c88672021006600088672c9a038c008800528921f2c04d806d010202f401b801d239255ec07c83330ebe00646018679258e0e8430c832106de20dc15480cb0926284450982551242279421f90850611007600e800501c604640ed8e110daa0dfc2248291093a105208cc0e3241a33c462b40e1883a22248e040bd800a01b404d8f7d0002056c00840a1811a026a01ccf1b173100a678d8e2728e9000601480390f4a02f400280e301020f9c4168f7d0136042c434884700da562c01b867910c606d400886bd109a287c49080a12b2a17d400080dc8143001401c8f7d01c2026a014c775000a00e47be809b00524b8435480e310c60044036810b006e02f443481b50d7a213450f891b2b16107c050410f8f4e2cc2050c0810642392201cc0a110c600e202bc321127d00e600280a1021600dc072806d017a038c04083e7105a00447fc884d143e288449089e504d61dd48e495952a6a17d406e800101ca038c00280a102163fe40368011109a28844f28a1f006e02f4040867910d2565402b85f52a6a0c84470870300720044002806d017a00a407180811d0e1dd41ce8f4904823b343ac88070a620244a6f920d15de119c44640a181ca02f40148005013604d43ba80a1002a38440088f3b27ce01cc037853500a233646c7867903950286072809b026a02f4002806d01c600dc0508867002214d442691811c7a3ee47bb8a1f168a17d438392d2814300dc0148e87073a039404d8135017a0014036860101c602041f381b52b2a0a7433f931f0bea2844505894913c2451448d89332a6a197c1908ccb11c2043c3368437091a0284562410f902e516c3838b8d14a22cc207cd589239103964c8939481c302f4071899104d503765918573171902f6464808d10de02f4046800500da005401b809b24164e547be931f13c247fcaa08ed91c3502f6046800500da005401b809b01c6482c0408bc914b62e1c59587a906264e545e28fd917523b7c76c87070bea10ec21c89e113ca235c64b89d1065a033c64c405781c602040aa886300220014036810b01ca287c6f68a9915b60c840878a25112228744e8891b006e47fc02b80b58bea190447087071629015e1908ccb175e2e0c5858c9b234e))) (q (q (ReplayFast.packedGroup 6 0xe400c93cb000a000432780a3017e24043af812310c6026ca24867f058a20f45088a171242224410b872b0e5208842858da728523dba091c01900da0f3c32780392796001400080110d7a4c9c50f8de90e7a1cec1208521197a48448e281d30dd218bc09180f8817f00640028b9f17022c245cd8b2500da1e9c76c801d9bfe0072051c00102da0204194803900324f2c0028f7f01462c8c51d8b2d15fe2cc423a806d0d461e9c63e824f258a0fec2fd85fd0026117c4ad8d2313a21ca46db8e8081470204125800102da0ca400c8039014611d412c8b8d0d4601b490f81250f4e27142fd85fd125e27447408c9b0fd219641f5848681473dfc000816d01020ca400c803918ca249c63c93cb00da0abc6fa401980720014000816d017e006409680a302662e745c08b0928622c94a6e966a8267028c01c8019004e02fc0968081000205b401b80050bde191c5898b1124622bfc382901a824b2e241728b22814702fc0968f7e803304b401c80bf0146049405f8f7f014600e400088630022380400c9438824b0014000809b024a005401b867f21ba04cc508967a82670204002800102da37b455b95410c823aa45834125826a0492051c0a3025b00e4b5840a3817e028c054d23d2c5a14bc05440a39f2e1cfc7c98191150a028c09683b1183904b600092b52355028e000816d01020ca405f8f7f00a200e400286a110c620c401b80111c02491435e92df014614849938c1f143e2cb46f489f4824b00440008e011efe049200ccdef003104967db801882170d7c6b940bf817e042c431811981da0f6c41989f1000200f42a5910d06ce4adc30e410b817e005401c800110c6026c64f806117361edcb58831c817f00e4b58886f0002020401c80bf02da00440028c51004e2ffc7fc897f08de042a05fc00102da00441ed8039000a23fc43780811c0231441948027006e1af47d28a1d125e254405e8c33021619ec2f7865b12fe1564381838d0f361e842ee962d017d042e75e8b9c817f09fc2de8d9307ed02f603780e908c902d6565867d0cc102be31780a989ee18ca01cc621015e20b405f8039164e2e0c00280af000205b4424847b016a0cd49058b0b01524bd47fc894719c6214c631806c816b00e40578b27016a482c58540b597060014000816d01020e9c23d831310924bd46d8894b128e00dc6f68ce30216371c61587190482291a057d20b272a482c04d8039000a00040b68b8316163a1c1ce83cf10de020400a92f7006d00e6905803881530f0c08540398c3e3b9c01c80150002482c4c38719272620ac91e80a90d4221ba054c57f0c4a0d3201cc0af000202a443180111c0202bc0408005000205b41e48a1f0c8228944488ded00721c64905861f0eea3dfc8038af6815302bc040800102da00dc9058005013619fc7bf967b0c6e285c448864101522c1a057c0390e32482c30f83350b3639da01cd20b006e00143208b07162a2bfc74383cf16220204000816d06521e9c0368ed9016a278a002c00102da2e1c0578129165602f40028ba900720f3c0408e4b1bda252c054809b10c602f401c83cf010200040b68b87165602bc09480051752392c6f6894b0152026c50f8a0d00223e7c61586eb28723fe43e987190506145c7734039800205b407f8b8716562d145e292a9011100165c38039168a2cac00284b90135001608c8039170e2cac416800102da00145a24039800205b405e83cf01022cac5c3882d024a353408c8bc70072407a093cf0910550496000816d017a0f3c0408329141a2cac5c38313015e0efc09281271ce2287c5128ded11220de409684d4824f00040b6832916560efc0368719192904965e392b921dd02f605e8011024a00040b68b8708f6049c7439438824f3f645c38b2b000205b405e801106262f140928ba908f602bc1df8129143e28943a2891b1bda22445408e4b099e2d1420f8a891b4e088413a8241197a1a7409e94b4824b00040b68b87017a004423d80af16560efc52d8bc502322f1c3b2825721120c4c7388a1f144228946f489e5112227d49d2881d09aa45dc4eb85b903be1ab208cc0af02524e5207cc335150a32dc8b040bd9d0e2f1c5958769170e00040b688630136109c80f8081017a5ac439740bd800205b45e4806d267502be0578863017a038e0009048817b2c3c90580bd1732009c01b85ef000205b40578b2b178e1da458783db170e0c4c52d8bc510c61c1400889ad08f61f74738897304ae0cd447f8a1f143a288c5d48ff91bd223844a88919188a263454f8c370efa580419885950f7603dc4518683110a29dc0ee88b2817b02bc5878c51017900165e380bf000a40e205ec0af000205b443180fe815f2c3c5c3800102da026c59580af178e482c5a283b304e102be587809b00c22e643998001015e248c55889a5017a1d7c1118226817b269400089f101da466454492b7060502be5c3800102da343492e8bc4811b3bac0444039884e022200ec313000205b441692f5145211ec21380bc803300040b680810652446489e868d101d00163ee956c80030064046809b026a007400080e3000a01b443380111a26287c6f481c90072021e5e39687293100e6046809b003a219c00280190002004409a8d13143a34340438f35015e19e4349867f006e023404d80050032000400e8867002204d46898a1d1a1a) (ReplayFast.packedGroup 6 0x2fc2067c6e5262102fe83482a500de39f2044d38f0111026e0008ee4811b00049fb4089882a0a5c20e4081a41a0822036c9d713b901860008872808b00045358b7b17c605840ac80ce804f000430c836506d214041099653023a0f9200fc44f052247b200ec00125b500666f3833d003203240bb817122dd006619e821926fa0e6a008cb1b1a9a00645b4801d291200445ec401d800255ec43840198002045c9858870802300045a88d4d0eda2c6c5f683e714e6180419080110d423b0443880370552131c098882f17ce044c4fd87a70e0e415c2858ab50c3208a40658c8112de17f444d8819126e254c221805d0a2500466a686170c26032c075850b190247d40894005883e088466f4001800a219c000800510d210c40714001803a0064008801f004e038c022800100c20cd4002963500a2128c26d8f410a66173c1f086331f1e3da4a594061800a21a404d862307b220cc3af92111a3e090408f950b0c5e1adcb5893d08003038c0228335000a21a4013964d0022298c5e88b2f00da460c000816d091e0014434809b0f6e0f64419875f235201844f08c6914261f0446789930f861f8c184406d800a009c071886901362f443db8045066a0f64419875f2c9a00440009183235228740308c6914263e3401b835b2d621adca614061800a0f64419875f2c6a014439587290442142ca008da70c2616a426d854f18ea347a022c00501c60f64419875f004e21a4b1a8eb701360044000816d010202a4194848b008a2f4459787b7075a43848c191a8808b0044000816d0102122c1948005004e038c43496351d6e026c19987dd24d9009e002886908b1007e00c8011000a000400f8e8707b23f8200fc01914ea21a4002401d803e0014000801d000a219c434964c803f187c002801f07a63a1c43488671066026c008875f008a00dc0138332808b00141e9800102da3a1c43380ff066a20cc959835b01f21b947c88d090279009e04d8577000205b42fa867f004e1f743f18a6317a21edc7c6931f141628744998d550073197c440816107e6220c92340279b5a460450f8a1d0f6e1efc3de8de912a2297c5e88c370efa15dc000816d0bea19fc571401f8aee0014000816d0102007c43380110916214450e8d0d000a21a404d88670002372ca11807d2566107c66d8036803f001443480050102007c433809b000205b40088eb701f60d5c07a401f800a000400ec16d1d0e219c1ec80fe8033219c002c01d000205b400c801f0102001459e8b2317120e847238088800b006400f8081219a00145a38b1d00720222002c019004e00040b6801f002a001404090cd08ea00dc73c8421008a400c8a984cf164e164c5968a3b06220c2c2fa886301360e1433f906526c63b1c3858440808b00040b6808d129100e600f8081000205b423a80192a7e1c4a013c019003e020400e802701ca01b4866800102da11d400a80371cf20014431809b29b654fc33f86090f26032c5978b2d0c321a8c3829316804f007401380451701009e00e8015006e022400f8081000205b423a8019000a018433f8b3f0f262c9200fc019000205b407f8045003e009c0f4801f007229140138019000a00040b68b491716108405f8b1303ce0ed408c95448073009c00080110072555405f80190002502408ccc41129500e600f88032729009e013801900721ccc000809b2a7e007c0029423002a00dc33f8cdb1422285c6f488911802023c05f82170e0a1d8460b850b151a18646c793871ec2039c2908f54817f007c4d28997033d009e00c800128e2218c00c8b3f17022c941d980010912026a00fc019000205b4013801f134a01b400e8015006e218c04d80bf16922cbc1d98e4717a102fe04d81350032078c002867f000205b468e8a0b1266284c4f28a1112421d7c2fa858d0cbe196c683815f02c202fc19188e10e1e1c4440d884b15061b4490185aa817f001433f8019163a2d1c4fb89a10b1613cc44340a3914602d2036c01900d9007e0138019003e01b659e827b013600e6431801c803f00e400280192606001401c8577004e01b400f8eaa80db0014000816d002234cc81f89b0803f00e4013800102da005401b85f500da2c4c00f8b1080db1904002403980320014000816d16822c2c5c18b27084241144a5891b15022eaa013c01d00320014000816d002a00dc183890d10c6026ca9f867f1ec6078c50b8891042e009c5328b3c804f00040b680191ec6285c448953f000a009c58e90451601009e00c80012a7e05b47b18a11121a00143208196803b038c00cc01d0032314408c4019803a00e400c93cb000a00040b68027006e01b403085ef0136218c00886bd12fe020447f82dd04824844239863915f501b601c8027006e00741ed88330ebe00640368005000205b45c086b517363c44592886300221af4850407b802a00da00ec03900f62c4c01c8bd100722cbc00c8bdb17160014036801d273501ee01c801927960014000816d017e00dc051860100c219ec2f7809b00da048c1e7833500f60abc71281f72122484423981d310c620cc260801105ae1af499390e5143e28741988dcd124225446838f6b0cb6057c27c85bf157d048e05f8037014617bc00c808100724f2c000816d0652209c75188d9136e23844f1806d00a20abcb4e966121e61e9c40a8eef0e5102fe00c89868147)) (q (ReplayFast.packedGroup 6 0x27ec500895113ca31e45a2806d00ee01e43ef86bb0f721eec9c18d5d0406030c2df852301462cea03bc06d104a0c7c5a280bb168e04cc0c18b3d05f2302c5028891140227944fd89511a46044c41a877916921d8cb458a3f00f607dc1268ab505b61ca440f850b0bc2164414984d509ae362c23983e9083e2cec44592fb082a105c0c0807500ee30cc32285b30d522cfa149c59103c21bf437b875b0cb6259c62c424d83ee01b45a28b470266060c59e82f9181628144488a0118f227944fd8951022620d45a487632d1628fc03d87b90f7609340f2859f0b5e24ec0f081e5104a1d6c5418035103a111437e86f707e1093605d8b470f4a01b418f8b450266060c59e82f918162814448811309aa135c23983e9083e2cec97d88470c8a3b0459f41f783062cf41898b1c83870c4c1858311104a2d140998c0b13f625446918ab50e5207f4285823311ce23b435689590d7e191459f8db71982184a063c6810479030e2908b4501762d1c09982f9181628044f28113169216d403c852723361e945a0889d042a4b84317842f070101b65a28b470266060c59e82f91816280463c89e513f62d243b1968b147e01ec4b790550bea17f4063806d018606b43ef85e521862c720d6c52912be258c425824d0d2d030e03d85f51682044c2f78b3f168a02ec5a3813303062cf417c8c0b140a06b40f086bf2542070c59d8c01042a07da036c07b0bea2d0408985ef167e17f45a280bb168e04cc0c18b3d05f2302c5008c7913f6348c5028b490ec65a2c51f8d5d22861f4c600821500da030c35f81c3167607de3f3919b25c202dc3e48380818702ec5a48133168e1d8c17c8c0b140231e46ae87df0fa6356c0898a3f0a8a15340618b3903ee03d2036cd5d0fbe356c0f081e50a8a1534356806d018503d603d8c01042a023c05b88610f920a54a97829305561c7c3ce40c780f65a2c0998b4703062cf417c8c0b13f625bc2fa8b411692280463c8763147e03dc31985211ab6090406380f51671031e1ba8c0b13f625bc2fe85ef20aa281444889f91876348c3b18377049e20644a980c7195e1cb43dc8512818f0ddc1278069018d044e09981831ffe2d1c5a7813300f6044c4fe40bb80f6060c59e82f9169604cc5a48b470ec65a2c51f91672b16302c9c18ab513f628044fc81f91a4627444f282db187601647408c9b0fd2370c119856911ce23c448186ad1032094c145815f08f217f419680ab01fa02ea17cc1831ffe04ca17bc68111c90ba607a8632830704cc0c182e905e1016e7148d25138a37a4691895113a2278c395877f19361fa484e88170ad236dc0fd805a85e3025c9f542e9968a0bc45a34183894e04cc5a2818304122d1c17882e9105d0bc603d89fb10ca34347c68b4e85d308141ce82df9822045c321839485bb1d340a483a702e1099e40b8595103908ae3f882fb1bbd016e16c822a80b3016c02c4003864a000a12fc53d04cd07ce0f9825e85ab01cc91042cb8c9e1aca162c64f0dd10af632786ae8043193c01040238c9e008a15cc64f0b090aae327858082fb193c0be40378cea00da152c66f006d0a86338803682ef05dc01b429f8d4e00da14ec66b006d05be0b7803685371a8401b42978d4a00da148c6d9006d0a0e2be803684f71b5401b42778afe00da138c07b028d09be1d38a3884570aac53f405980b2283a015c02b0455052e3b7814a81af1d9406b40038006272a0b3c3a502cd0576248815c84d7208c55742678e3e34a2132d1c714a9098e018898e84bf3f8ca3540a9807a02a212dd1c302d9095e1db936c84ab36ec0a2424989e214aa121c0310a1908fe0188988847b00bc4a1423580e62982113d4610289088e2518714843f1c6c9a2421d866e092210bc3cb1fd501de1508076842b1aa46a0420fa2e60512104d15902650816302813283e7474c0a241eb9ef2048a0f4cd2f02e1078e33b803683bf1d9c39e41dd824a05c43b481b283b753ec1c94001800244220e9c001158d073e0008acc83970004a9c40438002010a079c00101e5012600080488393000482141b5800249a20d9c0011811025e000809683630004a0141af8002571a0d5c001296106a60009478833f00049f8419b80024ee20cbc0011345060e0008f5a82f700047af4179800238520b9c00107c905c60008b3282db00045e54165800229aa0b1c001171d056e000887082ab00045f1414980022d920a3c00110d505160008be8827700045d8413580022e82099c001169904b60008b16824b00045ee412380022f5208cc0010eed044e5a7867f168903ee7a0808e81f317d492340f58a6614bc0478c4c81e3047431840cf8a663bdc94340c792de415463285fd1032458a05fc29510ba3c5200ac001002a00dc5d885f5159a2fa47f8865a811312c419e80150112024405f839b01e20bd412f8415083a253c0cd8022817f022404a84b1067a005439b82f5053624e41ce80bf023a4d3c08b8de70a02031c2a193f31efa2b9a063c0010112005404a84b10e6e0a6c17a833d017e4d3c9e5827f006e2fa45f180c717ba2f2c7858a1313aa3f7a05fc089002a0254258873705f2033a044c33d002a12c407a80bf18ba022205fd069017e138207ac001067a12c41cd882b0432098c3a79311052a01849858f5e81cb00045f48be317aa2ccc5e58b4d1e363054aa740e38002) (ReplayFast.packedGroup 6 0x9d43cf8d1b0e8a0aac4a689e30baa4c94239826e85f704bc0b6812d05f62114320813b015220ac0b9830a86873e4c0c8836885f704bc7cb873e825f044c0aa81230292058c167816d06863b0423182fb025203b40b88097062600f46d486190442142c39889c11a4604bc44889e104fa361c73980b1009e179444c42fb86863b04231816d05f635340aa814902c60b3c0968641027602a4415834501e6041c23a8027024a32340b84027804e32ea1a2cc011d2a466c14a936b2ce50d0e1a2834301da00f461882d500e90d0e1998339842a42d2199c73f02e63e1a013cf09004d0b3e10a82cf05ba42d460c82a2859f058c16e8171077e04b48cc80ed18320b3c85a8ec118610b7616e8a3302c504f612e813c865f1af471a431b8d7e1d6a105c3b7140a2244548820a85a72f248e18bc482f32e2408887288183030400e413993f627e46918c3b14360372086c7cf0635030660082150bd62194037811902f244dc08680c102720b4c422832e8273074c036811901960abc3708c0100f618043d5878d0272148402d93eb066627ec5ba8b2116ee43d45a9405ba79605940b6812302aa044c09287d500b504e631981390b4d043604590b51f0d0076318862f0a5e52d461282af10ca0854600801d02da058c0918155022604940b887d51b8642b4189924b13c227a4099814913a2224407690b5023e326c096878d25ea28a41f58106803b309408c86310c5e14bca5a852127960abc10a8c010bd6219408683492c5a03b485a82391f0e014400e839d0712155c03b88610a161f4c41789fb1402348c63c87290e762f42086cc25023218c4317852f296a01bc065807b00da3ffc7b08333022a04e48bd80210aae043428581a886670c8c04b9497190227ec2108d2301b90cbe10a831b10ca300403d86130c2e211caec850b0a32032c20f92e100da0aac199832f1ffe06a4191809719010cbe10a831b0c2e184c28c807b18020aac199884725c257644328163065e041a199d515063252d4318432f824601b418ec1551dba05c2060c0c1129d0c6e03a8ec10c2e069442343198dc20a54600952f085e545c05b41058ef2044c0b2877f020a1e02150c149020e03cc92d417f99fe0a6c17d82a108c2214435b817f05490a861508850862f14644364037806e324420c42a199fe1adc360829b108e0a8415283170ab24fbc61293b71cce2eba188c28305490b86223833706d216f48f64001822605546a6812500023c0c386940b1b5e1fb43bf93db0d8a0b8427c8cd6861720a4390871f15a90c1e3428e54860b09dc38f879a82ef20a438f817708350a7614c93af093a0a7448a41098fca0422181cef11e5a042442641d98e321fd40ec41038262002207cc0f902750406081810100910a4638287dd205d0766141879a829b04540f6967d029a0a440ec420185b608020b7c16f006d0bfe3098c070a6e3094028854f0b52173c2f542d7aad223bc1ca40fb8bde05944a880fb1ed6041c0a8841a84e75a24b0e827282af01ec33d85ef0d6e0a547b5865b0b1a0b5c0af8a5c818f055c06342e384fe33da070c2e301c10bde2c382f70f090bee424815a84c70a7c13140a186ca0d8cb4480a085f31b9c31842f784fe4b8420a42f58ab20a920cec19d004208e4131c29700e9008e011802101bd02868f68a35014108d634880d904c6183a00fc099066e4e4c415829f052e1c6c03a8177046a007c9ab8631052209ec00d42938e0e0a24114824f116909861dc812c83a3191c096417d83a205f2126c29b04220984126861284c30a94a828036849b423c6fe8d810541084614d861684131c74a784203913616aa0fbc829241a14bc73741c383ca078454941b9832e05c20c1c3f707fe1b5c0af875a8303170c4518bfb12bd03ee4a880fb0ad2196a07dc95112de3dac19788a280ef01dc3d2806d01f608ac0c18091022606040f54091896e024404a833500f61feca8b882b0e3e047466a839b05ea47a43cf82ab00e2168c0be884706c203220c1c091012a1e94a2487fb2a2e018404e83cb042243fa07dc07700da0a5407880fb15d2201207dc29501f621820c0c7a72ba504466298b8c81e30a5419a917910561c7c078407780ee0444089800902af023c3fe85bb02ad044603b8111022705543d38122822301b419a8009018f16ec8288861250615bc00d40bb8f52055203bc3c300db2d14099806d0011009615f82610f3a1e8c01287c70baa0aaa036c06d0176060c0998fff0ebe20bc4fc8c3b00ee14dc5228b391c1e160c061ccbb01ee04541bd9319259502ee099800900da14dc0888204814719f417b407780da060c0998fff014627ec4e48076814704cc5548b1c80ef01dc0c181331ffe2cf403d8b4b02662d1c104958b2386142c05186790cf6184c59f40a38266302c50089e5016228144488d2310461cac0fe91c313a225444128a3f014602ec36f875b12ae24143228db70cb61e0cb66828a817704cc6058a051122280c4498825104628fc0f086bf1b161c0432f81c303721eb2051d1c30662191405185690ac611b2051c9d112a22094411878307ea198a03bcb470bca01ec35d88251046060c0998fff167a302c3b689fb1402348c4a889e500ee2ad440f8e73102a07f418885c10cb6576c0634077863e01b4631958a80db04cc51f807b16922d1c3b182f91816)))) (q (q (q (ReplayFast.packedGroup 6 0x224c448900309a211dc36f85e50d76448c38040c580f618045bc8b770ec620bc4fd8a011a4625444e889e518f2376c06287a713ba313a062c76316f206a43d38ad30ca5015e9e5806d00f6296c8638b7317922f1c3b1882f13f6350c4e8905512de35fc2fe822900260b4c8df895b1b6e3ec201ec07100323ffc012815b007a2e2c3b1882f0012280463c8057273a04aa02bc071007a2e2c00c8fff02b601b40128e790ec620bc4fd8d231a864b3c5008c7913ca2dac03d89d112a228145aa8b870c022e3414987eb171a2e2c3828763149604443298178807b009400c8e7900e23ffc0ad806d00f61804004803d0ef24e74157882f13f628044fc8a051a46350c4978c79187622446b580b301ba015c4b785fd0bf6031409b40578e0a1c245bb8b61157255f421081291522015a09bcb77025701ec10a8c0102560aac05b87c9063254bc318926f003504ae600807b042a0aac390882b04361b6c3d18521038903765b98b5d178e28341a384211afe094438283f7257e093c79e889b120d00f601280191cf201c47ff815b00da01ec30093cb01ba04ac10389fb1a8633346a1807b0bf617f43008a05112204dc2108d7f06a608a444d801310ea241c4ad88c10272360c01e8b62827307942b0413793f230ec5008c7913ca350c05989d112a2348c03d85fb0c022de45a98b7704a21d8c6c887a70faa1fa47828c7e82574f2c4b7810d93f6081a06eca5b16e62f245ae8bc7141a10843b18c81188620bc11489fb13f22814497896f20ae30ec44894770bfa20645038d8302b222ec095962680e3056c2f18070818b10846bf8c810452226c40c890711760a343258eb080e3037400c802502b64e7438c8009105601c40628cba80e3318c38c87f300f6086ca0a92a70f4601c42e982aa81bb0064012815b00da002452280dd16ea2d7c7ff8cbb05e203dc09c40dd9cf23ffc036807b021a20842fe85fb0eda302c18689fb005e08bc1148d231136206448389531662037401ecc0b140227944fd89d10eda0c3411482310c02470c3d3850b1b6e02c430c8783019600f4145410d80da39e47ff876d181627ec4b7870716f206bc2108b8c81232f2493d8c0a80af51dc0b08056804b056c012821518020244970919b0fce02dc03787c9026d031e26c8c7b04a1020642c92a10c5e14bc0404091842a4b84600807b021a0ae40fb834480b708a4329402582b6006403686010012058c091813b04de05ec0128125055e016c3828bef0122211476082991abe05240638923138a0aa41c087d31bea05c2154c32108e631940b840c7803201b404888451d820a646af81490642049438280c6804b00640ad800902c604ec137812300da33b401282a900f605542fa812312f605c202dc123024a1c14157807b0bea05b40b2811302aa016c3ea85270a4a0b1453d88d711c2420c4e289e118d2275416d899b036619244ee8c7e858b055409287d52652044c3828165063e0c8419283270292206442584b112a623cc16289c513c206cc0588252858b348c4e88fa105ee144a154c155063e0c8441581490e3a1c6c25890692ab60e6c0b88241045e47946c64025804a1714631402599da01ec15492390fe61c640128dc48553318c9ba82a924190b0e2bd831685530c5c2bd919a84df01b4104c3b302e107365408170823b32ec612853720c6047c6da82c5023a01449a041cb84ee0c5a0d2c851109a11cc3e9838082fb37dc0b84175867a4bec05b412f9d1e2caa070c18f06a1014e8bc80531055032669e8c0a818f41740b840c18c5e18c429e82092ca502466a08bef25c5023e30b91690116069422a87ab016d022e025914702e900f62108c80803b038464d40198672023c00e801901da056c03d803d1d821aa442086190a320024600917b055654ba00cc01d007a3b04354884101160cd4631805100320244415811906860b0c06385551c7e174c06040c78bd6172c060c7f90f3d006601e801d0116210400c408b807a3b04097801d007a21040e6808b0e3e05ec054882a807b032400e4027a9462ff200ec08f003a03b401e8da901823b0411c86190a32002441580270e45030601e80ed01e2211c16a87ce803b056c0608335003a3b0435480c6818303040be8ec1025f04bc054817a82fb211c30d851d0a321f3c91e812e8183056c00e8ec10d5218440be81cb018205ea10cc72b0e5208cc47689591b6e196c2fe85fb10ed05f619a882b00a23c240be41cb80f63c249c9882b01160cdc0e58316803b056c423817b003a0cca0e5c2b90baa175c91a419185fe05f608c8cd8825f0da411c81ca811f0ce404740f181da30c2048c33518c60242047c12f1832023c19a815b01922104631817b0123024407840c9abea012a00cc1cd05361aac0bd83351f2606449a4811d0a660064064817d0c61023e0978335011e3b04354846318320864063c82b02f6306402883351802031c2f5811919b237443088a2f0e4508660b18113011e05b404b817106260a6c0aa8d4d0d7a3c32047c12f011e03b46448c18811f0ce4097815b108e05ec00ec335042a300441587cf011e185c39f82c7059a007410c885906020a52097c12f024605240b18165059e05b40ad807b05f603b48f88ec10d52211442082a902e2025c189803d1b52318c30c82210586049428c870513d6092c3e987e10fbe) (ReplayFast.packedGroup 6 0x4d42f7816302ca0d240a480350ef2038c0b6861f0cf6026409282af0e0a015c08380f308ea41e446c88e311ae23844db89a9128e243c63c893109b202ac3dc87bb017a3c146ae8181001e148c27c80650d7e196a05ec7df101a202c0e1870109a61b5c05040ab8e0a17bc470893111ae31e446c89df136e420c39591fb0a22060c79e82ad03f607d202bc0990026056c02b80348133004c0ad803501c6026c72d87f30e3214dc03584bd0c660afc2e5846b254e153c09f80bc806b00f40a48035007a04940aa81130246058c3ea924b02e100d601e8149002604d40b1815b013203cc071816d0a6e0b740b8810708ea07240aa81130246059403d8097006a0c4c2558425084602ac4a489e1195102ae03d85ef1a462544394872b0f62055c306850f044a221c31a88a3247d0266009809901c5028635d831a806b0c4c083847502aa454c52c894905120a1401a9112813314dc0ad801308a60cdc04c80a1052a12cc51a87ff23d20afc99b40a1866e114c29b807b1e620be431a871d022a4c643ae82bf1de647b452681990041026619b8173014100f60ad8013007a039c998809a807b004ca7c84e9007a0abca5e89f91876026442d847506522ac432280aa813300f40ad80130132015e071809b08a60cdc11b92a1017e3cc417c801b1c4215c42e58119019d00f60ad8099002613a4a7c80e30fe6396c035805710b60904a5e8c3d007902ae5ce8c3f16490266073801309d20264a7c8e4302b601ec15794bd140231e40558645010d02ae15794bd13f6348c6b58a0118f227944e8895117322e6c5ce8f1125920b6c9fe8f050c92194a04cc01329f20eac0ad807b0132216c19480ab012317bc3228091178902ae1d58b9b164a3a3c4fc8c3b229a286a04cc01329f20eac0ad807b1c8602642f78645178a2cac3b8825b012202ac2888a0113ca2f1452d825b237e143c76c8e73000e1f644bc85e88133004ca7c83ab1c862e6c59287070ee23a3c4fd8a011a46279463c8f11156a3e84110809881cf004c07140998a16004c5cc815b08a60cdc526836301ce0264a63922f00e616a413981430a9e155c915811881cf0cdc2298363149a142c0098f1117022e645cf8ecf004a2c940a194751ce62e742f0922b0a9d032e6918b99168a2f145958069178d03162ac8e30816703fc42d40318e0e1ecc116872a805f418c04d402d806200b401791ef147d02ae5e2812f170d028e4e88d231b2246448d3407f969648b45a240798a1e08fc40d88a30d0e2a1c7b54071a4e2409c1e08f2880cb1c1435681ad11ce143c032406b8a6e3762034c22f0489015e3af8e9d055d014e3ad86ad0b3e275c2889228808b1c1c61c403d87563a8200ecdbf14921f5c73581c100390096b0e96892191006607f95f08027004c00c815b00da058c1048013007a0abc029801902b601b40b18025020e048c03d804500ae45e407a842f21624a8202bc1250e0a1084191816d02ca04ec0e785f512de238c46b8949138a243c634900300ae163489c887d00d21ee44eb859f0d5a2a0c2938d5c80d31c14471890f12de27844e2908323f6207c05188e50b16196a022c013007a048c092801902b601b40b18025020e044c70e8170807b00640ad806d0026058c10480130032056c0368163004a041c02288fb0246014c52280690fe61c642a0806b02e24744120803c80d708bc0b8406982460c740b1405788ee3902029c0130032056c0368163004a041c0228949084205248a98170808b00640ad806d0026058c01281070246350c0e6403d80a6371201ac10702b205840af89d102ca044c0aa8045050e041443e87d90eb6090c2cf867d0b39004e012801902b601b403d8601106a3ffc038803d17122f145ba8bd1064610840598779055e20bc64089fb140227e45028d43125e41544f28c79187622446bf900300ae00d400980691b160aec156847703ce01e41fe866711823ac2009c7031afe032c2108a5f001220ac073801320022c4408b8ff2802707fc2a3801310960c4c4ec8a83102e099c3e24035978a400c2108a5f257e00d42fe807f113601ac36f82bb00f101fe2fa8bab03f203143a0406b9096206403f924c80af2e245ba8d431afe0c8c52f825916be015c03580ab04d502ce00c803d00e22f447ff8bd3001202cc157882f140231e471480c58a4230440f540b382b6180400c807b00da00947ff803d00e24f2c5c48b7517a22f1452f8259021a015e21083231a8624bc82a896f1afe0d4ca3b83f70bfa05640fd864b10ea2304b13403d80e200647ff802502b601b403d8601007a015c5b58b8717160c8c3b1882f001227ec5008d231a8625444e88c79259e031405940dd8646226c4518907085616aa059cc7913ca2e2c382876314962e3408881790402313a02bc03d06da01c400c8fff004a056c036807b00ae1de4157882f13f6348c6a18d6b016604ac06e87051f1504ae00c815b004a3ffc038803d00ae0abc4178a0118f22ddc00480c5a2f204ac07a852f0ff63fba059c82f140a22445008c7913f624bc6a190c716e62f1c0598421150235fc3829055006a4afc11485fd1136212c48388f3051a094c0af8a832705015e03686012796015c10389fb1a86333406280dd80da1084191807b0c02350c4b78d7f06a617f42fd8229113621d44608139040e032c2108a03140a)) (q (ReplayFast.packedGroup 6 0xcf400789f30936113478092fb1d82012c30d851902d5003600c800f0016003401295e8801b0064007800b004a006409481d31cf2302c4fd89f919c630ec006802b1f661af4126864500a500ae0158025016500365ae8b73001206fc2458c2b0c3e0032015c01d003100960078019001600940158bd316be3f4400c81d3012e2cb49f58e3514021adc9db8c7928ea03045e8402b804a0064094800f00161db49f589fb1a460adc015864500c900ae3b681d327d627ec69189f919c627441f3860100c600c414d804f16c62d2c8ba802a8063074c3b6807f0d9a36340158b62804b0064007800b004a00645e2801d12d5009600c800f004a006460589f919c600c402f8037001e18fc5ac813109d1017e007844d08b60f8c8308c330b7a33dc10e91ed08e612740ce8cff02ee29c201bc01900620f9c09480370196302c4fc8ce322ea191402f40859866003c38c819b03b20a5c14e8074806f302c3b689f919c60f9c09486cd065e19143e9803700bf2c940158b3e806f33fc23986bd24ca003c22681a505e61f241be4031981627e467189fb1a861db41f38129001e131c41a8b5d14b62cac0188b45064208bc01587e31a8e433c3dc89708063002c007402b981627e46718ef11876280468d876d001e131c41a83211c6608bc0d086ad1886063c49a8443056a017c01540258016074a00ec103001d00660f5801d00323f6c60589fb13f2338c7d9809922ea1af40128b6316a6292405189671101009600e80191fb6302c4fc8ce301323ecc36286bd22ea27ec778869712da028cb25401983d600645ae864b1605006600c809a803f1c6441580ab247900667ed8c0b13f2338c00e8019003e05fc24595ec803f30ec6718b0f16e6031cab58ac918561c645d482410fa64e4c10f818c803b07ac01b8337011e003c2268fdb181627ec50089f913a231e4671801d008a2e7c5e48031010a517c19b800f089a007c7679393004a44748c240858bde19ec7d5404594921f5c23982e3193500767ed8c0b13f2338c50089e513f627446918037066e023c1f38097001e1804031801d02fe11cc6168cf70b7a461407780450d6e1af414d840b054901164fc8ce31b7e592a018c097098a4f2ca56401d979246fc0228031044a0072031cc0b13f2338c4fd89d116562cc46df91a7238645d435e8062806f025c9f589fb1a46023c01b8b5f16c656d459c40378136025c9f589fb1a46023c4fc8ce313a2350c7ed81eb056e05fc239800f089a025c01680850536211c02787a51d9e00dc5988b4b212a45a46ce40858926124435e807f0d9a0cbc6df830306421ab489a8b310342033404240cf801e113478080ce811f023c04d40d3801e113419b80bd053e0a5c03a829925f647b426f9218819f003c19b8c2d25f65a242a8408f811e032e14d80bc811f002400781a7012e4fac4fc8ce31fb6023a063cb5d16e641ec5e340c384ee078a05fc27704be142205ec00f089a211c025816f04ee0a0c3c8920d093a461a057c719067620ac055c53d015d023e007844d011e3b0435588411b1e0694906833b0d7a4bec5e3847319cd02668f58b7280d351340f4406580ca2e6a029cb9b0df6014a032cb9f27522cfa029cb9f25122922027cdbf234e1adc17a403d9b7e292435b8473054a4fa4b5e4035adb21e02009c2412559003e0ad800f002600d40b681350c72191c071809b0246058c036804f055e019447d803d022e05c40cb822f062609d412082e8807b0494382807b0bde01b40a481d3064200f468c90a6807b00f419080c713c227144d5892300f619ec0b2806910fa014c35d87df0e02357440e84cb0a4238641bc4069864227144d58949124619ec2f786bf03c211fc6c3870106f2204440981b701fa357422f88cb09f226dc499865c80a719ec2f7805310fa1d6c35686df137e24842cf89d7118e223c28888b90c1e157c06986990d950196092813502c605940368d2300d205c2027c64700f617bc091816302ca29140dc8537029205c404b8321045e0c4c03288fb1292278413a827d1b0e0904123804f1b8a225408986ad0bca39ca032c22f1a4626046a189b3046a22b41aa93650ab618340a0403da27233ac01e4057849e0a3c45b403582b6003c03680131ffe00d404d80e329f2045c5228bf7105e27ec5008d231a86346c6b580cb0c8a2e6c8db8b251afe474442d8241125100d60078fff02b601b403d801300ae026c07184e9064200d42f78645178a302c4fd89f912de30ec3828091178d00d603683212c9253e4071809b1ffe01ec5278b99173600eca5e89fb13f2280c6918d4312a230ec449825701222a9c5ce8251006a17f42fd80bd0132019402e81e5000611f442586df014202aa05ec6510cae1954aed8003016900d6a7c803b297a27e461d8fff00da0c8404d80e3012200d44fd40ab8bca1c0204cd4bd140a2244501889313f230ec03d86bf03c211fc6c387011b12204407b8cc902350196a5e89f918760c8412889fb1a86348c12b8b99149e01943dc91b71569019643e8a03112628044f2859f01422a0c38080651039024638c85370185019626584cd0415015e0078fff02b601b403d801309d20c84048801302b6390c007806d17362c943838f11196500f61188433158100d6553896e801f004c0ad800f01364cc4071400f807a048c0ad807b0026) (ReplayFast.packedGroup 6 0x51409a807b0d0a04943db8133106e0066508892102f9005e006813502da005c0e98647025a418c0714017812e00040068145024604cc3db813502da1a3c41b8a11002200640b8891b124208bc0128016803300040a28133087e33d40b84017845e42549b2823e802310f411890a8801b00040068011167e2e6c5d18aa70f6e32cc592400d80222cfc764800100222e8c5cd8b3f0076293c5cc89fd18161a4c33f869513f628044fc807b1a4634347758d1b19c630ec5d2871710b645d42cf806524722d5c0068f2d0eb5004698392751d92000400882710d0a27f2008c001044d003e0008146801b059c1a78b1e8003000400b8027003200340b68d4d001e04b400886bd009e0842007c00f08ba01f2008c001002e009c0078019001a35340d38107002205247cf8a1f1bda010c245817101e60eb4633913d229a04ea00cc001002e009c007845d003a0a6c0068097108e044c0aa81230392353412687d7066e006401e8221143a22c44e884df05c61e0200ec00d02aa0724091811302da05c400b800f000211746a686bd012e36fc786807d143e36f40968de904d219040ee813b0c0e142c17f4017801a04d40b68171002205240b2800f0002048c00b809710ca353400e80f3020e00c40198045024a007c07140458fba0b92019c00f10ca353404b8171029220842f6813b003e04943ee924f20f5007e0078719003e0f8c1eb882b108248f448980bf060a152c0a687f6806319ec2f786bd12fe3e7c50e8a2112a227942c6865f02c2057c44188a10212275c40b830f0611007600b8001001e0cdc00e80bd01a62104131829f07ae418411c8063123d0076000800d001e005c0b6801d01360f8c22d906118660af49bd8062803b003c4328d4d0d7a04d433d833705c2247c0a883d71ed6033c4a8847328fd005e013800d039205540898123026a05b40b88011029205940008d4d012e068c00b801d01e6041c2458e4f2116399c2f285e7143e28746de90b300660894056401d812e003c22e833700320884830836306d25a2462540199b7a1cacb0f8044802f003409a816d02e2003c000845d002219ec2f786bd054236fc7868607066e2874187851113a2497c07d4001801e21940068d4d002e04cc00881490642003c09180010032067c09d81cf089a032c00e85f5024a1c640188c330f9221040bd80b7011603ac0f78f0127161262018c0cb001e113442381a50cf23b0450e80c5275d0006006813302e2048c1178d4d02da044c0aa81c9012e36346de89b7146236fc65889cf02761adc6128000802f003c43280e30032003409a8133002205240e98d4d02aa07240898171024608bc190816d02ca025c0d1815d12f636346de90811e5a21342f985f113822784361804919e60bf400b80d906110096385872a8023003c432800d0246025c0b6800f1a9a009422e809f044200440d1811302aa07246de8a31109e04ec23981f1009657f2008c00d004a0cd4007809f08ba0044026813b0062017c04d404d801e117430f804d27ca05ea026c61f01c500960068d4d024605c4099819f067a009413f804d027600640d181551b1a587c64d404d801a04cc6a6812302da05c4026864d02a90136006819f0c3e038c007844d09363c040ba402b8e0a01641368728803b17d41484019801a05b400e8019026a0034007819f14da074200cc01d001a003c0988019033d0076006813302e2048c1178d4d106a074c0a4819f01fe0c840158135003a049412581bd1ab2582c4e2401d801a35340cf802b026a074c0998171024608bc0b6801d0d7a17bc33d81d10a6e01343fb81150c65013629b8719012e01ac12082bf0f4615642e5846b0cb6153c4cd804d0e8a09e2015c00d0292048c0b88133001e04c405781250fba035a006c00f10ca0032013c865001d00461e58335004e00aa006c00d27020034007801108ba01fc03e8b1a80230214094800d106a4e049de80110011006600c800e810b003458d807f801a035201bc4a305ad007605e829f01090036007801d001a00dc04f800920c6017a01bc03703d5012e177931c806f0024007800d003a027c1108037012e014419a85bd004a012c9e58119011e57c403f820d03b5023e23984a327de287c490872d0a16173203fc00d00960464028800f003a0f2c04f833508ba08ec66a91610592047c0e380950a723f04a41404b8012003400e800f013e012c12e82132bfa128cae28c2480970034028800f003a027c9c4845d047601cc16481c70a7e026ca8c8519032100de00e8037001a003c04f9389066a117480c8c191866012c2de80630472127c2d190d880c716f406f823b0e3e01cc3d082bd04ed017e11583f90fe1009e013805389461fba01bc00d006e0072027c00f08ba03bc14d804a806f026c018c00f013e4e2410a941f021500ae1e58335004e128c0e395692639009e38c85bd14e2009c88e4025801e126c8c3401d801a003c012801d005657a200ec0ff003a0094006800f0056557459d948f0e0e1e9c7648ab4803b03fc00e800d004a00c442d401d803a0092018c00f005729b40044025813600940f5401993e645a400c40258056009407f95ec80575564012c069001a003c24d833d230e09fc4f99169003200943008c0b13f6348c03182050c96363458a402597922c3c8738b4519360ef406489d28033))) (q (q (ReplayFast.packedGroup 6 0xbfc00140778686000a039ce77000501c672d800280db4e4c001406199ee000a02fc09d0005015e006814e80ab267400140539a06000a026d23d0005011e006823c80874cfc001403d980e000a01bcd63000500ce67d8002805b0f2c001402b86c6000a012c00d0465008e1b48002803f0cdc0014019888e000a004c00307ae111c03d8d03094233dc2de82ed06d613b407481ed0045000600080090546002400780011466007c00c8070803f000c000800914660cd41ce80ed23321bbc542400980060004030800f1fb6358c028839d0012047ca858c01002e04642d3401d80aa000a00bc003066a00da005c0a900050006005801f0016009460589f9187627ec00b8001001e007401983290006348c02f8091009a00f44b7850b0c06301c016401d8086007401540438032017a00dc00307960cd400d81d900a5002e005802680230f0c001400b8006000400780110016026c0018001001e00440058097105e27ec6868009000602a4090873f18c601b2008c0430136000c021809d04ba0cd41e5931b1ac6025c03d936b18c64cfc18b928501260ae40398e9b0022015a00dc00307960cd40ec84a3042e57f4ab482d715ea097400d804703aa030a037ccbb023e1fdc08e406d8cf22b7a02bc82f1a1e51a2000c001000b01a402f4001804e01a404d800f055e20bc4fd8d2300022f1c5e287b713fa41c496440019a463434002807b0cfe336c56f841f0012000c03d80a906863e5c39f810b0c3208ec28e806f000100160018057178e00145e24057801a01ec785863f00ee015a034c02700c3000c00780430015015604e8d63000603b41c594868087002400cd3310005004e39f8002800b1edc69680051071004620f8cde801b0d24001c0270032000c0b680310246010c03d867f1f1a284450589211266004400a803102461edc0068601026605c404b8d8d212a0a040094011802229140e940438006004403080030086073c6a68123001a00440e98019073a04cc0188171033e052c02a8d270446055412e82c32951010e00c801103a6000c83180608033000c0b68043000604cc091807b0062006409240438006010a030c06102e101962248caa805300a40b8400380ca01a4001406580ca074c0014065801e002425383d105bd018e3428837141624cc32f4061a89a0984099405b8376196a008c0970021004e2c584f3194236da008c003001e01ec02d8003001a048c099800f00c2049401887b702da01ec7c68a110022282c499892102ca180438c87f3002600542ac803b0b0e05c41178cf51db610fc19f4013824a1fcc018812300f63e345088ded148a004c0a4406182da01ec01880198f6e00647c6400180020b2a02fc00101190056000801480bb0004044405b8002039202cc00110a9015e0008398809f000475b404d80023f8a025c00127610126000964c808b00040d84043800206aa01ec00103e500ee0008aac806700045b3403180020512016c001174500ae0008bb2804b00045eb401780022df2001c00100062f5c00b82af005601ec5a38bd1181e27ec6868eeb16ea2f14012867f0f4a3df41588d110942107c016863f073100b67808c01010231dc1ac8cd08057000c5a3801717a20abc5ec8c47178a00046738bd7181e27e4671884d038227ec68685c9140231e44f28a5f014a18fc79a8429222e16ac1738cc30de500960008bd71e162f12001c001002e003c03d800317be2f1c33f89fc800700040308001005a2f3400b800f00da003400480010c0201ec01887790ec620bc4fd8d23227235ac4978d430e0a00ac02e802516fa0c8c6c2896f20aa000c06e403180021d8c41789fb1a4644e46b58a0113ca27444a88705289207cc5f282db00b62ad2012c00100f61a0402e8763105e27ec69191391406224c5008c7912a2350c382877900622d9c19084d9004a25bc82a82290bfa226c4258969014200ec6408187031600ca01dc68100ba06240c280338e02236c05a402b898e1d8c41789fb1a4644e46b58a0118f22794382807b0c0200ac3bc8033064625bc2fe803d0bce1ee416d803a807b1d8c41789fb06464154382896f1a4644e449785ab01ba255c11480a6805700043b18d6b18f22794382944925020b6c659802b03bd00ce0008b7d098e348c89c87050ec601ec3bc803116ce0c8426c896f0bfa00cc2f387b9007732cc1328315103d00ce19087050b5616bc44d890b0452015a018c763006213941608d26805b1d8c00b882f13f6348c6b5800f00da0034300802d00f61d8c41789fb1a1a3e32018c33d03ae1f4c9508749243d00b6382882f13f6343438b8d230f6e27f46628d2d1072576c1148193040605a2012c32101c2258200bc001002e003c01287f30e3201ec5eb8bc50cfe01b404b8b2d105e344471c8f1f13f6518c3d2911116ea2544175915f0ab21adc14a865b0bea2eaa012c001001e01ec00b8bd7178a19fc7be80971c71005e007806d00f60034300876d181627ec6918d0d1a8600b401287b7002e17247c68f330b56255c595822f1db5009e0008060804b00043b68c0b13f6348c007806d001a2cd40128255212a208c2858c550341004e65d801300d500960008d2300da2cd46c68be50fe61c643d2879d003e291415f806a803f0004107401d8002549a00bc7bd0d1238e2006c001001a048c00b81ab0002) (ReplayFast.packedGroup 5 0xcb408086df150e382c00f4029800a005c00081fd020e0cc403c822d02e1009e00b8003001600040088021026a072418387d30052009c00780170022000c2f780530942054443086b700c500a60008019005e03ca010c0970c02006c00580010022000c00a8023002e04ec2fa87db0fb20724091816d039e3c6c33f931f228a282c60b898b0ac636dc499824912a633f431581b70d59006e00580010006005c0e481230036142c0b6867f182d006e03e8018802f01ec0074015801600040aa401180163df4001400b8032005c010800b01c6000c00c8001002e048c3db807b02da19fc08381711f1a282c499801102920a9c0b1800b026a17bc3f987190a6e01ac25e82bf0ab21e748a280590b4a1adc03a8c5b26ea0b4425484df00ce00aa008c00100321fcc52280450a82005442e80270ab200cc90484bc8017000c0008019002e01ec091816d1f1a282c49987f30e320044005813b002a19042ac812d068200ec2d8807e8023004400c4017803201c40008d4d0052056c00b8001000a000c09a812302e205b435e8040802f000401481071a9a038c0018019000204d409187b70a6e05b49118a0b19c6005c0a48ef91f3d005e00c802d0036005c025827b062100a60008031020e35340918029000200646a6806f027605b40008003000a17d436481230f6e3e3433f9181263e282c3f18a1d126600e47eb40318032072c0268c62805305240b68003220a3e32011c7330031007e00186850bde016c9824019804e0004092800f0032007c03d8001000605240aa802902d9007e0008003024a003c0da805f0482006405d807b02da043c0d9400b801620aa00cc001001e049400c81230e0a046400f80098006000409d81230f6e01ec0b6867f0c8203e4096800901e5007e0008003000a1c140a48171049606d403d861f02da19fc7c680db182e284409a850b1bd200f46ad80510a42491200cc00100060014007807b02da19fc253803706da049409182af13421edc7c687051416305c499850b02e204641168225003204ec00a85f519fa162c2799247114602e402b4019822e047c02892a110c218b42a9400580020592001c0310003025c00280690136000400f8049001e00847be805d00d200647bf8e390cf2000c30b40198002003c024801f0032128403085bd0006008a010c07b003e1c6401f87f300e601643e68055096a0082024c04f0002012402e807b1efa01a47ed8ae7040e280463c867f010d013e0408049004e000400f801909423c04032823b00ed0126034804f0c960122040c069013500fe00f87190fe600fc0394003824e000a006c00d043101fe078800280fb)) (q (ReplayFast.packedGroup 4 0x440018017003e048c00481350d0a2b7c50989d51422248470189e52abe326c16c8a0b1266072460b92a50b22001c09d8029060d002600580010022005c0018015000e04ec2fa801f0392048c00d800902c6003401a88e1248e435415689e30d161a240fd91ad008d003600780010016000c00a80050022005c003801b0012058c02e81490c0204ec00f81c902460cac0098adf1422284c505892113ca24cc70191ad0c9202c4006802511d62a1a009c0190cf201b400940098002002c007805d0392002200dc0110006000400f81070036058c99781708037002c000800f000e0724004800f000200640088003002e001c09d85f5094e00cc016801d027a010c0b681cf0a3221b42ac9144800f025c0088003002a002c0078001000a005c00f81c90246006c09a85ef0d0a2b7c9528c171422284c2c8850f124227944ea8e032abe326c74082d9056600840fd856707ce017414581491216241c00380830b5e21dc07e815301a222ba010c00b0006005c0088015000a0004091801b026a1a1456f801f0392282c2f78107113e05b400a8003000a005c35f8194803f025c00a80110006002c0078001002e00140118123004204d40e48685182e143c56f8a111242380c3d88a0b126635e42f787db0fb20c1c0fe8027027600a402e81490906) (q (ReplayFast.packedGroup 1 0x1c09d85f5003e07240918009026a1a1456f8c171422284c505892113ca2754701955f193607ec00683e700ba328c0a48483120d00360058001002a) (ReplayFast.packedGroup 0 0x25c00b8003002a002c0078001000a))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2475890 : (runProg 6 (evenMask 217) (s2475890,get4 s2475890 0) p2475890).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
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
  have Z294 := (m.upC 6 0 [2, 38] (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z498 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z542 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z592 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z593 := (m.upC 12 0 [14, 8, 44] (by decide))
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
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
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
  have Z742 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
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
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z966 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1008 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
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
  have Z1167 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1362 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1398 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1399 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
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
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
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
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1853 := (m.upC 36 0 [37, 38, 32] (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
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
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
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
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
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
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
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
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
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
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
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
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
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
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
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
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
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
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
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
  intro h44 h56 h58 h59 h61 h84 h100 h105 h112 h114 h120 h122 h123 h125 h128
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u36 := (R u100 Z1799 100)
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u64 := (R u128 Z3264 128)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2475890 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z2853 u120 120),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u1 Z804 1),Z3862,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1455,Z2117⟩,⟨⟨(R u7 Z295 7),Z3323,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1008,Z3944,Z1008,Z1008⟩,Z1541,Z2333⟩,⟨⟨Z490,Z3515,Z490,Z490⟩,⟨Z1158,Z4016,Z1158,Z1158⟩,(R u65 Z1676 65),(R Z2459 u64 64)⟩,⟨⟨Z633,Z3708,Z633,Z633⟩,⟨Z1349,Z4091,Z1349,Z1349⟩,(R Z1900 u69 69),(R Z2722 u61 61)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u57 Z2926 57),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z845,Z3884,Z845,Z845⟩,Z1482,(R u44 Z2172 44)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3376,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1048,Z3962,Z1048,Z1048⟩,Z1564,Z2361⟩,⟨⟨Z521,Z3572,Z521,Z521⟩,⟨(R u57 Z1220 57),(R Z4034 u84 84),(R u57 Z1220 57),(R u57 Z1220 57)⟩,Z1746,(R u121 Z2532 121)⟩,⟨⟨(R u70 Z673 70),Z3742,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1377,Z4120,Z1377,Z1377⟩,(R u70 Z1938 70),(R Z2751 u125 125)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R u128 Z3198 128),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z898,Z3908,Z898,Z898⟩,Z1502,(R u44 Z2230 44)⟩,⟨⟨(R u65 Z402 65),Z3417,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u70 Z1086 70),Z3980,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1584,Z2388⟩,⟨⟨Z564,Z3611,Z564,Z564⟩,⟨(R u121 Z1258 121),Z4053,(R u121 Z1258 121),(R u121 Z1258 121)⟩,Z1798,(R Z2618 u59 59)⟩,⟨⟨(R u7 Z706 7),Z3783,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨Z1393,Z4138,Z1393,Z1393⟩,(R u7 Z1974 7),Z2770⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R (R Z3263 u123 123) u125 125),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R Z945 u84 84),(R Z3926 u114 114),(R Z945 u84 84),(R Z945 u84 84)⟩,Z1523,(R Z2300 u61 61)⟩,⟨⟨Z451,Z3479,Z451,Z451⟩,⟨(R u7 Z1122 7),Z3998,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1621,Z2427⟩,⟨⟨Z599,Z3645,Z599,Z599⟩,⟨Z1307,Z4071,Z1307,Z1307⟩,Z1858,(R u56 Z2648 56)⟩,⟨⟨Z749,Z3827,Z749,Z749⟩,⟨(R Z1423 u84 84),Z4157,(R Z1423 u84 84),(R Z1423 u84 84)⟩,Z2011,(R u56 Z2813 56)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z2857 u120 120),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u1 Z811 1),Z3868,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1460,(R u44 Z2128 44)⟩,⟨⟨(R u71 Z303 71),Z3331,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1022,Z3948,Z1022,Z1022⟩,Z1546,Z2337⟩,⟨⟨Z498,Z3522,Z498,Z498⟩,⟨(R u56 Z1170 56),Z4021,(R u56 Z1170 56),(R u56 Z1170 56)⟩,(R Z1687 u105 105),(R u57 Z2496 57)⟩,⟨⟨(R u6 Z644 6),Z3716,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨Z1354,(R Z4095 u114 114),Z1354,Z1354⟩,(R u6 Z1909 6),Z2729⟩⟩,⟨⟨⟨Z35,(R u121 Z2943 121),Z35,Z35⟩,⟨Z854,Z3896,Z854,Z854⟩,Z1486,Z2188⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3384,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1057,(R Z3966 u114 114),Z1057,Z1057⟩,Z1569,Z2372⟩,⟨⟨Z527,Z3579,Z527,Z527⟩,⟨(R u57 Z1229 57),(R Z4039 u84 84),(R u57 Z1229 57),(R u57 Z1229 57)⟩,(R Z1768 u36 36),(R Z2562 u58 58)⟩,⟨⟨(R u70 Z679 70),Z3758,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1381,(R Z4124 u112 112),Z1381,Z1381⟩,(R u70 Z1946 70),(R u56 Z2755 56)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3211,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z905,Z3912,Z905,Z905⟩,Z1509,(R u44 Z2239 44)⟩,⟨⟨(R Z417 u105 105),Z3434,(R Z417 u105 105),(R Z417 u105 105)⟩,⟨(R u70 Z1095 70),Z3984,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1589,Z2394⟩,⟨⟨(R Z576 u108 108),Z3615,(R Z576 u108 108),(R Z576 u108 108)⟩,⟨Z1269,Z4057,Z1269,Z1269⟩,(R u100 Z1837 100),Z2624⟩,⟨⟨(R u71 Z720 71),Z3789,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1399,(R Z4142 u112 112),Z1399,Z1399⟩,Z1979,Z2788⟩⟩,⟨⟨⟨(R u70 Z274 70),(R u128 Z3303 128),(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z952,Z3930,Z952,Z952⟩,Z1529,Z2306⟩,⟨⟨Z459,Z3489,Z459,Z459⟩,⟨(R u7 Z1129 7),(R Z4002 u114 114),(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R u128 Z1629 128),(R Z2432 u112 112)⟩,⟨⟨Z610,Z3665,Z610,Z610⟩,⟨(R Z1320 u122 122),Z4076,(R Z1320 u122 122),(R Z1320 u122 122)⟩,Z1869,(R u56 Z2654 56)⟩,⟨⟨Z760,Z3832,Z760,Z760⟩,⟨Z1429,Z4165,Z1429,Z1429⟩,(R Z2033 u36 36),Z2818⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R u56 Z2869 56),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z826 65),Z3876,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1468,Z2161⟩,⟨⟨(R u71 Z311 71),Z3339,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1032,Z3952,Z1032,Z1032⟩,Z1552,Z2342⟩,⟨⟨Z504,Z3546,Z504,Z504⟩,⟨(R u56 Z1178 56),(R Z4025 u114 114),(R u56 Z1178 56),(R u56 Z1178 56)⟩,Z1710,(R u57 Z2503 57)⟩,⟨⟨(R u6 Z651 6),Z3722,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨Z1365,Z4100,Z1365,Z1365⟩,(R u6 Z1918 6),Z2736⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R u128 Z3096 128),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z863,Z3900,Z863,Z863⟩,Z1491,(R (R (R Z2219 u105 105) u108 108) u123 123)⟩,⟨⟨(R u1 Z376 1),Z3390,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u6 Z1067 6),Z3970,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1573,(R Z2378 u112 112)⟩,⟨⟨(R u44 Z540 44),Z3593,(R u44 Z540 44),(R u44 Z540 44)⟩,⟨(R u57 Z1235 57),(R Z4043 u84 84),(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R u100 Z1775 100),(R Z2567 u58 58)⟩,⟨⟨(R u7 Z691 7),Z3763,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨Z1385,Z4129,Z1385,Z1385⟩,(R u70 Z1951 70),Z2759⟩⟩,⟨⟨⟨(R Z188 u84 84),(R (R (R Z3234 u59 59) u61 61) u64 64),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z916,Z3918,Z916,Z916⟩,Z1513,Z2277⟩,⟨⟨Z428,Z3445,Z428,Z428⟩,⟨(R u70 Z1102 70),Z3988,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R Z1610 u64 64),Z2399⟩,⟨⟨Z580,Z3620,Z580,Z580⟩,⟨(R Z1291 u58 58),Z4062,(R Z1291 u58 58),(R Z1291 u58 58)⟩,(R u100 Z1848 100),Z2636⟩,⟨⟨(R u71 Z727 71),Z3803,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨Z1407,(R Z4147 u114 114),Z1407,Z1407⟩,(R u71 Z1994 71),(R (R Z2805 u114 114) u120 120)⟩⟩,⟨⟨⟨(R u70 Z278 70),(R u128 (R (R Z3315 u112 112) u120 120) 128),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z966,Z3936,Z966,Z966⟩,Z1533,(R (R Z2325 u105 105) u125 125)⟩,⟨⟨Z468,Z3498,Z468,Z468⟩,⟨(R u71 Z1144 71),Z4006,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R u1 Z1644 1),Z2439⟩,⟨⟨Z618,Z3674,Z618,Z618⟩,⟨Z1333,Z4081,Z1333,Z1333⟩,Z1881,Z2662⟩,⟨⟨(R Z787 u112 112),Z3839,(R Z787 u112 112),(R Z787 u112 112)⟩,Z1434,(R u57 Z2072 57),Z2832⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u56 Z2882 56),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z834 65),Z3880,(R u65 Z834 65),(R u65 Z834 65)⟩,(R Z1478 u125 125),(R (R (R Z2167 u105 105) u108 108) u122 122)⟩,⟨⟨Z315,Z3353,Z315,Z315⟩,⟨Z1039,Z3958,Z1039,Z1039⟩,Z1560,Z2348⟩,⟨⟨Z512,Z3564,Z512,Z512⟩,⟨(R (R Z1212 u84 84) u120 120),Z4030,(R (R Z1212 u84 84) u120 120),(R (R Z1212 u84 84) u120 120)⟩,(R u100 Z1721 100),(R u121 Z2525 121)⟩,⟨⟨(R u70 Z664 70),Z3735,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨(R Z1373 u123 123),(R Z4115 u112 112),(R Z1373 u123 123),(R Z1373 u123 123)⟩,(R u6 Z1924 6),Z2745⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R (R (R Z3180 u58 58) u61 61) u64 64),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z876,Z3904,Z876,Z876⟩,Z1496,(R u44 Z2224 44)⟩,⟨⟨(R u1 Z385 1),Z3410,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u6 Z1074 6),Z3976,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1579,Z2383⟩,⟨⟨Z555,Z3602,Z555,Z555⟩,⟨(R u121 Z1251 121),Z4048,(R u121 Z1251 121),(R u121 Z1251 121)⟩,Z1783,Z2607⟩,⟨⟨(R u7 Z700 7),Z3776,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨Z1389,(R Z4133 u114 114),Z1389,Z1389⟩,(R u7 Z1965 7),(R u56 Z2765 56)⟩⟩,⟨⟨⟨(R u6 Z259 6),(R u128 Z3245 128),(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z935,Z3922,Z935,Z935⟩,Z1518,Z2294⟩,⟨⟨Z440,Z3467,Z440,Z440⟩,⟨(R u7 Z1113 7),Z3994,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1614,Z2421⟩,⟨⟨Z590,Z3639,Z590,Z590⟩,⟨(R Z1295 u58 58),Z4067,(R Z1295 u58 58),(R Z1295 u58 58)⟩,Z1852,(R Z2644 u123 123)⟩,⟨⟨Z735,Z3817,Z735,Z735⟩,⟨Z1414,(R Z4152 u114 114),Z1414,Z1414⟩,(R u71 Z2002 71),(R u56 Z2809 56)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3319,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z975,Z3940,Z975,Z975⟩,Z1537,Z2329⟩,⟨⟨Z480,Z3508,Z480,Z480⟩,⟨(R u71 Z1152 71),Z4012,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R u1 Z1653 1),(R u44 Z2446 44)⟩,⟨⟨(R Z627 u69 69),Z3691,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨(R Z1345 u59 59),Z4085,(R Z1345 u59 59),(R Z1345 u59 59)⟩,Z1889,Z2700⟩,⟨⟨(R u1 Z795 1),Z3858,(R u1 Z795 1),(R u1 Z795 1)⟩,(R Z1451 u61 61),(R u57 Z2080 57),Z2846⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z2854 u120 120),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u1 Z806 1),Z3863,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1456,(R u44 Z2119 44)⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3325,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1009,(R Z3945 u84 84),Z1009,Z1009⟩,Z1543,Z2334⟩,⟨⟨Z493,Z3517,Z493,Z493⟩,⟨Z1163,Z4017,Z1163,Z1163⟩,(R u65 Z1679 65),Z2488⟩,⟨⟨(R u6 Z635 6),Z3710,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨Z1350,Z4092,Z1350,Z1350⟩,(R Z1901 u69 69),(R Z2725 u61 61)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u57 Z2927 57),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z847,Z3885,Z847,Z847⟩,Z1483,(R u44 Z2175 44)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3378,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R Z1051 u69 69),(R Z3963 u112 112),(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1565,Z2362⟩,⟨⟨Z522,Z3574,Z522,Z522⟩,⟨(R u57 Z1223 57),(R Z4035 u84 84),(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1758,(R Z2537 u114 114)⟩,⟨⟨(R u70 Z674 70),Z3746,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1378,Z4121,Z1378,Z1378⟩,(R u70 Z1940 70),(R Z2752 u125 125)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R u128 Z3199 128),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z900,Z3909,Z900,Z900⟩,Z1505,(R u44 Z2233 44)⟩,⟨⟨(R u65 Z405 65),Z3422,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u70 Z1089 70),(R Z3981 u84 84),(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1585,Z2390⟩,⟨⟨Z567,Z3612,Z567,Z567⟩,⟨(R u121 Z1260 121),Z4054,(R u121 Z1260 121),(R u121 Z1260 121)⟩,(R u100 Z1828 100),(R Z2619 u59 59)⟩,⟨⟨Z709,Z3784,Z709,Z709⟩,⟨Z1394,Z4139,Z1394,Z1394⟩,(R u7 Z1976 7),Z2771⟩⟩,⟨⟨⟨(R u70 Z271 70),(R u128 Z3291 128),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R Z947 u84 84),Z3927,(R Z947 u84 84),(R Z947 u84 84)⟩,Z1525,(R Z2301 u61 61)⟩,⟨⟨Z453,Z3483,Z453,Z453⟩,⟨(R u7 Z1124 7),(R Z3999 u112 112),(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R u128 Z1623 128),(R Z2429 u112 112)⟩,⟨⟨(R Z601 u5 5),Z3651,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R Z1317 u122 122),Z4072,(R Z1317 u122 122),(R Z1317 u122 122)⟩,Z1860,Z2649⟩,⟨⟨Z751,Z3828,Z751,Z751⟩,⟨(R Z1425 u84 84),Z4159,(R Z1425 u84 84),(R Z1425 u84 84)⟩,(R u56 Z2014 56),(R u56 Z2814 56)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R u56 Z2862 56),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z814,Z3873,Z814,Z814⟩,Z1462,(R u44 Z2130 44)⟩,⟨⟨(R u71 Z308 71),Z3333,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R Z1025 u5 5),Z3949,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1547,Z2339⟩,⟨⟨Z500,Z3524,Z500,Z500⟩,⟨(R u56 Z1172 56),Z4022,(R u56 Z1172 56),(R u56 Z1172 56)⟩,Z1693,(R u57 Z2497 57)⟩,⟨⟨(R u6 Z647 6),Z3718,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨Z1356,Z4096,Z1356,Z1356⟩,(R u6 Z1912 6),Z2730⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R (R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123) u125 125),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z856,Z3897,Z856,Z856⟩,Z1487,(R Z2196 u59 59)⟩,⟨⟨Z368,Z3385,Z368,Z368⟩,⟨(R u6 Z1060 6),Z3967,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1570,Z2374⟩,⟨⟨Z528,Z3581,Z528,Z528⟩,⟨(R u57 Z1231 57),(R (R Z4040 u84 84) u112 112),(R u57 Z1231 57),(R u57 Z1231 57)⟩,(R Z1769 u36 36),(R Z2563 u58 58)⟩,⟨⟨Z682,Z3759,Z682,Z682⟩,⟨Z1382,(R Z4125 u114 114),Z1382,Z1382⟩,(R u70 Z1947 70),(R u56 Z2756 56)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3231,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z907,Z3913,Z907,Z907⟩,Z1510,(R u44 Z2242 44)⟩,⟨⟨Z421,Z3437,Z421,Z421⟩,⟨(R u70 Z1097 70),Z3985,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1595,Z2395⟩,⟨⟨(R Z577 u108 108),Z3616,(R Z577 u108 108),(R Z577 u108 108)⟩,⟨Z1274,Z4058,Z1274,Z1274⟩,(R u100 Z1841 100),Z2626⟩,⟨⟨(R u71 Z721 71),Z3791,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨Z1402,(R Z4144 u112 112),Z1402,Z1402⟩,(R u71 Z1988 71),(R (R Z2800 u114 114) u120 120)⟩⟩,⟨⟨⟨(R u70 Z275 70),(R u128 (R (R Z3311 u112 112) u120 120) 128),(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z953,Z3933,Z953,Z953⟩,Z1530,Z2311⟩,⟨⟨Z460,Z3491,Z460,Z460⟩,⟨(R u7 Z1130 7),Z4003,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R u128 Z1633 128),(R Z2433 u112 112)⟩,⟨⟨Z612,Z3668,Z612,Z612⟩,⟨(R Z1321 u122 122),Z4077,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R Z1874 u5 5),Z2656⟩,⟨⟨Z761,Z3833,Z761,Z761⟩,⟨Z1430,Z4166,Z1430,Z1430⟩,(R (R Z2061 u112 112) u120 120),Z2819⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u56 Z2875 56),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u65 Z828 65),Z3877,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1471,(R (R (R Z2164 u105 105) u108 108) u122 122)⟩,⟨⟨(R u71 Z312 71),Z3341,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1034,Z3953,Z1034,Z1034⟩,Z1553,Z2343⟩,⟨⟨Z506,Z3550,Z506,Z506⟩,⟨(R u56 Z1181 56),Z4026,(R u56 Z1181 56),(R u56 Z1181 56)⟩,(R Z1715 u36 36),(R u57 Z2505 57)⟩,⟨⟨(R u6 Z653 6),Z3729,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨(R Z1370 u123 123),Z4101,(R Z1370 u123 123),(R Z1370 u123 123)⟩,(R u6 Z1920 6),Z2738⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R (R (R Z3102 u108 108) u122 122) u123 123),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z866,Z3901,Z866,Z866⟩,Z1492,(R (R (R Z2220 u105 105) u108 108) u123 123)⟩,⟨⟨(R u1 Z377 1),Z3401,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u6 Z1069 6),Z3973,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1575,(R Z2379 u112 112)⟩,⟨⟨(R u44 Z542 44),Z3596,(R u44 Z542 44),(R u44 Z542 44)⟩,⟨Z1237,(R Z4045 u84 84),Z1237,Z1237⟩,(R u100 Z1777 100),Z2594⟩,⟨⟨(R u7 Z694 7),Z3764,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨Z1386,Z4130,Z1386,Z1386⟩,Z1952,Z2760⟩⟩,⟨⟨⟨(R u6 Z255 6),(R (R Z3235 u61 61) u64 64),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z919,Z3919,Z919,Z919⟩,Z1514,Z2278⟩,⟨⟨Z431,Z3446,Z431,Z431⟩,⟨(R u70 Z1103 70),Z3989,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R Z1611 u64 64),Z2401⟩,⟨⟨Z584,Z3632,Z584,Z584⟩,⟨(R Z1292 u58 58),Z4063,(R Z1292 u58 58),(R Z1292 u58 58)⟩,(R (R u100 Z1849 100) u108 108),Z2639⟩,⟨⟨(R u71 Z729 71),Z3805,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨Z1408,(R Z4148 u114 114),Z1408,Z1408⟩,(R u71 Z1997 71),Z2806⟩⟩,⟨⟨⟨(R u70 Z279 70),(R u128 (R (R Z3316 u112 112) u120 120) 128),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z972,Z3937,Z972,Z972⟩,Z1534,(R Z2326 u125 125)⟩,⟨⟨Z469,Z3500,Z469,Z469⟩,⟨(R u71 Z1146 71),Z4009,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R u1 Z1647 1),(R u44 Z2440 44)⟩,⟨⟨Z619,Z3684,Z619,Z619⟩,⟨Z1336,(R Z4082 u112 112),Z1336,Z1336⟩,Z1883,(R u56 Z2665 56)⟩,⟨⟨(R Z789 u112 112),Z3840,(R Z789 u112 112),(R Z789 u112 112)⟩,Z1440,(R u57 Z2074 57),Z2843⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R u56 Z2883 56) u64 64),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u65 Z835 65),Z3881,(R u65 Z835 65),(R u65 Z835 65)⟩,(R Z1479 u125 125),(R (R Z2168 u105 105) u122 122)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3372,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1041,Z3959,Z1041,Z1041⟩,Z1561,Z2351⟩,⟨⟨Z513,Z3566,Z513,Z513⟩,⟨(R (R Z1214 u84 84) u120 120),Z4031,(R (R Z1214 u84 84) u120 120),(R (R Z1214 u84 84) u120 120)⟩,Z1724,(R u121 Z2528 121)⟩,⟨⟨(R u70 Z667 70),Z3737,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨(R Z1374 u123 123),(R Z4116 u114 114),(R Z1374 u123 123),(R Z1374 u123 123)⟩,(R u6 Z1925 6),(R Z2747 u125 125)⟩⟩,⟨⟨⟨Z88,(R (R (R Z3181 u58 58) u61 61) u64 64),Z88,Z88⟩,⟨(R (R Z894 u84 84) u114 114),(R Z3905 u84 84),(R (R Z894 u84 84) u114 114),(R (R Z894 u84 84) u114 114)⟩,Z1497,(R u44 Z2226 44)⟩,⟨⟨Z391,Z3412,Z391,Z391⟩,⟨(R u6 Z1076 6),Z3977,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1581,Z2384⟩,⟨⟨Z556,Z3603,Z556,Z556⟩,⟨(R u121 Z1252 121),Z4049,(R u121 Z1252 121),(R u121 Z1252 121)⟩,Z1784,(R Z2615 u59 59)⟩,⟨⟨(R u7 Z701 7),Z3778,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨Z1390,Z4134,Z1390,Z1390⟩,(R u7 Z1967 7),(R u56 Z2766 56)⟩⟩,⟨⟨⟨(R u6 Z261 6),(R u128 Z3246 128),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z937,(R Z3923 u112 112),Z937,Z937⟩,Z1519,(R Z2297 u61 61)⟩,⟨⟨Z442,Z3469,Z442,Z442⟩,⟨(R u7 Z1116 7),Z3995,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R u128 Z1617 128),Z2422⟩,⟨⟨Z592,Z3641,Z592,Z592⟩,⟨Z1298,Z4068,Z1298,Z1298⟩,Z1853,(R Z2645 u123 123)⟩,⟨⟨Z739,Z3823,Z739,Z739⟩,⟨Z1417,Z4153,Z1417,Z1417⟩,(R u71 Z2003 71),(R u56 Z2810 56)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3320,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z976,Z3941,Z976,Z976⟩,Z1538,Z2330⟩,⟨⟨Z484,Z3509,Z484,Z484⟩,⟨(R u71 Z1153 71),Z4013,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u1 Z1659 1),(R u44 Z2448 44)⟩,⟨⟨(R Z628 u69 69),Z3696,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨(R Z1346 u59 59),Z4087,(R Z1346 u59 59),(R Z1346 u59 59)⟩,Z1890,Z2712⟩,⟨⟨(R u1 Z798 1),Z3859,(R u1 Z798 1),(R u1 Z798 1)⟩,(R Z1452 u61 61),(R u57 Z2081 57),Z2847⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z2855 u120 120),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u1 Z808 1),Z3864,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1457,(R u44 Z2121 44)⟩,⟨⟨(R u71 Z301 71),Z3327,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1013,(R Z3946 u84 84),Z1013,Z1013⟩,Z1544,Z2335⟩,⟨⟨Z495,Z3519,Z495,Z495⟩,⟨(R u56 Z1167 56),Z4018,(R u56 Z1167 56),(R u56 Z1167 56)⟩,(R u65 Z1682 65),(R u57 Z2490 57)⟩,⟨⟨(R u6 Z638 6),Z3712,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨Z1351,Z4093,Z1351,Z1351⟩,(R Z1902 u69 69),(R Z2726 u61 61)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u57 Z2928 57),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z849,Z3886,Z849,Z849⟩,Z1484,(R u44 Z2179 44)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3380,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R Z1053 u69 69),(R Z3964 u112 112),(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1566,Z2363⟩,⟨⟨Z525,Z3575,Z525,Z525⟩,⟨(R u57 Z1225 57),(R Z4037 u84 84),(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1760,Z2551⟩,⟨⟨(R u70 Z676 70),Z3749,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1379,Z4122,Z1379,Z1379⟩,(R u70 Z1941 70),Z2753⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R u128 Z3200 128),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z902,Z3910,Z902,Z902⟩,Z1506,(R u44 Z2235 44)⟩,⟨⟨(R u65 Z408 65),Z3424,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u70 Z1091 70),(R Z3982 u84 84),(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1586,Z2392⟩,⟨⟨Z574,Z3613,Z574,Z574⟩,⟨(R u121 Z1261 121),(R Z4055 u112 112),(R u121 Z1261 121),(R u121 Z1261 121)⟩,(R u100 Z1829 100),(R Z2620 u59 59)⟩,⟨⟨(R u71 Z714 71),Z3786,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1395,(R (R Z4140 u112 112) u114 114),Z1395,Z1395⟩,(R u7 Z1977 7),Z2778⟩⟩,⟨⟨⟨(R u70 Z272 70),(R u128 Z3294 128),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R Z948 u84 84),Z3928,(R Z948 u84 84),(R Z948 u84 84)⟩,Z1526,(R Z2302 u61 61)⟩,⟨⟨Z454,Z3486,Z454,Z454⟩,⟨(R u7 Z1126 7),(R Z4000 u112 112),(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R u128 Z1626 128),(R Z2430 u112 112)⟩,⟨⟨(R Z602 u5 5),Z3661,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨(R Z1318 u122 122),Z4074,(R Z1318 u122 122),(R Z1318 u122 122)⟩,Z1863,Z2651⟩,⟨⟨Z755,Z3829,Z755,Z755⟩,⟨(R Z1426 u84 84),Z4160,(R Z1426 u84 84),(R Z1426 u84 84)⟩,(R u56 Z2019 56),(R u56 Z2815 56)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u56 Z2863 56),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z821 65),Z3874,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1465,(R u44 Z2132 44)⟩,⟨⟨(R u71 Z309 71),Z3335,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R Z1027 u5 5),Z3950,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1549,Z2340⟩,⟨⟨Z501,Z3525,Z501,Z501⟩,⟨Z1174,Z4023,Z1174,Z1174⟩,Z1699,(R u57 Z2499 57)⟩,⟨⟨(R u6 Z648 6),Z3719,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨Z1360,Z4097,Z1360,Z1360⟩,(R u6 Z1914 6),Z2732⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3052,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z858,Z3898,Z858,Z858⟩,Z1488,Z2214⟩,⟨⟨(R u1 Z370 1),Z3386,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u6 Z1063 6),Z3968,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1571,(R Z2376 u112 112)⟩,⟨⟨(R u44 Z534 44),Z3589,(R u44 Z534 44),(R u44 Z534 44)⟩,⟨(R u57 Z1232 57),(R (R Z4041 u84 84) u114 114),(R u57 Z1232 57),(R u57 Z1232 57)⟩,(R u100 Z1773 100),(R Z2565 u58 58)⟩,⟨⟨Z686,Z3760,Z686,Z686⟩,⟨Z1383,Z4126,Z1383,Z1383⟩,(R u70 Z1949 70),(R u56 Z2757 56)⟩⟩,⟨⟨⟨Z141,(R (R (R Z3232 u59 59) u61 61) u64 64),Z141,Z141⟩,⟨Z911,Z3914,Z911,Z911⟩,Z1511,(R u44 (R Z2247 u36 36) 44)⟩,⟨⟨Z424,Z3441,Z424,Z424⟩,⟨(R u70 Z1099 70),Z3986,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1601,Z2396⟩,⟨⟨(R Z578 u108 108),Z3617,(R Z578 u108 108),(R Z578 u108 108)⟩,⟨Z1275,Z4060,Z1275,Z1275⟩,(R (R u100 Z1846 100) u108 108),Z2627⟩,⟨⟨(R u71 Z723 71),Z3792,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨Z1404,(R Z4145 u112 112),Z1404,Z1404⟩,(R u71 Z1991 71),(R (R Z2801 u114 114) u120 120)⟩⟩,⟨⟨⟨(R u70 Z276 70),(R u128 (R Z3313 u112 112) 128),(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z956,Z3934,Z956,Z956⟩,Z1531,Z2317⟩,⟨⟨Z463,Z3495,Z463,Z463⟩,⟨(R u71 Z1139 71),Z4004,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1634,(R u44 Z2436 44)⟩,⟨⟨Z613,Z3670,Z613,Z613⟩,⟨Z1322,Z4079,Z1322,Z1322⟩,(R Z1875 u5 5),(R u56 Z2658 56)⟩,⟨⟨Z771,Z3835,Z771,Z771⟩,⟨Z1431,Z4167,Z1431,Z1431⟩,(R u57 Z2067 57),Z2823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R u56 Z2880 56) u64 64),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z830 65),Z3878,(R u65 Z830 65),(R u65 Z830 65)⟩,(R Z1476 u125 125),(R (R Z2165 u105 105) u108 108)⟩,⟨⟨(R u71 Z313 71),Z3351,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1035,Z3954,Z1035,Z1035⟩,Z1555,Z2345⟩,⟨⟨Z507,Z3559,Z507,Z507⟩,⟨Z1184,Z4027,Z1184,Z1184⟩,(R Z1716 u36 36),(R u57 Z2506 57)⟩,⟨⟨Z656,Z3732,Z656,Z656⟩,⟨(R Z1371 u123 123),Z4113,(R Z1371 u123 123),(R Z1371 u123 123)⟩,(R u6 Z1921 6),Z2739⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3158,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z868,Z3902,Z868,Z868⟩,Z1493,(R (R Z2221 u108 108) u123 123)⟩,⟨⟨(R u1 Z379 1),Z3403,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u6 Z1071 6),Z3974,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1576,(R Z2381 u112 112)⟩,⟨⟨Z548,Z3598,Z548,Z548⟩,⟨(R u121 Z1246 121),(R Z4046 u84 84),(R u121 Z1246 121),(R u121 Z1246 121)⟩,(R u100 Z1778 100),Z2598⟩,⟨⟨(R u7 Z695 7),Z3767,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨Z1387,Z4131,Z1387,Z1387⟩,Z1958,Z2761⟩⟩,⟨⟨⟨(R u6 Z256 6),(R (R Z3236 u59 59) u64 64),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z921,Z3920,Z921,Z921⟩,Z1516,Z2281⟩,⟨⟨Z433,Z3456,Z433,Z433⟩,⟨Z1105,Z3990,Z1105,Z1105⟩,(R Z1612 u64 64),Z2419⟩,⟨⟨Z586,Z3633,Z586,Z586⟩,⟨(R Z1293 u58 58),Z4064,(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R (R u100 Z1850 100) u108 108),(R Z2641 u123 123)⟩,⟨⟨(R u71 Z730 71),Z3806,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨Z1411,(R Z4150 u114 114),Z1411,Z1411⟩,(R u71 Z1999 71),(R u56 Z2807 56)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3317,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z973,Z3938,Z973,Z973⟩,Z1535,(R (R Z2327 u105 105) u125 125)⟩,⟨⟨Z472,Z3501,Z472,Z472⟩,⟨(R u71 Z1148 71),Z4010,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R u1 Z1649 1),(R u44 Z2442 44)⟩,⟨⟨Z622,Z3689,Z622,Z622⟩,⟨Z1339,(R Z4083 u114 114),Z1339,Z1339⟩,Z1884,(R u100 Z2681 100)⟩,⟨⟨(R Z790 u112 112),Z3841,(R Z790 u112 112),(R Z790 u112 112)⟩,Z1445,(R u57 Z2076 57),Z2844⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R u56 Z2884 56) u64 64),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u65 Z837 65),Z3882,(R u65 Z837 65),(R u65 Z837 65)⟩,(R Z1480 u125 125),(R (R Z2169 u108 108) u122 122)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3373,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1043,Z3960,Z1043,Z1043⟩,Z1562,Z2354⟩,⟨⟨Z516,Z3568,Z516,Z516⟩,⟨(R (R Z1215 u84 84) u120 120),(R Z4032 u84 84),(R (R Z1215 u84 84) u120 120),(R (R Z1215 u84 84) u120 120)⟩,(R u100 Z1730 100),(R u121 Z2529 121)⟩,⟨⟨(R u70 Z668 70),Z3739,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨Z1375,Z4117,Z1375,Z1375⟩,Z1926,(R Z2748 u125 125)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z3182 u61 61) u64 64),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R Z895 u84 84) u114 114),(R Z3906 u84 84),(R (R Z895 u84 84) u114 114),(R (R Z895 u84 84) u114 114)⟩,Z1499,(R u44 Z2227 44)⟩,⟨⟨(R u65 Z396 65),Z3413,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u6 Z1077 6),Z3978,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1582,Z2385⟩,⟨⟨Z558,Z3606,Z558,Z558⟩,⟨(R u121 Z1255 121),Z4050,(R u121 Z1255 121),(R u121 Z1255 121)⟩,Z1786,(R Z2616 u59 59)⟩,⟨⟨(R u7 Z703 7),Z3780,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨Z1391,Z4135,Z1391,Z1391⟩,(R u7 Z1968 7),(R u56 Z2767 56)⟩⟩,⟨⟨⟨(R u6 Z262 6),(R u128 Z3247 128),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z939,(R Z3924 u112 112),Z939,Z939⟩,Z1520,Z2298⟩,⟨⟨Z443,Z3470,Z443,Z443⟩,⟨(R u7 Z1118 7),Z3996,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1618,Z2424⟩,⟨⟨Z593,Z3642,Z593,Z593⟩,⟨Z1301,(R Z4069 u112 112),Z1301,Z1301⟩,Z1854,(R Z2646 u123 123)⟩,⟨⟨Z742,Z3825,Z742,Z742⟩,⟨Z1420,Z4155,Z1420,Z1420⟩,(R u71 Z2004 71),(R u56 Z2811 56)⟩⟩,⟨⟨⟨(R u7 Z292 7),Z3321,(R u7 Z292 7),(R u7 Z292 7)⟩,⟨Z977,Z3942,Z977,Z977⟩,Z1539,Z2331⟩,⟨⟨Z486,Z3510,Z486,Z486⟩,⟨(R u71 Z1155 71),Z4014,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u65 Z1670 65),Z2450⟩,⟨⟨(R Z630 u69 69),Z3697,(R Z630 u69 69),(R Z630 u69 69)⟩,⟨(R Z1347 u59 59),Z4088,(R Z1347 u59 59),(R Z1347 u59 59)⟩,Z1892,Z2713⟩,⟨⟨(R u1 Z800 1),Z3860,(R u1 Z800 1),(R u1 Z800 1)⟩,(R Z1453 u61 61),(R u57 Z2083 57),Z2849⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z2856 u120 120),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u1 Z809 1),Z3866,(R u1 Z809 1),(R u1 Z809 1)⟩,Z1459,Z2126⟩,⟨⟨(R u71 Z302 71),Z3328,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1019,Z3947,Z1019,Z1019⟩,Z1545,Z2336⟩,⟨⟨Z496,Z3521,Z496,Z496⟩,⟨Z1168,Z4019,Z1168,Z1168⟩,(R u65 Z1685 65),(R u57 Z2493 57)⟩,⟨⟨(R u6 Z641 6),Z3713,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨Z1353,(R Z4094 u112 112),Z1353,Z1353⟩,Z1905,Z2727⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z852,Z3895,Z852,Z852⟩,Z1485,Z2183⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3382,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R Z1056 u69 69),(R Z3965 u114 114),(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1567,Z2365⟩,⟨⟨Z526,Z3577,Z526,Z526⟩,⟨(R u57 Z1226 57),(R Z4038 u84 84),(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z1763,Z2560⟩,⟨⟨(R u70 Z677 70),Z3756,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1380,Z4123,Z1380,Z1380⟩,(R u70 Z1944 70),(R u56 Z2754 56)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z3209 u122 122) u125 125),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z903,Z3911,Z903,Z903⟩,Z1508,(R u44 Z2236 44)⟩,⟨⟨(R u65 Z411 65),Z3425,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u70 Z1093 70),Z3983,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1587,Z2393⟩,⟨⟨(R Z575 u108 108),Z3614,(R Z575 u108 108),(R Z575 u108 108)⟩,⟨Z1263,(R Z4056 u114 114),Z1263,Z1263⟩,(R u100 Z1835 100),Z2623⟩,⟨⟨(R u71 Z717 71),Z3787,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨Z1398,(R Z4141 u112 112),Z1398,Z1398⟩,(R u7 Z1978 7),Z2787⟩⟩,⟨⟨⟨(R u70 Z273 70),(R u128 Z3297 128),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R Z949 u84 84),Z3929,(R Z949 u84 84),(R Z949 u84 84)⟩,Z1528,Z2304⟩,⟨⟨Z457,Z3488,Z457,Z457⟩,⟨(R u7 Z1127 7),(R Z4001 u114 114),(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R u128 Z1628 128),(R Z2431 u112 112)⟩,⟨⟨Z609,Z3663,Z609,Z609⟩,⟨(R Z1319 u122 122),Z4075,(R Z1319 u122 122),(R Z1319 u122 122)⟩,Z1866,(R u56 Z2652 56)⟩,⟨⟨Z758,Z3830,Z758,Z758⟩,⟨Z1428,Z4161,Z1428,Z1428⟩,(R u56 Z2025 56),Z2817⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u56 Z2865 56),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z824 65),Z3875,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1466,(R Z2142 u58 58)⟩,⟨⟨(R u71 Z310 71),Z3337,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R Z1028 u5 5),Z3951,(R Z1028 u5 5),(R Z1028 u5 5)⟩,Z1550,Z2341⟩,⟨⟨Z503,Z3531,Z503,Z503⟩,⟨(R u56 Z1176 56),(R Z4024 u112 112),(R u56 Z1176 56),(R u56 Z1176 56)⟩,Z1701,(R u57 Z2502 57)⟩,⟨⟨(R u6 Z650 6),Z3721,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨Z1362,Z4099,Z1362,Z1362⟩,(R u6 Z1915 6),Z2733⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R (R (R Z3074 u58 58) u59 59) u64 64),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z860,Z3899,Z860,Z860⟩,Z1490,(R (R (R Z2217 u105 105) u108 108) u123 123)⟩,⟨⟨(R u1 Z373 1),Z3388,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u6 Z1065 6),Z3969,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1572,(R Z2377 u112 112)⟩,⟨⟨(R u44 Z537 44),Z3591,(R u44 Z537 44),(R u44 Z537 44)⟩,⟨(R u57 Z1234 57),(R Z4042 u84 84),(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R u100 Z1774 100),(R Z2566 u58 58)⟩,⟨⟨(R u7 Z688 7),Z3762,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨Z1384,Z4127,Z1384,Z1384⟩,(R u70 Z1950 70),Z2758⟩⟩,⟨⟨⟨(R Z163 u36 36),(R (R (R Z3233 u59 59) u61 61) u64 64),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z913,Z3917,Z913,Z913⟩,Z1512,Z2276⟩,⟨⟨Z427,Z3443,Z427,Z427⟩,⟨(R u70 Z1100 70),Z3987,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R Z1609 u64 64),Z2398⟩,⟨⟨(R Z579 u108 108),Z3619,(R Z579 u108 108),(R Z579 u108 108)⟩,⟨Z1280,Z4061,Z1280,Z1280⟩,(R (R u100 Z1847 100) u108 108),Z2633⟩,⟨⟨(R u71 Z726 71),Z3801,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨Z1405,(R Z4146 u112 112),Z1405,Z1405⟩,(R u71 Z1993 71),(R (R Z2802 u114 114) u120 120)⟩⟩,⟨⟨⟨(R u70 Z277 70),(R u128 (R (R Z3314 u112 112) u120 120) 128),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z962,Z3935,Z962,Z962⟩,Z1532,(R (R Z2323 u105 105) u125 125)⟩,⟨⟨Z466,Z3496,Z466,Z466⟩,⟨(R u71 Z1142 71),Z4005,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1640,Z2437⟩,⟨⟨Z616,Z3672,Z616,Z616⟩,⟨Z1328,Z4080,Z1328,Z1328⟩,Z1880,(R u56 Z2660 56)⟩,⟨⟨Z777,Z3837,Z777,Z777⟩,Z1433,(R u57 Z2070 57),Z2824⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R u56 Z2881 56) u64 64),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z832 65),Z3879,(R u65 Z832 65),(R u65 Z832 65)⟩,(R Z1477 u125 125),(R (R (R Z2166 u105 105) u108 108) u122 122)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3352,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1037,Z3957,Z1037,Z1037⟩,Z1558,Z2346⟩,⟨⟨Z510,Z3563,Z510,Z510⟩,⟨Z1191,Z4029,Z1191,Z1191⟩,(R u100 Z1720 100),Z2511⟩,⟨⟨(R u70 Z661 70),Z3733,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨(R Z1372 u123 123),Z4114,(R Z1372 u123 123),(R Z1372 u123 123)⟩,(R u6 Z1923 6),Z2742⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R (R (R Z3179 u58 58) u61 61) u64 64),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z870,Z3903,Z870,Z870⟩,Z1494,(R (R Z2222 u105 105) u123 123)⟩,⟨⟨(R u1 Z383 1),Z3405,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u6 Z1073 6),Z3975,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1578,Z2382⟩,⟨⟨Z554,Z3601,Z554,Z554⟩,⟨(R u121 Z1249 121),(R Z4047 u84 84),(R u121 Z1249 121),(R u121 Z1249 121)⟩,(R u100 Z1780 100),Z2601⟩,⟨⟨(R u7 Z697 7),Z3775,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1388,(R Z4132 u112 112),Z1388,Z1388⟩,(R u7 Z1962 7),(R u56 Z2764 56)⟩⟩,⟨⟨⟨(R u6 Z257 6),(R (R Z3237 u59 59) u61 61),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z924,Z3921,Z924,Z924⟩,Z1517,Z2283⟩,⟨⟨Z437,Z3465,Z437,Z437⟩,⟨Z1110,Z3993,Z1110,Z1110⟩,(R Z1613 u64 64),Z2420⟩,⟨⟨Z587,Z3635,Z587,Z587⟩,⟨(R Z1294 u58 58),Z4066,(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R (R u100 Z1851 100) u108 108),(R Z2642 u123 123)⟩,⟨⟨(R u71 Z732 71),Z3813,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨Z1413,(R Z4151 u114 114),Z1413,Z1413⟩,(R u71 Z2000 71),(R u56 Z2808 56)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3318,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z974,Z3939,Z974,Z974⟩,Z1536,(R (R Z2328 u105 105) u125 125)⟩,⟨⟨Z474,Z3505,Z474,Z474⟩,⟨(R u71 Z1150 71),Z4011,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R u1 Z1650 1),Z2444⟩,⟨⟨Z625,Z3690,Z625,Z625⟩,⟨(R Z1344 u59 59),Z4084,(R Z1344 u59 59),(R Z1344 u59 59)⟩,Z1886,(R (R (R Z2695 u84 84) u114 114) u120 120)⟩,⟨⟨Z792,Z3854,Z792,Z792⟩,(R Z1450 u61 61),(R u57 Z2078 57),Z2845⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R u56 Z2885 56) u64 64),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z840,Z3883,Z840,Z840⟩,Z1481,Z2170⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3375,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1045,Z3961,Z1045,Z1045⟩,Z1563,Z2360⟩,⟨⟨Z519,Z3570,Z519,Z519⟩,⟨Z1216,(R Z4033 u84 84),Z1216,Z1216⟩,(R Z1744 u114 114),(R u121 Z2531 121)⟩,⟨⟨(R u70 Z670 70),Z3741,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1376,Z4118,Z1376,Z1376⟩,(R u70 Z1935 70),(R Z2750 u125 125)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z3184 u58 58) u64 64),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z897 u84 84) u114 114),Z3907,(R (R Z897 u84 84) u114 114),(R (R Z897 u84 84) u114 114)⟩,Z1500,(R u44 Z2229 44)⟩,⟨⟨(R u65 Z399 65),Z3415,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z1079,Z3979,Z1079,Z1079⟩,Z1583,Z2386⟩,⟨⟨Z561,Z3610,Z561,Z561⟩,⟨(R u121 Z1257 121),Z4052,(R u121 Z1257 121),(R u121 Z1257 121)⟩,Z1789,Z2617⟩,⟨⟨(R u7 Z704 7),Z3782,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨Z1392,Z4137,Z1392,Z1392⟩,(R u7 Z1971 7),(R u56 Z2768 56)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3257,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z942,(R Z3925 u114 114),Z942,Z942⟩,Z1522,(R Z2299 u61 61)⟩,⟨⟨Z450,Z3472,Z450,Z450⟩,⟨(R u7 Z1120 7),Z3997,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R u128 Z1620 128),Z2425⟩,⟨⟨Z596,Z3644,Z596,Z596⟩,⟨Z1303,(R Z4070 u114 114),Z1303,Z1303⟩,Z1857,Z2647⟩,⟨⟨Z745,Z3826,Z745,Z745⟩,⟨(R Z1422 u84 84),Z4156,(R Z1422 u84 84),(R Z1422 u84 84)⟩,Z2005,(R u56 Z2812 56)⟩⟩,⟨⟨⟨(R u7 Z294 7),Z3322,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨Z1004,Z3943,Z1004,Z1004⟩,Z1540,Z2332⟩,⟨⟨Z487,Z3512,Z487,Z487⟩,⟨(R u71 Z1156 71),(R Z4015 u84 84),(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u65 Z1673 65),(R u44 Z2453 44)⟩,⟨⟨(R Z631 u69 69),Z3706,(R Z631 u69 69),(R Z631 u69 69)⟩,⟨(R Z1348 u59 59),Z4089,(R Z1348 u59 59),(R Z1348 u59 59)⟩,Z1895,(R Z2721 u61 61)⟩,⟨⟨(R u1 Z802 1),Z3861,(R u1 Z802 1),(R u1 Z802 1)⟩,(R Z1454 u61 61),Z2086,Z2850⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2475890 ok2475890)
