import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1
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
private def s2471306 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3539301) (lf 286739) (lf 286739)) (lf 12819226791) (lf 62128917192781) (lf 132507057823917)) (node (node (lf 1237015) (lf 138550545711156) (lf 1237015) (lf 1237015)) (lf 9076653869361651826838) (lf 122610379350171) (lf 811091)) (node (node (lf 12684861589) (lf 139654083887216) (lf 12684861589) (lf 12684861589)) (lf 1135011022027194524) (lf 140202699612319) (lf 140204310388927)) (node (lf 10847144912193109418018) (lf 13356277897) (lf 135805324288167) (lf 3227943))) (node (node (node (lf 1679517) (lf 3473779) (lf 1679517) (lf 1679517)) (lf 3959873587) (lf 6107586627) (lf 17114734831)) (node (node (lf 88520954929301) (lf 123157785346106) (lf 88520954929301) (lf 88520954929301)) (lf 101717040857240) (lf 68725987057755) (lf 16577781943)) (node (lf 12819095707) (lf 140200551833775) (lf 1153045214564941984) (lf 141304224686305)) (node (lf 10920940896786848202788) (lf 13758980291) (lf 7584161893) (lf 3391797))) (node (node (node (lf 5570256915) (lf 3506557) (lf 5570256915) (lf 5570256915)) (lf 11363446580124630417428) (lf 117112149942421) (lf 1974385)) (node (node (lf 10404224882845128286226) (lf 119860995244116) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 103916399648923) (lf 121510733455565) (lf 8523833435)) (node (lf 11208532131) (lf 15235326147) (lf 15504007363) (lf 3449251)) (node (lf 1417261) (lf 14027432139) (lf 15906660555) (lf 3277119))) (node (node (node (lf 46732801155093) (lf 125354526933016) (lf 46732801155093) (lf 46732801155093)) (lf 11437260579666835947542) (lf 696345) (lf 132507192074449)) (node (node (lf 2214830107) (lf 126458870415456) (lf 2214830107) (lf 2214830107)) (lf 68723570860061) (lf 1826911) (lf 139104060407996)) (node (lf 99517413499043) (lf 14295867589) (lf 1062977070778040516) (lf 3260687)) (node (lf 15906349229) (lf 7449731143) (lf 68727060930637) (lf 3293529)))) (node (node (node (node (lf 1335443) (lf 3457383) (lf 1335443) (lf 1335443)) (lf 7583703087) (lf 132506252353743) (lf 139104127590573)) (node (node (lf 10256632915856673923090) (lf 116560447045686) (lf 10256632915856673923090) (lf 10256632915856673923090)) (lf 31339772813337) (lf 122610245066955) (lf 2023651)) (node (lf 1302559) (lf 69823216705591) (lf 1144037465621381278) (lf 1153061708850118846)) (node (lf 127005875364007) (lf 15638077577) (lf 9076870068535266394310) (lf 3424553))) (node (node (node (lf 647199) (lf 3408249) (lf 647199) (lf 647199)) (lf 12550840499) (lf 14295916691) (lf 132507192058063)) (node (node (lf 88520954912905) (lf 136351925076026) (lf 88520954912905) (lf 88520954912905)) (lf 1531963) (lf 68725718605853) (lf 141303956300009)) (node (lf 14966841503) (lf 1144019321196298398) (lf 1859683) (lf 1157564759124345056)) (node (lf 1400875) (lf 14698537163) (lf 136904835916005) (lf 3359031))) (node (node (node (lf 14161191059) (lf 3408255) (lf 14161191059) (lf 14161191059)) (lf 103915996995733) (lf 120960574963860) (lf 62129722695761)) (node (node (lf 120407194837147) (lf 131955623329876) (lf 120407194837147) (lf 120407194837147)) (lf 105015911211163) (lf 139103053766813) (lf 68726792364093)) (node (lf 11476983971) (lf 14161633475) (lf 1876069) (lf 3178761)) (node (lf 4094009381) (lf 14027432133) (lf 16040878251) (lf 3227973))) (node (node (node (lf 117108257235091) (lf 138548666662936) (lf 117108257235091) (lf 117108257235091)) (lf 105015777091751) (lf 8120967193) (lf 132507057856721)) (node (node (lf 2214830101) (lf 139653010145376) (lf 2214830101) (lf 2214830101)) (lf 11658900734477227884572) (lf 69825498701855) (lf 1720444884832075870)) (node (lf 98967590576290) (lf 1026937276964839618) (lf 1062977070777794724) (lf 3195157)) (node (lf 7449485359) (lf 14027448519) (lf 13429734148748914294828) (lf 3490139)))) (node (node (node (node (lf 1122313) (lf 3342703) (lf 1122313) (lf 1122313)) (lf 11879694508) (lf 16175079633) (lf 62129856897103)) (node (node (lf 100615985488019) (lf 126456051843126) (lf 100615985488019) (lf 100615985488019)) (lf 3825639449) (lf 999920078253867210) (lf 1859763)) (node (lf 4228112407) (lf 69823216672799) (lf 53332690051153) (lf 141304359002361)) (node (lf 126456052433063) (lf 127557309087880) (lf 1908841) (lf 3195179))) (node (node (node (lf 1695903) (lf 3539321) (lf 1695903) (lf 1695903)) (lf 12282388643) (lf 1744981) (lf 17114718439)) (node (node (lf 720660063086346376) (lf 1785946) (lf 720660063086346376) (lf 720660063086346376)) (lf 94905178124558541550665770) (lf 68725718556749) (lf 140754200477928)) (node (lf 123705863954585) (lf 5033730115) (lf 6913024067) (lf 3187075)) (node (lf 102815948431523) (lf 5167996997) (lf 16712016103) (lf 3359035))) (node (node (node (lf 12013756563) (lf 3539327) (lf 12013756563) (lf 12013756563)) (lf 103915996881045) (lf 778323) (lf 13577312605488510795824)) (node (node (lf 102815008776339) (lf 123159932829786) (lf 102815008776339) (lf 102815008776339)) (lf 855787295844155546) (lf 139103322218701) (lf 14020088513050138345532)) (node (lf 15235113123) (lf 55531042021443) (lf 13134568226422339960868) (lf 3195149)) (node (lf 11611234469) (lf 15906480325) (lf 130857723248810) (lf 3457359))) (node (node (node (lf 99516339658901) (lf 1474612) (lf 99516339658901) (lf 99516339658901)) (lf 135802102669463) (lf 51133398278171) (lf 9445818464107210014928)) (node (node (lf 85837127663781805736280084) (lf 138553766936676) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 139100906021037) (lf 8523604047) (lf 14093884496544365527102)) (node (lf 1368103) (lf 1468229558850871362) (lf 56631493189671) (lf 3277079)) (node (lf 7449468967) (lf 14966972619) (lf 16175177901) (lf 3514795)))) (node (node (node (node (lf 630813) (lf 3482023) (lf 630813) (lf 630813)) (lf 3691421747) (lf 6107603027) (lf 69826438291535)) (node (node (lf 100066162565266) (lf 139650191573046) (lf 100066162565266) (lf 100066162565266)) (lf 101717107974297) (lf 999919527894007962) (lf 16712130791)) (node (lf 10805829783) (lf 105015911309471) (lf 141302345474257) (lf 141304358969569)) (node (lf 7046832165) (lf 50033081278531) (lf 66528037642343) (lf 3211569))) (node (node (node (lf 1543675923) (lf 3391869) (lf 1543675923) (lf 1543675923)) (lf 1482805) (lf 5704818709) (lf 17114718383)) (node (node (lf 1269787) (lf 1966192) (lf 1269787) (lf 1269787)) (lf 105016045559987) (lf 123709890978005) (lf 140754200363192)) (node (lf 123156108132504) (lf 6644392003) (lf 1876195) (lf 3285391)) (node (lf 11745452195) (lf 6241787981) (lf 16712081641) (lf 3522875))) (node (node (node (lf 29138736029715) (lf 1245208) (lf 29138736029715) (lf 29138736029715)) (lf 846776247694688404) (lf 6375923735) (lf 141303419363565)) (node (node (lf 837756402579759250) (lf 136354072559706) (lf 837756402579759250) (lf 837756402579759250)) (lf 33539064504365) (lf 8265136760400524181660) (lf 141304224522429)) (node (lf 55528894275619) (lf 15369543875) (lf 130307766132933) (lf 3326221)) (node (lf 12685025453) (lf 6376005711) (lf 1941613) (lf 3424597))) (node (node (node (lf 810733705035423890) (lf 125356405981236) (lf 810733705035423890) (lf 810733705035423890)) (lf 7010591510958326464662) (lf 104576584816600607743361050) (lf 9445818464106941382832)) (node (node (lf 14832345243) (lf 138553901154406) (lf 14832345243) (lf 14832345243)) (lf 851282596235411612) (lf 123710025195679) (lf 141304358887647)) (node (lf 6912598055) (lf 127007486173379) (lf 13208364209916567142438) (lf 3277083)) (node (lf 16040468655) (lf 16040845519) (lf 16980484301) (lf 3375461))))) (node (node (node (node (node (lf 548883) (lf 3359079) (lf 548883) (lf 548883)) (lf 16040452263) (lf 1513262256791076940) (lf 139104396091597)) (node (node (lf 3691192343) (lf 139650057355316) (lf 3691192343) (lf 3691192343)) (lf 9076653868811560468630) (lf 121510733439179) (lf 811059)) (node (node (lf 14832345237) (lf 138555109113976) (lf 14832345237) (lf 14832345237)) (lf 1564735) (lf 1144037465621479630) (lf 140204310257855)) (node (lf 100617059360931) (lf 15638077637) (lf 128108608413863) (lf 3309863))) (node (node (node (lf 1679533) (lf 3539315) (lf 1679533) (lf 1679533)) (lf 3959840803) (lf 6107586579) (lf 16175194319)) (node (node (lf 84122774184073) (lf 125356808634426) (lf 84122774184073) (lf 84122774184073)) (lf 136351858475188) (lf 53332555816989) (lf 1144050661371723958)) (node (lf 14966579355) (lf 140200551833759) (lf 9445746397716005126304) (lf 141303956250849)) (node (lf 10920940896786177097736) (lf 14698520779) (lf 8121032805) (lf 3424565))) (node (node (node (lf 10134659219) (lf 3539325) (lf 10134659219) (lf 10134659219)) (lf 11363464594523139899412) (lf 121510330671253) (lf 62129856946281)) (node (node (lf 10404368998033204142098) (lf 123159530176596) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 103916399583387) (lf 139103053766869) (lf 8523833403)) (node (lf 11476967587) (lf 13624729795) (lf 15504007331) (lf 3482023)) (node (lf 7315234859) (lf 13758980293) (lf 15906660523) (lf 3350935))) (node (node (node (lf 46732801187861) (lf 126454038577176) (lf 46732801187861) (lf 46732801187861)) (lf 11437233557518980268054) (lf 991329) (lf 132507192074417)) (node (node (lf 1946378261) (lf 131956428636256) (lf 1946378261) (lf 1946378261)) (lf 68723570810925) (lf 6510338139) (lf 1153060608667254972)) (node (lf 125905692565667) (lf 15369609413) (lf 1062977070778040484) (lf 3293455)) (node (lf 8707709976289488486564) (lf 7449862223) (lf 68727060930605) (lf 3359067)))) (node (node (node (node (lf 1597587) (lf 3309933) (lf 1597587) (lf 1597587)) (lf 7583703085) (lf 15101206733) (lf 9298240007367613317292)) (node (node (lf 87421443301523) (lf 119858981978166) (lf 87421443301523) (lf 87421443301523)) (lf 66524279136309) (lf 122610245066907) (lf 2023635)) (node (lf 2080595991) (lf 69823216705583) (lf 1144036915530023070) (lf 1153061708849987774)) (node (lf 100067236438178) (lf 127557309087940) (lf 9076870068535266394278) (lf 3457321))) (node (node (node (lf 647215) (lf 3424633) (lf 647215) (lf 647215)) (lf 12148170915) (lf 14698569923) (lf 132507192058031)) (node (node (lf 101715631349909) (lf 138550948364346) (lf 101715631349909) (lf 101715631349909)) (lf 34638710399003) (lf 68725987057749) (lf 141303956299961)) (node (lf 8191210140627843104918) (lf 1144019321196232862) (lf 6913040483) (lf 1157564758855909600)) (node (lf 1342097980676988962) (lf 14698504387) (lf 15638257893) (lf 3408183))) (node (node (node (lf 10403111059) (lf 3441023) (lf 10403111059) (lf 10403111059)) (lf 103916265447589) (lf 117112082825364) (lf 62129722499121)) (node (node (lf 102814874558611) (lf 136353669906516) (lf 102814874558611) (lf 102814874558611)) (lf 102816351084699) (lf 123709890928845) (lf 1711436586065690716)) (node (lf 12013854883) (lf 15235375299) (lf 13134568226422340206660) (lf 3211529)) (node (lf 7315234853) (lf 14832771277) (lf 16040681643) (lf 3342661))) (node (node (node (lf 99516339626131) (lf 139648178307096) (lf 99516339626131) (lf 99516339626131)) (lf 105015777091735) (lf 1549304248956256280) (lf 141303419347121)) (node (node (lf 4093878293) (lf 126459138850916) (lf 4093878293) (lf 4093878293)) (lf 103916399665325) (lf 8523604059) (lf 1720444884832075838)) (node (lf 125355869642914) (lf 1630279) (lf 1892455) (lf 3227925)) (node (lf 4228243499) (lf 14966989007) (lf 16175177957) (lf 3277149)))) (node (node (node (node (lf 17716936713) (lf 3408241) (lf 17716936713) (lf 17716936713)) (lf 131953275027628) (lf 1080987069898670284) (lf 62129856897071)) (node (node (lf 86871620378770) (lf 131953610063926) (lf 86871620378770) (lf 86871620378770)) (lf 8120639541) (lf 999920078253867162) (lf 1728691)) (node (lf 6375596055) (lf 11732412989545260630046) (lf 12986944728738600452128) (lf 141304359002353)) (node (lf 3288653861) (lf 127557309071496) (lf 62129454243941) (lf 3260715))) (node (node (node (lf 1695919) (lf 3187075) (lf 1695919) (lf 1695919)) (lf 12282388627) (lf 51132995624981) (lf 16040911055)) (node (node (lf 828746454143238280) (lf 1835104) (lf 828746454143238280) (lf 828746454143238280)) (lf 94905178124558541550665754) (lf 68725718556701) (lf 1153058410315186360)) (node (lf 123705863938201) (lf 6644342851) (lf 6913024035) (lf 3195139)) (node (lf 11611234467) (lf 6241755211) (lf 136905372803301) (lf 3391803))) (node (node (node (lf 14161240211) (lf 98966247473176) (lf 14161240211) (lf 14161240211)) (lf 846777897163571364) (lf 778311) (lf 13577312605488242360368)) (node (node (lf 120407194820755) (lf 125358956118106) (lf 120407194820755) (lf 120407194820755)) (lf 846779546229620890) (lf 139103322218653) (lf 1711436585126035516)) (node (lf 8338730055520019054755) (lf 55531042086981) (lf 130307766132963) (lf 3244301)) (node (lf 12684992683) (lf 15906611405) (lf 130857723052202) (lf 3178833))) (node (node (node (lf 117108525703317) (lf 116560312827956) (lf 117108525703317) (lf 117108525703317)) (lf 105015642742935) (lf 104576584825608357357961290) (lf 9445818464107210014896)) (node (node (lf 10805813403) (lf 139653278580836) (lf 10805813403) (lf 10805813403)) (lf 139100906021021) (lf 8523603999) (lf 141304358953199)) (node (lf 3691307043) (lf 13893165251) (lf 13208364209916567371846) (lf 3162395)) (node (lf 7449600047) (lf 16040714443) (lf 16980484325) (lf 3162467)))) (node (node (node (node (lf 630829) (lf 3359091) (lf 630829) (lf 630829)) (lf 3959857203) (lf 5704933443) (lf 69826438291503)) (node (node (lf 1253401) (lf 1523770) (lf 1253401) (lf 1253401)) (lf 136901614297269) (lf 1810525) (lf 16712130743)) (node (lf 12819112095) (lf 140200551866551) (lf 141302345375905) (lf 141304358904033)) (node (lf 7046897701) (lf 1486230763086635074) (lf 7584161895) (lf 3309873))) (node (node (node (lf 1812111379) (lf 3416479) (lf 1812111379) (lf 1812111379)) (lf 33538661834789) (lf 12544200348022960848916) (lf 140203773452495)) (node (node (lf 50031738724379) (lf 2031736) (lf 50031738724379) (lf 50031738724379)) (lf 105016045559979) (lf 123709890977997) (lf 8523849851)) (node (lf 1335331) (lf 13356277955) (lf 15369789635) (lf 3326211)) (node (lf 12550791339) (lf 6241755205) (lf 1117024664621465828) (lf 3178813))) (node (node (node (lf 29139004465171) (lf 116558433779736) (lf 29139004465171) (lf 29139004465171)) (lf 846777897163456660) (lf 1540282755110715414) (lf 132507192107217)) (node (node (lf 981871590655615122) (lf 138553095848026) (lf 981871590655615122) (lf 981871590655615122)) (lf 33539064504349) (lf 9298167940976811278492) (lf 140754468831452)) (node (lf 3557138469) (lf 117111747289283) (lf 130307766132901) (lf 3162383)) (node (lf 15906250925) (lf 7449747535) (lf 68727060930661) (lf 3359063))) (node (node (node (lf 954848893111279762) (lf 126455917625396) (lf 954848893111279762) (lf 954848893111279762)) (lf 9076653869361651925158) (lf 104576584825607806998102042) (lf 9445818463007429755056)) (node (node (lf 10805813397) (lf 139653412798566) (lf 10805813397) (lf 10805813397)) (lf 1135011022429913260) (lf 140202833862863) (lf 141304358887615)) (node (lf 6912663591) (lf 126457663250626) (lf 135805726957799) (lf 3490077)) (node (lf 11745452199) (lf 8781650092566125297862) (lf 16980484269) (lf 3391845))))) (node (node (node (node (node (lf 548899) (lf 3408231) (lf 548899) (lf 548899)) (lf 16040583343) (lf 15101206735) (lf 139104396091565)) (node (node (lf 3691175955) (lf 102266795671606) (lf 3691175955) (lf 3691175955)) (lf 1515577) (lf 121510733439131) (lf 679987)) (node (node (lf 14832607389) (lf 139654620758136) (lf 14832607389) (lf 14832607389)) (lf 34638576148527) (lf 1008928926708908190) (lf 140203773386943)) (node (lf 127005338427555) (lf 14027366537) (lf 135805726941351) (lf 3375401))) (node (node (node (lf 13691617436) (lf 3252619) (lf 13691617436) (lf 13691617436)) (lf 92484965266054652776169490) (lf 14698586323) (lf 16175194287)) (node (node (lf 101715094462613) (lf 126456320278586) (lf 101715094462613) (lf 101715094462613)) (lf 136351858475160) (lf 68725718605909) (lf 2039929)) (node (lf 12819095703) (lf 860289795624386718) (lf 1153045214564843680) (lf 1157564759124410608)) (node (lf 10920940896786848202760) (lf 120410416439491) (lf 8121098345) (lf 3473717))) (node (node (node (lf 10403094675) (lf 3359103) (lf 10403094675) (lf 10403094675)) (lf 11363464596172608667668) (lf 120960574963908) (lf 62129856946257)) (node (node (lf 87421711769747) (lf 125358553464916) (lf 87421711769747) (lf 87421711769747)) (lf 105015911276715) (lf 121510733455517) (lf 8255135803)) (node (lf 12013838499) (lf 14161600707) (lf 1859779) (lf 3547567)) (node (lf 4094042157) (lf 14832738507) (lf 15906463915) (lf 3547567))) (node (node (node (lf 10182981046451145187346) (lf 131951596797976) (lf 10182981046451145187346) (lf 10182981046451145187346)) (lf 11437260579666835849238) (lf 794649) (lf 141303419363537)) (node (node (lf 4093878299) (lf 136354475212896) (lf 4093878299) (lf 4093878299)) (lf 68723570810909) (lf 69825498701915) (lf 2089087)) (node (lf 125906229436579) (lf 15369674949) (lf 1044961022799544484) (lf 3326223)) (node (lf 1433647) (lf 100949364644900102929465414) (lf 68726792429645) (lf 3391835)))) (node (node (node (node (lf 1597603) (lf 3285391) (lf 1597603) (lf 1597603)) (lf 1369155862660497452) (lf 16174948557) (lf 1957999)) (node (node (lf 100615582834835) (lf 123157516910646) (lf 100615582834835) (lf 100615582834835)) (lf 3825655833) (lf 122610245001371) (lf 2023603)) (node (lf 4228112411) (lf 69823216705567) (lf 1843297) (lf 1153061708313116862)) (node (lf 126455515504802) (lf 114362498449544) (lf 9076843046387410583718) (lf 3522857))) (node (node (node (lf 148439304618014) (lf 3449251) (lf 148439304618014) (lf 148439304618014)) (lf 12148170899) (lf 14698569875) (lf 140203907735759)) (node (node (lf 101715094446217) (lf 139650460008506) (lf 101715094446217) (lf 101715094446217)) (lf 33539064487963) (lf 68725987057741) (lf 136905775456441)) (node (lf 1297054836638056472) (lf 1144019320927797406) (lf 6778806339) (lf 1157563659344281824)) (node (lf 102816082665643) (lf 981897982156300482) (lf 136905372803303) (lf 3424567))) (node (node (node (lf 12013723795) (lf 3473791) (lf 12013723795) (lf 12013723795)) (lf 103916265447573) (lf 990909030104334484) (lf 13577312605488510992464)) (node (node (lf 120407060603027) (lf 138552693194836) (lf 120407060603027) (lf 120407060603027)) (lf 855787295844221098) (lf 139103322218709) (lf 1711436586065690684)) (node (lf 15235080355) (lf 8338874188302428700867) (lf 13134568226422340206628) (lf 3227913)) (node (lf 7315365933) (lf 15906513101) (lf 15235375275) (lf 3227975))) (node (node (node (lf 117108525670547) (lf 100067638165556) (lf 117108525670547) (lf 117108525670547)) (lf 135802505339063) (lf 1794139) (lf 141303419314385)) (node (node (lf 6241361941) (lf 131956697071716) (lf 6241361941) (lf 6241361941)) (lf 103916399665309) (lf 69825364451407) (lf 1720444884831944766)) (node (lf 125356406513826) (lf 6912794691) (lf 61029942616163) (lf 3277077)) (node (lf 7449468971) (lf 16040730831) (lf 16980517101) (lf 3318163)))) (node (node (node (node (lf 1245321) (lf 3441009) (lf 1245321) (lf 1245321)) (lf 16107577518) (lf 1728595) (lf 69826572574799)) (node (node (lf 100065759912082) (lf 136351656640566) (lf 100065759912082) (lf 100065759912082)) (lf 66524279119897) (lf 999920078253801626) (lf 135255098540210)) (node (lf 6375858207) (lf 11732696719070832476190) (lf 141302345490653) (lf 141304359002337)) (node (lf 3825524773) (lf 1663051) (lf 66527500755045) (lf 3309867))) (node (node (node (lf 13825851550) (lf 3219847) (lf 13825851550) (lf 13825851550)) (lf 12550824099) (lf 46734814781461) (lf 16040911023)) (node (node (lf 828750302635278472) (lf 1867876) (lf 828750302635278472) (lf 828750302635278472)) (lf 94905178115550791936065562) (lf 105180088500219139439820828) (lf 140754200477880)) (node (lf 88521290514584) (lf 5033746499) (lf 13060754226330580041762) (lf 3219847)) (node (lf 12550774955) (lf 7315497035) (lf 16175145189) (lf 3440955))) (node (node (node (lf 7748434236364146507923) (lf 100065759117336) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 846777897163571348) (lf 581655) (lf 13577312604388730732592)) (node (node (lf 120409073901723) (lf 126458467762266) (lf 120409073901723) (lf 120409073901723)) (lf 855786745484361882) (lf 139103053717709) (lf 141304224653533)) (node (lf 1351717) (lf 1459212463857246274) (lf 128108474425541) (lf 3260685)) (node (lf 15906218155) (lf 8707854109071898132676) (lf 129757540335786) (lf 3211601))) (node (node (node (lf 117110136316053) (lf 119858847760436) (lf 117110136316053) (lf 117110136316053)) (lf 135802505322663) (lf 104576584825608357357961242) (lf 8892402629997261095088)) (node (node (lf 10537361557) (lf 131956831289446) (lf 10537361557) (lf 10537361557)) (lf 139100905971885) (lf 123710025195727) (lf 141304358953183)) (node (lf 6912532515) (lf 15503777987) (lf 13208364209916567371814) (lf 3195163)) (node (lf 11879702699) (lf 14966972615) (lf 15906676941) (lf 3195235)))) (node (node (node (node (lf 147339658756124) (lf 3391859) (lf 147339658756124) (lf 147339658756124)) (lf 3557187619) (lf 5704933395) (lf 13503521126143398363182)) (node (node (lf 1677893641) (lf 116560715481146) (lf 1677893641) (lf 1677893641)) (lf 136901614297241) (lf 53332555817045) (lf 17114783975)) (node (lf 14966595743) (lf 140200551866543) (lf 1153045214564942032) (lf 141304224751857)) (node (lf 7046897713) (lf 113813212455107) (lf 8121032807) (lf 3227955))) (node (node (node (lf 5570207763) (lf 3441021) (lf 5570207763) (lf 5570207763)) (lf 11363464596172608782372) (lf 121510330785989) (lf 140203773452463)) (node (node (lf 50031738740763) (lf 2064508) (lf 50031738740763) (lf 50031738740763)) (lf 105016045559963) (lf 139103322218715) (lf 8389615707)) (node (lf 2886000675) (lf 13624713411) (lf 15369789603) (lf 3350935)) (node (lf 12550758563) (lf 7315497029) (lf 16040960203) (lf 3277117))) (node (node (node (lf 46732801122323) (lf 119856968712216) (lf 46732801122323) (lf 46732801122323)) (lf 1499191) (lf 794709) (lf 132507192107185)) (node (node (lf 981886983818403986) (lf 139652607492186) (lf 981886983818403986) (lf 981886983818403986)) (lf 68723570860085) (lf 9298154428528259072156) (lf 140754468831420)) (node (lf 6778363941) (lf 125907840311491) (lf 128108474179749) (lf 3211535)) (node (lf 12684992677) (lf 7449731147) (lf 62129722662989) (lf 3424599))) (node (node (node (lf 954862087250813074) (lf 131953475846196) (lf 954862087250813074) (lf 954862087250813074)) (lf 9076653869361651925142) (lf 122610379350227) (lf 1007715)) (node (node (lf 12684894365) (lf 136355548954736) (lf 12684894365) (lf 12684894365)) (lf 1135011022429913244) (lf 140202833862815) (lf 141304358756543)) (node (lf 56628540137507) (lf 14027382981) (lf 131407277777095) (lf 3178785)) (node (lf 12819226795) (lf 1712209) (lf 139104396091621) (lf 3424613))))) (node (node (node (node (node (lf 141841429446674) (lf 3424615) (lf 141841429446674) (lf 141841429446674)) (lf 8781505959783715651750) (lf 16174948559) (lf 139104127590605)) (node (node (lf 3691241495) (lf 1490998) (lf 3691241495) (lf 3691241495)) (lf 3825655861) (lf 121510733373595) (lf 1666398938913718322)) (node (node (lf 8117414157133615939732) (lf 139654889193596) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 34638576148511) (lf 1144037465621479582) (lf 1153061708850118878)) (node (lf 127005875298467) (lf 15637979273) (lf 131407143297191) (lf 3408169))) (node (node (node (lf 385055) (lf 3375481) (lf 385055) (lf 385055)) (lf 12282405043) (lf 14295916739) (lf 140203907735783)) (node (node (lf 101715631349911) (lf 131953878499386) (lf 101715631349911) (lf 101715631349911)) (lf 136351858458776) (lf 68725718605901) (lf 206716307046456)) (node (lf 14966579351) (lf 1144019321196298414) (lf 1153045214430625952) (lf 1157564759124410592)) (node (lf 10920940896786848186376) (lf 13893198019) (lf 132506789404901) (lf 3522869))) (node (node (node (lf 12013707411) (lf 3383707) (lf 12013707411) (lf 12013707411)) (lf 101716973740181) (lf 990909030104334484) (lf 62129856946225)) (node (node (lf 102815008792731) (lf 126458065109076) (lf 102815008792731) (lf 102815008792731)) (lf 105015911276699) (lf 139103053766861) (lf 2072701)) (node (lf 15235063971) (lf 15235342531) (lf 1859747) (lf 3383707)) (node (lf 7315267629) (lf 15906480331) (lf 16040878283) (lf 3195205))) (node (node (node (lf 99516071190675) (lf 136349643374616) (lf 99516071190675) (lf 99516071190675)) (lf 11437260579116744491030) (lf 991257) (lf 141303419347177)) (node (node (lf 6241361947) (lf 138553498501216) (lf 6241361947) (lf 6241361947)) (lf 11658617006051033448476) (lf 8523620447) (lf 69826438225983)) (node (lf 125906229502117) (lf 125908377247941) (lf 1062975421309026468) (lf 3178773)) (node (lf 4228259887) (lf 14027448523) (lf 68726792429613) (lf 3440987)))) (node (node (node (node (lf 13020446866) (lf 3309935) (lf 13020446866) (lf 13020446866)) (lf 132503030849709) (lf 132506252353741) (lf 69826572574823)) (node (node (lf 100615985504407) (lf 125356540198966) (lf 100615985504407) (lf 100615985504407)) (lf 8120639543) (lf 120410684874907) (lf 1859795)) (node (lf 6375596059) (lf 69823216672815) (lf 6510338141) (lf 1148553160883421374)) (node (lf 126456052375714) (lf 127556637982856) (lf 9076870067985174806694) (lf 3162411))) (node (node (node (lf 1433759) (lf 3473785) (lf 1433759) (lf 1433759)) (lf 12550856883) (lf 981901281160872082) (lf 140203907735727)) (node (node (lf 101715631349897) (lf 1736788) (lf 101715631349897) (lf 101715631349897)) (lf 34638576115739) (lf 68725987057693) (lf 141303956185273)) (node (lf 123705863954589) (lf 1597507) (lf 6778806307) (lf 3162371)) (node (lf 11745468587) (lf 1679437) (lf 16175145191) (lf 3522871))) (node (node (node (lf 14161207443) (lf 3506559) (lf 14161207443) (lf 14161207443)) (lf 101716973625493) (lf 120960574849172) (lf 13577312605488510992432)) (node (node (lf 120409073885339) (lf 139652204838996) (lf 120409073885339) (lf 120409073885339)) (lf 855787295844221082) (lf 123709890928797) (lf 1711436586065559612)) (node (lf 12013887651) (lf 1613893) (lf 13134550210374361710628) (lf 3178765)) (node (lf 11879686315) (lf 14832738501) (lf 130857723248842) (lf 3195211))) (node (node (node (lf 117110136283283) (lf 102266661453876) (lf 117110136283283) (lf 117110136283283)) (lf 135802102669479) (lf 52233044189211) (lf 141303419314353)) (node (node (lf 6241624093) (lf 136354743648356) (lf 6241624093) (lf 6241624093)) (lf 139100906021045) (lf 69825364451359) (lf 1720444884026638398)) (node (lf 125356406571173) (lf 6912860231) (lf 61029808365607) (lf 3211543)) (node (lf 4228243495) (lf 13893198023) (lf 16175177933) (lf 3490145)))) (node (node (node (node (lf 368669) (lf 3457393) (lf 368669) (lf 368669)) (lf 1466419) (lf 696403) (lf 69826572574767)) (node (node (lf 100066162573463) (lf 138550679928886) (lf 100066162573463) (lf 100066162573463)) (lf 8120639513) (lf 990912328639266970) (lf 17114800375)) (node (lf 10805829787) (lf 105015911309487) (lf 141302345490593) (lf 141304358969585)) (node (lf 3825606693) (lf 50032947060803) (lf 7047274597) (lf 3178801))) (node (node (node (lf 1204243) (lf 3375485) (lf 1204243) (lf 1204243)) (lf 12550824083) (lf 6241820693) (lf 17114718415)) (node (node (lf 828750302635262088) (lf 1884262) (lf 828750302635262088) (lf 828750302635262088)) (lf 94905178124557991190806554) (lf 105181121531399715324264476) (lf 136905708339384)) (node (lf 123156108132508) (lf 6644359235) (lf 15504023779) (lf 3227907)) (node (lf 102816082649251) (lf 5436448837) (lf 16712016101) (lf 3506491))) (node (node (node (lf 1220629) (lf 102264782405656) (lf 1220629) (lf 1220629)) (lf 828761849185206420) (lf 5570617367) (lf 132507192107241)) (node (node (lf 120409073868947) (lf 131956025983066) (lf 120409073868947) (lf 120409073868947)) (lf 1548349) (lf 139103053717661) (lf 141304224653501)) (node (lf 3557072931) (lf 14295802051) (lf 128108474425509) (lf 3293453)) (node (lf 11879686309) (lf 5436465223) (lf 130857051963562) (lf 3342673))) (node (node (node (lf 117110136348821) (lf 123157382692916) (lf 117110136348821) (lf 117110136348821)) (lf 135802505322647) (lf 104576584825608357357895706) (lf 9445818464107209818288)) (node (node (lf 12684861595) (lf 136354877866086) (lf 12684861595) (lf 12684861595)) (lf 139100905971869) (lf 140202833862875) (lf 141304358953151)) (node (lf 3691372583) (lf 15503843527) (lf 13208337187768711561254) (lf 3244315)) (node (lf 12819243183) (lf 16040714439) (lf 15906676909) (lf 3309923)))) (node (node (node (node (lf 1417373) (lf 3424627) (lf 1417373) (lf 1417373)) (lf 3557187603) (lf 745555) (lf 16175194343)) (node (node (lf 3825410069) (lf 119859250413626) (lf 3825410069) (lf 3825410069)) (lf 136901614280857) (lf 53332555817037) (lf 17114783927)) (node (lf 10671579287) (lf 140200551866527) (lf 1013431976714698912) (lf 141304224751841)) (node (lf 10920724719606016802824) (lf 13893214411) (lf 66528037642341) (lf 3375413))) (node (node (node (lf 1812127763) (lf 3473789) (lf 1812127763) (lf 1812127763)) (lf 11363464596172608782356) (lf 121510330785941) (lf 9372026984762097385646)) (node (node (lf 50031738707987) (lf 2080894) (lf 50031738707987) (lf 50031738707987)) (lf 103916399648939) (lf 123709890977949) (lf 8389615675)) (node (lf 6644129827) (lf 14161584323) (lf 1892579) (lf 3416479)) (node (lf 837765199746654370) (lf 7315628109) (lf 16040960171) (lf 3309885))) (node (node (node (lf 29139004497941) (lf 123155503644696) (lf 29139004497941) (lf 29139004497941)) (lf 11437260579666835947558) (lf 991317) (lf 141303419363561)) (node (node (lf 1286173) (lf 125359358771296) (lf 1286173) (lf 1286173)) (lf 68723570860077) (lf 9298167940976408625308) (lf 140754468700348)) (node (lf 6778429477) (lf 125908377182403) (lf 130307497435301) (lf 3244303)) (node (lf 15906218149) (lf 6375989319) (lf 62129722662957) (lf 3227993))) (node (node (node (lf 954862087519248530) (lf 136351522422836) (lf 954862087519248530) (lf 954862087519248530)) (lf 9076626847213796245654) (lf 122610379350219) (lf 1007667)) (node (node (lf 14832378013) (lf 138554572243056) (lf 14832378013) (lf 14832378013)) (lf 1135011022429847708) (lf 140202699612367) (lf 140204310388959)) (node (lf 56628540203047) (lf 15637995717) (lf 131407277777063) (lf 3211559)) (node (lf 16040452267) (lf 62128917192783) (lf 132507057823949) (lf 3457381))))))
set_option maxRecDepth 524288 in
private def p2471306 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x260c01243298a6e0c9e1bb858c85030ca4017832684f30a04346827895731e4c11e4ab789ae13540124ab589a2134c0124ab38042008c17c4ab182520caa557c25704a6040403d481d903a1a1a317c62f063a1c22556c21b043222124dac15f136a29823adc8330eb526d64da823c942f15cc50b854a955712f44854771805a02243b0880d0ee12aa610d823c953b1c4454e49bf8d2e26fa553c6bb14752a962ec8aa38d761b2a550c5930a952a7e1278564953b1a5c38347d9905a1f623fec82d0ff92a6e2e68498953314ac2cb8a5e93ef1aec2ed89f714ea1b2a3d7c7c50f5d2a5e2e682d480a3014406c4a95844e1a52549c60d0ba12a460af8240936326c43744a8f8d36278a4f5c69913d52a3634c85b10d612a2e34c8a898b621ada543c22914252a161178a12950716a42c54a81909a194c40bc819102d29fe2da89fa885f0024006842e8ebf1d7c0164a7d8d3a18c438347ef8fe21fba53dc693075624ec165849894f306f416a4a778d7e0b7436746ff8dfe173a49bc31b0e111df600389370ef91cc648e85db0e6129d6401883694e718fc2e74a7184520b3a537c075016d29b650d86ce94d71b2c50d86e894d31cc43534a6786061c224a4c05712912996037825894c70a8c03a82a494c3057c4cb4a5f82be153a52ec5c905a9296e0c9864e94b317642a5497d92fa00b252bc17b0ae91cfe0bd86870aea1cfc40e4a5584be294e42587ad905a1eb2528c84b100f20b44034a4f8a7e173a526c6310e1127a634d89e894970d2c1d64a4985ae08f2523c42d01b129164bf854c9487061c2c74a41897a1b7a51fc7130db928f638986da9477139c374492392461ff24b1c49b089924f62ec86e08e6720d439947358e6a0d444b14925927a00b2415c05f047d1d3e3a7801c8e632494415472f8e621cba51cc061047d203e016861d0ec61fb440742fd867a0f0c1b442fb85fa007c17d4845884a124a3a3c6bb0d9e20dc3a38845125928de1e683c90ac118ae3158a35830a162a519c983075928c61e78368945f14dc2b2495989922562516c3770b1128ae03984cf089d28a630f85888f4f20bc35347458f4e1d143534a278cf607e43384a2583be0092511c365089d28860ee8024943f0a7c35a4a1d8d96286e4d78836943318844c347dd905a1f723edc8470fb5285e40187f8862700b418987c18ec220343e04a158bda1b6a509c5390d2928462f5856287b70f641ed4765888609623a2c74510611cf6016873d0ec9283e16e82b2941b1a442e84a0b81ae1262504c2190481281e14d86b6940b0bbc3704a0381ae0b52500c5ff00491e363a2878c93ff18643744789905a1e224fec9f90d9d27ee1b2856093cb180c4f249f992461e8a4fbc60f0a5615ca4fac52b0aed27ce295860f0b2615d24f8c22f06360b3a4f7c4e70dd927b6100803493d716b435849e985361ad21edc3db0dd1279e3dd82e88f4320ec3d047fb90761fea4f2c605004926ce48f860f1365278e2dc86b093c3132c4efc36108891d063a0882a8ee720cc3b949dd82520cb24edc6ed07c61baa3bac8350ee927662ed8593132d275e1d5849693ab185437449d385de0b3a4e8c4fb0c6e1c1a4e7c82f101215d24e6c36700491e2e34d8227053609f23a1c7430f15272e1d4849893930d6c22249c78c1200924e2c79f0e8e211437446278c4e1c224e1c6cf138320a441cc83b107126fe38b86b08e7f1cfc40249bb884a26ea4dec3ab093126ee25c849293731d143d349b7905220ec3d08240936b1ffc3d249b38dd626c641389af908e21124d6c803104d1ce639c80c293571cc43c781aa8f0320943c049a98c3e162a4d3c2b10f631d1c3d849a58b6a0d941c949a38b521ac24d0c5f30db925f63af87cd904a1f323aec02d0eba1cd43c881aa8f2725f43d047398ef21ce43c981aa933f089c34d829b04fd267639186b09337086c16e823c9007211c4014999879e00924cbc52b0a99265608284db078a0f4c2ea4983878a260a4c9c5650ac60f44300802493230fdc4c4498f8c7a0fdc01a498d837a175a4c5c6990d2926261028034930f1a5c38b8706930b0f1c24b47859006211c3c24983878e1b6a160c6930582124a4c0c53d0d2925fe3fd897d907620a2404c819101125ee0aa856692f3013434a4977820a0b3a4bac2cf0252124a4b9c0d709251ffe3a187fe92e3020c130496f82f6097a4b6c50112d713fc01a49698d3a259e29f869492cb1a242e749638e66001a4b0c1690acd257e24b895d885a256e215800e92b3131c012495785e624c24aac2f312a70bc40124951846a253e11b800e929b17442eb81e112970f1c0124949869e112a4a3c0cf1261251634b87110e15250e1d18024928318e449fc637006924f63ae8751803a1cd43a8472f8e5e001a49dc5450756175249cc007003a1cbc419874e926f20cc397493584be24ce41387a9908e1ea2498c5fb0bf20092497c3a909fe1242496c3090dd524ae1d2834c9253001c0168733106a1d72493c75d0059249636589238e8220f2490c341067a173a48fc5990d4d24762cf86a692370d7c225491980ea112a48bc28f110d24561b2844492270a141298911910e0a2c438490f921e23bc47b859311f9243e48788eb0b3223b2487c5950b3e23d2486c46311bd242e485845f08c6230a485c8cb08ba2392484c0f50049) (ReplayFast.packedGroup 6 0x4b42894bcd852622ea5e5c2a917951d160af85a30e8a2aa25e5c4c30dbe1b6c0f0842505f22f260808448978f057c2a84bc590961e8c5e0c23f00ae11225cdcb391782241c27384651702225c5468b9b11f12f0e55e88ce97832f044574abb8dbe1b6c55d849297830aa455ec4c30dbe1b6c0f08425157a2efc08080251306125c0228b36977f10942618448977b0a4c5d1c21b174510d634084350a9d2eee307892c9773106c20e872e976f1ac45c08bb3176b2e6c4434bb3916a16a445b4bb188461cda1dec15f0a5629844ff854f124e0ef43a84baf8dba1b7c26b8930975b08340d3494982be25225d5c49b08ed25263fd87a10a9e25241204ba988421f924d8c9b10d4d2e9e2b28561174b077c0b44ba385b2056c11e4b778be62ddc5d0cab70db52e662118421017a24a25bbc6090a721b740ee81d30ace17442ea835f07e628ca59ccb3916ee2e644668b9f88ba239a5cccb9912152e76474845d119d2e662db8b958a7217cc36d86dd0ac20f3c08284d896ef2ce45ae8b77170a2e6444089070b6e2a345ca88f9112e2e6e59a8309050e05ec529ca5316b52e661b285b70d621a2434585650ac22afc3038a24972f05ec45b4b958d361ac23bbc0c300ca1dac3bb4b93861209825c8c5370b521a642c44b8f920a118c4744b8d8a6e158259cc8b516722e125c5c8e71713118c4814b87861a0c2c4924b8591662da623188ba96732d74458841f170a21dc2328853151a21ec295897d11062ddc4368b3904422da25c2c41f1166119445f821b16ee2e0459c884b0f3a14ac5c1ca8d116d2ce65bb8b3897031a6c35a829d10b125f634d829d0d690dc618586e907c225f41b84b7f84361f925bec6970e152dee450845d11392d9e5b380c096f3117443b4b778d861b1446e4b7596da22ba5b9c53306e12dc6185877096df08c40c64b6d88ba22ca5b5cb3516d31f944244b658a5a2d925b3c775124d2d96297892896c70a4c4384b618d861b0444f4b5f8d862cf25aecb5d09ce13ac4684b5d91d2138c46e4b5b8442097a5acc1af0ba5239647284a111b12d5e1f583f5072110060de8ac687ff10041ff892496ab0a3c14b885496a71a2c221833d092d2d461b38566969f07fc1018152969b06142c74b4b837a2bd42e84b4995ea173a5a3c03307e22d162eb87f1037d2d0e2d785889683049c04b4b3f87ea0dea59ecb3911352cee184888696732cd44434b378246036259ac3090dd92cce1fc863f166300bc28445078a8e08ac34a45038a0e00c42814b2f8cbe199c2e74b2d8d7e1aec4564b2b884e151434a4b29824e024a593c361071920b658b882c964b15042c44b238b4216944774b2184aa096c115816a963f109429c835f075611342e787f1092e17d44844b1d915221fc41188ee9637237c25088d29633223c40e886c962f118c233885e962b2afc26d844496270d7c0074abf8896040c22249b5845a10a434a481b8982206a423c6bd0d7e227a41dc1cf0ba120d619e835b10412066004822d103120ce35f8a770d96176c43c482d91ca1194433482590ee118c43f482385ba1afc2ed881d13f21b3222bc52b02f61f942bb845704c520862e787f10c151fb60a187ec903f1694353481d82be266a40dc47f098a1fc4012481980de203612b825503ba05aa3fbc15f04791fd61d5834c8fe716dc35b47f18b9e07542eb47ed83a205a23f4c59713691f0e3508abe803b1f0c00e40078f86001a016c7ed00591f863f687e08eab20343aa473b901a1cea112c82504491cde41287368fbf20943ef476b904a1daa3a6c8250e9914d641a85348f9f20d43e74791906a1e423b4c8350ed11d8641987608f1f20cc3c7479d905a1e723f2c83b10391f8e41d87e48f6720ec3d9477b908e1dea3e2c8470fc51ee63e287b881e31fc407847d18fe21fa21f2c81907c91a1e41186868f3b207c343477b90361a1a3b1c8210d0d14d63fa85348ec31fcc29a47598fee14d21f2c7d107c908963ce822481e31dec078402d8ec600b23aac761005900763ac801c8ea71d4c00e473b8eaa0072003c73b000d1cde39b8006931b151c4c649f78b2627da18ac60f0629285e2958a1695f314e457c46278d3a189a194c5ab06512afe1188abe93a708a44e94a618b2e2982315c5430c5524b6361892c96231aec3754b0f820a137c586c02306012c2e1d4849096130ea42ea4b078752173a582c3f907d619e2581c3a90a7e18cc2e74b0187520fea57fc5c5092d1e8e41687a295fb1a5c3844afb8bea0d8c2b44af98bea173c1e1856095ef048c1674af58bde17c40124af392621b72578c1b505991d6e3ad802c95df0e7c2e74aed895e2bae17286ce95d307cc0f8825e80bf017c172823e95cf06d40f14ae581da08fa3abc01d0fda1d5a571c7410d4d2b8625088c095bf1aec36647338e66001a506ca0d05991f2641287c88f8f20d43e34add829605241664adb8a7e162a56cc6bd09421b2a56bc6990d6d1f060e882cc8c2718c4387417d82fa14cc2ba43158c22184c01687c106292b560de82cc95a70d642b04ad188ce216a567c6bb0bb61b32566c41f11812b2e32786cd102720e44094ac986c61582563c2d5059a03dc4a64a018be61742300c60114012b162a685510a5a0d52561c22106120aca560c92d110d2afe0c38282957b109426186df108a2aee24881e101ee)) (q (ReplayFast.packedGroup 6 0x8c460ac3ab001d304e5a383ab0a1230460918496825b0ffc0964c0f846230362a38694981706242c74c09830609ea603c0f5008a01e25e9c0f5089924ce2ce817b0d4e24cc5ad4bc5884a130c224884500ae03d45dbc23f05ae2e4e49886e095cb086c57241c7838e0ad25b9c5f30dc12b9616d8ae496cb055c120482b84360b6c41541f183e20ad254cc2df0d9a070c1584935861a0c2c4934041808221c2445c22117251f362ce817b126a1a9a157c83d106e1f1423a8473017e0abc1ee8b650f39010602088be8a270e5c239404195320104289828705260a443e688b305522cb43f5888b11b11f364598a9905220a1c142804104360aa42898b2d0f9a222c2508a77107a2e0435a86b9083e1a643ce88910b6e14ac447488b911625f442e47cd95320a1c14982910a260104273830b061a086c1548b2d11b2239453b883d106e1f743e289af0dd2107c3ce847308ea0f7419c80bf124e1d7c5b887330f9a2dcc22d4ae189562b8254cca9911652da629b89fa96a70d945174b1f8f661daa54cc0410552144c5968a990fd622c254cca991372210c53b8adb894222c254cc4e916d20c2410d82dd047e22c4272846500ae20745c08bb716321a2c5ff47eb8942139453b8a1b0dd913a622e88ae80830104274828705260a4444c890512fa21aa01fc10b007e030a274cb6d0082233c212821b0a260b74274883d0f4608fc40e88f300ae2ffc46744e9919e1094274890505ba29dc3f587a50ffe126c4678445069e245454688f3153223ea4d3c52b0b2e153a3f5c49b0fd51ce60868c0089d3233c10d82dd0e8a23cc39c82dd0e8a23cc27488ce8fd7086c5e0476b80760ad40f5c1eb0355010602088b282b7086c16e8a770d9a0efc0ad84b501ce03b4159823f0f461ed225ac4b50e971cec3f54739907a1e8c11f805717fd13a653b81a789362452020cb6d0a26010410d82dd05522cb445781a7050a0a1c149829109ce1bb442588490f461ecc15982b1107206a405c842504360b741548b2d14ee2bb4366849b095a070c27486b51702112422286890d1a1a645a9885500ae01a442284970486003c1f881550a12054c017819089d310943a9876b122a23bc0af8243007601920d3c8af084a11b410d82dd034e13a4287c21b05ba29dc24d850f178a1bb20d3c21b05ba069a274c83d106e1e8c3d889af15522e8c11f82b305621bac3768157007607b427487388a1f143c53b41a795da20f441b87a30f622f4a0adc21b134d01061848b6d0552144c5968041050a0a443a581a70d6a2e0435c86991122056c2738837135e16e4374860f1125056e2c884e706121094185830d04360b7453b8aed093612b4224805715b61ba442587a3100e090c0ad81950ea215e41b7892695b7183c2dc8892834f01041488309034d1d2e28982a9165a2db45e680408adf1d543a5876d000201922b6c15b0485067e465842511de2b6c29c8b1f00e601a422285d1001e0d9c0d980248083067c020846505ba086c3d1823f00ae0c240d3842508962e041b28b18834f2e04444404188da1ed441e884b034e29dc3d2879f0a1e1d0c23283090dd211b402089ff0c2a2e0444989eb1121071e0ab81aa80830c2c1868755124e1de453b84ad05ba1b34576830d04361d440ad81c30bce071c15a80c300820004001877b0a6a15b42b781a0834f20f40d3419f85ba086c0cf883d0f4608fc02b881d08c6232c477842517ff0d94225474b97a2249a0cfc21b05ba29dc576849b095a067c3d1874115522e8c11f881d02ae1d5c39d80570eda2b6c2348065000600f43a5879c95b7232c3acc42508911d2e353859d0eb1067e0cf809b1059069e3da8a77095a2bb4185830d04360b745548ba31802055c3ab8bff0569067e4258aa70c1a139c53b84ad09360b743668aed06160c2418682a91216118c2128895122a23bc58e815f103a179c3d287510e861d2c3cc8927002608344ff81a7033e23dc2c881710d422b6a602caa91746055c49c4c0386be1112600c21b174608fc39d803b0ef2030a5ffc79503552ff610d883d106e1e8c3ce87b105660ac409f81ab002e056c0618bfb80ba090a5bcc21b05ba2fe44ed884b10921e8c41c87b317122e8c53b82b309622de43b9874e97f3086c16e87550eb61de45fc8a770d9a12c4259874f134f2e8c0e189a70f3d2fe610d883d106e1e8c3d88b79056527be2558a77106e26bc4f74bf780c6090a5bcc21b171208fc02e80c2967306ac15a451385522ce4289888116f22af44394bf58d32163a5f9c87d0c1e21ea39ac6df0dba18244ac422397e21dec2a782230e692fc6297852d0e652fbe29781808a27144c4594be98a722fa220dc41b083a1cca529c17b14a61baa5f6c149037d2dc61868b7097d71e1c0d0451388ba144a5f4c5f30ac52f9e3bd87f90a992f961188be38466003a0f8c1a90ba107a60f481f103412f66143829117b12f8630788b697bf22d45d985b30c1e22e25eec5b70d612f6e29c856697b32e0444349ab93561d3a0ccc64d033219425ebc5f30db52f56327864d04120ffa5e1c9311737151c0d985d09713086c16d8063047d144e59c82a90a261b0c5e189068a272ce45cd851317112f4e11f80e305652e962b2856102822e925e8c7750f2206ac15a803b01852f3e29c85f70acd169e29b85a70ac5144e5e588ae825b) (ReplayFast.packedGroup 6 0x1b0c3cf89b9135e210c41886e914ee1a9c306849b0b3a30ac47a4ae385260b743a288ed0436266c11f815500ae0d94227844b09361a3c53b8565107a16445714b818e3e133422784490a4e1a2c1c186b086a70d4c5db8b81117a1c7c27082a9176a30c627588b0985f14c43f24bb5897a148436d86df01fa078417c44af8d86249c49a84ae9707109425c844893471a644d14b8186a62edc45e871f0d860aa45da88b502be2e0c5c08b3d110e212c14387a315520b5c5f7caf309a61b7a5c1c8b9176a22d40af871f0d86086c1488b8310961e8c554824105ae01845d788ae97071c7c374860f17052ed638f86c3151a16dc358869b176a22da5e2c6990d612ef63e984028ec71ffc3b149c78d860c2c30b86ea893f181c4e3435397de22f45e68353178a22e21a9c8bb179a1b0c45c85a5103e20a441387fb0f4226bc5de86ed0dd218343078615116e127c45a874505ae0b6c5d78b8706a622ba616c4cd0dbd1d263a4801297ef086c16d8bf686a70d4c2ee8bc698570d9448a85370b5628bc5d3868b0282162a613c45f11912da6266836516d2113c303860900e600925f7cbef0e4a309c45c4bc5978a26e44188c2c978b13ac270821b11622f146154c2d903e22ea615c8bb1853117c4574c2791760a4c2d286a710521e84270821b09d6117c4588bc5115d30763a288ed09d6117c46b88c9178312e45e04bef8d862fbc376884b0e8222ec1498c1c97df2fbc425874111762d8c60ec81f11712fbe1858309061a1b0c10d86e90c1a22f445d8b631172169430786150d4e22dc49a875f105220bc24f874d0f021fec3d08743116a2ef40af874505b62e1c60e85dd002615345f781a2983b057c2ee82410a9a01645f84a818d3216b435b44af8c2e082454044ad982e12bc3a784ad0bc21b2a257c4af05c21b3a604c2311811305e16f8c118bc61b3252dc9f30bb6296c4cb4bb7976e21c2540ca810dd52ff60bd8b5a82eb14cc0ba8574893f14fc2f985ab093e17420aec7c70ea205745624bfb980e11325eac5ab16d12f0e14287f29783109448a4bb7808222fa544c4c3088927be0f381a48083010445949ab827e06aa3aac30d06161d6c3e984b109662e1c2f1820b08061942287c15f17f62fc220ec4b109662e1c21b856c838f1d5c3ca82dd0436071a20dc2dd0d861e7c4dc89af10861ba453b86cd0c2a12c425985e3170d04b629c84250892111434a806904622c4a020c12d170a1b0c020850f135627bc457402d843620dc3d882b103da0acc41e87a3005a1d5449387950ef22ff420e841b0186055c5fb4a398b6e158a4fcc9f914ed26ae16e86c704361ca44578b3b095629dc41e87a313560a4451c473993f208fa0e3c99b0e72071a287c12d0d8e2e14020872909ce143a3f5c42516b9143e16e86c30436119454487eb0dda212c42487a3107222c453b84250936143c2248285050e015c44382430d36057c35b85b311692a2659d89ab90b21a6c14e893d8b721ada405c001007615b40d5464f832e194a2f4c20b0bc6193a1b8c5910b3605dc35b41938d861bb41868b3506e22dc422d40e98c2e26aa070c80b0bd1005e00b821b01d203840e3824282ef1a6434d8890825b13a40c988bd170a0104232893d0e3a212c3d188b90f5a1b0c10d88b110b22a2459d8887050e097c5d1817309ca21243f1884b0d86107c3ce817702592a2634d829d0d6e2a242db88b7116a107c295879c927b01045c2871d1172119436182a91162216427286e9167a183c34d829d151222da415c3e90825064e45e882b084a2e14361821b00821c742618bb70dd6212c42687fd0f461eb440b88b9183a2f0c42c8449088a015c5e08887050e097c120823f03260b5c49e864e97830d3c34d829d0d6e2f04613824305ae1b842ec8559178e22d25e1c21b0522130c212844900ae090411f815f05ae2dcc45a4bb7898601045c2871d084a1b0c10d860d18222f545e1884b0f46216444382870892015c0398bb69787109426186ed09c212444228449088a0f0c19e8c0700e601a44848bc3001d2f561548bd498272cdc24b4c1180822e1438e82a9013622e45ea860f05422a2c45b4bd5982222e2415cb850082304c425884d0f46205c41588bd061a109410d82a90e3a130c59d88b9183a1a6c2248057182e15b4613824305ae0b6c37085d917a9309e142815f0fe622d22b6c21b05b215b260bc60d182d20ae0208b851826213440b884b0f4620ac45e4c2585ae08fa415c30d084a086c38e84c3167622e434d882b10b20a7422484450d6e015c5e0c23f04820b5c0af86e10ab222d2415c425098630745d1821b055220ac6088bd50bb21b8416b8bc0983b168448a88b498231a6c26184250c1a304260bc60f182e22da609c6c30552139c60984c31179304e374860d084a22f459e871d0d3622e4608c60f116e14fc60949c1982212423f7c5eb0ac11df64e08a768947159c3f685d4893f1fb42b143ff885a08cc34a417789463072096c41f109e1fbc42487e310961eb442686c30612097c130817708aa021404383ff1846127c239812d06721df2611c7510e9e249c397861507320f92610c30912e1307e6038448983b02ec23a43b388ea0ecc23d4c1b873611ea60cc7e308f5305e350853f084a130c609cc170d2a08cc1188c13001d305e350853f084a130c34a84910466))) (q (q (ReplayFast.packedGroup 6 0x100c25741a58f46055c09f824308661e720cac0290056202c06140bd850e039c3a788070d86086c28680bd096a166c3078175032904f63d1821b05ba266c0ab815501ce1b0c28687570ea21e543ea81ab004e00ac30b8209180211c43ce8529027a16440cbc4030ca504f62b188b4813b22e409e81970d8620dc4d786e90c2a086c16e883d0f461ff4185830d124e02740af85a10bb6143c2a6409d827a1b0c41b89af0dd2183c04e83090179065e3618837135e1ba430a860f013a0a441858309061a0b7405e85db107a1ff42d0815f0a9a14b43408bc70f46086c12188370f8a1ec449381970ed21f3c1578c270776306a0cbc7fd0b42057c2a6852d178e1e8c10d8243124e1f1c5f8805b0ade006c1aa413d813a0a14185830905ba1b0c10d8a770d9a305c2f085db027a12a419c87570e9e18543ca86e906e202f44258849100e1ecc0ba81ab056a065605f84710e5e14c43ce413d86121b0c16e86cd0bb6178460b8a77013a0c2c186813d09660e5c20d873b0eae1de43ca86c30c2a1ba4426881710921ecc4258807050a086c1b880bd02ea06ac15a80c300ba090c0ca81970af20f5c329413d850a1b0c10d850d096a03b40738371017a183c374884b10921e8c40387b3048605d415a813d0eb902f60bb8285017904f60ab82910d4a1b0c10d850d0c2a1ba442487b3056a06ac3ca87e108d502f65d986b6813b0c2c18682dd0d86086c04e883d106e1e8c3d887c5135e266c11f8ba30dd2055c30a89270f2206ac15a80e300761d445e88733094e2e64289409d8d860b7436685e114ee305c184830b043602f45c3873b0ea61d5c30a876d0f021e54374884b109221343c487a30f66266c11f81c702ae2c7c252873700ca10841cc879d066e14c41f281810c92192c04e81a4817b0c2c18686c304362b9407387a50f3e1d0c3d889af056a1ba430a86470c861d740ab813d0341017e1a98bb7017a017a0cfc4ef09da0b74361821b14ee305c23784a709520acc3a887b9124e21444e340e985ba1b0c10d87b1135e0acc4e389db021e2fe205ec0bd01d222ea0cdcb8717ee066c327419d86160c343ad8bbc80331dd410d8019076e10ec02e8bd1018604fc15a41938c9a067432840e985ba1b0c10d8293103e20a441388390f421ecc4d78a770d9a305c11e89c715ca17840ab8193056203a4375419395ca086c16e86c30e9e071c3c7846f167102f605e88fc81c3086c16e8437047d02f614982dd183902263ab80e080bf2edc1a98ae305ba1b0c10d850d00be0a4c148828703261bb442588490fba20e43d98a770d9a305c15882b30bb217842ed81a901ce1d443a788ef0ede1dcc3c78539011212d401f85d1082e116c2ea83f30f3a0cdc09f8761035615ac0f2863e81131f7420f80bd017e1e74044813f08b60cdc397419380be0a4c148886705ba1b0c0c9879f1372106c4d788430dd229dc3668c170c1a185424d85d90bb60ce40cf88d883270c2c02f829305220a1c16e86c3043607c446584170326212c424884d0fba20e43d9881714ee305c20e84b30962185439d87570ef21e5421b84a50486086c0cd8157032e06ac32982b507ae00fc22d4193882e1b0c10d86e90c1e1854199805d16e2107441e87dd0f3a116c19b8192883b1b0c53b8c17072d0cce49a82dd0d86086c2b6824302ae057c1cb8a77107a1f643ce843b066614d21cbc4b309622e1a0f8c05f05260a4416e86c30436143421881f111b2107c1cb884b10921e7441c87b30a5229dc3668c17094e12a42ec85db0e9e1cec477878f0eda1074121806500021daa20ec15506ca159a1cbc30b061a1b0c37486150ebe1f7c2354339894e12a45c341f185262e0c02b824302be2f04477405f85ba1b0c10d81f1047e017c19c86ed109621243a08839103e29dc21b88ca86730ce420f8397109621243a08839103e29dc25288ca872f1b0c37486151336055c5d1821b05ba08fc4118935083a207c4658b8900ba12945c3873314ee0e5c322c8370f8a11ca20ec6c30dd2185449a87910c1e0c2c186821b05ba08fc414882f10721f9453b86cd0a6a0cdc57284a70c8a2c7c611433986162e8c3618339109621243a088390f66207c53b88cb096612c40e343398d861ba430a830b061a266c0ab8ba304360b7411f8935067220a440f88cb171210745e88a770efb1ee4421433984360b7411f88390f6629dc5728bd083e30b74361821b05521e7c4dc87b1135e210c41886ed0dd229dc3668c17103e183430a85d90bc22c7429c8b8701ce07c202fc2dd0d86086c154823f00ae2e0c02f86ed109621243a088390f66207c53b86cd05620acc58e88d909362b9425385d9035202fc2388449089e30143ce868f084e0d9c29885d50ba223dc31983ac80bf086c16e823f00ae0aa402f884b10921d0441c881f14ee2c7424d8a2280bf0c2c4cd81571746086c16e823f0862208c36186e90c1e185402f877d083e24d43b487910356309c15a87b50f6e1e743e88535067211ea613c0bf017601923bec99b02ae2e8c10d82dd047e2364613881f15ca1df202fc6c30dd21854185830d1336055c5d1821b05ba08fc02f8059184e107c61988370f8a1d7c5c38737094e144a619c21b00be18545d18a77094e2e1a613c30b061a1b0c46c881f126a20a43d98bd095c723f4613829305ba1d144768ae30526) (ReplayFast.packedGroup 6 0x168c0af8a450d4d10e6094812305a110d6296852f0e5d04662c68635031502ce05b80b3023204da211c38f10560e4a20ec77b106d106e1f8849687cb18e438443d7823a04da1dec5f70bea00921dbc17b0a62098c042873687670a7c1ccc07504a90e5e2dc839286df0d141f4837a86db0db41b7892886e30bd417b802486a71b7436d82f505ee266219bc6dd0db6158c0828a20862b0bc4179831486671ebc3434315956e00941e886da85b72af426186df0db60bc417983d100490abe067849685571184435422388220e42104c33b06f507c620f879c838f20142ba41a58d1a0b3c16a81d30601067e16781d305a9067610c85930a5629840bd87f910061ea42ba826304be044418a419b822e147a0aec40302ba1f520ccc7fd0f46065e2a68683047905de26686db0dbe07840bb8025032b0f340c9c51d0a4e047409a417781fa04045c0415b85360a64416415786360b3209fc7630a9504f629f8a28825b0b8c2f386cc81d314bc10e87e4803b1aec2ed852b0b26183c07486e9025a15cc50b89f7100a201c1dd87fb107220544cb86cd0c9a03bc0e4801d07b614443eb8402825b183c35d80e908a61ba2078c29b04f503a63078593109621343fe8807102e296a070c75107be02f608a8926813b11242258105139900b63488b44805713b44ff401b8036117c45d401b80360b741818017176e2f3459d88bb115e1d1445a802d10b216d40158365013a126c2678a770c0220f42b487a302aa266a04ec365122a113c3458693015a028c13e402d85ba1d1445a80bd115d006e00b8bb700361c8c5478b3a8037005c5db801b117600b404e88bc81771044293409d85260b5c3a288b50e42086c14986c3055217f404e84bd020a22c417c841903a607742d388b70b3a1a9c41487e50a522f3c2ea85d107e60cf4519409d8bfa017e39086da805b0a4c02f8745005a22f202fc8bd0d861904184830b05b200b4149821b02be168c3538829105e209c3fd87a10e86090402e843504461f943bf87990a5e14ac02f402d916a1c844d0401b9176005c5db801b115e0a4c0168745017613ac04e402d85ae00b200dc017176e006c45782930e8a005c5db80bb117902f604d805a81771c8426686db0bfa22d2016c02d1179016e00a802b8822269200dc29305ae006c3a086a70b3a168c457802b00b6133426788f911e218045ea402b805a187c47c401b8d86212c37487e705560b6416d82d7052622bc00d86a70b3a168c05d80bd170e107c1d9401b88ce1b0c42586e90fce0aac16c82db0526086c41487a1003600ac49a8b870ed20ecc211842100ca2d94399402b87ba107c23d401b915e212c00d82d906160c3416d86c310960b5c39e881110521fec37486410c3a00b42ce83bd0139006e36186e90c1a186416b821b115e20a43d082930036016c0af802b048102f630683dd1756016a05dc01b0175016e016805a8177027439086e3179617f4469409d91b62f04478402b80ae00aa02fc181041a068202dc8f9185623c2016c721175d00ae00d8b8311b600a639086de8037133425c88da80331e4c11f401786a62edc02f809d1172005c00c8285050e006c16e86c3043600a40af85a10bb61b3441e87fd0f46154421c824280530064142828700360b74361821b005220dc3d889af05661bac4ed810f09d600b2014c019050e0a1400d82dd0d86086c2868a77182e067c25884b30e7600743a8874f0ef21f5c27984f1082e249c30b8209138e212c424884d0f3a1ecc40b82b10566069406180030ec2166c0cb401b85ba1b0c10d850d005221244e386eb13b6006c0af85a10bb61b3441e88370ffa1e8c3d8854d04860ac4159813f0a5a043c01d892880530b74361821b10721ecc53b86cd182e067c15985e101ce12d200dc60f02ee2f7c35b401980320b74361821b0052006c00c805b0f3e00aa02dca77094a03a2015c01901c229da014c6c3005200ac2768b7880330b74361821b0a1a006405e801b907a20dc3d187b1135e266c5d182b10566271c0ab810f0eb9006636184ed13b6286c0ad4017813a22e402d82dd025a20f43d18837135e1ec441f8817108204f418586c30a1a006c2f085e3032600642768935170e1e440318017017603c200cc50d027a04b441e883f102e20dc3d889af0036178c2f087a30dce13c400c819a83271b9c28684f10ea9006e37386c303260f6c2758019861a0c2c10d82dd0dce1d5449a87d90d86105c3ce819d0036006209ec6e706160b74361821b025a20f441f88370f46205c3d889af1712266c11f8ba302ae04f40cc85e1170e13b40e3413d86160c3436183db126a13ac5e8412d89e2107202dc8b9013a04f437382dd0d86086c096815f0b42176c3668acb107a20fc41b820b0ffa1e8c40b89af0a9a2f1c121819307b60edc49a875100b62fc2096c29110b222bc27588b1097222d459d869b025904f604e88b905ba086c457813d107a1e8c11f8057170630c209ec30b05ba1b0c10d850d14ee1b3460b85e1027a2b94073879f0f620ad427889350f2206ac09f84510ef504f625a84ed170d02f636184eb02b5027616e86c30436143445c809d0dda212c424884d0f4620e43d9881714ee1b3460b82b1056617642f085db01ce1cec3ab87510e9e04f43bc87950faa02f42528195034a06ac5dc80270f3a030c00187610b36)) (q (ReplayFast.packedGroup 6 0x32ee0e682e68fc30b4c16681210fc132e629585950a9532de26284c1004932d603a80fd01fe0e6434984489967077c12c4cb18a0200d2657c68f07a20f4c2264cad911a05ec4704c5b8d121a2c64b4af783ba041417f49e783c2077c12d48138b620e2a401c9310ba1200617982f1057a00944ac83a309291e6632c87988f6f1a8413f858d18b6162a3c6c8130c9915de0948af687c30a1c0bd85970a56057c2a787f91002200c3d4878d137230742bb825f04c61edc0d0823d04820f8408881c501d61d6c4f34b258d1a1a442c68b250406062a655c4cb099e0092377c6ef14a2307261bc60f186e27ca654c4c1092d329e65389070d7a2372653c6bb0d82236a652c1bd0f79328e2ea85cf03fe06fa64ec5cf193a174a650c6890e02173a460c45d1181327e3108b490ba61c2464ec547193707f40df4c99898e13241b88af2926b24d436d4c9786ca24542b08565157e0f4c5124c958a7a05a2649c3ef06860eb2648c3a3004a12fc0648492991f08d4007463d8c7a1c3a632c11f18c9323624c8c8b85921752644c0fb0269321e10281fd0ba132162528aa2990716ac2c54c81819e0b4a087c1b50ba1030623c8473021e030263fc12500a930ae00a8c2a84cf0c24110826698fb022c0074a6b8d7629aa63dc01d10f931e60e78210831306242c54c778fca2124378480f89e61bb4088845a87bb26bc3e286ed0dd211cc0f983dd101d31d62dc838a98e721bc110886c883b10743654c71914e228c452819d110931be0af88a298db04941924c6b8932124407c80d898d3007c26f4c67914e176c4514c6580960362631c52b18c52a862958aa098c7165c2b94ae195c2230c25288d087cf0f9c1e0841298c30bf424c849101f20f3c26f4c5f82020c0262ec2d5029206321f2c32107c9316e092899098b3080c01a44578b2e115a00dc23900352b2e3728aca808308e4020439d8a8a0e7200bc6e5002d144e2ce8512959708e400b4a998d7e2a62020c6e500810e761ce8aca88a30a4c2284835868220d25afc2a916bd2b063618ac0982f1afc60b4b4787f22d1a624c6bf189100ae360802a969b150c5a64b358d862cd2561c6c31585296e2a38a5a8f8f18c43e34157845e055a62bc697117d26ae0e189aa97db07ec5f64811828620421f4c38f07d20e4a516ca2d00691e9602587a498ab01a402a4c538d360a743f94c51846a1a52627c69f045e0c6c13d4c4d801201e2625c7ed0ba1191e35f82dd0c8d312616e86cc988f07240e281a095af16a456b4c45828605aa621c1bd0ba1310603a82588f4f1ffc3d34c3f801201fa0cbc7fb0f42065a0cec5db033930f610c82629877186c58881ef183930e60058078986f29443774c3594da1baa619c4ab154530ae1cb82090721309e3d0824498471a6c5034c1d8a5615d260dc29d0125304611380f098030a6c5404bf9828205aa4bdc5d912f52fde114869497bf086411f4bd58952129c3a8483586be20d25e8c4b30d9d2f2e1a7843a977b0a7435b4b6f84fa2dbc13c4bb9865a052416a4bb188561a524b9c42d12e52eae0b2825887b30f641f1864c97470eac248433f867e1a525ccc25700862aba1a3c34706f52e2638a86de9703035c1694b658bb62d942a54b79900e15ca5b8c34106d12d9e06b849696cb1ffc41f86ca968b0a1c3f449718fca1eac4b84979809e25e259cc42718052ca605b80b50086026258fc6a10d292c7603a844895c70e441048392959717d41ae85cf07ee0d3255cc2ef04520b32526c69d14991dbe13f876f04f92a3e005807a94b706f42ea4a1784ae094c0808a16948b08a41298a2985d60bb40124a21845614f412b82530ac6159408083d1142f078401249f983760b3410285d093ef1b2c36785e105c21d3a4f5c68d059e0b5408281d30049213e14f80148fa31f4442749cf87a60414012442188422ec24e6c229073126964cb84d3156a27944ccc2f10db9039e23d8473021a039c5b349978dbe1b6c17989e4926b24c417b86de925311342af825891b31a842c5858906ea061c007441b884a106c42248d3809e2ca2428c6930d1609ec13f812501250dbe1c9836f071d210e024807c9083041407c82d0833b0a1c0ce48318d8213ac374482b87860eb240ac0f701b1017e266805e902307440df480b83a209623f0c0f901b51f7e145821915721a9a05ec3d901791f5e08187bc8fab14fc350858e8f8f14fc34e858e8f7b05ac12c47b98e2a1b6a3dbc17903d215d23d8c9f913351ebe29f863508a51e9608f80928f33196c291479389de1bb23c8c6c109d61bb23c4c4910f030fe42e7477f8c6e13fc38746e3831a080c37147758e1e197c385476f840206323b5c20303191da635f86cc8ec712f450a4761882214923aec4110a391d5617782588e8b129435e86ce8e7b1c8c4f5473987be15ca371c1fb0ba1194e0dd85d68ca30814196464f83760c7416a464b83760b52324c2a10d69071e0bd81c68c8f1ce436644038316163a1edc3db08050c461ee847a82270c4413081130dd9190e2f28bc707761b2a060c03b018118761718c108bc7109422645a785d21cec3de456f8d161c1a173c73b0f7a0b9a2b6c501092112b635f84ac8a6b1a9c3bd88268a2705ec14789cf103d084e0fc82128a1f1c5438344af8c1a1bba237c4f70e1511ae1878ae90dd5114e0dd85d088a3) (ReplayFast.packedGroup 6 0x121c02a4d8b996e130c25c84250e5a365c1028d8a9b3b26d46cdc507001d366616e88709b2f2e6c38386890d1a3284643848718da365602a800e9b270c8c190893f160200d26c8c6bf1b1f14ac5b24d8d85fa28c4005842b193919fe6098383070e0f3c1bf849b069e188449083690972110c2618cb7160218844c38d030cfe362e1928c6d023602c441647ff96c622ea33fc5af0c420c0c2c881fd03ee321c33b85290d22151c007866f10320a145fe883d12661ffc33f86bf110a22943e688a8926722ac44b88f91266240a3ffc6cf05ae09640aa88b50a9e1ffc41786a711752ff63d687410d4e22a447b8bfd11293626195872719fb081467e4d7f88c6239a64ecc9d093135e609b826b1059327607c812101b1322e2bd863e9827322c2aa8c87193a304c6bf81291ada35ce1ac800e9a4728a412c4c8b9916355c64e8d7f1a4635b46098357001d348e6bf84e11916109464e82a918260c0c1a78205063a07f418b8c870f5e35cc6bc869101ae0e8c1698cc105ae28a4224806d004a0bc469185b91a62361435d86ed109220e43668d879172176c45a4d85833a2402691c5911a6222ec68d8827135e348c6c1c46710d536064b9800e9aff304c64e8d6592e63592645cc9d18260bf46a18b67191635cc6bc8d7d87f200d26bdc5b90b6218fa6bcc5cf0ba61a3c16484969ae70814490800e9917124424a868f1915327664e8555190e304c6b98d77968e35d609480349ae732742aa8c8718262e8c6b8800f161710b458580349ae30484007842d092535965d1800e993b35946098c9d1aae0cac6098c9d1aae3594212892f0069357e2128d5f092535966098c9d1aae1094019820503fa07dc6438d6f12421a2434883a3001e0e0c66084491a7e01bc03688451ae214246b9816d03261c7c6b24d73884a1124140804300de0804153827e9ae301bc0fb81fd0dfa1b6c0b68d64993b0bf46a18d6f006a25742488b4707f22dc40118c9c9adf08145ac8c9c9adb00d41f88b67885a2d9a532c22d14c9341610d8d049ad735246a5c8a91a96241200bc017115535a6452860f114d359e4558907002f005c4404d6580de01b417d81e3004909ae058826b016d358e01983249ac3089c12b4c6f98de21ba6afcd3f08913576037800e8cdf19bc0b682fb03c5100e34c84029ab7244445d4d598d521a5269fc0451a7d355622f88cc9a4b008401182fe982734946098d571aaa00d26abc129024221126aac547190d354e1358d1f8e521ad2609cd251826347c29e855d1a8e35440de85d10b5616d431f4d51846a08046a7c1b702a5351e18e831f0069347e68f8c129a372d543534c13801a002468d868f0aaa0da417e80211826124268dcd250706351c2db8c87006a346c4854d4d965a1b0c4554d2d8dda1bac695860f1a59352e00b887e9a9324443534d479a4a0bf46a18035040a173a6a2c45f119d350e09481210929349669284250a8e0ea42e78989092135066a08bb7115535065db88ad1146229400e88a69a7f03d406c478187e21e02507c21b141d34f634a81530d3e0642692c3a91a4934ee12982590532322269bc417119134d634f8cec9a4b34d42ae853d1472349469a853d0f0234da69cc417113934de0188009092a036407983830a3e242a69acd2500620bf4004800d06d2008406c8023092a0fe464e4d3384221c9c33b42758d2a054c13a86a29a6323c447c889711020f8610c83e09a5f241c27388e69a5b139c470419d91e623ec441819d113134ae48084e711c534a62a1898a9a4f06440a94d258752296a486c90d11dd16062a181610d2a16040a94d238d761bb2461cd2310b611944614d2388ba118442f4d218786296a68fc2fd14b5347617980249a3713e408d851e9a33033c08082d29a2f00941d18b48990328a46404d15824a047c16a4d1384020cb2688c8f9094a23524d6c595183a26b43534ba388562e8a687c3c9079e149a686c2f50c0a1b723aac2290ea9342e33b81f518f13426348825699ab14dc66a4d07864613f43874d0585ba31243be82b29a070c84680c323006933fe2258abf00f1145628a84448a1f13ec2874cfd83ee19da4c4c3f9025226220edc6790ce2076c1084cfb8756328a67cc0fd026933de31b870e99eb00941b3844499e732ac2244cf182ca095a677c32104f533b6396870699d70c6c3874c9189f232420a8c5d30b9e05440df4ce980e20952673c66f0cce078a4a1c94309253396212884512871244067894299c71a3c2eb87f117d9338614e801499bf0bc45784b89899a2e224dfc5b9137d2f5636e86db09aa0dc24edc5f50b522e442c58c930292175a301c6df0db6180c1b849c782ca159a19cc6c51052209c41c89af138e276c19c861509da1ba219cc30d182e1b1419c875b13ed276e41389af138e20a441c8c170d8a1bb44ed84ef0eb6249c5ea89f699bb06e401a4cdb899a1ee25a8ccdb05ea0bdc5a84cdb8d26096466b843f093e1b82336c51f0cda148266cc2d30242036a66bc69300ee096266ac5ab145910f6347856706ce10f4669c9550dc128063478a0096a31a3c012849f16a13346347898d0ba2255c0f083c70c15333e02b844e999b094c665ca6304b1269639089a4999306f40a94cc781b6009409082f103620b32662c6231987189401a4cc180d2112265fc5a30b3a23aa65ec5a311e1)))) (q (q (q (ReplayFast.packedGroup 6 0xbf40108491092e173c27080b900a214a42a38dc31b6e2ab459e884b10921ffc3ce8dab1a712c061eb85af02b61644580836108922dbc661860d0cbe371c27084f91b8a37365db88a9115622b45b18b2d1361371e2c88daf1b8a2edc45488ab114222b45b18b2d09ce26c251dc8bf1166353451d4cc3869e164459484f91b8e31ce5db88a9114631bc4528b630d4e25fc4d34b6f87ae16bc5f2815b1602112459b83a906c20e0c6af85091986371c6e582fb0d12151c2e68c7302da009467381e30a4e064c10780a101562dba6e5c5d119ba37240d780349b9336f40124dc780ee01bc505ca0b00492cde2488db5092d2c061b482fd0042008c248849702462cdc0288c650012331465185d30d122fb414143d787ae0dfc1c18b010c4228c465b8dc70a0211fc5ac80349b8f0dfc1c18b0102b618845188cb71736092422187750e1a1a243468b2f0ba2121c0d78035001e0154045882c9a1724446a488290ff61e8468588a318de269c4524d0b916a207443843d7870618841eb86890b9e17441d182fd08922ca437a8d0a9653124c484804514172e6c00743d782b6188438483d70d222cbc2e882fd029e1124337c047001d0f5e0ad87750a0219bc1c18a0b070e1a542a38dbf07ae371c1518b291059371e6e18dc5963a20b26e1c36905fa008c692849702d6370669f82589b7f00841b484491b7b01b4007466f97ca056c34f87750a021884384892f0d2a151c6398dbd06c211240128d3f092e35742e6866e9b7b0bf401a85d3092e07ec632828298e700841b4844900e601dc03682a71b752ab65568c7291a71a4c345828304f60a644694dbb84f6003c0c180349b730c244444db79a8a24126dac1231a7d36ce52886f09b6322ac18488969b5f0e0c28e4dab8f661e8458c8d99158534c60af88809a47130c5184a0b89ee1c6c28e8249897228c20adc2491a46056c5058c138aaa157451c4a0b98260f3c0ad85b904920aa424d8303069e0dfc1b484250972130c65b83830b6206d46d58d970d22151c50583a9090e0b4c16b8a291a6236b618c8317006934c66988d850d7629b46964a0b8ba608146bd83f91416003a6d5c31d063e2c0401a4da9845e1a6c34a4da5845236a20adc2491a46056a6bec1fd03ee078a691c341067a10ac2ea8c8712420b2424c81291af92c7e1178b1e84eb06d42ea415b84ea0d94609824904ea32dc0ad84250b7606d429f85d10af6259e4a8869484d71a844b3415b84ea0d9460983cf0b5e0e0c6918275196e130c22184b9084a09243938cfd02b63694351832d024a03546d3869504d636a611a816c9b4f1a442a38d9484d706d434a85d10cc609aa6d2c319036a00d466283a90ba5056e25c8cb7045228a412a870103a20b4c06a815b0659348e13a8365182609d41248cb7084a0c7c18e8d231b4a369a580c4ff0c6e2c026d3c69112d216ea6d2c1b50c42368e2e98da1875200d2691c31f063a06d449f85d08e0308a46914275982609241e78a310aaa15742d585b50e0209d425f80251b2f321c0da8d798ba217545fec3a90c7d09d651883cf17fa09d42168483191b296c0074275990e2f8c13a8d79075232326bccc870c7e174416286a3142509de092803484eb08bc509821504ee09d426f8b0f019e040c16980551aef06f40074bfd879e08a464584df0e560d4a573c95905e21cd2380cc13146216d42ae855504920f3c18e8215121612fc01281b504d617442ea87010906284a13ac95910022b9a135c2c50572078a124cc1304d6155464382750b6e092213ac00d1aee3272124c26b0aaa304c1e78249084a120c2ea895d0366009425f890a8493304c12484b91b2d0926609827504d61554643855d079e0e0c2d585b517c6242c25f84bd004a09243518d8b1265092612489339aa6117c6a54249849224ca5f1c47f0b9e0fe431f4933952a09b46b046f78d46362a13ac26b0aaa304c37b85b704e91bde23f87050b9d09d6135855518260f3c24d8591193a365c25f84b9097a00941c185ab04ea10b424185d50366003a13ac025190e0c0c37b82750ffe24cc5fe883d17c6117c44e8a7710e52f8e4548a7710fd09d664383230d3e09d45f186948def35e4192811b1b161bdc2924d9784d6364e1b2890a9397272c01a4c9d885632726c6c28f0f99362e34a85071b1308b40074d798d3e2a5264ec00b075632726b7c4bf0049354e44e88cf159621ca645c103020a0962644c2050e0d0926392852502363224195820103fa07dc0f182fb0492019c584c153001d1df614c8d6084d7304c135847f1ade04a4195812912d519fe35f8b6484d7304c1c383831b1a109425c84c50886130c65b83570cfe09ac140877d1af22c24102832a96132e6c195869b190e35bc0078d531b2d1df6018802f0efa08c42a38b9b19161a5213ac1b3006a151c584426b996e130c25c84250b7216bc1408d8902361df413581b30462151c13a8161176e228442b846911511df60928121001e08cc02a467f982636341ab844307060e1c1bf867f084a364c6c586970b621df410286fb064a31b435a811b024202c415084990a0e171c6cfc9b5001d1df634b8cb70986131425c842509360c0c5cd87070d5e367c0928121001e015440c8691042e17440d488bd10e231c416e8a770d7e1df41584d9f826e0c9405b8c871ade003c04b8d978d22) (ReplayFast.packedGroup 6 0x10943ff4df580f21c4455e86db0dba28c44ac81dd0aaa28e26c8c8e708ca21a26c7cc7110dd298e45e80791b2237bc2dc8d8f069e226c45b88b90b2221c445a852b0bb6298a6c7c8bd069e164444d8df5093622dc45c86bf1b1e22d26b0c2270536358434a8df7828e20326fac4250d2e11246f9c5071ab936460ad8079069e16446f785b908de37cc5bd8b6d118a23344638d91119137ce23788af116612ac45e4df182d6050c2ea4def8b6e01e26f6c25904a60a7c03d40518d26125c4e0805088df1a5c38c846e9bd7130c4854de989862aaa6c9cb2d1bc515b622f889c80f301e42b68d929bc71b3c568cd99113515b62b688bb097230a233ec67d0d7e22944538513110915b603c856d15a2378c3704de78d8637965f086e89bc70d941b185b506e224ca6f0cacb10e1377e13d80a5050537764538acb10f9012e025800e9bb71a2c4e04dd9824e047c24a4dd7882e233a568c0790b6a01e42d58ad09b5f13e424a81170a45362e03984488f130ea43c44d6b845a24ca568c07906ca2b444854b0999ba2c22568c56d00f22b4445e87250aaa16446d784e109f213d43518dd70d2a36246b58827135e362a6ebc4891a77371c01a4be197c222e2568cad10ada01e42ae838306ca242c39285270a3a13e449982271a75375622f8d5295a301e42d58ad09b172cb459e88be9b1308ac6c44ad18ada1c94568807906ca242c03c838305f615b42aa8daf0a4e03f435182ff03a617542448d8a9ba72f9434a4d399ba213e469c84929ba30ea427a84909613174462c8b0895a301e46c9856d0e4a01e417d855d0aaa056c1c18daf0a4e13e427a80fd05fe064c0e9877d053217440508c5904f1202e01a8c73001d15b640585010ada109448583830a3e04c4433c8670567117c56841eb856a07ac1594dcd819200922b6c15b1016140403c8613005e15742aa856d09260f0c06986f7001e172c6e6868d1a79373640585010926034c0648079023e045c2aa8d8b06ca01fc1c383830162147c4164b4d806a03346858024901701e41b280790aba15540ad890b09ee202c345842d0e1e2d346e6849507e600d26e6c0d901e60e0c28f480b921613dc03c855509260e0c28f80f300a2202c34a4c738d261a2c0c18282969b1a4c5a7895c9017155449783630926202c379820f169a00946858034969b0334007480b925e056c38686ff8c7200d2137c6ff092101e6405826f00f2109417e842d1a460e0c1b4802116de242a405c079084a0da4011802105fa10b4347826f1a46173c2ea8dc31945066e01a8b4d001d01e61378d2300f231cc1c186db10161cac27c819b0925202e1bf807902b6202c2dd4dc5810a0db200cc0190d4d31ce03c85bb04de348c6398dcd1abe2e0c59b83a309ea3712639c07918e616ea433c8cb08c2219a6e6c0791b9a16ea6e7c043001d37361378d2302b62c0c6398d5f06fe202c284426f84de1a3c212842d14620da41c182fd0042008c2e785d51946370c6e58b6f89f22dba6e5c4251215370e06c8cdd07f21252137c26f0492370c27c84930706066a6e1c0791b8616ea6e3c5cf03fe17526e1c26f1b8613d41248c7306c2371601a853f0c6a083c2e881af1b9211226e1c26f049212446af82fc966b370c3078893166a229a6e1c8a5166a22426dfc63916b136de4478879051608fa6d5c20f001d368e231888c9a7300bc31f86f6965312441d484491abe2ca4699c02f0c7d342e31c81af0ba1330e069800e98cf22a4477890311ee364447e4a0b8bb63122137c07902b60d3c2dd837f18e6282c2218cb704de202e685861284df16ec29f859118ce09bc007822d136a15ec2e881d31015184e34e8612941701e42dd837f18e60d840ad834f0b22330c6858c670a7e11246c5806f00ee15ec5054d0b8a7e2c0c52685010df21f1c2e881fb0069319e6b38bb71a96228c637886f114e319c2a8829312fe207a661c49300f216ec639836102b60d3c2c884491abe2ca4022811f001e15ec31887c30a0e35ac6b38bb71052319c4518c6f0ff61542639c53f160628c41b482fd004617544e08cdd19452dbe24a851f022e0362531c54b1247248c6244581911e007444943d7803a22e2137c22b0b0205840a8c1d304b101e603c8d2302a21a3c2128a1505fa2cba0a8c0791a4628f450a86e10cbe1c840a88361177e0dc408082f91736003c034882c82a3348c1b482fd004612444e081510066142203cc0790d1e1094518836905fa008c2e785d5165e328c3118cdd121613e46d7420f8a8e33742e8407987ae0d3c2c88079079e28c42218cb704920e0c2d7820f005e298c3068b6f090e171c2e58c731b1609bc346800f00aa2034048808b054909be115816102a6095c137819096df2c0400780d3093213840938dcd045a0152580c54703661752531c20f0e4e1bdc5cd8677001e073c0eb81d90ba21a446d3825901222edc45e8d0b1151083e3938cc50cee073c1078da28fff2cdc22446f78192034c505407987ae16bc1c3859116021ffc5b7860d13820bf42e3844914c601e427084f90dee373203cc49301ea01146328117016a1a8c6c5807896df1ffc2d7838307ae2dbc1b08cc308912dbe017836905fa008c24884f91a651ffe66285af07ae2c040ad87ff06c2112459b83a91b96151c2e68dbf006a063c012820f040d1ffe45e8b2d06d2)) (q (ReplayFast.packedGroup 6 0xf3c1b4842b028e2cbc24c84c900162dc463380d900621aa443e8a6305fa01e41e78369165e25645b8893b03a63602633c87d14c60bf403c83cf165e37044ac4b2f80f20f3c43e8a6306d210ac0a3815b18ce2cbc2378c6098cf21f45318079079e0da4215800b07060bf40a3849b069e16446308499097e2cbc6e980d9022e149438d8c2918cd2cbe03c83cf10fa298c1b4842b028e318425f82fd0932002c1c18b711ba6036401881170a4a2cbc3544dd380f20f3c43e8a6306d210ac0a38c61097e009417e8dc196e209d26d8cb3b117d298e53183591bdd34ee3498485033d304e51482291bd9298e0a38079079e056c5318025019e04141678693046a08dc60a849894c7155403c815b06b211f2518c17b11111576380822903a2157223ec47d04e921f61ab807902b6014465b81b510fa1a442a38dc3033d21f665b85d508fb121c23e47b1836a32da0d2c8ff11da229c43e886502be0a443d84147828e140427f807908fe0f3c51881a516e234ea0d2cc1303490d0665b850109fe11fc6df8034828f36c40d28079079e298c1a0814714622dc42d88be28683298c03c847f04920d046e38d2694c736c40d2807908fe15542d48a631be111f623e894f033d298e0d285a90aaa36c403c847f14c536c62dc81a5834a0d0403c847f1b8e349c518890a9b032cbc36e4d6d9aaa240a518c357034911f611a81b105a9069603c815b00a237644a783cf090227ac23e82d5034a06d465b8a3098231a6c6084d2789ea302e27c8034961323242308864902b20546e0407980f20d0419e82c292a71a8460547898dc20d6c4a9455d94520b32161c42b13821e2469d41a58aaa1a5209fcda91a4d01e609f80510aba01e44b984910926250c16080d503ba0ea40078547161101e62ae805102b6376403c82f305e200941e18c6480f315740ad80511bb23194161815b00a2376409f8079091a2a5c17e8449129e04040d286948abb01440ad8ad51b02056c0288ad51ad90b0e2db813f00a2056c2ae8dd91b62374c16183c30cc5376652d848d14f1374e6328a978d22123454b4db180a2056c6d88ad5846a2b526e1c0d7001d36c62ae805102b635b6632848d129e0b3a331c2c3091a29e44a782d5036a06ec0128101001e198c6b64da58d5212344a882ce97932f2401242c38586125a53cc23514f1198e09380548af7140411b80d70c9e35b22aec55d00a204fc4a181b50926035424883a90af6056c2dd8db1059a28346d2866303c536c64b982c103ba003c2a38401169e00d22aec051027e250c0da897302b6157464782cc8abb014409f84910752124c06a8943036a15542e88c590aba25cc16087c1001d36765b186a69ab32d8c4d8457b80a2056c58187af0af608d40de8d4f806a035416a4d4185e21b822bdc5ab00a214fc09f815b1b0234e4346857b18ca17441e182fd091a06d4012844902020b3a69cc00f1a1308dc34a4c6596ce003a578c3f507f2163a3e0c1b102a504fe216800f00a2056c52d8693091e29e203cc05102b608a403c813f079e110c65b8a290f821c0209fc15b00a201e4212844900ee08a41b08a2915e2009203cc05102b604fc03c8a30827f01440ad813f177f2d9c6464b6f81aa13e424a4b3388be231a594cd4f00692ace3108d1694c713d4354c5cf1b8e18fa1f0c49505870b0c2ea40798aba08a41b18a2900f104fe11483c305fa28a42ae8079859a29c438081b5121101461a7807914c637bc09f86c71a461b6c37086a90d5e1c7438f805115660da42128bbf0b622cdc0808b2907e200945998871176e228c45283e111092cce599850917362f94093876e80a304fc6f78d2300f21b8417b83710786014417a86db0d5e298c5b78d59166e37dc6844b6f8d1e319209fc0790b6204fa598cdd9012504fe03c85b9027d051e0198b30827f298c0a38def1a82298c03c813f1bde2dbc24d8443196e367445e8425069e164469c4d9d8d1a1ab46fe81dd04a934e645f8d4d1b3a14a4604c8b516ca22e25b7c13f06c210942248077004a01bc0a38a631652003c5998b9a828f01e42d880790b72051c03c8383027e2e0c6f7824914c6056c45f8d3900e601b407d85270a3e1aa435784f509f200d40078c0916dd34e65318def00f2051c45f813f06c20e0c5c18249084a056c69c8dd1006a370c6d88de11b1d370e34d8df91ba630243488d9b9b9e1dba0a3c079027e2e0c0378077084a37bc1248b1d0706064c3548d9a827f37bc53180790b7216c40a3813f1a8131962d885b91b8e29cc2e78ca30baa10b46bd80311b852dbe5568db11bfe363a09fc14700f237bc2d885b906d2008c01082fd070628c4531815b069e16446328aad027e2dbc6a98d4d0a521a3c248841709c21e744258b3c96df29cc2e78ca30baa10b45b78dc298cb1a6c6fc805104fa37646328495092e13d42168dba9be32ccc2e7414780f237bc1b4802300420bf45188d251be237d40a3816a9be328c417e8369004600846928df11be904fe47988ad120e23ec48088990a56176c59682211bae04fa6d8caad115623e447f8881112e36c40bd860f125a0a1c52a4dff959621f443d885310da05ec307828d061229544964dfd8d1a1ab412b4dfb94ae21b26e9c69b1ba529ce6e3878914e537e6357829d032537d60288ded04b210b459b4a6380f237d42d88a628fff) (ReplayFast.packedGroup 6 0x10943aec07708911d3629380fb170511a645b8c290eba014433686410b22004e5df87cb1b3a2d8c6ac8829105e186c3fd88390e8622cc43888bd02be2bb4321812d0eae1d4c234879b0e9a004c5d647cb92322c5a3dac229145207a23aec051152510362f783a3081a0d8426083d48cdb30a427086e7084a12e44dd875d0cda37445d186670cbe03cc08b8051026a083c223875b80d2003a2f4c1e919be34720f7c3710dc107a616782cd019e17a20f3c1e91622079c0f781a08ae717bc02885728dcf139c45946178a8a1fd20bcc1790c3630722fec3bf0a9517a60da80248ae717bc1d184bb07a9144641c87fb0bca32e41dd8aa2895b25644a142e585ca2f4223ec51d0be2319a22cc591069e296443e430783a23112182c11701e604d2159c7cb06a905f625c875c81c30c141834063917631a403185f30a72159c070817d05650c1e0b3895916e50ace2f982b303ba256436d872b17823754182c1dd0be614e40b283710746328a159c6e10e6a12f4395417d80c617cc23e40e180c631a42fe847d01c214e42b3816702ca25646518b7307460dc2070c06318d217f429c856718961b6c39a81dd12b1018e0be80e115ce16d448288fb0b22018c15982991b050ace29c822718d20f8c1dc816702ca328c1d18025165e3512031c907115a1afc480890511062edc10d829305ba00645e086a71aa620a4031805d10721e843668a770bc210cc6178c0482fb2b9c07088ad113208842c885b5120a241c35f890111f60a3c35387cd10520c1c1828839182e05f4308875b095a27dc4748bc1119e12cc258874e82fb23ec0bd828f115a08842c886a7104e1ea4131882f10121f34182830702fa37142bc4271893203e41de40e19176116455380e1044e2b9c2da8c690b2209c4353828507b22f04159853907c60ee4288816702ca321c64d8ca30a272ff42e845118a722f6c1dc818302ca09e41edc08d001d0f66485891910590ee6113856704ae1a2429d853d1b3509c66a68827135e09c447c88ff0c1e1ba46978bc11aa909c65f08539104e26bc1138c690b221bac374830b061a138445c83b90bb22f6c2b3816702ca328c1d18025001e03342168270877320a441c882f102e209c4d78aa30c9a0f641dc851107b61d6c3e9445995ce226a070caa715ce35342da8c690b22116407086a716aa24644a28591051e1a9a1f1c55b0bea285a070cd4d104e26bc07088f911fe2eec44b40e1904e26bc0708b3507c61b9c28988930c1e2242289c60d104e1ea44d788290f6620e41108a990a2617641de85f71546037c59785730c1e185c463828f0962044c49245739b1a23d2289c221104e1ea441487b30e8214e45ed85670ba2173c3da816702ca06a41d182d7056e25740078025017208b4035805504aa0204142888a81c3209c4d7882f1012205c4148839125a1bac374889311220c2c2f4817501c22b7c551864d07b20b841dc8b8681c3224444985390bb217845ed856702ce0594651800f074600dc01280df0ea6038439b85310ae5116645288a7110a35bc30785130d4e1a0c4178827101226bc3d484589233109448c4aa795ce16d46b38aa7176e2f044994aa78b222a9a0c1c6e31be2060c6bc4aa79bba2294307886f05261a9c41389af154e22845e08dd488b32294442860f02f61ba413184590af125ee3d08839189225ec4cd427189262a54035810500aa09c412a4b2f884a01dc6e04a93884a2cba3dac7b510960ac437581a9152537c60a486e29bdf0b7410d82b0876f14cc1db49ef82f227ba6f4c42509722c726b7c28f110931a62ac887c95cf164423e85d90ab617d41de85f7019e37a4573822f18d235bc16b88bb1b3a22fc414883915be22f2634c4c518d137a606782291452322c6b7c2d30b8a37a2573c47d077a17dc5738553117617642c88d49104e26bc6f788bf019e1c946e984e1128612546ec86930b7a171407e8ac71ade0c0c69786bb1a5937be6a488291072126c45f8aa3117937a65b384970d2610ac6bb82d29bb3250c24a86930b8a0b4a6e9cde5177f1aec45e4ae78bd611f2331ccb7108909960bd826488fb014433185390ace35d45738c4b17b611f44ac8b7305e600941d18bbe88fb14e40ee8d9708fa2dca625c5390cbe312a573cae70db536961788958970308dc5c04d75940a059c4ac4bdb8856374a3c0ca29059d198e29c85b517b61e043318c871ae9198e3c086a90756122423f83a30cc63692634cc6712152f6e29c85b517b610ac2168c8d0752123c4ae81bd14f21744643863e97b701442da8bdb0a72374c6348c8d1bb20e8c1d481bd02c617444a180250c7e321c4204c69846e035c6c089730932365c64383a30752009463480349bb301440078dd387560d342e783f70d51287650e86ea9b8332dc2264d8181ae25cc0cf82cf093232dc6338105078a137a6b7cc670a41051e3f6814702d131a6092810300a9114e312845298cf12ec6b74b718752188c2e74b2f89721112555c19f196d1e5e3ad87970419298e0118c6882b70774180414783ba0b42028c87d0b6221f40a3815b0c26014203cc42b006a035424c405180f237a443e814700f2298c6e98051001610ac19e849901f2036408b85af06ae0e0c63087250a49251622f888890fb051c0ad8b2f10fa25145b8487d90fa01e45558b2e96e321f453182fd00f2))) (q (q (ReplayFast.packedGroup 6 0x126c037800f193a185c387836b0c1a22f445a85530d7e226a2a9cc6314ea2d12123c1c719ce10940d3824700a20d841ab860b03c2077c532800f0456141c3568a16848f339c0d3842515262464222844b002a130465b806f048e1a2434686ad0aa6094c50b81d31a5e2f6c2ea838d07520dea2a9c1df02c22f6c0074247884a112c0378a930a0e003c59582471a3d0ee62ab85530771071e0d385b7038d341629c8c690d360a6c1138a9507c610b4215856702ca003a0e3c8bd116a2dd467381a70b22341434b846f0e3227a4383860d0c720c9408d85210a4a126c1fe889b0a561afc0e385db0f1b1e343654d0599ce33ee45c8ceb803a22fa078c2270d36060c4cf80f10cd30494195cc870655071e4498669038d228622e88a099cf16e40d34cc38d36327a650c141001d327e14d8507044e358434a876f0a8a373a636c83d15bd2c1e6dc889c960310942618aba95cf181c67d41a7834e22ea51fc959090617ec58048259746330c24946098c12058c2b3467d893e1b842b381dd05f115be0188d62874b00c400583a501b212620d3c1a7002619f438a84bd0a4215bc31b8639147e12542de87b88adf12f438a856f157519f66e5867d104a12442de8051154e242a412cdeb034d17f61dd85fc8f9b21e4295887a8cfb069c48584250986124c6af8ba3092203241d189310ded069e0d38ae7178230a2138c3bd0b7a12fc13845e38c6e2c1a138c0c9092906be099851e834f242c6bf801315ce31a429c85e30c6e18e430681af0b2200d4138869f104a19f4414883918da159c40885d50746069c0b387cc834f10940d38de284e318dc31c803504e2109429c860d0d2a2f94412867d105220e46368567028a003c023844a84e3109413885f7179e31fe0e8893a98db17641de85bd0d96032424d849484e30eac5d182711621178e4858ae7002631a42f1870f0d1231a421289150f97131465b83bd179e07442e845e38bc613143e54b7987521fc23e5c3bd0f952dc645a8b458d962c5e2ed88b88cd334dc3348892904b1a9c1ec88250516368a576c6bf1a09291e01083d3148d2b9e0d785ba9557118446641af8b6a06ba54dc31f001e19b6216866c94b314e45b84a3f822e00d24ccc89d14622d6c44447d38d7e37ba2f1c8450bc6048469f47cb8a72321c2e888110acd18164ac860513311dd65bc883c8ed30ea463f47138e2618842f687750e0d1d7611082dd16891c0e57a8b70835f06bc45d466984421f92333c3030e1915ee149881c8a471204555447d8d3e33aa223c031006618b4192870c86830c8438441af835e17c457a86690cce004c1a0844709ee148a223c90b035e2bd41a080cf002618842f88425098a116449784970a0215ec1d58035081f0c74206c401001d0d060d785ed0bb2103c2c88d9d105220e41a0826f11790f9634f83e48683228c452852b0fa509be6cc8768835f30a40d78bd10eba004c2078c29035e10341a0850109fe014401a8ae702da0b0c212800f04de111c23e426f85f618841378d7d0e11103600981af0f96188461484250e0e1c34344868d0d3e321c65085d1064a31b41d587030dee12e465b8b9b001e315458b41af80261c4c207875d05f630a40288a3f09fe1404573816d06820b0c01a840d084a003c0d78025088f01b422341af835e339a51fcc29081a1d7421280510026188451f8ba309261bdc69f85e2947f16442078d9d105220e43ae80130e361c4c24d88bd08c629623aecc29084a004c3ae8cb7128615ec161892f0a022bb23e5c021004611f23bac7750f950b0e2a283ab058528f634780d715362e023e5c95914791dd600f86210d12200c0e98a3e84df188401186890d1609bc5b885d11a160eac3818c9f00691d760098621036a17442e983a91a8e1a2454b8774881f103c21287cb15ea13143ae47cd8f9a00923e5c40f00a22a4c3e54ab38d1a095223ecab308fa009264fc5010e19185e21586168e071a2c381869f1b02124a207c40f121511f634483a3193d103e00984f70e36103c23e871b0c4213dc383869f0d1215bc3868ca1190e17441d58d811af2124a6c0c6f705920c926bccc67039e104433b4d6f80e61d6259bcb370bc5356649884c91a9b255c36f4d2f87ce104c1f685ce9a3b06d45c04b7f8d862dfa67dc4c70db533961d18954993301cc5c14aff819e2bfc3fa4c81993224d263fc7f108b1279e4f38cb6989700744714c4588ce218a031c46311c1004e00980630b7530be07d80fd04a9309e464801d11992a262128a888027004c45f49ad82e226b23e0c2350f81301611a82d297fb07f41674a478922291c24a41ad835a0b325e8c4c314292eee6138828975b2bd43128b588ae70bc40da82750d220b4a207c40f0ae511f6334847c88d311a424c4b358bce0b7c56f4b2f825a1d3a573c54716e22b9a588c00d0a8a33ea576c00f15cf00d4312820e954f10942224a59914229dc43b497f8a8a0eac3f84523819e319c6ec80fd0a4525161d18a5a914f08dc6c08c7f0069222e3fa83a30ba921f606784988feb08a464080248e9b0dc436f44018a8e08d4200466d846e3602009c013117511a652d8dc288b332dc672401380c622d461484250026130c2f680510889004e61486410cda11a42f886670cd22bd465b874d116e1f342c8852b002636744bf84588fa7114443747cd996e) (ReplayFast.packedGroup 6 0x1cbc39b89f7096212cc3a942678d02116c2b8826696d72dac34d8bce96d700fc27081a716d622ba67dc03f09ea16cc678c72308221ae44278ae2834f00fc27b88be83471a6c14d8d05034e068c0e34c37916e21c46998763186d31d635f86c3120d30de61b8c75117a33ae1eb88b498eb00fc27b890719f623ca61bc8af007e13dc270872313d222fc5b5c417110e1b0c1108b6a8fdf14e43f74a61946230da389cc7516ea1c4c44d88b709ee13d427c8a6118d1331e066810694c31d8c3fcc5eb144e00d23b1c52b11691c4e45b889b18ea2dd427b84e10e261c7c25e86db0ec61c7c2ec8a610ff22b2c6eb4a618d8622fa3fcc21b0ef61f943fc8849117e29844be8db1198e22e2530c23919a216dc53088b499a31ac435c869b0541331e30786f08ec71c7c3b1471398ea2dd427b84f509f213843894cc1802a2b8a389c8af082e086c11c88bd0d7e1dec41b826f006a17645138713117d289e39185b90822289a389c7131bcd32a611c8bb6993b0f342094c73806a08c46818c730d29320e098852098eb00fc45d413f846a04fa4fbcc1713ed2fd63728d2c93b71a644ed45e381a6178a2aac69b1ac1037600480dc82ef1c7c0bb43b98aaa0ee25b4c5ab16d115ce2fd8572972b15145ca4a438d42290a301c7211a1a2ad43014b4d8c621a5c38c870709ee14fc27d8709025227b45fa803503fa175c64383c719250f7636083dc827f34a409f49f78d7e27da57fcaff0049229e06b88a694771b9451d49db8a86276a2f1c5e31699037666380dc98ab2c74438401b8dca006a1dcc5370771312e0de8cd09877165461d427189f209c23e5c5390f9505e62cb81788abb008c2ae4c2b825235c25cac68f1b4d2ca611a8b28964b003459246478436191a5bbcb771729309e2628d6e975b007c5d6440f8c72103a5a5cc9d1745283e35f8a0e96771a7c6834abb88523302521c54314852a5629b8c8294b310a462a4a21884a32a231ec69d0c79273e2088c74925b151c5a546098a7a1822450c2391ab5215e1158cf090570cf4415478f83c2273a17ec5eb14b103c601d81ea807f004401f80f10e3e12f455d868b0d6103c6078803f00221e3c64080e111860a7c17e86b712b21b6436a868d1566094c03381d102c224ec007478f989603c44508b4481c314e42f980e10ac50bf635b868b09220f9c17e40f1989600fc38e8d2f142a12f40784747913609bc41e87ad04c2221a0d3c539152905fe0b28a20807f22f4008803f1846226c0bf8b75034e309c45b88b9110e22fc5f0892d10961eb4403859b02f6099c22a8578848f0a7c35c403f802200fc0d1824710ae118444e42479896004401f81a31856091c439846110a5091e0d18acb048d00fe6158c4b11362cb42368d99116e22e4457888710e222fc5f0841716762b043a3884b109212cc25888390f661874624874f0ee61e3c01f4c69959622fa625c1a716e930ae5ba817f184f00440ebc72308221ac4292851d0d1223a40998c67132618040eb867a81eb371c07a4bd7853e1fca5e7c29b0fe52dfe1c8839304120fdc2b7870e958714ec2b0417f82fe22f2124c7230d72092447441a780222aba0bfc1a7116900fe3d6822115861e74158803f135605fc1334b7b8d360a6c35941a7834e22da557c6970e321ac20d3cb75034e2abc38c8cfa955f069c00886b111721a5c67542fd85fa0e2c1a183ef06f51d8600886b0834f2dd40d38011155e092639184110ec21474057839707220cec1244aaf802223a639184110a4a147407f8135006230aa470c5f10cf5069e5ba8723034d237e144885890a3118442c478591ce237c4708c4b11d11cd661388c48e272dfc42441c7844e10b4215885119422aba0d3c0110d71068e34d8bbc81eb20442ea40f1976e2dea008c1c7002210942618449108a111407a893100a100460e381a701e200440d1871117ad068e0d3801101e2071c388873518d22f3a008c1a7038e03c43888d37002212f452087b903c20be407b81a28023071c0d380f10e2234fc5be8a9d040a0c94090801103471c4454e86db0b7a1252008c1a7038e03c438886970d6a0a1469b87131a7e2a745be856f0c1a16442638c9d08260dec691838d002221c445b88b5110e14ac0bd815f03461e1452b4d3f81e2071c0d38a9d0e222df41918205127d1c4e0e3871301e134de07881c7034e1c446404d1f8e3e12f45eb40f1834e16dc0784bcf92b207745e74bb58e6a2b9c1b84a4781fa1482078ca4701e2069c0e388a10e3e2ed2450cd1f176e228268fc6411aa5291e0d385b9117103c60d381c7148e03c468f4a478e3e12f452086db06e20f1c1e68daf148d34ce38f8c808ddf1c7c4f440f1834e071c6978c810d5e1c7c078889b1166164445f88b5110e2f8459d84e702f61bba078cc811a5e089c661868f085a10ac078800f0bf224c436b8a1704aa050403888509a5f1c7468689590c05071e0e388b69a3f231c22e88e0838f069c2db81c699cf118443441c7917a22d467381c71172226c2ed826f107a1ff4530887097b70a1c4114b459bba240253ac0311a651d7655588688aaf0f4c30542ab8bb61d72123c2ab119d071e0e38425048e31a4222824718d2071c65b855382ce2f3a123c1c7034e339c1238697084a141c2a9805106c20d5c30581e103be299400745538d2e109428384450896)) (q (ReplayFast.packedGroup 6 0xfc4b9863317461032160c2c1014200fc2568997098f2ec425ec7af006912b6160866d007e2ec45d1800f090b1004237c635006911a61ba8b2487c3162c0c281491a9d0b0601f853f05820c16263895512b2132449881b514a90b0601f869905821a4c2f485f907460f8437042c18d2a12b416082fd8bf61b8215ec93114f509262c68c590b11075e3198a2c8143028439481d683ef0dd41ac861683af268c01f41c787e60fbc2c440a1807e16a429b8d0d176a17cc5f480a10db21fb468285d4814317cc5b9856106c6255201fc0a116ea13dc01f846f0d2e1c6438381a38c6e351a0c1c0230976250a050cb750d4a028438981a2827f007443440a196ea028439185b9027e33c412384f511d104fe5ba80a10b721c8c358869b0822060c09f824909f219440fb832c827f16e40eb84f9027d060e5ba80a10b721c8c35886b9134a10446dd813f049213d45718cd1015e02ec25d848113d504fe17e87f8814304fc05081c716ea366415e8183060a28a4305801f1a3a304a182c4bb07462dbc5b38651065a26340fe800f0a8a175a0c1c2290306151c2a2800f01ae28f427a84f9006a19440fe8ac917f90af629c8469030617dc63387f5037617145b7832c8307321c6cb818311160cb4633842d0ae22dba0e3c13f038e36e4177880a838f04fc23487b4814304fc5ba86ef0d360a6c59487f3060a36b42028b7509ea0a6c34d822919861c0c1d4842d038e257464681bd057a094c1698255028212144cf80a10a3d0c1634d8b7505361fcc114827b04fa36e451482eb0976102c5fc8b9904ae028428f84f5060a00d20c1cc871b2e0cb463384f9128504fe5ba8183027e0aa425e413f830604fc5ba8ae7117a22fc29c83030d76144c10281fd190e175c2ec83bd0756033c56e887c8a271aec29c8303065a00c427c80d50c7e144c2ec85f718ce376456ec2d715be20dc4d78be10dd521f65fe8b81191d144e27c8d9718ce368a0c1cb7510fa060c4058b75027e0c5c18c869b0b6e08bc29c870307fe144c2fb8c67006a13d41d48d368a2714e42b18c8d0fda144a43ecb7518a625f438f880b917a1e9640588be87af0f5c45b41e9901622f209fc13f03d20aa45ba84bd9b3222f44058d84827f2dd409f8305805e00cc117869b03761c0c16a80d70f4a303400741838e3e12f436f82f312aa102c0c9413f845e1a6c0c18d99165200d427a84050cda024c43e8283019e0c140c68add02820524180851f029a34ec09f4183845e1a6c4be829d0e3e09ec13e8b29031a2b740468c1b029a033c69f81829663101428f4b2989f22cc20f4cb7515ce16dc6dd81e9006614e40dd8c5d04062ca46758a03846e280a594cb2915a933ae6b98ba698bb06ec29c8ac7046e33aa594c23518ba2ca2675c1bb0a7210042eb8ba7067a003a0f4cae71b7637145ee86890d161a340f44ae7897a2b9a0f4cd1f08d200d40f484f507523744675878f0cda32326e2c71f1b7600d427a83a91a6e12fc6cd8c6698bb1fb462e815a9b83183c4a24dbb89f22ec215eca29057a1e3c1e384949b7308a453882cd019e035c1838dec9b5f0b5c6d3c6bb0dda286c56f4da58d1a1a240dd8ac69827077c6094da381aa25cc5b784930ae21a3c2e84c358d7630d233cc211039e076416641f783ee19e26cdc539036a0ef42ea4d998e3e2ed2573c71f15ce1b7a4a5cd8112961582431c6bb143900764318865003a218269bcba312e6323469b849499f7319c4a14ceb87562e8c633878f04e9306e11782d5036e052443e8c1b19f5202e67588b68f4b1a4c6dd880b053a1e926c0c56503be1582133c89904ce224242ac46110a92ec603c80d50cda29e40074079805e00c403c4b3181aa00bc117831910fa0b540cf866d011e319c2b88b3094831c7c25e8a41176225541e6851c9af324042ed88f298f721ec441888118f621e26bbc021003e182a628c53d18a12ff65fe82d29aeb19ec33881f904212b2656485d2981b08d460643c987220e3c1e4841294c32c1c53088c49ae304045b94d6f96be226a6b1c319006935860ee816e9abf077c0b74d598d8e1aec5368dd29a7f0784180498583c2261252acd0504e9251652a86ea88d325142344d37819e0ef2234c95d08d125162fa8944947b035c3478a3d159212625dfcbbf0dd134ce033808b00a934be327803495ff0bbc57f8d1d001d2bfe4ac8a050bf22bfa0d3c1a7118d2b261d18a28930b182c2ab89848bff17fc5644d2d8a7208a40b28cc897c7007c0b3899294e70a7c69144698a7217d41d18dc70d5229cc5f1839d08d1348e1148a29148a09540b380710049343629c85f31aea341e2b380510ac5341624382d096d7103c3bf8b6b006933ee34d822f04f5317606782d4986f0c7c3854ae795ce25525e7cc5311852ed66ac8bb18db6369436e464f863e2daa207c40f046e035c3274b6b81aa29e454dc02f0a022a6c03cc3ab00f1103e31c81bb081e1514531c3ab0bad265e53185568c0b1c74302899693ef08dc2bb819f18be015243ec69b045e317414147358dda1ba4181860d08011c0e2a28bb08b030ea443e87028ae30eac6bb42678b02225a0d3c735119d068e44d8871186e069c0d188b6834f1c7c5da41a383462dac67d803f034e22bc27b88bd1b6213846f388490f6620e442587dd0f5a1a0c54c85330a62221c45c8267010a) (ReplayFast.packedGroup 6 0x11c026844b08920e0440d861313da046c05880e2826f2c64442410b84521c0417581d105a5026e1188d288087068c04d87170e221c6434b842502160aac64f8043050a0a743578ce1026e0d3c119892f0936069445e83c91136208c45a43c990f621e42c98768846708241e441378346010c670809b0d5e0a7434b87190e2e042c2128c9f181e05b467f870f071e002c59f404381361c4434b87190e2e068c0858425193e303c15586b70ed6140437e86f9026e1dfc021835700a2003c1ff85290b821ffc24d81a5117a0d3c2c8889b0cfe22d2021c44b19fe08cc021827c8eff0fa41ab8387001e01a405b43e9884a1114225881b00d21514007410b8fe616dc1b28ce107d2042a3b5c01108fa36a4627814d0ed51da643787cd0cfe21e2387c747084a1a5c04d871103460aac17d8717089633fc60383ff0932171c2e085cd0e1e078c190821485570c6c2078c0d0efe0aaa0d1c1a301361c4434b8425181a2dac6a383e7884a0f9a31ec7fd13b10f9e27f863707521da424c85451b8504de09b80fb01fe1122155ca9b0069068e1f3869701361c5c388863d10e222f40d18d8f117222dc44382ab11691dde2d08b648ecb164c5b241a38346004421287618a72325a3a3c4250cc632dc60f43e78346004404d87170e321a5c212801516fe0f9c24884c1082615bc3bf471388ca21620d1c09b0e2e1c4438c869709fe068c31e88bd1172226c4438871050e208c45a85b702151c16034844a8c7b109458e8075053e279c14f891900a21ada0d1c09b0e32038a085c425122a0d9464b84c1068e104c1c540e390b21194459409b8d2e026c1f280e30e161dfc65840e38d2e0f9419180e3127e1c1a071c32312d5026e34b809b176a2dac0d1870709fe351a04dc697013613dc3b0409b8d2e1c1434b863d137e2af443888bd155a10c4236830317ba1ad463888b9050a0a8404d88b50bb62bb4323874701c600ec08587768c7b1a5c382863d109e1ad2382c70b0e121dfc28086fe8c7b109434b8507157a26fc2b786b100221404382832503fa18f42228449106a357231eccb7098211fc40d84130ba61a441a3838d0c771e3c0ef876485b70b6c544462b845a262a30bc71f0d61181621583ab18d5160642888ae8afb18d42eb43a58932124407c83a4860b00fc0c183050a020c7c30944ad853e2a2a182c183060a13fc1bcc40f00690c160c1803f0b0218141bc8305007e16a429f857d0c0a00fc0c18581006a060c01f863b12ba003c2568a9d18c1181601f81830b0210b406b89ca8b030c7431e437986f200d4389803e86f3060c01f86990a7e003c1bc84df0c7a00d21bcc63b06f216222bec1830a272d3401f4183807e14fc0c1448b8d7629b437443e1860e0b4a182c7130069060e050803f0d32060c2d681b7060a18ac30b8034860b00fc34c80a1030616b40db860512ba0b0430f813d098e345c06783050ff20dd4007430589be160401a41b787ea0fe42c44183814200fc0c18305046a34a424581b6860b00fc34c83e112b600fc34c851307c2060c050857d01aa04a4007830513ad15f60508d990a11144e0c180a1007e144c349848b0fea06de2be8699006a06dc16a85b109bd1fd64ae8513807e1214289461781aa15f60948a788a2700fc16081830142144c2d4888b0fea00d406a87f9001e0eac4e089970b9e01442be8616911700fc28985a90306028460587f58f5e18d40dd85d7091a0eac4c2887c8a271fd428948018e521ac23fcc127025227da3fac03f0306028434c84f909be302c2c0c6350376175c5018c14880707ec0ff858a8307028401f869915e2060c01980310d26257424581871771060e01f8713007e02841fa83f9006636a420140a1807e14fc01f80a10b02060a373c161121119b605780148b031c4c1d4863316f2257463384908307028401f873d0305131e0da85f10ba1060e01f85b10305121611a8d28830700fc0508a41030612140de82350d32131c26f80d505a60b5c2c0860d0cda0c0c45e88b5117e1aec3758849117220e4567466d807e1a64520848509be046c1388a5b0ac6158424181410a3e0df42c64581837a08d434c8a41090a137c06a82d3023626342c4858b1896120c0a08a2f09930df428f448597621212263c183046a34a401f4183807e16c40508a41007e1a644ae818319f6132426f866d098e003c2fb83ab006a18d441044c9807e1a644ae80791a71028601f853f01410af60108b0c8143132411a82bd0c0a00fc05083030c3e06f449685d1019e176416982d7173a22bc5cf86e71b4d132615e80a10c0a00fc2d684c912ba1602264c03f0d32132426f4713875218cc4c645e987e60fbc521457183620b4a15ec03f0b620af4289c729178a00fa264c0d500f2003c21684c889bf09244f689910b15132601f82c10926126458783c50756137c0078103046e10365fe88a6857b00fc29f80a1007e0af411a8d29046a200451f81bd0dc2251c16942bd8d320f844ad869907c21a54163849309920af400743e1885a3422050c0a10c0a19b401f85ad0d3214fc1f086290b120de420643e1807e16b434c8513046a187c1f045138c0a00fc33684c715ea003c067895d137912b61bc892a858308a44c540a1807e028434885410a86003c06b866d12e6067c4ac40a18582028401f84ad16060c144cb44ad8582))))) (q (q (q (q (ReplayFast.packedGroup 6 0x44457408d8956378a021c69f06810046008804309ee1c6c0be404380862e12045c4631165020601780330d3a184c29f84de80d333742eb40638cd607d42e8402d997e1a9a008c01109ee26ec0168045170500b6212801109ee12e424883a300862f040d289bb174624bc0318de915260d3c016800f1aae045c28382790c261484379890f0dee176445b88bb1a3620a43fd8cb9116900b6016803480c7004427b89bb1782069421284b9125e2e8c0168063006a003c08b851f070a004427b8425097226ec08b8043023e112413c8c07054602d2031ca93002100b601786391102003c2a387fe8023010c212801106ca0d840318069011a08b4045823301b2020401680d31a6620b2016c035161618dc0168cb6810300441b2836100c60234034808b01b2010c31c81370101036606c860a8117002421284c3104a022a046c01100d2068c031836106ae10940468139001e1d1c2a3822b0366058469e41398022018c034808d033600d2046c35706c202340cd8365084a00bc2078639001e083c115860b03c2077c40a82590886124a046c043084a130c0f78371163a24c40078077045609e4152825480d3018c00883610086109427f850100d208b403780350c72022c3e6808d15762d0402a848d019a00945ac80d983c2077c532408d996e11fc1ec8b58811701bc26181ef06e22aec09c8cc7126101a64b6801106ae0d8403180690a0213fc1b28043084a18e4007820f045609e430581e103be332c50b4069884a320400786f50a0d018e1bc808d01b2010c212806900c634d41f486370b8e1da401a406380d2010c008808d03460d3c1b2837901b208cc3ac890f084a022c3068637006a034c249849b1a9220a441787fb107220240318150811701a41bc80430022023406c882d06c2010c6138abb004a022c09bc68919d9022e1b0836500862de44108035090e022c52c868d19d901a60218069105902062f18d0b0cc501a600883650c720d841bc8043011a33b434488210d1a34d40d180d90466109455d8069090e015404081368467103c43741a3884a1a7411986130a7e18c44978d5704c104de1a78759026e118c65641378346244409b86a70b46243209bcaad1052209c3d087a904c604dc44b426193da137c1bf858e811b010c416804300220d941bc84ff01b2140401a8639081e0d841a78c2715760094240847f103636fc29486890d2214fc2ec878f03be2964487875901020234556872d12261c2435383031052209c3fd87a90a9609844474379808603642618abb1059036638280d9033710941f380a281b3010c416842500220d5c1bc800f04f2036432787050336010c37e475991fa23bc48185db10651d1e6e686628dfb0d944878361069e1094613802503463524414882f0ff620e440481510dfa18343a380570eb2126c031c0630a56297c6fd47479a9220a43d08aad0e8e221443c47479a9220bc40488290ff62444556852b1bf6153c00c8c6f05ba34c237ec5471736176465c887911461bf4478437990a200441b08c27004a010c1b280d90e0a066c4878357069e10941bc800f0a8e00d413c81a31a1635242ec88290ff620e40a88cb91219036602180110e0a066c1ab84250986124c06c80d50192003c49882790dc22ab416b8c1f084a130c1b2890f0eb2315402b88a1003222ea06cc4250e0a130c249801106c2036400f8c270e8d0366012867f01b1066e1ab84250d3a08cc309853f0c6224bc6ab84df06fe066a382c01106ae2144382800f0a0213fc2a380350c72206a382c04300220d3c1b283570e0a1dac3ba890f0a0213fc1b08425184e1d640128057001e151c01a82790346342c6a489110bb220a43fd883902a232e443c88a30c8e23c2419c8fd10fe22a4477890311ee248c5504775881e25b23b5c043002220b426183570a0213fc61389310db61be46d547058a0213fc34e8631033625b4007837f0ed50f663c78cb28023004402183d88c0b176c29587750d950fa634f83fe8023010c21280110e0a20b2008c425002233fa13cc69f181d018e47688a3106623c2008c3e9154e181411984c3098232dc0218425089621bc008876100c6028e01883a918d5018e487801108262b8c1c580a3015a0dac1bd8347001a0eac5a5818d0fe209e430681a31a9220bc031890d1012318a0d1c1a311f9221645188f105ba36da437c3e71a5d181611984c10066103c20980110c0a002c4374605806600bc2078605084a33fa302c011084a112c1c580690c0a0dea440c02f081e0362437c37b07150fa655383e910a3010c41643e992da18e440d854707d11ffe010801f1042182c1d58daa871b10141f7851f01520e323fcc5ab0a6e36023fac9b70d4d1f3634f83210e5a1c223b5c69d0ed628d20a8c15111f11dfe1ba834c8ed715042a1800e874b131c22c415191ea21ec4528a0b11d500b65cd842500660ea41d2800f0ba600b4037881102a11da606984988e1f14e46c043e78c6e0ea44c683e68dfb312453b85d90936173c5d1849307461bda33fc4c30bf635022e0c29904f9156629e81630ac50f2618a86de855723c42288880846718c434e87070086130c39640518ab201420d2c7151601068e4778903115222545ed887e809b14dc1af8c511a71010e34b80430b621ac438c84250a7e18c44b485890b160dd41bb814b001e) (ReplayFast.packedGroup 6 0xbec5bd86d30d9a2e2a369c837135e1bac5c741f185ae07c4176828083e30c0c45988bd15b630d436988f3110623ec44c883d0a5608640f849978d1e17441f985d4932317442eb83c7075926161e7844a8c970c5c325440f926a103c5f7497385a60b34090832c92db183c418496b885e34a24adc4c5007d24a64948449180636f24acc69b044e0a6c3b7802f024a06346084947885626f230dc1bd18090c2e30d830b0dd5250e2988ba8927f0dd41ab838a925f119c4324207806a061466e8635040d24ae2a18185169e162a494ccab19e9248e03b8913899e1122214c429084e003c0b28b5292232ad449a490d806a062c57841df90d6369c434416b83be05aa237c63308dd23e6349844491d3032424b48dd95de00d246dc077089923661bb8b42918314fc4d448198b3a22da3f0cb1d08960f3c08284da8faf1b0c3628763917e1d6600888b08eab32dc59b41f38dd207cc37646af93a200d22d3c4eb0eb115e62db888b06ca12045ee884f0726146448a844f0d1e2a7a19bc5390be61b6c2b083cf066d15d62698af28697174c4a68677069610241d643f98ec61e721aec7b90ba2174c2688a4a83a315bc38483f90e15060e1e88444811f00cc196407b85360952037c183011e01ec177842900de29940b38ab70891023e047835d0e3e230a0c1c35d0e3e1c440c1807b011e0bbc0e88574830701ec005800906ba1c440c1842515fd15d603d800904520bbc4e980450aba1ef20e8c8c300160024114806f14ca09543de829b0046077c0e8810b0df603441968033067f0eb42e9407b86ba01ec38f808f118501ee03d8a05067e127c03b8755095f157c227433f867e01ec502822905de12bc2ba802500ee32922bac35d011e0f441e68a89002a169c3578392895f0d7419f807b140a1c74388871f05de2ae42ba822905a6048414d884f0d5e1aac37d832d1a2600cc64e84af0d1e162c57144af888a11241e88908867f01ec2fd8a0480f70d74388808f04520bbc36a85790fc201ec0d1c1b5156d01ee0d1814303a2003c03d810307c2095429d86af0d560cfc2b0407b801e01ec01282550f7a0f3c3578ac286bb0bbc36f84af06ba1d2600885798986060a257c2ef0dbe128c114800915e60f8600f87d686bb0bbc36e86df07a6128c11487e103aa2adc01281a30206050c3de408f84520bbc14f89cd04a60954182807100ce0d740e88025011e1b741e986de811f08a4177829f04aa01c44e6830500ce0d74129814303a21c4404783e1005e24c40078545004a00c438e83a10b9e18fc56b830687c308a406d8bfd065a29c21aec22905de15e2047c7110e3e0bbc14f89cd173a08a4177829f04aa01c412989cd060a019c1ae871f0e222d741f0808f060d0d7611482ef15720b4c18c80da811f1a6c11482ef053e09540338071139a0c141298d2302ca127c0078a050a760d741e285610b521dbc04780db14e20c0c25785ce87c30a7c17789cd0e3e2f3c38f88b3053e0bbc4e683050e3e105c3888b5d0e92230436083e08e9308a4177829f04aa01c424d893114090f8642487e304520bbc14f825308ea02e41f045a784520bbc129825510320c1c03b857999b22ae22bac5f907d1128e17789a087bf176c56c4241848208f407581cd0b4d0db64ff861907be15e212fc7150f72103c36e41758be614e42514111904e1ea40bd828f105e20242ce85750d06098c12f81110a6215e40ba8743010602141b6872f0e9227ba2f1c5e30a950ed623c83b50d95178e4ab85e2914f16cc50848a38e42133450a48a19b360092445c4810fe5088e2dc8222910b2e2426681e10f7122062058b2690df13342244851899a245241dc3650b6a1fba087c5f7021d20ce08284dc82331a6429b8119172120962af8821802a0e4a40ac68d0d1601dc49447ff90961bc23c0c68d0f011f36571803116ae04d628e852501fe04d23bac9c30d4d1dae213835f089a1e3c2b34199833231b2335ca810cd60a7c3894769803e136a3acc6ed0dd22cf4181860d045214fc20087479656367a335c5ad0cd51c166eb8011082d1bf62ec8ade8df70b4c16681210ca11be618182cd0def36c444d4417882e2b3237ac8bd094a22ba379cdb116b519ae34c86b10e4622ca323c647113519960cf8c5f059d0f2626683c88c9f2ff419645f19582226a2b8c2350ae107c646e8ca703e1178e36f85fb1569170622583930d1e10a433288d906dd127657088db11ce1274466454b8dba1b6c1788ab48a271e3c5ea4509876601d436c83710a0b0d84227434d8d221a4c1a645018a0a004428440138022004a04cc00b013113fe29b85ab0ac113de36d83cd0a4d12ae1f683f90a4912362138429001d12062db8c5a816f01dc14f8cb5016d118e38f86dd0db6103e268837087d308a412a8a4500ee28921f3c69915290de63498c028683052c34686930d220c9c2c586350b7a270401a42978df21bec09542798a720ef42b3816702ca328c1e2802484672e243dc8101093d02d663f8b108023004405a8513046622ea130c5f1107619ca124c1670ac508ce0088c2882fb184c190817c837f0a5c42c41a597ae230a0d1cc8b1bd9028e1d486890d162de42eb80a3001206fa0cdc149031505f6680861282a306d42e941398a86203209bc227011e170206ccb2311fa168c47640d38b5214dc12440b596da)) (q (ReplayFast.packedGroup 6 0x285c2af88db0d1a30bc34d86f7117e22f406b84e10de22d7428f83fd019a22e206bc68d1b4e0b5c43e858081931a6c34583bd0bd61764142829f109e1ab435588bf0192248c58480d707fa1f3206bc8b7019b183c2f8884d102e166c32640c98be617ac45f86f700aa329c2ec8d9117ea212c42487ad107222cc45b8c330ec22662051c6a107fe303c007406d8e522a3202ac5f700aa109465b891480ab2dd45e080470bd6028c02388bb008e01542f980a1077a17dc599801118ce01b423689470a1a176406680c91aa903363078599107e20dc40b89af0c9a1ba443383fd09c206ba064c56d0bb21b2c60b80c9096222ba064c0df08be12d2051c8c908be23f203ec17f12960952036cc75165a22aa035c89d1192233c36e8889118e31d41108dc080ab17ac02380a10a720154035806d075217142de807d006a06140088a950d1a054c0b2893280fb01b42de80550bee319c1de8539025e13e4648868b152a05042d58a2f09921622036c0550bee319c050853900da01f42eb8bed019200c427a80a319a9032601a8ddb152901f63198271006901b60dc857c80d701542fb8c67077a14e42128dd100d623a41ce406b8bee319c2128dd100aa32442e28035030a111429c80510abe0d040a940558bee02841de805500d6003c0368b8280d710941d5835f0ea9015602a81f7001d01562fb83bd008e17cc2f580a10bb214e40668c67085a124c27c801109c201f434686a1019201ac02a80970266041c37b82d701ae240c6d3890481af138400889bd119903266b680c908be21fc48288a901ae2252064c89d10e6233c36e80c881af0c24064c2dd1b4d01f6008842d1ad61a52023c5f718ce02841de85f30a7201f4004842d019a124c494803f0d3218ac34a8a8d008e145c17d810680fb17dc633853900fa003c2158ba30756349c494803f0d3216a4201857c80fb028400883bd0bea032403e822b02ca285c14f829b0502035c01f80771705035e0b2822b0a721a644c585a912560f9c04a81d7025e04aa064c5f718ce02841de85f50a7224240648b83007e1a642d483410d2a123c1ce863319c60c9a03ec5f718ce0ef429c807d0d16109401f85a907ce12541d485bd15062e4406b8141006a28bc09784c887cf13e427a8489073b00d466e857c80fb17dc63383bd092e374464885bd006a035c01f8c9900fa2e0a06bc18507cd01f62fb8c67122a01f2050c0a101ae0c12050c0a1077a033c00885f71292319c27c84f5006a06ec20683ab12a234641ce890508be2e0c467439d8142252427c84f5077a033c2fb8c67006a10341d58951037634642f984e1073a240c466c45f17062332206c40d12bd26f66d38d449293035c485494780223512206ca79131226321cec5d9075617144a882d505a6040e1818dae81af0ef406785f7084a32dc24b83ab0b8a25441698d19013902861de80cf002217dc33180a112160ef406780d70c36041400885f30bd617dc33180a10e4a291a06bc3bd019e251c4a885f70be6359406b800f0f1e040c216840c81af35944ae83a9093203e406b8025073a003a0ebc1d700691e5e28684e30f2e34aa46bc60706ce13541ea47978022235a3c3c427001d1df603a877c86db086429582870b2e25220bcc59702f61e1c3d5880510920684089817906da1e5a4ddcbaf05e2255c5d049b785ee2c824d4c21902be2f9a486c6990a7e18c45268b4d14fa1c741e5831d121a14041f8898c934727f411e49a18252137a059c075016521b64368886929f26bc2f849118202077412882f890d708040c8413f827e21aa148c859052221c246fc0c705a921b646f8870811b22f459688af011a22ca38ec53f149a18c453e81290a0207445a383f514850cde2dc83368dbb2c1c467434b83a607641a543378bda0cda1e5c70902521c1a048c091001d0cde38e86db066e008c1e5871d1ae90cde488871d0db61b7408282d7004a0dc44aa81d90cf6104419b46f189d623521fccaad07f222da19bc71d0ce6183434d86970dee1a6419b894f16ba1ae41428c5716c21bc442587a30f5a1fde55688b712de21b43fb888e929f1c745e88b7492231c7435843378b661c7419b45ff8b6a17fa3dcc71f0da7118c48881e117dd05d60ba86d289b31f4423944a3956a1ee21a9c0110e2a136213cc4a30be624d44d08353020a09e24a5c06b001d1ace27d86b2914f10bc628487d853e33a23ccc539114d1b4e29c85f313421b6c082802503ba28e20bac5f90db6260c1e781748d6713f401a46618b52252a0a7c87d17fa053c4a7465f90560fcc2e8465981ee29e211bc539181a284c5d38237162501360268ba68caf1adc35a85b90e511916330865f0a4e047428e4625801a0024650857f0ac50a8e32286ca811f00c404741f18bda07c445e426f84520b4a0f8c1f10c4222fa0f8c6210c3e17b457a85eb0b7a1894311803503e209bc08d81290242196432b85bf0c1a176418186bb116e0a0416986930d1a08a424c82a30d661bac50e884b09361d040838799093a239445a80730b2a346a151c68d0d620a8a199c22106662d6a137c26f0632226a137c8bd117e0c64596860d0bb20c0c36986eb143609ba369c319165a046c09481210c1a17641818a1d0936041c6a1879900ee2b820f8c11b0252196432b860d0bb20c0c16b878f1a861e6465381f10632) (ReplayFast.packedGroup 6 0x149426984cd07121c14058800b187e19bc02486950a521f5c55687e50ef61eac3cf87f684f30f8c38c86970d6a0a1454688b5034a09e445e40a78132029c1994277840a09da053c0990e321a5c0188405095604d405386b486671bfc09283268133026445a86970e321c244f48aaf0d6a16c414282790da622f213cc011113612bc42388b1116e221c0bd841f0a560cca04cc7190d2e1ad413c8755076e0f2c287803505422d340fe8285155e16443a288b500221b945f7835d05ae1764498878f0266040429383830712113c0588705013228cc2eb85290ec2235443d88910e6626a23b0c7e910e11d5655785b90e321a5c35a82850e8a2d3445a88b910e21a5c38c870911361d5445e82dd0fd222da3aac5db11791d1634b87190e1209e455647098e121c1c18e86b280871c1c02186b28e7302ac27b47338d8a0f8c44d470d8e321b4a379c22b12d509e638c81a482eb09e40ba46f18a7e08bc6d487af091a296c0de85e91b5a00d468a87c28d970a641cc46af8432057c0bc87e5082a0db2356c4a915d51aae38d862f0d661c1a08fc6b30e19012e025811f0011012e025811f01b518664ff86190e711a963db827a82270a2c10c8112847714ac3fd88390fca276411d86cc816b015405180b50ac5028e29f80a28cb30a74545464d8e222432325ccab089d18e614d82270d32061c31c409b844e1a6404d86950a82357231cc27b133e18ae09280928b7b2e8c2128df3170516660a0816889e313c44ea45698b3625bc3418a568ab700e429c85b713f5069634d81a5064d14c62d9899c8a2f0d9464e841313f615a40118c948a2712045ee44c98a763572258cbaf0a2624d2257c303064d128e14d865687cb1a7c1f2435d97de004436d84a309a6074c1ae88030d12143a1a5c0110bda188450a84d3156a13441a58bee892b040449844898d86226a216cd8904b110ae5a88165091910762888c3b12490f9638a81a507ca1acc385440d911e167c4494091812203146ca43fd88922ce43ad43b78e222bf21cec1870683123434a430f8d060eda00dc6a500350c2e12e86f28467088461041f98d860c2a031c1f900c506be115834082ff133411940d1845e192a065c631149d003e065800e818b0314007407f81a2003a033c067001d014e029800e809301240074045808a003a027c04f001d00de01b800e8017002c03f40db8016036a004c00901b5024e0048092828b216c42e874510d1050e37a88b0819b265c2f98039120603342338868819b17cc01c89031afe17cc01c8903077a355405ec073099e288a030c951142500e601c839d00c101ae3748de71ad101862f988bd00d621c405e803902fe17ac45788b7117201542f985eb0bb214e456580cd0b36314c00a8060819b105420c8da9113d018630785b718a6329c42c88b100c21294642878d107a0ff43ec8bcb072502f60bf88be807317ac0bf85f300d601541de85d9081a03341a788b9028622f44388ca7117e22dc30788b1115e221c20b86f5190a166c187821902f60a1c535841d0f1a20f42998531017a1f643d68733087600e461e41438bd617cc035817f077a103445c8055194e17640d740cd8bd622e42f585f300d605fc1de85d900aa103406685390b6e2e9c2b28145028610ac18186590df110ae2ec85f300aa329c0d740cd819a2d12206c3650902222c5ee82a114561ca2066c8bf117a2b4437b8ca71aa61b340668d11106e183c4a7417f82fe07dc5ba43ff986e00d20bfc39d02fd0f9e0638a78873b314c2db8365002a0c8e1b7876082ff07dc34b806b00aa0ef42fa85eb0a7216dc44583650ec20a845d38565084e01cc0a1844f0f1e03e430d817f0716324c1bd83f70bad02564bc8094851b01cc058422d88ca214a0d2c3e506461aba035c06b034a07de2db8aae834b035c115822d001e1a4c1de81a500ee246a0d2c06b0d2e06920c2c859051a221a06bc06b0d2e17d429c818501ae07dc51483e307ce0e7429c81651a5a10046a8819087cf18e431b85bf006a0c7c16643e38d2e1c64193831f063a1aba0fbc5b703ed0e763a388c2868305940a943278e321a5c5be8709061318e435941f780d62abc06b818500d61a5c2fa85eb02fe07dc2b78cc083ef17ac2fa806b0d2e06140bf80d7002a07dc5ab8ae283ef035c00a806b0d2e33dc571417f88260fac2b78cf681af01ac34b829f01ad01ae035822902fe061614d83e3184505fe03582290bea29cc00a8a2900aa17dc1de85f30bd617640bf818503ee0c0c37c8a710376242406380350e02157c2ad8405072507de6538b09035f22fc45b860f0dd6212441c88bd1162321445740f381e604bc327418580ee133c257870082ff14e403585f514520324539817f0d16230c4da878682ff17d40358a73145208a41de8a1302fe29c407c8815118505fe0358229142617d453985eb002a023c64e817f148a1ab4571417f8ab61d8446140c9845214e40de816515aa35444b9406b80d603242f985eb0af21ca45ee406b819217cc02a85eb0bb216dc03586b681af0f8c35b406b994e0a1414d86f7117e22f406680d700d61294458406b946201aa06bcd11118d03365f08a1c819317cc02a8ca7077a17ac2ec868b0d1a1a6c064849b1916157c37b88bf157e22e445e80d7143a183c37840c98d1a1a2c02a83bd0bea17cc2f585d90192))) (q (q (ReplayFast.packedGroup 6 0x52e01f882b0d5104c644d803f194e22fc5f68c9b1822061437b80d3910e22dc5f08a52816316dc29c80b1095a00e401f85630ac20d8c1ac8a73015e03d44088033105502c607085390b6e0fd434c806d016210140db81c706ee18cc1fd40b187ea314c34c85390b6e02c45418ba5117e0d1c29c8305114e20ac329818a81630fd42db8c5301c201b406983750d3214e431a8035026206941828061085e01245d38c7d070202c2069c6990a7204642c68b9101a6052c312827112d50fd629c85b7007200fc13cc3f50ac503862db80e104f214e45f485f307eb1fb42b0865f0ba909e60708d1f04f103862db806f01c201bc2db853917d217cc07a856110560d8c1ac8033102202ba1f0c03f12ba262a1cbc22f0b820e4c60384070cca03446b142db85b60f7a1c7c58710250da611384691b110b6e31e883c84cf0d7c0304247884e1124222807312621e22111cbb71135027603a809c841305ec143815f06da2faa100c5d90da1073e3ad8448814f1a6c05341758e3e05d20cec1210011035e1148747037a253430d40af8ba217541f983ac814f08bc6d48b2b091a296c0de8997075a0af409a40998176226c00580a6810702ec06b86b10106152c231839681072a3405d800b010600fc289880a8107002c45f80bb117202ec5468be1116222f4358869b0d161a2454680d7015e101420586b9050a0674438829f109e020c14f8580810702ec00585791246099c00e802509d620c420f8083109602643ee822108b6226c1b5838f105609d20cec00b01761ac434d868d0d122a3406b86b9050a067428981e8833b08e4275883110961eb440381e90286221c45b85631ab215a43f682d70df105ae16686fb12e608042c540d78176035c1238a8d0d62315c01c81e903ee0d1a0b4c2db007d035e057840b0176002c06b8a8d19a21d3401c880a826b36b416640d7802a02bc20280bb151a1ac4668868d01ae0e3c1bd8039001a1e3c00583e102d6096454784cd1015035e3468a8d0f1e102c09a80d717de0da431d8556826b1e3c006835906ae0f840b58a8f04b102be0578015041204d401881ce815f2a3405d88b90d720a7412380af001605a445e8039034a0aa40f4819c82d31ae40b4851d0a4e19b41044169815e1e3c2ba40af8d7205a4057851d0a4a03fc012866d07221ac40e7868907de0fdc3f840af8d72082400a884f015e149c54680bb0446185c2a5839798ae0d1e6f0889a844702ec005822307e212ac4b286b0844722f424d84e10d621a243468c571ba61aec42488391b261b3c16b89f90aee00d20b4c6b90176002c1118393002a213c67080af1172149c26883c5151a069445e82a902d2315c5ee819c82d3008c52d81e902d22bea111c0210d720f3c687851d032602bc104cb57039f2a3457140bb8b721c8c20883470176008c1e88d7481770d1c0e784e30b721c8c35c8411041202ec28e80af026204cc5ab8223006a0cec513860106d108261a381cf0b721c8c35c84e3053a091c208833700161cf44f1803f0d121a3441984dd003e04cc6ba85250bd6329c1b48209001a2d1c0198b05011e19e2104c4e1082e142c017857703b622fc3068208868f273c39184110b721ae42718397015e14941fa84e10a4e073c14e8247066e002c39e89e3007e2cfc1a3868d18ae329c20b850b001a00bc0948123174e076c306820909a617bc4f542098dee0fe43ff41cf89c616e439186b90822278c34581cf089602b41cb41cf8e46278c34586890b721cf427186b90822002c1ab83610412088c05680af170633cc29281cf006600bc28541cf83b612ac1d688e10cba073c2ea4209841200cc1fb81da89c7104439185b9002a1cf43e644d388221c8c51386790cf5132639485128513223446888770512217a257cd5d04a90f2638f86b5099a0f246168177089e1ce44aa4289883e0a2410c8970816f22c425088bc81670a7c05b80b28137026c2aa43ff8d3608bc38184250d3636a46078d651b86034424b841b006a30ac54b43e38b522e321c4c38917fa124c24b83f100690e2606a89748667301c332425b9596240204ec25b02ce0274225825506be362212dc2570666096a078c4e309ce1d8a000c065000203c21c1c96d14a227ca1aec6c10c2a13b44d841b1807e10940d8888704cb308c2db8cc28363097413281b11095099600888bf04ca01bc6b74265802222fc01f88bd0d760e0c1ae41b1807e06c454988b312321c4a0d8c7fd04ba22dc00888bf007e0d3c0d8849b088612e426188b3117a139c35d836506ae22d40f48d890706212441c86cf05ae09640aa89a6836322dc01f8425163a1eb412e8425002222fc42c8357089235740d8889b030a08ca0d8c01104ca28a40d880cf0c3509961e88d20836308a412e8a29004a0ecc0d88859030a1be404182648707109459e86ed0e6a0c0c3da83a30bde130424b82c31b850d766f288be80f7089c03d43338d221dac6c44325956e0bd419243278a7a1322192c4d7156e127c0b3832504b21a446c4835f0acd0c9655b816709ae127c22185670c121322184c6b307fd09e65db8305113507de38f85e283ab075416841a59136029e6f088be8133374c42587ad172e098a005c1f701320c2404c8327040a0c0c05387190d2e1b9455786b5151a0a1413c870d07c6226c0d28bef064a0a8416b811b1906) (ReplayFast.packedGroup 6 0x1a640b486970d32202a0adc699090200fa02cc69900b2096c0d8410b8f0a119409f40598d3200fc2408697117e016426181e90d3200fc02c8cb70d2e130c5db889b036a256c24d88bf0d361a34345868915ea131c12484531276183466286fb08fe121c0c88d1505ae056c5d887c1060636543ad8c351b21016634c803f04f2120434b88bf0d36042c0f4805911361bdc3618bf510e2090c34c868b109222dc1b688b480b31a6401f8059049d042e3458699007e112434b868d066e2edc44d810b198a03546ab866484f31a2c26089de84e323c42d088fe84b703c4459410b8d3200fc346868b0d120e94263881b1a2e033c1c4810102150166179868d0d161d2402c424f8cfe0092124c68d0d1217542eb8af503e2237c66242438d36221a11fca5b078a020a07fc0ff0a49083e33b8cfd0421080613f862b04f5010e34f8621008507ce681827a83d7175c1f8899083bf167447a41d788be16944644047894a106435d85db008d041e6c4869300ea041a03ecd8900f905a638f816883971a3c29e853b0161071e2c88561121d031e0de81b500fe031c1d08024838700bc018813512e506de0118bec83531a740a54185864a11341b3835f06e210b20b1c7210695052e38d86ab0c5e18b41844145864e11320a1c00f004904365f2835711f104261ab8444820f0d5c22540c38a72092204fcd5d089102362a283ab058609d463340658d16278202ec0251956277a02cc0cf071100f61d589508003051400088391892072c35f82dd0d9e0efc02e87a10af60a4c5728088804f123467940018f42086c16e824310721afc36784370f420b745548293011a232c084883918921764000853914fd00063d0821b05ba090c41c86bf0d9e03b45548001086600f4013809f00c9009e41c86bf05ba1b3c62483bf020e1ecc10d87670eda1dcc39d812d03862a6447982b5061a11c406140018f42086c16e824310721afc36780ed18920efc554808d0fca000414a805911de10d4597400184361e8416e824315520234000829311dd000641c86bf05ba1b3c0768c49077e1ecc10d812d01d21cec3ab87790eda1e5400081eb094a009a084c05d020e096a02ec1070c8231a2013c8390d7e0b9416e86cf18921ecc10d843300ba1f94061810d0fa6283c01389aa820f20e435f82dd0d8e00443678143021222e441c86bf05ba1e840a2814b043631244cd823f00ae05542ed81071169052e11c8b62828b023445d41319192176c4624109828a20e435f82dd18921764084871b0f66086c3f285290c4217440d481310cce0ac2098c21b05ba1afc3d981090e3620e462485d90c421b3c00881310d8e050c24d84fb09fa083c415848d08890516008812f883e22c2084c12f002220e435f82dd0d9e2c6c29c808d11ca1b1c24e8293021104c62e985cf03521a2453382b0825f004404687a110721afc16e86cf0af6239208cc1b71341023604688390d7e0b7436388bf01c21b3c00580b711650236565808d00821e8416e821b0e4604bc45a85b30d720a144cd823f02aa015c08c412f80821c8c3d08bd9103904662d985310d121a2c4898992804f009c061408d823200fc37287a110721b1c11c82a9011a04bc50588b90b5a1c8c35c8285103904be01f86990ad61e8441c82dd116a2ecc29b8c490bb2158c0aa8bc31551046641c86c7028629da085c68b089104261b2897a820f0d94225844f0d1e126c100856681e712a43ba40e1802222fa06fc5ab002503266a686da818b2574082810111d20eac6ca40b58972035427c884481631d6c2254083801a151c057406d83ba0404012405592ba370c24b8ce50711012602484ad0b01014e61886e8809300dc405404795460a8c41b87c508ea176c5518837135e20f43ec86e90dda07cc30a810d124e1f3c02383b106a20e6a023c777087600ec5f8403780a61a6c02380b101c216dc29c8037007e0c1402a80b505f6341c27f884312ba1fb40b180f506c61744012848f090618d4083806d025e075a01bc047117e0d1c0708ca70a72014c34d825d0162011c2db88bf1b5208bc2178049174e176401c83bd06b2003c01b804f01a2075c084831905aa0b3c2df82d701fa2e44095836b09c222bc20b80830dd207cc67386cd107a1f74230886508b618543b84083909220e43668aab0289014e02380b10b6e22fc43882a11596226c182804915ae00e2024c53904f1011e2db80e1184604c434c88010b6e308c09880490b6e14e40b28563008e1bca024c5b701c2308c02486f7113602c400a80f302621a643f9808306d214e445f83e102320dd41bb8c930192037c12c805302ce009406280350c6a100c54185d102e2176445e8143030a22bc551883d0f5a0c2c42a40df8a72093c4a583bd0ac5014e00a80f306d2014a064c539117e0b5c12588330aca158c1be85d9077a03f428f84e11b4e2aac0ef40538a7209640b380f5004a209428c851b020d01262db80b1002a03cc0708c2302621a6429c88bf058228a4064811906ea012402980de81e7102c1b1839281bf0aa41b482391452042c5fe82cf004a062c18180f301be2a5458481070c1a126c3ae8863186a178465d41318a7200e42db85630ac2059c0b2814b06c600941ac808f026228a40078a70826302c40708539007216dc2b1856102ce05940a58015026217441fb83ed0721)) (q (ReplayFast.packedGroup 6 0x5e602388af137e22fc35d88b7109621243d688071072115c45a82430396126c5524147845e004c21280b7181a33141ff8b2b12b60be465b4041806e22dc45f804111361aec09c8641008e22bc11c81a7116a05e41718146834f02dc2d98236828f0a1c29586ae827300dc4598139117e00444588147116a057c0fb4147808e156c45741398d8e011c45780370dca13240f4403784721b1c00588bf006e04e405d81a703d104e600588bf116e00dc35d8887050e04e4320824f116a14ac0bc82e30d5d04e64438287116e05ec10c800b117e00dc35d8239016e1b1c0f48be11596251444d8303027200e429c81d5091a0d04030837906be133c6558567036a051c2e88a7501b507560de8ad5057a020a0d3cacb11360d4409cc0b703aa2a4a01bc139008e02dc01b8531119100de0058641006d04e602386c7001602ec0d340678a8615040338138809302dc3918648808f10c45b6800b016e011c2988036808f2db405b839b0d8e10c45b6800b009221c45b6800b008e31a444d404796da002c45f843101760c1445888b9116a13ac023418f831e0644435820308010ece1ca8a5a85b72b540de819d05a507de45c88b505b622da04cc8bd0e3e02dc0fb8a1f013107de45e83b30dde02660fb809887671c7c05b86b5081e0a821d2c52b0e7d0e6e39189e285f32bd40da8dc30ba603446d042b386aa153a157c60103950a4e008853f0c62162c2c4837706ea26440cdc1fb033508ae18d8400831708ac5d5404d890a02dc29b85a90099020629c80b70b5218c4309808117222a0c57c8c930b9e1fc42eb89db193611f40c54265870e113a0c1c79711c505a607b804a823b00fc2128264807b10942618b93019e0abc01e816881531b5c266810103c2009427b83cd0a3a04741e88445084e060c67c851d023a0404012807501520be44408709131e2cfa06fc0df0116133437040df88ce24c4039885880bf022c06f810110a2127c0bf868f084a1234215844100be31342b085910d4e08744138875110626bc5b48bf31061037e06f808a843b09f402b868f087e159c370815505ae2eec35340078d06087410f854f000e0aca06ec4d5156e130c4aa80dd0ae1072e1b281cb14fd08f6149823c87131a3c2244381891a11221b6c26308aa27d21b4c377080e0e4211ec5a302be1fd208fcda5023d05e60af8219050e08f43f487a10bce05e2191c5b706450d4629c8039014d0d1e1a68950846310bc283420184620802191c36506450c9e05b8229037a0d02187c0b7143e041c284424386ca222c48a85b706de090c227430b9bbe113a184c48d08990bee38a84b085e7008c3b442e5844e09aa16ec2270d950b0629f82c0813b01d404e88570919026e04d863909190b0631985d6856b1b546c58930856314fc58f41ad9afa06b2147c0b70a0200d46448b7c84fb113c2258ab70c12123213cc5410efd099e2d0859711e9093e05b8530848702b400a420982ca1e620ecc48d1425067e350858a824f01dc1de410b8d1e271c24640df899a2dca05ac9110acd0286233886080f328a45fe405981de12d2009c013084a01e41d58545138232dc0da827503c210e2028ccbf14d1004e06a80a1108a198c0088951033e06d40e181dd0f1e0c6402c80130d12174402881530b0a1a8a028c0d50142198c0da8845002225440cf81c30f1e004c34485d10c1a016426182d7016a0494181849b084a36543ad80111b2230d45c7401381aa028442284c3016a2544331819f0022016439381b5038607643c78125084a12640288c0d0d2a365429f85c70eb6004c339810a80b3035405088450986198c0088951033e06d40e182d7016a0494181849b084a016445f8c0d1b2a1d6c6c886bb018b1b3c41b89af04b61bb2050c951084a04a40938523018a2702028c0d5084a037c02880a112a2067c65b86631382049c062c0d5059e067c1d18a79018a0092050c0a112761ec416140df884a016406f8cb713820eac03041d5884a099a06fc059084a099c212805918a2035406f819f0d2208a40a3856703c2075206fc01101aa04a4422870f0b5216cc53a87ca80a3109406f844b01aa04a43318125084a01441af80a112a215646ca40df81aa04a442286630886037c387415b84fe09f40b8815a838b2f940ee81610532019c1ed8ab30edd05a62128388825f1a0c41387a9051e04441878ae90ebd02de12788bd02d222cc2748059049e02dc34c88b70d2e329c12188bf0d1609e44388219025e190424088b502be0a1c2cb820906da05e40e289a284f30ac4127816900b21a343458278856305a40714295894222ca13cc3b300ea1f82127c243049e088444d806f043221c2127c69700b222fc12786c11161093e19b869700b205a434c824f117e2d746f2884b082e1e7401b88b50a5622da127c337025f1a5c02c816916ba22fc34c8de5109604bc3ce88b70a56120445a4249883e21d20bac5b716ed056e181815a82d3016445881690d2e22fc34d869902ea1bdc0fb824e82eb1a5c45f86c1049201640b4841704861a642758279066e1ee45f08871043231dc2958175116909e634b88bf02d21a64127c0bb006e07a2124c699116d06c6476833711e105a605d8697117e1a64240816903d1060e3458cab030600920b4c68b10de1c7c26686db092a1b7a0adcdb3183901660ad80590176) (ReplayFast.packedGroup 6 0x12605b848d12ce14fc2948951009600f4181801d0c1a172405182d3063e04945ca8a7505ae22fc3ad8337117a012445886c10512128461a404b807a22c403788bd0d7a02dc1148b2b06060074025868f082a1234193861b05ae28a417680d70c1a262410280a30062046c18f88bf0dd6212441c87e3018a08fc52d81ff072a0f0c1e0851f04b611cc2508b1b15be176c471866b06f635ec1c540c58dfa22f2025c0b704522cac00e8c0d17ee2a1c6f98d95024a012c05180c5036a0aec3de40c584de174c6578a2881472504328404b8b9a09bc51483c50786113201ec01d0022004c196803d03fa09bc51483a3144100f605b8425181a00f445e801300220c0c00e808f065a19440258845092e0eac0308967013614fc0518037009231ea051c0130a01012e00888bf016e1094606803d117a1aec24d84b9196e25fc0a782d70189007605b822f04ee00740088425117e2cac1ff80a31426130c0a381e8803b007413b804b01571c444dd404b84ee032424680ab003a0c6c005822f016e0bcc07c810501e230443c5804b01ba0b5207cc31b045e055c4f880f900960a0c06ec1fb04d60632064c0ab003a0c6c0058277045e037406440f1820a0c02064cad50a8e06f44ca40ab803a0c6c11780c9015608ac56a8a79037a250407b8d150f16033669f81d4815709dc00e80b7045e2cac064831b0016123404d89691426327c078409b891a073a00ec01d117a026c0558277045e01bc19b816d049e0bc42fd81b503c606b410a40ab816e08bc13b81d90137007445e833704ee08bc05b809b1302017c0de80cd0156280204dc09b04ee08bc00e88bd01ba01bc0a6c1031ac20bf40b741038a8e01b204dc01d117a0cdc04c88b1117e1b0413b822f016e061c0a681490d2a10543f5809b014e1cd411b884912ae1f8c56a861b04e609a405c847b072a175c30688b702b622d2053c8bd066e099c0d8859b11d5026e00e88bd030e0cdc13b822f016e00e429c8341037a08da00ec09b02061b1c45f81af014e1e14394897d08ca0072053c277014e0d8414986c7020609dc05b86570b720a7467083970d61029e13b82930d8e0664053868f016e08bc08185b90cae2ef467080f106320c5c6628035080e0e4433a8c9302a208420ccc103117e22c436085d915ea066441b89af04ee02dc1178b2b117e096c39a86ed0682003c18185c305a90a4e08186c7016e128a104ca2907d106be04d86c704ee08bc05b80390a72029c1a08209035d026e13b805f04ee08bc05b809b0b5a230429f839c83332b64459409b8332040c363827718021ca44be809a8207040c14988b500be09da149c2770d8e0a4c1a880b70a620a6c50383b9035f09dc11780b700720c9c1a08237035d0a4e08188b4815702ac31f41998d8e09dc11786f104d635dc2468d3f05b5040e45f88b103321c8c45c83d704ee176c2a488bf045e13ac158868f091a061c14988710136304408186ca8527061c2a4827704721bc46af806c8333152413b86c7117e02dc35a89e90d620a144388591006e057c39e88b90bb6066416b82b1091a1bc456a861b1aee067213bc277051b22f4140c047115d02ae18b80aa84fb0d142c1804f050509de363809916e9032638880c8849f2adc04f424393f217542e8897307e604d20c2c44d030a0d9c2af81ee846b151c62141458d1e0c941b38144834726ec36a81a31419084e1e285ce81bb135c06e420792621b5c66b412395aa29e409180f70011080e30689ac83ff28a41b3856702ca094418441f785320272013c18b004d027e2468109013d0156246810900a9010e38d804282ff06ec29c8ac682ef2e2466d80a910dd05a610c846a828710442da8670818f06ec0da80c7006a0e7c1d38142827301d42824119891a272402a40d18a56186420e40ad8d661cb2055c22f03fe080c06882cd02d20a0a052c5330e6d01b611a8cc880bf16ac29b8c9706ca1fe42d58a2f0a6e27ec3458429084a16643f68a950c1a017c13e844f19560f4c26d86310d26176424d8cab0f1e03e43f58bb705a622b453588aa80bf16ac29b89fb02721a4c2d5853713f61a2c1b287f9145e10a42cc8a9500da017c121805706521fb42468015189a301c1c9810105a6145c0528177054d029614285d9049e22f2036c3650c02196c039882080bf1a2c1b285ab145e10a43f686930a6e27ec05281790c0e07dc00a8c070846356c03682d502fe017c6a540a58b5610a429b89fb0232222c15080ad0156029414683bc82330d943fc868b0b5628bc2148599152a084c02b8329091a1a4c29b89fb0bb2356c0368119077a081c1f38d67049f191c43841198b560a4a036c43f06ca1fe42d58a2f0852166454a83290a6e27ec08c84df00da0e4c09c801480db046c09082770fda28dc32d841300da148416982970501090e2d585370d421a942d58537030e123464b42378baa174453a83f318b1027e246844508920d846e44055891a027a01ec9bb098600f44a88054834f129c0d341f785422a2a01ec4c3007a1b5c16141a78d7a1f9c41e83b482eb1c440ba4179893e01cc13e413980e60ef2078c3330892112c1e784db01f225da020c6c7006e02dc09c89bf0cae22cc020829d0e25010601b8047115e04e44df88bf116603c4654889b0d8e02dc32b82850d7608e44438219054205e439a848d0081)))) (q (q (q (ReplayFast.packedGroup 6 0x370c03f853f0b9225041668049009a0f24655855d00dd013624d82d7117e2d7402684d5091622f2026c95509b5012605b8c0d0096004c02489668027012c01c80b716561514165804d0baa0cf4009884117a5004e02580b716560b2c2a2804d0baa0cf41d08395181a004c05c8081088a22c401e860d0936136c05588bf16ba1b0423b87d10dd1020602580b716560b2c2a2804d0baa0cf422580570119013602580b716560b2c01e860d00721764084884107a624c402688bd093602040058b83117e30c4535404d8072012c05b8b2b05960424420893107a6176401e860d00ae110c0408a930099020645e849b04b6136c53580e0809702dc01e80390106012c2df82d103c21e3c222835b1791012e05b8039007a020c59580950096112c1ad80810049012e05b8c0d007200f40418013116202545958229042e1514197860d003a015c61c808d012e22f412d86bd009606d42e58025075e0d6c1a3844512c20dac24d80850c4218c445c804110f221ec2c98604810b0dac30688bf110e107c45e86bd177e212c4248a6b09161f743ce87e3039a22d422d84750a5e021407289388097151416885d5132a012a009c0131275025e4dd82470db22adc0da82d0811b02dc595803d0c1a0234026c8b1016e0f240058ca7117e13ac4e280990452085c00e888710e200dc02688b5050e2a4204ac0b7007200f40418357157d020e4a88a5d12cd02063488951067a09d201ec03d010225443488039080206d424680830b9e24841d08abf0049020e01e808105960afc4a88691016e00e420080130376123400e809f006a025c19d808307920edc0d189310a06113412380fb012a04aa041c08112a2025c19d803908021234222808112a2025c19d803d0d2202dc01c8401002606d42468cab0105027e040895106e6025e01e85c5010225441ab834c8107111458a83d30425020601c8401007a06d404f803901020b3c200848d007a06d40828025079e112c01e80b7007210040da8ab7010212345958df30cc9020601e80b7007210042468b2b036a003c0228025130a02dc01c840106822cac024c0450711004e0dd81b50026116465b803507e2106c63282cb0e0500f601c8401016e00f4024869114c62542024cb2b1b860b5201ec039080202dc01e80491656011416a4049809200e4200848d0d2225442eb804b867a1112024c03d116200e424d88410886012c012804903c224c416688bd09b61a44114800b0bae22fc04b88708093100450685d1145225543488545008a199201ec049007a012e1e983c50ba500f601c8049108200f2024c03908020e0201ec0390802123405b8025007a259c40184c7106a112a01ec039004a1574348853f0a72337c1c484db001601ba01cc01d016e00f416382c902422cac01c8dc3008a0d0400780a307120124055893109aa023c19f4049807a0b2401c80b7058e2cac0228341003a04840518389001e370c024808f0016136c1cf8caf0ba5012600e803d059202dc1638b2b007212346e18045001e04840518049117a0d0429f8a131a8e1e92024caf50ba601241d6882b078a1132024c08f07e2261a01cc03d059202dc6068425058e2cac2a3819d004202bc090801d014626440f5808f143202ac01c403d816e00f40258049181a151c0de861b013602040418a5b046a321c4cb83c30782351c15e83370c7e0f8c1c7814c8103012430d89570bb20b5c0de8547001a012c01e83031a7e02ec0648d470c6e07ac50c80399aee020401c40c9917a096c6d388be8177012430d8957009634fc01e81bd0a8e003400e800b011e264405181f114ea017c6bb409b837a1e3c11f4049816e012459582c50572151401e88b10606026c1e489bb01562d7445f86c10dda21243f180bb09361b542ea8395083e11ca05dcb930163007c127409b816e012459582c50a8a1234181801d117a026c2eb85d50c1a028c2ec831f117e218c24d8108813722f405b804916561514246804b007a0c0c1d0833d074e351c45f88f9162a2afc24d839511621af404b824909d613643c84097872a1af401b873d0cc222d445c85db083e13ac1514049891a012c01e88b10606007405b895100c2259c294853f00921734169809b117a02ec15e86bd00160c7c1d683f11432025a04dc2d7016e12344b3853f0a5222c400e8887066e0f244dd80ab12aa1b6445f83c301361b045fa844d10da0a244258057045a1e8c5ef4049816e12344b3853f0a5201844a8804b007a22c4181801d01ba002c18f80ab117a1af40248717012f025c24d84a101360a2204bc8b1117a1af40058529012e1d6c0644097916222f435e8529091a365445c809701620d3c020887b0eca21e2024c03d1162037405588bd0d7a0c7c18e8035009202dc24689670a5201844a8804b003a1c1c1f580f105a606d42e180f90936046c6ca809701621ac41a7820f0b22302208dc0b70eb6192207cc0b701361922078c0dd01560c7c0248951091a012c00e82bb0ba634fc3c78dbd0136025c6ca40dd809202dc246896712a2007404780bb0ae62adc06e8035024a2e546de893117260aec2e940dd83fa2ff44ab85d28177007405b848d12ce14fc2948061009600f418188bd00de02ec45888bf0d8203261448041045902ee4a8848d003a1d6c04d8d9505e60494078864e80df22f401b80bb18f5) (ReplayFast.packedGroup 6 0x1d41c4844f07860f4407a4191837e0212010c4cd031a00845c9418d810a06241b882dd037d062648b8084830b061c100417d81e205d4603813502520f0c28a417581e211220b6c35704f105a6006892d131a00840a141638d22151c2a284ae82b703ec2ea4125819e055c496812482af03fc2a285ce829714fc31981050b9d04be03780f90239046e08480f11229032e20885b517c635d204bc2991a4501be08b811b004901b61c883f715c5013e04a8254809b04ac6da8134809310843a9403f812e01b201ec201009e09fa01cc2990091007e2ec869f10e2089c29f86310ba2007c062832112a606e413e826a803f1764318853f002200f400f8039063600fc4e9806e803f14fc31885d10196004434f82270eb2052c03786950692007c681817d028606dc469401f8a7e18c42e880cb0d3e089c1f88cf7073e17a464d81ef0e8e007c1a9403d8bb214fc31885d10196004434f8227009a2cec359803d006a11f41f785e9193620442c781d304d2094a026c6310d3a1c54287804d1499016e02d80bd055d021e043812e809314dc024411d823a0546082812a815302a466d414f87e20e320a5c69d0e3900fe11a803e81a710ac069414788da142a004c46d0011036e23680da828711b41d64135892e22c2095c491116104a624988b0824b370c4584123898222c2090c4c51161033e06788b081ab0354458411f89f222c208ec4f51161046e25f88b0822f12ec4584109897222c2082c3a9116103fe1d588b081f70e8c45840f992ba22c2078c4251161039636380310d9d038636380310e6103761458168815302a45c440d98d3e31ca038c2ab00e1034e192818481232f9404840cd8d3e07ca064c5af06d1031e1178134818b1a840c440c38c52236205dc0a100a502de6228060816717dc0614081881a0202057cc29010902b665e807081571a7c67740a78d861bb2005c00b1ab5028e00580d8813f002c0e3409b80162c8a04cc00b1a95025e0058bcc812b002c152408d80161c92042c00b1175020e005872a8103002c44a407f801623f203dc00b0e4d01c6005890280df002c396406d801621fa033c00b0d45018600588f680a7002c477404b801616ea023c00b121d010e222834f197100de65f8d9c8023002c45d808b0016011c31080111162010c38d81630062012c01b8627116e22ec44d88b5110e08842958595083e1f943d58805122e05ec1b6404b8096014c0d488b680a7012c38d80430c4215bc45b804d802214fc53e81290d6627b40fe87c70afa0d0c4c8404b801622ec0258d471136011c021871b06060d2c00888b1083e00c44438221116a14ac3f287ab122e25ba025c71b09f6102428e862100861c6c27d84470e0e1a2426389a5081232ac07f8621002213741e28b48808f011c38d86210bd6050a023c00b105a002c48585eb03950106293808a807f174406385ce807b002c52680ad0c2500e634f8936806f1c6c08f814a806300c445886bd117900c600888bd0d7622fa00ec00b1999004e2338858801700f413b800b00be002c009889b006e007401888b9110e21c445a82871046193445e400b916e00742b5803f0062221c2b580131136004445886c5003a002c55680b70d8e1c4401c81d1014e0a3c1e5860d116a107c1d2403f917a010443840398022002c0ba403184ee00e401f897d003a002c009889b10e2010401888bc807f00e400e80131136005414887d7116e21c410d8041117a00f400888b10e22107c19188b50a56057c3438baf1372292201cc039007b004c44d800b003a2eda01cc037003a004c44d8659151a017c1488711117a22e445a882310e100de00589bf006e007601e80b7053e007401c86b50e2201d414f80b70d6e002c0598013020e0e1c1cc825715ee113a01cc01d016e287c388828c803b02dc5eb829f008e004c05b8039023a0074187804b193e08c4498868f0dc625641958c10803b22f400e828080730a7c05b8039127a002c05b8729143d00e60098047117e002c01c8337061e22e401f8b5d08ba2984463404b803e01c44db40498d22019a023c4ad007b1c4c01cc00b116500de009822280631c445db401d816e2ef40058013016601d43be807b15ee0992005c099008e22bc05b839b01321b1c00588bf003a00c414280368063007404c86c7001622fc0188037951607a2018c031003a004c44d80990d7e002c45f80b705360a7c44386f710b2034c11987ab0f5a20e44258b710b4e2d7c24d88b109c216f2018c00b0026069200ec0990af2017c01b88708027007404c8047002622ba00ecb75002700e401e860d0026105421288b1091a2b5453c80f70172012c00e80ab126222fc3f58a5b0d82014c1ca8c191091007601c8013091a1094024804b117a096c009842511621af401c848d14f22b5405c82d70246105401e860d016e007438588bf177e212441c87e3018a0ecc23d401d8072004c2468ad51452012c2128a79013603dc347803d003a00c457a83d10e5218c42278251031e01b2018c0390026123453c842514b62b5407b8009006220ac347809b005e00f400e80b7089e093412886b700da15fc0c8404b8072004c2468a79084a2b5407b8009022e026c09180b70792147c0248a29079a0f0452d404994f22b5407b80cc802700f43068039016e3034025801312a201844b3800f008a)) (q (ReplayFast.packedGroup 6 0x21c4002800711e60064483891d10521fec2cf80e10936176c5e3803b08a1001e0458017015e001c0028871086222d4286809b0bb602c200bc0191afe0064057800702120014478891d10521fec320827101e221c400b8053016a176400c88f1015e01c401d8bc6800f001c0454057806217842538a68800f001443880af0862026c00388b500621a9c41488390c3a1ab43fd85db01c2129c00dc7530f92057c5624007803200c4478800501361a9c41487fb10e234c441389af0fc61ecc3d08641159602bc218800700e22f1c0cb86810d0614bc296834f047a015c075844f093632ac0e082e900361eec1d887730181001e018850d0bba177c120809f0d061a14003854f066202a205ac14b0979001645a8005117102b62e882610ce607d41084005800a022c2868871015e10c405280ad0b4602c601886a714d220a43fd8839025a1b343218058815b1764041c53f0c3e17442d78411010619d40318c7880771a0c01d4005916a001445f403b869e333c11e400590e202bc05880ad0b4615ac218803114d212a435388290ff6129c41c812d0ea61f243ab879b0f061d3c3a888270f5226bc41787430fc61e840af8451000a079c340843502262824493803b09da0c444d840ad803202c443880ad1a6201c435381890d021a0c297852d10520d3c11e87e3032e02f400c8057015a1a9c41389af10521ecc05a801a817b00c41dd83b1015102d600c8031015a1a9c41387a9135e20bc3a1856b015e070416c8c4702de22ac0b88103091a192c47384e50562225c089896307b9006e01880eb0eae1d3c3ca87bf0e5e0ba401d801b056e1bac0f681aa816321c40578431014a168c2b580310bce1794353882910721ab43a987c90eae1e6c3c188270f5226bc41787430ff6001406e80b0814b006445e409f814a027a058c0310bce1a9c41488390d5a17943ab879b041a1d4c3e487830ea2209c3d489af105e1d0c3fd815f000a06843ef811302e61b24493842109da0f72002c15f03ce08340d08181000a14bc15940a989d611ca052c0ed01de091204fc74b096d026601880e10bb6247441488390d9a03bc2cf835d06720f7c25382e7123a20bc40b88290ff6167c105815d0ca9020e20885af0ce101a6018841900d1020601880d080ff00c40748c3b107204b428880010fc613ac35687910e9e1074073872f066a203a010c0cf15ea0082018c019006101ce0a8812901aa00d201ec0f1007901a64a180a50fc9019629c869d0c6217440cd8a9480c306d4121405381aa047c094404d88160d8c0264019803202ba026c0fb07a900f607f816c8033021400c808a806f03ec09a8021824a0354662401980320f944518019099a0084086804d0d1e1a2c246803706ca113c304803d017a05e433e8025087a102c0a088d71bbe053c6d6403d899a00dc1b2844f009a12340108d71189900de026848d01e2008401b88bf0132014c010807f099a00640328061070605c40a640378042013424680f10d161a3c00c84cd006e004c45f848909d601a4275810d030e028c5b18d9d1362209c30689af0faa067c3c8837f007900de02688bf004212340788019099a1b04275873510961d0401b80658042061c0a6404d8042013404c802100320134266844506ae21bc428810d117e0194039875b00ba09ac5c989310a8e06cc488823702a50196010801909120204135804709d60192040c48910de00846038019099a04a413584e100d3011c032c06b10961d046ce404d899a21bc04f8064807b0c0c185402989d61b0439a401980321c54266888517121d6412781770152113c1c4800d0d160d8418a81d1004a050c07e852109fa25040344019899a00a400c87210822149c09989e50db5006604288bf0052008400584cd009a020c01e8aad0dee0064078879110961d0405186a680331334437805700e62e4c16b80a3003100f6010800b048e254404f868f0d1603c424686c109d606f439a884b0f461d0435385910102011c0b5821912aa00f4282409f9376277c15a8cd281070084438404d8042002c428805f06ca02f424f868f009900f602b8c2501bd00a6266803d0e4210440c9852701fa00a201ec0850042002c01e885100be0d9429c85f3009b027c10e8870807b22fc010804d104e00f44d784cd01061bdc3c840838d820194224848d09d61cd2032cc0700ca04041788c4d049d01965c9861b016100f64d784cd004203c4222886f06ae301c09a8129020a138408f8035007a35bc45f403d807a25445fe404d9a3602ec2cf892e807b03c4266895502fa260c18a8bfb02690086041837109aa04e4041802101c60dc426a82f70e2a065412f402181c60084113808306e2135417b82f506c201740328119089e1a3c59586030bf2093401e8187029208da010c0e305f6038c04182ef0dee0dc426a80b5010a0084451804d117e1e4442580bb0e82247445c404d86e2135417780f101f6013426a81748107021404184cd0115020e041810700ea09640aa80d3010a0084370844f0bb217b41a781908107020c26680e28107020c5c480e281072e4c03b86e10bda17645b984b1010a0084041886f089e081c1a781550323028c0c6c8b503131e9c2a841458bd20b0205ac37105de10ac3038367028a02d422640f5965637cc12c4021810a022c0c68189099a008417781910efa) (ReplayFast.packedGroup 6 0xa60008917001a08a40168827135e00a465584cf09960bac0da82cd12e6070c169808f175a036c0a14029801a00a4021403381160034057802f80021df416e81dd05da018a015c00101160034010802b022e01bc51481b504dd00ae0008229004200ac07c813500a603ec03c402b800200840de861b0a8e28a42f7815a801b00340df80af0002003401780af0002003448b822700560a1403a877d05ba20340b08bf901c6012405580cd185e022c3598b30805f0a1404e402b815e00040068917037e0b743be81dd009203f40718075005601ec1428a6f089e0e14020402b801a245c0068285011606fc0578001044e01d416e877d03ee203404f81dd01c6050467980250d1603c4099841104f6147c0178ab0803f16d45694017880e188c33a400d801a0292009c00100ea062c083400d802e003402f80ae801b004c3ac8033007e000400f8013002e18c429f8033014622d435388291072030424d8043001a362458b803705ae007418381610ba2175c1e3803a803f001400b8033002618c43ac801f01461a9c4148839006e013416b8b3b0056000411386310a7e1a743a382dd1486024c1bb80d8802702bc00986f7006600f405186a7104e26bc3c888be807b000400b8013006603c401e8d89014622d43538829104e20e44d780c109362c7404a88b9117e176c6b7803709c20b5c0958129003a095407d86e7008900fe051803e802702bc000803301461a9c4148839010200dc16b82dd0025020600b803301461a9c41488390182126c02181870a861a842ec8081010f24bc2ed80ba81030004113829904f619a413f406b81e20b940004069814603a202ec6a1030900ce02e80ae805f00cc017814680bb022c02e801680c7000465581390049017602e80830002187c29f84110b5e24fc2f78af512461a2c46080c30286338a02ec00101e2248c57a808280af000435085af0a7e187c460813d018a061c1ba81db091a35741be844a808f119c02b4017814a005c057403f8d4e20a441c80d30181005e000801701160d9401f8915089e049c085403f8002154c6554017802e1d6401f80470d4e20a441c80c10952129c24d80430276017445a88b91136305c3a988b7110e108429582210135017601f80470d4e20a441c80c10936005c0098001008600346c4877d163a04e40e28299060e050401d89970199016e000836500ea2ffc227848d02161e3c0c5404d852a030201fc011002d00ae06980e8802f029445f8017007e00ac45288f50672207a015c017007e226c45c8339123d005e45f88b70c8200fc00b854900b6226c45780d30832167406e80e90d4e0b7c1708829104e1d0404489af034e00ac07581f9017e0ab4034875e807f005c08088b71852005c01f859d0d4e209c4d7806b0236060c30780a8807f005c045803f11f622b402688990dee08846c6403f80c6019c02e8017010218342f8884b0f5a117c01f4081800217ac29c81571b121a5407c81650b6a158a031c08b002e013600084110b6a14e42f5804d0fde02cc065856306b200940b2894b01f204bc048803500c603ca02ec0ff002d016e00b805b011501560008367004617d4085805c807f231c36e8998802f029445f88b5116e14ac2ca86a7105220bc41387fb107220244d7801b002e15b40538081007e22ba00bc0010b2a1a9c41389af0a5620bc40488290ff620e400d889b002e03c4053808105c2037424d8b1d0025010e02a8000807f12cc17080e4801703842ed849b0085001611c8001810a02bc5b1800500be02140828871007e22e4000800b116e247c44382190eb2107c0434001810a04144388b63000a00fc05288b71172247c4148001113602bc117831b0d3e1d6459580ed091a08ac56a8a790c6e034407b81431141041604288bf015e00fc5b18005021a22dc45c8105023504360458084820f12341fe404d822e17d402640eb861a03aa043c17b1052209c088808d0f5218440438262820b247c41389af12d904066a280ff8236022a029c053023a00d203fc2a903ca05fc189807e814f13cc18680a681db1a7c542403f81da00fc5b180ec81e717ac662867481df017c2c040ed81da02ba056c61f015903b641d8005010903ae27780a680ff183403f4031806213c200cc0191aed0146018805081d300c453440e7806226ca071c01915ed01ae018806a81bf006409f40dd80621dd2069c0190de9034600c82bc819f00c439a40c180622dc205ec0311bc902c601889b08153006451d409f8032349204dc0310a69023601887e480ff00c4375407b80320232038c03108f1016600c807a80af0064434404980320bfa01dc0190c1500de01886cc800b001445a4007824617bc01b40058116001405784310a1a21c445b8595000e029401d88b8800f0044003403b806214ac3538829107204b43fd85db01c208ec4ec86cd0bfa0564077804900b1006e01885e70d9a07242a64017806216543538827135e20bc4048829002e0b840794017806220e459a85950a561864288841d170e1e4a003c8bf014a21c4002802d105232fc41387db135e20bc40480af116e00c429586190ff6057c4d3834f000e04240788444800f00c4295841f0fca087c03f4005916a00c400288710eb202bc21880070b3e247441487fb107202942ed80570c3a1ab400d4007800a004445c4005815e))) (q (q (ReplayFast.packedGroup 5 0x4c2c0800d0006004c00380150016006e29f861f098e32ac02180c902d1002e02c853f001a004c2d78057015a02540104007800e0032001c01b00061d64009800b037e024c06980508003011400e831b0d3e2b5424680008017006c0258013002a06fc01688290ff6008c45a8013125e02dc550800b069e0dba011c013010d006e00880038026009c0098581001a004c00a808b00060254014849b003600862f78080800700340038013037e00b404588290fc60054022800300a203742ec82d7003632ac0da80c705a6188c05c85d3072a107c038400384ba00340038013037e00b401180031051006e2088043046a3314322806c800712a4253849b10721fec2188013001a0aa405d80430a5604ec00d87530f921084046806f00060d5465c854f0bb2055411a82030205001e02280f1000e008403a8089059e0c1c00e804904da0002014c013012a06fc006804500a203742ec82d7013e27e44b983070039009e23380de804702dc009c0a50046004c01481d68047004c014805b0145004e614803300460034022804d122e1a9c0748829093620e42278037069e0b5c04e80130165008e034808b001a1764017802b007214dc01180651a89008e0268027004600f403b4027804e32ac04d4039801a00a4034802b0bb235e405a8092805702bc01780bf0bb600ac034808b001a013448b86a7104e26bc29f88b509d620c4067860d091a043c679402f801a01a4350807b0072176401780970f5e11bc46e402f805e02aa05fc029117102d634e80450a7e18c411a8340815700a4049c45f026100ae22f808b005622ba034cc29103202ac006804d00d2024c48b80e90936004c227836700e901a6026881901560034022802f00d2245c24d802d089e20a41a78839006e0b5c04e80b382aa0632055c0af00b600a46c3402f811600bc00640a98b4a077a034c029122e01a2053c5d9016901ee18c807a813301140788694805300440144005800a0262000c0f50001027e0b18000809f013c0004097812e000201cc039000102766208000813707fc0004027804e0002049c1f7000101f603e8000812302cc000408f81ae0002044c26f0001020e3c0800081030824000407b826e000203ccd2d000101de3808000803b0074000407594520002037c0050449018e538800080bf01dc000404d80ea0002024c25300010116114800080830bb4000403f8496000201ec167000100ee0b28000805300a402d80ae8057000408480f1163900a605780330056022c01d8029117d00ee00080750066022c00682290b5e00ec65583d9010500ee0008075045204e458e838914521c04345830702d5) (ReplayFast.packedGroup 3 0x1412e86a7104e26bc001800d008a22dc45c8be101ce25b401880b106060454078825b00fe04240294005985220ec001c0030026011a001c0130b020034002800300161a743ac80450a7e02d4318834100321004047831f0011002e0088005985210c40018013003a002c0028d8280170034022853f00261a841a081bd030e01740a28103007e031a002c00b002624bc050801316aa001200ec00d000614fc009806b00422d543538829107200dc16b800d0026011404a801d060e1bec12185d701f60202010c53f013203c403580450bb2029c3d780d50042048c090807500c20092010c073026a277407d80828017)) (q (ReplayFast.packedGroup 2 0x18c18c8094800732fc000cc29000a000c009800d008a14e404580090016013c02f8055004a00f4000400b808a0c6c34f8ad50681002603a804100a900160028013037d0016009800301de004c6c18009000a1a9c41389af0006003402280671426002c27580bc801703e40c780788013004c6c180130b02) (q (ReplayFast.packedGroup 1 0xc0098015001a001c00d808a8007000c05480008007000c00085910026003429c80910bd617fc00f84530ac6084403a80250076005c007807d006a) (ReplayFast.packedGroup 0 0x214001801301de004c2c080010146)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2471306 : (runProg 6 (evenMask 217) (s2471306,get4 s2471306 0) p2471306).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1.H1 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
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
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z542 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z543 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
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
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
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
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z966 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z969 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1057 := (m.sepC 21 (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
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
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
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
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1355 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1357 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1358 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1366 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1367 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1640 := (m.sepC 32 (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1844 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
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
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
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
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2638 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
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
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h32 h44 h58 h59 h64 h84 h96 h100 h107 h117 h122 h125
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u36 := (R u100 Z1799 100)
  have u108 := (R u44 Z2223 44)
  have u53 := (R u117 Z2700 117)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3913 u32 32) u96 96)
  have u66 := (R (R Z3914 u32 32) u96 96)
  have u3 := (R (R Z3953 u32 32) u96 96)
  have u67 := (R (R Z3954 u32 32) u96 96)
  have u8 := (R (R Z3989 u32 32) u96 96)
  have u72 := (R (R Z3990 u32 32) u96 96)
  have u20 := (R (R (R Z4035 u32 32) u84 84) u96 96)
  have u43 := (R (R (R Z4092 u32 32) u96 96) u107 107)
  have good : Claims4 f s2471306 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3783,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u71 Z1153 71),Z2025,Z2792⟩,⟨⟨Z474,Z4061,Z474,Z474⟩,Z1373,Z2306,(R u57 Z2926 57)⟩,⟨⟨(R u70 Z676 70),Z4164,(R u70 Z676 70),(R u70 Z676 70)⟩,(R Z1533 u96 96),Z2424,Z3255⟩,⟨(R Z924 u3 3),(R u100 Z1829 100),Z2629,Z3501⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3839,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u57 Z1229 57),(R u57 Z2081 57),(R u117 Z2834 117)⟩,⟨⟨Z554,Z4082,Z554,Z554⟩,(R (R Z1422 u84 84) u96 96),Z2332,(R u121 Z3040 121)⟩,⟨(R u71 Z726 71),Z1578,(R Z2484 u108 108),Z3304⟩,⟨(R u20 Z973 20),(R u117 Z1884 117),(R u20 Z2660 20),Z3564⟩⟩,⟨⟨⟨(R u1 Z386 1),Z3878,(R u1 Z386 1),(R u1 Z386 1)⟩,(R Z1293 u58 58),Z2152,Z2859⟩,⟨⟨(R Z601 u5 5),Z4114,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1460,Z2360,(R u57 Z3117 57)⟩,⟨(R u65 Z821 65),(R u65 Z1676 65),(R u121 Z2528 121),Z3333⟩,⟨Z1057,(R u70 Z1935 70),(R u117 Z2732 117),Z3610⟩⟩,⟨⟨⟨Z437,Z4025,Z437,Z437⟩,(R Z1345 u59 59),(R u44 (R u43 Z2227 43) 44),Z2891⟩,⟨⟨(R u6 Z635 6),Z4141,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1491,Z2382,(R (R Z3209 u122 122) u125 125)⟩,⟨Z876,(R u100 Z1730 100),(R Z2588 u122 122),Z3386⟩,⟨(R u70 Z1103 70),(R u7 Z1977 7),Z2767,Z3730⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3789,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u20 Z1170 20),Z2045,Z2797⟩,⟨⟨(R Z495 u3 3),Z4066,(R Z495 u3 3),(R Z495 u3 3)⟩,Z1378,Z2313,(R u121 Z2936 121)⟩,⟨Z686,Z1547,(R Z2433 u107 107),(R Z3259 u125 125)⟩,⟨Z942,(R u100 Z1844 100),Z2641,Z3510⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3859,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u121 Z1249 121),(R u121 Z2100 121),Z2838⟩,⟨⟨Z564,Z4087,Z564,Z564⟩,Z1428,Z2339,Z3083⟩,⟨(R u71 Z732 71),(R Z1583 u96 96),Z2488,(R Z3314 u96 96)⟩,⟨Z1004,(R u117 Z1892 117),Z2675,Z3572⟩⟩,⟨⟨⟨(R u65 Z403 65),Z3882,(R u65 Z403 65),(R u65 Z403 65)⟩,Z1301,(R (R Z2166 u108 108) u122 122),Z2871⟩,⟨⟨Z610,Z4119,Z610,Z610⟩,Z1468,Z2365,Z3178⟩,⟨(R u65 Z830 65),(R u65 Z1684 65),Z2541,Z3351⟩,⟨(R u6 Z1074 6),(R u70 Z1944 70),(R u117 Z2739 117),Z3635⟩⟩,⟨⟨⟨Z451,Z4030,Z451,Z451⟩,Z1353,(R u44 Z2242 44),Z2897⟩,⟨⟨(R u6 Z644 6),Z4146,(R u6 Z644 6),(R u6 Z644 6)⟩,(R Z1505 u32 32),Z2392,(R (R Z3232 u59 59) u64 64)⟩,⟨(R (R Z892 u66 66) u84 84),(R Z1744 u66 66),(R Z2593 u122 122),Z3413⟩,⟨(R u7 Z1120 7),(R u71 Z1991 71),(R Z2776 u53 53),Z3739⟩⟩⟩,⟨⟨⟨⟨Z141,Z3825,Z141,Z141⟩,(R (R (R Z1210 u72 72) u84 84) u96 96),(R u100 Z2054 100),Z2812⟩,⟨⟨Z512,Z4071,Z512,Z512⟩,(R u20 Z1389 20),(R Z2323 u125 125),(R u121 Z2943 121)⟩,⟨(R u7 Z703 7),Z1553,Z2437,Z3291⟩,⟨(R (R Z949 u67 67) u84 84),(R (R u100 Z1850 100) u108 108),Z2647,Z3519⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3864,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u121 Z1257 121),Z2117,(R u117 Z2843 117)⟩,⟨⟨(R Z575 u108 108),(R (R Z4093 u32 32) u96 96),(R Z575 u108 108),(R Z575 u108 108)⟩,Z1450,Z2346,(R (R Z3099 u108 108) u122 122)⟩,⟨Z772,(R u1 Z1647 1),(R u57 Z2502 57),Z3318⟩,⟨Z1035,(R u6 Z1912 6),(R u100 Z2681 100),Z3589⟩⟩,⟨⟨⟨(R u65 Z411 65),Z3886,(R u65 Z411 65),(R u65 Z411 65)⟩,Z1312,(R u44 (R u43 Z2171 43) 44),(R Z2883 u64 64)⟩,⟨⟨Z618,Z4132,Z618,Z618⟩,(R Z1478 u125 125),Z2369,(R Z3183 u58 58)⟩,⟨(R u65 Z837 65),Z1701,(R Z2567 u58 58),Z3373⟩,⟨(R u70 Z1089 70),(R u70 Z1950 70),(R (R u117 Z2748 117) u125 125),Z3684⟩⟩,⟨⟨⟨Z459,(R (R Z4050 u32 32) u96 96),Z459,Z459⟩,Z1358,Z2283,Z2906⟩,⟨⟨Z656,Z4151,Z656,Z656⟩,Z1516,(R u43 Z2399 43),(R Z3237 u59 59)⟩,⟨Z898,(R (R Z1769 u3 3) u36 36),Z2610,Z3427⟩,⟨(R u7 Z1129 7),(R u71 Z1999 71),(R u117 Z2783 117),Z3763⟩⟩⟩,⟨⟨⟨⟨(R u6 Z262 6),Z3830,(R u6 Z262 6),(R u6 Z262 6)⟩,(R u57 Z1220 57),(R u57 Z2070 57),Z2823⟩,⟨⟨(R (R Z526 u67 67) u107 107),Z4076,(R (R Z526 u67 67) u107 107),(R (R Z526 u67 67) u107 107)⟩,Z1404,(R Z2328 u125 125),(R u121 Z3027 121)⟩,⟨(R u71 Z717 71),Z1572,Z2475,Z3296⟩,⟨(R u20 Z964 20),Z1863,Z2652,Z3546⟩⟩,⟨⟨⟨(R u1 Z370 1),Z3874,(R u1 Z370 1),(R u1 Z370 1)⟩,Z1269,(R u44 Z2132 44),(R u117 Z2847 117)⟩,⟨⟨Z580,(R (R Z4098 u32 32) u96 96),Z580,Z580⟩,Z1455,Z2356,(R (R Z3104 u108 108) u122 122)⟩,⟨(R (R Z790 u72 72) u96 96),(R u1 Z1659 1),(R u121 (R u117 Z2519 117) 121),Z3324⟩,⟨(R u117 Z1043 117),(R u6 Z1920 6),(R u100 Z2690 100),Z3596⟩⟩,⟨⟨⟨Z424,(R (R Z4019 u32 32) u96 96),Z424,Z424⟩,(R Z1320 u122 122),(R u43 Z2188 43),Z2887⟩,⟨⟨(R Z627 u69 69),Z4137,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1486,Z2377,Z3200⟩,⟨Z854,(R u100 Z1722 100),Z2579,Z3380⟩,⟨(R u70 Z1097 70),(R u7 Z1967 7),Z2753,Z3710⟩⟩,⟨⟨⟨(R Z468 u66 66),Z4056,(R Z468 u66 66),(R Z468 u66 66)⟩,Z1369,Z2301,Z2910⟩,⟨⟨(R u70 Z668 70),Z4156,(R u70 Z668 70),(R u70 Z668 70)⟩,(R Z1528 u96 96),Z2412,Z3245⟩,⟨(R u20 Z905 20),Z1784,(R Z2619 u59 59),Z3446⟩,⟨(R u71 Z1146 71),(R u71 Z2004 71),(R u117 Z2787 117),Z3775⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3784,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u71 Z1155 71),(R (R Z2033 u8 8) u36 36),Z2793⟩,⟨⟨(R u43 Z484 43),Z4062,(R u43 Z484 43),(R u43 Z484 43)⟩,Z1374,Z2307,(R u57 Z2927 57)⟩,⟨⟨(R u70 Z677 70),Z4165,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1534,(R Z2429 u107 107),Z3256⟩,⟨Z935,(R u100 Z1837 100),Z2630,Z3505⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3841,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u57 Z1234 57),(R u57 Z2083 57),(R u117 Z2835 117)⟩,⟨⟨Z555,Z4083,Z555,Z555⟩,(R (R Z1423 u84 84) u96 96),Z2333,(R Z3050 u107 107)⟩,⟨(R u71 Z727 71),Z1579,Z2485,Z3307⟩,⟨(R u20 Z975 20),(R u117 Z1886 117),(R u20 Z2662 20),Z3566⟩⟩,⟨⟨⟨(R u65 Z396 65),Z3879,(R u65 Z396 65),(R u65 Z396 65)⟩,(R Z1294 u58 58),Z2161,Z2860⟩,⟨⟨(R Z602 u5 5),Z4115,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1462,Z2361,(R u57 Z3118 57)⟩,⟨(R u65 Z824 65),(R u65 Z1679 65),(R u121 Z2529 121),Z3335⟩,⟨(R u6 Z1067 6),(R u70 Z1938 70),(R u117 Z2733 117),Z3613⟩⟩,⟨⟨⟨Z440,Z4026,Z440,Z440⟩,(R Z1346 u59 59),(R u44 (R u43 Z2229 43) 44),Z2892⟩,⟨⟨(R u6 Z638 6),Z4143,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1499,(R u43 Z2383 43),(R Z3210 u122 122)⟩,⟨Z878,(R u100 Z1731 100),(R Z2589 u122 122),Z3388⟩,⟨Z1105,(R u7 Z1978 7),Z2768,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3816,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u20 Z1176 20),(R u100 Z2048 100),Z2805⟩,⟨⟨Z501,Z4068,Z501,Z501⟩,Z1379,Z2315,(R u121 Z2937 121)⟩,⟨(R u7 Z697 7),Z1549,(R Z2434 u107 107),(R Z3260 u125 125)⟩,⟨(R (R Z945 u67 67) u84 84),(R (R u100 Z1846 100) u108 108),Z2642,Z3512⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3860,(R u7 Z297 7),(R u7 Z297 7)⟩,(R u121 Z1251 121),(R u121 Z2107 121),Z2839⟩,⟨⟨Z565,Z4088,Z565,Z565⟩,Z1431,Z2341,Z3085⟩,⟨Z735,(R Z1584 u96 96),(R u57 Z2490 57),(R Z3315 u96 96)⟩,⟨(R (R Z1027 u5 5) u53 53),(R u117 Z1895 117),(R u100 Z2676 100),Z3574⟩⟩,⟨⟨⟨(R u65 Z405 65),Z3883,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1306,(R (R Z2167 u108 108) u122 122),Z2875⟩,⟨⟨Z612,Z4120,Z612,Z612⟩,Z1471,Z2366,(R (R Z3179 u58 58) u64 64)⟩,⟨(R u65 Z832 65),(R u65 Z1685 65),(R Z2562 u58 58),Z3352⟩,⟨(R u6 Z1076 6),(R u70 Z1946 70),(R u117 Z2742 117),Z3641⟩⟩,⟨⟨⟨Z453,Z4031,Z453,Z453⟩,Z1354,(R u44 (R Z2249 u36 36) 44),Z2900⟩,⟨⟨(R u6 Z650 6),Z4147,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1512,(R u43 Z2394 43),(R (R Z3233 u59 59) u64 64)⟩,⟨(R (R Z894 u66 66) u84 84),Z1746,Z2594,Z3415⟩,⟨(R u7 Z1124 7),(R u71 Z1993 71),(R u117 Z2780 117),Z3746⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z163 u2 2) u3 3) u8 8) u36 36),Z3827,(R (R (R (R Z163 u2 2) u3 3) u8 8) u36 36),(R (R (R (R Z163 u2 2) u3 3) u8 8) u36 36)⟩,(R (R Z1212 u72 72) u84 84),(R Z2061 u72 72),Z2813⟩,⟨⟨(R (R Z522 u67 67) u107 107),Z4073,(R (R Z522 u67 67) u107 107),(R (R Z522 u67 67) u107 107)⟩,(R u20 Z1390 20),(R Z2325 u125 125),(R u121 Z2944 121)⟩,⟨(R u7 Z704 7),(R Z1555 u32 32),(R Z2459 u64 64),Z3292⟩,⟨(R u20 Z952 20),(R (R u100 Z1851 100) u108 108),Z2648,Z3522⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3866,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u121 Z1258 121),Z2124,(R u117 Z2844 117)⟩,⟨⟨(R Z577 u108 108),(R (R Z4094 u32 32) u96 96),(R Z577 u108 108),(R Z577 u108 108)⟩,Z1451,Z2348,(R Z3100 u122 122)⟩,⟨Z778,(R u1 Z1650 1),(R u57 Z2503 57),Z3319⟩,⟨(R u117 Z1037 117),(R u6 Z1914 6),Z2684,Z3591⟩⟩,⟨⟨⟨(R u65 Z412 65),Z4016,(R u65 Z412 65),(R u65 Z412 65)⟩,(R Z1317 u122 122),(R u44 (R u43 Z2175 43) 44),(R Z2884 u64 64)⟩,⟨⟨Z619,Z4133,Z619,Z619⟩,(R Z1479 u125 125),Z2371,(R (R Z3184 u58 58) u64 64)⟩,⟨Z840,Z1710,Z2568,Z3375⟩,⟨(R u70 Z1091 70),(R u70 Z1951 70),(R (R u117 Z2750 117) u125 125),Z3689⟩⟩,⟨⟨⟨Z460,Z4052,Z460,Z460⟩,Z1365,Z2297,Z2907⟩,⟨⟨(R u70 Z661 70),Z4152,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1517,(R u43 Z2401 43),Z3242⟩,⟨(R u20 Z900 20),(R u100 Z1773 100),(R Z2615 u59 59),Z3441⟩,⟨(R u7 Z1130 7),(R u71 Z2000 71),(R u117 Z2784 117),Z3765⟩⟩⟩,⟨⟨⟨⟨(R u6 Z263 6),Z3833,(R u6 Z263 6),(R u6 Z263 6)⟩,(R u57 Z1223 57),(R u57 Z2072 57),Z2824⟩,⟨⟨Z527,(R (R Z4077 u32 32) u96 96),Z527,Z527⟩,Z1405,Z2329,(R u121 Z3029 121)⟩,⟨(R u71 Z720 71),Z1573,Z2481,Z3298⟩,⟨(R u20 Z966 20),(R (R Z1875 u5 5) u53 53),(R u20 Z2654 20),Z3550⟩⟩,⟨⟨⟨(R u1 Z373 1),Z3875,(R u1 Z373 1),(R u1 Z373 1)⟩,Z1274,(R Z2142 u58 58),Z2849⟩,⟨⟨Z590,(R (R Z4099 u32 32) u96 96),Z590,Z590⟩,Z1456,Z2357,(R u57 Z3106 57)⟩,⟨Z792,(R u65 Z1670 65),(R u121 Z2522 121),Z3327⟩,⟨(R u117 Z1045 117),(R u6 Z1923 6),(R Z2695 u84 84),Z3598⟩⟩,⟨⟨⟨Z427,Z4021,Z427,Z427⟩,(R Z1321 u122 122),(R (R u43 Z2196 43) u59 59),Z2888⟩,⟨⟨(R Z628 u69 69),Z4138,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1487,Z2379,(R (R Z3205 u122 122) u125 125)⟩,⟨(R u20 Z856 20),Z1724,Z2580,Z3382⟩,⟨(R u70 Z1099 70),(R u7 Z1968 7),Z2764,Z3716⟩⟩,⟨⟨⟨(R Z469 u66 66),Z4057,(R Z469 u66 66),(R Z469 u66 66)⟩,Z1370,Z2302,Z2911⟩,⟨⟨(R u70 Z670 70),Z4157,(R u70 Z670 70),(R u70 Z670 70)⟩,(R Z1529 u96 96),Z2416,Z3246⟩,⟨(R u20 Z907 20),(R (R Z1798 u67 67) u107 107),Z2625,Z3456⟩,⟨(R u71 Z1148 71),Z2005,(R u117 Z2788 117),Z3776⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3786,(R u1 Z17 1),(R u1 Z17 1)⟩,(R u71 Z1156 71),(R u100 Z2042 100),Z2794⟩,⟨⟨(R u43 Z490 43),Z4063,(R u43 Z490 43),(R u43 Z490 43)⟩,Z1375,Z2309,(R u57 Z2928 57)⟩,⟨⟨(R u70 Z679 70),Z4166,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1545,(R Z2430 u107 107),Z3257⟩,⟨Z937,(R u100 Z1838 100),Z2638,Z3508⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z3854,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,Z1237,(R u121 Z2096 121),(R u117 Z2836 117)⟩,⟨⟨Z556,Z4084,Z556,Z556⟩,(R (R Z1426 u84 84) u96 96),Z2335,Z3052⟩,⟨(R u71 Z729 71),(R Z1581 u96 96),(R Z2486 u108 108),(R Z3312 u96 96)⟩,⟨(R u20 Z976 20),Z1889,(R u20 Z2665 20),Z3568⟩⟩,⟨⟨⟨(R u65 Z399 65),Z3880,(R u65 Z399 65),(R u65 Z399 65)⟩,(R Z1295 u58 58),(R (R Z2164 u108 108) u122 122),Z2862⟩,⟨⟨Z607,Z4116,Z607,Z607⟩,Z1465,Z2362,(R u57 Z3124 57)⟩,⟨(R u65 Z826 65),(R u65 Z1681 65),(R u121 (R u117 Z2531 117) 121),Z3339⟩,⟨(R u6 Z1071 6),(R u70 Z1940 70),(R u117 Z2736 117),Z3620⟩⟩,⟨⟨⟨(R Z443 u2 2),Z4028,(R Z443 u2 2),(R Z443 u2 2)⟩,(R Z1347 u59 59),(R u44 (R u43 Z2230 43) 44),Z2893⟩,⟨⟨(R u6 Z641 6),Z4144,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1500,Z2385,Z3211⟩,⟨Z880,(R u100 Z1733 100),(R Z2591 u122 122),Z3390⟩,⟨Z1110,Z1979,Z2770,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3823,(R u65 Z33 65),(R u65 Z33 65)⟩,(R (R Z1187 u8 8) u32 32),(R u100 Z2049 100),Z2806⟩,⟨⟨Z503,Z4069,Z503,Z503⟩,(R u20 Z1383 20),Z2317,(R u121 Z2938 121)⟩,⟨(R u7 Z700 7),Z1550,Z2435,(R Z3261 u125 125)⟩,⟨(R (R Z947 u67 67) u84 84),(R (R u100 Z1847 100) u108 108),Z2644,Z3515⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z3861,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,(R u121 Z1252 121),(R u121 Z2109 121),Z2840⟩,⟨⟨Z567,Z4089,Z567,Z567⟩,Z1434,Z2343,Z3087⟩,⟨(R (R Z760 u8 8) u32 32),(R Z1585 u96 96),(R u57 Z2496 57),(R Z3316 u96 96)⟩,⟨Z1032,(R Z1900 u69 69),Z2678,Z3575⟩⟩,⟨⟨⟨(R u65 Z408 65),Z3884,(R u65 Z408 65),(R u65 Z408 65)⟩,Z1307,(R Z2168 u122 122),(R Z2880 u64 64)⟩,⟨⟨Z613,Z4121,Z613,Z613⟩,(R Z1476 u125 125),Z2367,(R (R Z3180 u58 58) u64 64)⟩,⟨(R u65 Z834 65),Z1687,(R Z2563 u58 58),Z3353⟩,⟨(R u6 Z1077 6),(R u70 Z1947 70),(R u117 Z2745 117),Z3645⟩⟩,⟨⟨⟨Z454,Z4048,Z454,Z454⟩,Z1355,Z2276,Z2902⟩,⟨⟨(R u6 Z651 6),Z4149,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1513,Z2396,(R (R Z3234 u59 59) u64 64)⟩,⟨(R (R Z895 u66 66) u84 84),(R u43 Z1760 43),Z2595,Z3417⟩,⟨(R u7 Z1126 7),(R u71 Z1994 71),(R u117 Z2781 117),Z3756⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z188 u66 66) u67 67) u72 72) u84 84),Z3828,(R (R (R (R Z188 u66 66) u67 67) u72 72) u84 84),(R (R (R (R Z188 u66 66) u67 67) u72 72) u84 84)⟩,(R (R (R Z1214 u72 72) u84 84) u96 96),Z2064,Z2814⟩,⟨⟨(R (R Z524 u67 67) u107 107),Z4074,(R (R Z524 u67 67) u107 107),(R (R Z524 u67 67) u107 107)⟩,Z1391,(R Z2326 u125 125),(R (R (R u121 Z2945 121) u122 122) u125 125)⟩,⟨(R u7 Z706 7),(R Z1558 u32 32),Z2464,Z3293⟩,⟨(R u20 Z953 20),Z1852,Z2649,Z3524⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z3868,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,(R u121 Z1260 121),Z2126,(R u117 Z2845 117)⟩,⟨⟨(R Z578 u108 108),(R (R Z4095 u32 32) u96 96),(R Z578 u108 108),(R Z578 u108 108)⟩,Z1453,Z2351,(R (R Z3101 u108 108) u122 122)⟩,⟨(R (R Z786 u72 72) u96 96),(R u1 Z1653 1),(R Z2511 u53 53),Z3320⟩,⟨(R u117 Z1039 117),(R u6 Z1915 6),(R u100 Z2685 100),Z3593⟩⟩,⟨⟨⟨Z417,Z4017,Z417,Z417⟩,(R Z1318 u122 122),(R u44 (R u43 Z2179 43) 44),(R Z2885 u64 64)⟩,⟨⟨Z622,Z4134,Z622,Z622⟩,(R Z1480 u125 125),Z2372,Z3198⟩,⟨Z845,(R (R Z1715 u2 2) u36 36),Z2570,Z3376⟩,⟨(R u70 Z1093 70),Z1952,(R (R u117 Z2751 117) u125 125),Z3690⟩⟩,⟨⟨⟨Z463,Z4054,Z463,Z463⟩,Z1366,Z2299,Z2908⟩,⟨⟨(R u70 Z664 70),Z4154,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1525,Z2410,Z3243⟩,⟨(R u20 Z902 20),(R u100 Z1775 100),(R Z2616 u59 59),Z3443⟩,⟨(R u71 Z1139 71),(R u71 Z2002 71),(R u117 Z2785 117),Z3767⟩⟩⟩,⟨⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z3835,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,(R u57 Z1225 57),(R u57 Z2074 57),(R Z2829 u53 53)⟩,⟨⟨(R u44 Z542 44),Z4079,(R u44 Z542 44),(R u44 Z542 44)⟩,Z1411,Z2330,(R u121 Z3036 121)⟩,⟨(R u71 Z721 71),Z1575,(R Z2482 u108 108),Z3301⟩,⟨(R u20 Z969 20),Z1879,(R u20 Z2656 20),Z3557⟩⟩,⟨⟨⟨(R u1 Z377 1),Z3876,(R u1 Z377 1),(R u1 Z377 1)⟩,(R Z1291 u58 58),Z2148,Z2850⟩,⟨⟨Z596,(R (R Z4100 u32 32) u96 96),Z596,Z596⟩,Z1457,Z2358,(R u57 Z3111 57)⟩,⟨(R u1 Z804 1),(R u65 Z1673 65),(R u121 Z2523 121),Z3328⟩,⟨(R u117 Z1048 117),(R u6 Z1924 6),(R u117 Z2729 117),Z3602⟩⟩,⟨⟨⟨Z431,Z4023,Z431,Z431⟩,Z1322,(R u44 (R u43 Z2224 43) 44),Z2889⟩,⟨⟨(R Z631 u69 69),Z4139,(R Z631 u69 69),(R Z631 u69 69)⟩,Z1488,Z2380,(R (R Z3206 u122 122) u125 125)⟩,⟨(R u20 Z858 20),Z1725,Z2583,Z3384⟩,⟨(R u70 Z1100 70),(R u7 Z1974 7),Z2765,Z3719⟩⟩,⟨⟨⟨(R Z471 u66 66),Z4059,(R Z471 u66 66),(R Z471 u66 66)⟩,Z1371,Z2303,(R u57 Z2923 57)⟩,⟨⟨(R u70 Z673 70),Z4162,(R u70 Z673 70),(R u70 Z673 70)⟩,(R Z1530 u96 96),Z2418,Z3247⟩,⟨Z913,(R u100 Z1826 100),Z2626,Z3469⟩,⟨(R u71 Z1150 71),Z2011,Z2790,Z3778⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z3787,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,Z1158,(R u100 Z2043 100),Z2796⟩,⟨⟨(R u43 Z493 43),(R (R Z4064 u32 32) u96 96),(R u43 Z493 43),(R u43 Z493 43)⟩,(R u20 Z1377 20),Z2311,(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨Z682,Z4167,Z682,Z682⟩,Z1546,(R Z2431 u107 107),(R Z3258 u125 125)⟩,⟨Z939,(R u100 Z1841 100),Z2639,Z3509⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3858,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u121 Z1246 121),(R u121 Z2098 121),Z2837⟩,⟨⟨Z559,Z4086,Z559,Z559⟩,(R (R Z1427 u84 84) u96 96),Z2337,(R (R (R Z3074 u58 58) u59 59) u64 64)⟩,⟨(R u71 Z730 71),(R Z1582 u96 96),(R Z2487 u108 108),(R Z3313 u96 96)⟩,⟨(R u20 Z977 20),(R u117 Z1890 117),Z2674,Z3570⟩⟩,⟨⟨⟨(R u65 Z402 65),Z3881,(R u65 Z402 65),(R u65 Z402 65)⟩,Z1298,(R Z2165 u108 108),Z2863⟩,⟨⟨Z609,Z4117,Z609,Z609⟩,Z1466,Z2363,Z3158⟩,⟨(R u65 Z828 65),(R u65 Z1682 65),(R u121 (R u117 Z2532 117) 121),Z3341⟩,⟨(R u6 Z1073 6),(R u70 Z1941 70),(R u117 Z2738 117),Z3633⟩⟩,⟨⟨⟨Z450,Z4029,Z450,Z450⟩,(R Z1348 u59 59),(R u44 (R u43 Z2233 43) 44),Z2896⟩,⟨⟨(R u6 Z642 6),Z4145,(R u6 Z642 6),(R u6 Z642 6)⟩,(R Z1502 u32 32),(R u43 Z2388 43),Z3231⟩,⟨Z889,Z1736,(R Z2592 u122 122),Z3412⟩,⟨(R u7 Z1118 7),(R u71 Z1988 71),Z2771,Z3737⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z3824,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,Z1193,Z2051,Z2811⟩,⟨⟨Z506,Z4070,Z506,Z506⟩,(R u20 Z1384 20),Z2320,(R u121 Z2942 121)⟩,⟨(R u7 Z701 7),Z1552,(R u44 Z2436 44),(R Z3263 u125 125)⟩,⟨(R (R Z948 u67 67) u84 84),(R (R u100 Z1849 100) u108 108),Z2646,Z3517⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3862,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u121 Z1255 121),(R Z2112 u107 107),Z2841⟩,⟨⟨Z570,(R (R Z4091 u32 32) u96 96),Z570,Z570⟩,Z1440,Z2345,Z3096⟩,⟨Z769,Z1640,(R u57 Z2497 57),Z3317⟩,⟨(R u117 Z1034 117),Z1905,(R u100 Z2679 100),Z3579⟩⟩,⟨⟨⟨(R u65 Z409 65),Z3885,(R u65 Z409 65),(R u65 Z409 65)⟩,Z1309,(R (R Z2169 u108 108) u122 122),(R Z2881 u64 64)⟩,⟨⟨Z616,Z4122,Z616,Z616⟩,(R Z1477 u125 125),Z2368,(R (R Z3181 u58 58) u64 64)⟩,⟨(R u65 Z835 65),Z1693,(R Z2565 u58 58),Z3372⟩,⟨(R u70 Z1086 70),(R u70 Z1949 70),(R (R u117 Z2747 117) u125 125),Z3663⟩⟩,⟨⟨⟨Z457,Z4049,Z457,Z457⟩,Z1357,Z2280,Z2903⟩,⟨⟨(R u6 Z653 6),Z4150,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1514,Z2398,(R (R Z3236 u59 59) u64 64)⟩,⟨(R (R Z897 u66 66) u84 84),(R u43 Z1763 43),Z2607,Z3424⟩,⟨(R u7 Z1127 7),(R u71 Z1997 71),(R u117 Z2782 117),Z3762⟩⟩⟩,⟨⟨⟨⟨(R u6 Z261 6),Z3829,(R u6 Z261 6),(R u6 Z261 6)⟩,Z1216,(R u57 (R u43 Z2067 43) 57),Z2815⟩,⟨⟨(R (R Z525 u67 67) u107 107),Z4075,(R (R Z525 u67 67) u107 107),(R (R Z525 u67 67) u107 107)⟩,(R u20 Z1395 20),(R Z2327 u125 125),(R u121 Z3026 121)⟩,⟨(R u71 Z714 71),Z1571,Z2471,Z3295⟩,⟨(R u20 Z962 20),Z1857,(R u20 Z2651 20),Z3545⟩⟩,⟨⟨⟨Z368,Z3873,Z368,Z368⟩,(R u121 Z1261 121),(R u44 Z2130 44),(R u117 Z2846 117)⟩,⟨⟨(R Z579 u108 108),(R (R Z4096 u32 32) u96 96),(R Z579 u108 108),(R Z579 u108 108)⟩,Z1454,Z2355,(R (R Z3102 u108 108) u122 122)⟩,⟨(R (R Z789 u72 72) u96 96),(R u1 Z1656 1),(R u121 Z2516 121),Z3321⟩,⟨Z1041,(R u6 Z1918 6),(R u100 Z2687 100),Z3595⟩⟩,⟨⟨⟨Z421,Z4018,Z421,Z421⟩,(R Z1319 u122 122),(R u43 Z2185 43),Z2886⟩,⟨⟨Z625,Z4136,Z625,Z625⟩,Z1481,Z2374,Z3199⟩,⟨(R u20 Z847 20),(R u100 Z1721 100),Z2571,Z3378⟩,⟨(R u70 Z1095 70),(R u7 Z1965 7),(R (R u117 Z2752 117) u125 125),Z3696⟩⟩,⟨⟨⟨Z466,Z4055,Z466,Z466⟩,Z1367,Z2300,Z2909⟩,⟨⟨(R u70 Z667 70),Z4155,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1526,Z2411,Z3244⟩,⟨(R u20 Z903 20),(R u100 Z1778 100),(R Z2618 u59 59),Z3445⟩,⟨(R u71 Z1144 71),(R u71 Z2003 71),(R u117 Z2786 117),Z3773⟩⟩⟩,⟨⟨⟨⟨(R u70 Z277 70),Z3837,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u57 Z1226 57),(R u57 (R u43 Z2076 43) 57),(R u117 Z2833 117)⟩,⟨⟨(R u44 Z543 44),Z4081,(R u44 Z543 44),(R u44 Z543 44)⟩,Z1417,Z2331,(R u121 Z3038 121)⟩,⟨(R u71 Z723 71),Z1576,(R Z2483 u108 108),Z3302⟩,⟨(R u20 Z972 20),(R u117 Z1881 117),Z2658,Z3563⟩⟩,⟨⟨⟨(R u1 Z379 1),Z3877,(R u1 Z379 1),(R u1 Z379 1)⟩,(R Z1292 u58 58),Z2150,Z2857⟩,⟨⟨Z599,(R (R Z4101 u32 32) u96 96),Z599,Z599⟩,Z1459,Z2359,(R u57 Z3112 57)⟩,⟨(R u1 Z811 1),(R u65 Z1675 65),(R u121 (R u117 Z2525 117) 121),Z3331⟩,⟨(R Z1051 u69 69),(R u6 Z1925 6),(R u117 Z2730 117),Z3603⟩⟩,⟨⟨⟨Z433,Z4024,Z433,Z433⟩,(R Z1344 u59 59),(R u44 (R u43 Z2226 43) 44),Z2890⟩,⟨⟨Z633,Z4140,Z633,Z633⟩,Z1490,Z2381,(R (R Z3207 u122 122) u125 125)⟩,⟨(R u20 Z860 20),Z1727,Z2586,Z3385⟩,⟨(R u70 Z1102 70),(R u7 Z1976 7),Z2766,Z3727⟩⟩,⟨⟨⟨(R Z472 u66 66),Z4060,(R Z472 u66 66),(R Z472 u66 66)⟩,Z1372,Z2304,(R u57 Z2925 57)⟩,⟨⟨(R u70 Z674 70),Z4163,(R u70 Z674 70),(R u70 Z674 70)⟩,(R Z1531 u96 96),Z2422,Z3254⟩,⟨Z916,(R u100 Z1828 100),Z2627,Z3500⟩,⟨(R u71 Z1152 71),Z2019,Z2791,Z3780⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2471306 ok2471306)
