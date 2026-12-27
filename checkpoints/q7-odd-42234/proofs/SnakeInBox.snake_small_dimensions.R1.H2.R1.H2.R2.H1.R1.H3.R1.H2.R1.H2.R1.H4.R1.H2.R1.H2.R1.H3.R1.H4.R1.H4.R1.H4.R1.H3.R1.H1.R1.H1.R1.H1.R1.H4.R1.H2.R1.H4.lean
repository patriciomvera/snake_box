import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1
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
private def s2458782 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 17249067233) (lf 286725) (lf 286725)) (node (lf 56628540137507) (lf 11274616839) (lf 56628540137507) (lf 56628540137507)) (lf 69823350956087) (lf 68725718605853)) (node (node (lf 1302673) (lf 3391779) (lf 1302673) (lf 1302673)) (node (lf 1417261) (lf 119858042454056) (lf 1417261) (lf 1417261)) (lf 1597507) (lf 1013431976714698912)) (node (node (lf 10134659209) (lf 3211591) (lf 10134659209) (lf 10134659209)) (node (lf 92484965266054652776169490) (lf 123159530176596) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (lf 128106595131529) (lf 16712016103)) (node (node (lf 12819095707) (lf 3539315) (lf 12819095707) (lf 12819095707)) (lf 9150449853405433594024) (lf 123709085556937) (lf 16040927441))) (node (node (node (lf 873787397950718084) (lf 3195139) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 8486285992611741450374) (lf 15301640199) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 106115691372719) (lf 139103322218709)) (node (node (lf 1450129) (lf 3457321) (lf 1450129) (lf 1450129)) (node (lf 12684992677) (lf 126455917625396) (lf 12684992677) (lf 12684992677)) (lf 55531042021443) (lf 7047258211)) (node (node (lf 50031738707987) (lf 3490133) (lf 50031738707987) (lf 50031738707987)) (node (lf 34638307680295) (lf 128657893703776) (lf 34638307680295) (lf 34638307680295)) (lf 129206509461699) (lf 9150634525732254580904)) (node (node (lf 15100813469) (lf 3506557) (lf 15100813469) (lf 15100813469)) (lf 855787295844155546) (lf 46734814781461) (lf 2039929))) (node (node (node (lf 1368199) (lf 3178765) (lf 1368199) (lf 1368199)) (node (lf 89464347826477860678565896) (lf 12214255633) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 1581121) (lf 69825364451407)) (node (node (lf 1220629) (lf 3424565) (lf 1220629) (lf 1220629)) (node (lf 16040468655) (lf 139650191573046) (lf 16040468655) (lf 16040468655)) (lf 8412634141899923931268) (lf 61029942616103)) (node (node (lf 2214830101) (lf 3514795) (lf 2214830101) (lf 2214830101)) (node (lf 35737953558581) (lf 138555109113976) (lf 35737953558581) (lf 35737953558581)) (lf 14027432133) (lf 8389484621)) (node (node (lf 93469629776035) (lf 11275378728) (lf 93469629776035) (lf 93469629776035)) (lf 68723570810909) (lf 14899789974) (lf 2089147))) (node (node (node (lf 1286277) (lf 3227925) (lf 1286277) (lf 1286277)) (node (lf 8560118009301034123400) (lf 15435874321) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 106115691323553) (lf 9371954918371161129118)) (node (node (lf 117110136348821) (lf 3522875) (lf 117110136348821) (lf 117110136348821)) (node (lf 11879702697) (lf 125357211287616) (lf 11879702697) (lf 11879702697)) (lf 15503794375) (lf 130857387475110)) (node (node (lf 1302559) (lf 3457387) (lf 1302559) (lf 1302559)) (lf 106115288719529) (lf 14966989007) (lf 13503584176538449985582)) (node (node (lf 125906229436579) (lf 15033475168) (lf 125906229436579) (lf 125906229436579)) (lf 139101174472861) (lf 12765570287955625000986) (lf 210015244501054)))) (node (node (node (node (lf 548883) (lf 141304224751841) (lf 548883) (lf 548883)) (node (lf 88859811120685952352403462) (lf 12214255623) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 34638576148511) (lf 68725718556749)) (node (node (lf 1433735) (lf 3178789) (lf 1433735) (lf 1433735)) (node (lf 368683) (lf 128654135607336) (lf 368683) (lf 368683)) (lf 5033746499) (lf 1153045214430625952)) (node (node (lf 12416458901) (lf 3162443) (lf 12416458901) (lf 12416458901)) (node (lf 11363464596172608782356) (lf 136353669906516) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 1044945627757707400) (lf 136904835915945)) (node (node (lf 14966841503) (lf 3424633) (lf 14966841503) (lf 14966841503)) (lf 33539064487963) (lf 8265082710607389065360) (lf 17248886961))) (node (node (node (lf 303109) (lf 3293443) (lf 303109) (lf 303109)) (node (lf 26940786663461) (lf 15704342535) (lf 26940786663461) (lf 26940786663461)) (lf 140200686117023) (lf 139103053717709)) (node (node (lf 1812111379) (lf 3244331) (lf 1812111379) (lf 1812111379)) (node (lf 3288719399) (lf 139650057355316) (lf 3288719399) (lf 3288719399)) (lf 97926681079912863791333380) (lf 6778560549)) (node (node (lf 102815008792731) (lf 3342681) (lf 102815008792731) (lf 102815008792731)) (node (lf 11437260579666835947542) (lf 126459138850916) (lf 11437260579666835947542) (lf 11437260579666835947542)) (lf 1053962173398221003) (lf 7449960491)) (node (node (lf 1335331) (lf 3408255) (lf 1335331) (lf 1335331)) (lf 68723839311931) (lf 51132995510293) (lf 17181909224))) (node (node (node (lf 13490266249) (lf 3293453) (lf 13490266249) (lf 13490266249)) (node (lf 101716705222823) (lf 12885426193) (lf 101716705222823) (lf 101716705222823)) (lf 11806208975238779568176) (lf 123710025195727)) (node (node (lf 10182836931262867980292) (lf 3359031) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 12819226791) (lf 119859250413626) (lf 12819226791) (lf 12819226791)) (lf 1630279) (lf 13208364209916567371814)) (node (node (lf 6241361941) (lf 3375461) (lf 6241361941) (lf 6241361941)) (lf 66524816023607) (lf 1695823) (lf 1639368545190641708)) (node (node (lf 55528894275619) (lf 12214902838) (lf 55528894275619) (lf 55528894275619)) (lf 106115557187757) (lf 8120868937) (lf 1144052859522465978))) (node (node (node (lf 1679533) (lf 3227927) (lf 1679533) (lf 1679533)) (node (lf 58827831894059) (lf 16643981329) (lf 58827831894059) (lf 58827831894059)) (lf 106115557171361) (lf 6510338081)) (node (node (lf 1252017190627065862) (lf 3162431) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 12953460909) (lf 138551351017536) (lf 12953460909) (lf 12953460909)) (lf 8486430125394151096454) (lf 57731273498665)) (node (node (lf 6375612447) (lf 3309933) (lf 6375612447) (lf 6375612447)) (lf 136901614297257) (lf 14966972615) (lf 16040943791)) (node (node (lf 125906229502117) (lf 15436128358) (lf 125906229502117) (lf 125906229502117)) (lf 9298023808194401697964) (lf 14967087323) (lf 141304358887647)))) (node (node (node (node (lf 1335429) (lf 141304224555201) (lf 1335429) (lf 1335429)) (node (lf 100617059377319) (lf 12886007872) (lf 100617059377319) (lf 100617059377319)) (lf 69823216672815) (lf 123709890978005)) (node (node (lf 927837191354318982) (lf 3162407) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 4094009381) (lf 100067638165556) (lf 4094009381) (lf 4094009381)) (lf 97322144410151951708749891) (lf 6778806307)) (node (node (lf 101165137297544) (lf 3490127) (lf 101165137297544) (lf 101165137297544)) (node (lf 101716973625493) (lf 125358956118106) (lf 101716973625493) (lf 101716973625493)) (lf 58829979623499) (lf 15638241449)) (node (node (lf 53330676293661) (lf 3539321) (lf 53330676293661) (lf 53330676293661)) (lf 34638576050203) (lf 6107586627) (lf 130857454665904))) (node (node (node (lf 1351813) (lf 3449251) (lf 1351813) (lf 1351813)) (node (lf 57728185999399) (lf 16912449543) (lf 57728185999399) (lf 57728185999399)) (lf 140200551833775) (lf 9298154428528259072156)) (node (node (lf 5570224147) (lf 3211569) (lf 5570224147) (lf 5570224147)) (node (lf 4228243499) (lf 116560447045686) (lf 4228243499) (lf 4228243499)) (lf 117111747289283) (lf 15571132580)) (node (node (lf 120409073868947) (lf 3490139) (lf 120409073868947) (lf 120409073868947)) (node (lf 105015777091751) (lf 139653278580836) (lf 105015777091751) (lf 105015777091751)) (lf 6241755211) (lf 61030076801099)) (node (node (lf 2886000675) (lf 3539327) (lf 2886000675) (lf 2886000675)) (lf 68723570860077) (lf 14765695124) (lf 140754200363192))) (node (node (node (lf 630801) (lf 3244303) (lf 630801) (lf 630801)) (node (lf 128104447402121) (lf 14227767313) (lf 128104447402121) (lf 128104447402121)) (lf 11806208974138999439392) (lf 15101321375)) (node (node (lf 12147925139) (lf 3522871) (lf 12147925139) (lf 12147925139)) (node (lf 1450033) (lf 128655343566906) (lf 1450033) (lf 1450033)) (lf 56630151012419) (lf 131407277777095)) (node (node (lf 10537361557) (lf 3539301) (lf 10537361557) (lf 10537361557)) (lf 66524279119913) (lf 6375989323) (lf 69826438324327)) (node (node (lf 88255274378863047984037892) (lf 12885991488) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 103916399665309) (lf 52233044189267) (lf 17249050845))) (node (node (node (lf 647185) (lf 3244315) (lf 647185) (lf 647185)) (node (lf 96218878664867) (lf 17046683665) (lf 96218878664867) (lf 96218878664867)) (lf 141300197728417) (lf 123710025212113)) (node (node (lf 12282224791) (lf 3375425) (lf 12282224791) (lf 12282224791)) (node (lf 3959857203) (lf 123158724870216) (lf 3959857203) (lf 3959857203)) (lf 4899512329) (lf 66527500738633)) (node (node (lf 4228112407) (lf 3309935) (lf 4228112407) (lf 4228112407)) (lf 136902151184565) (lf 1712209) (lf 17114718415)) (node (node (lf 8412526040113556504708) (lf 16644087928) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 9298023808193998979228) (lf 53332555817045) (lf 17114587327)))) (node (node (node (node (lf 1597575) (lf 17248821441) (lf 1597575) (lf 1597575)) (node (lf 127005338427555) (lf 14228185172) (lf 127005338427555) (lf 127005338427555)) (lf 106115691405495) (lf 121510733455565)) (node (node (lf 401425) (lf 3326247) (lf 401425) (lf 401425)) (node (lf 11611234469) (lf 116560312827956) (lf 11611234469) (lf 11611234469)) (lf 111063963566275) (lf 7181459523)) (node (node (lf 50029725442067) (lf 3277139) (lf 50029725442067) (lf 50029725442067)) (node (lf 101167217803412) (lf 138553095848026) (lf 101167217803412) (lf 101167217803412)) (lf 12175328513094859710530) (lf 16712016073)) (node (node (lf 12953329823) (lf 3391869) (lf 12953329823) (lf 12953329823)) (lf 11584834534455803985946) (lf 6241820755) (lf 811091))) (node (node (node (lf 319495) (lf 3383707) (lf 319495) (lf 319495)) (node (lf 89464347826477860678582308) (lf 11274616849) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 9371810785588751548574) (lf 69825498701915)) (node (node (lf 10134659219) (lf 3195187) (lf 10134659219) (lf 10134659219)) (node (lf 7449600047) (lf 126456051843126) (lf 7449600047) (lf 7449600047)) (lf 125907840344261) (lf 127558718357668)) (node (node (lf 2214830107) (lf 3342685) (lf 2214830107) (lf 2214830107)) (node (lf 101167352037526) (lf 139653412798566) (lf 101167352037526) (lf 101167352037526)) (lf 761933) (lf 130857655943338)) (node (node (lf 87650737709102135901454371) (lf 1187845) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 68723839311925) (lf 14966907031) (lf 2072795))) (node (node (node (lf 9887797121271134814212) (lf 3490067) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 6789194545579406164104) (lf 15033171985) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 141300197744829) (lf 17114587355)) (node (node (lf 117110136283283) (lf 3391803) (lf 117110136283283) (lf 117110136283283)) (node (lf 11215908654132681342992) (lf 109964048269376) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 13490512067) (lf 130857454854342)) (node (node (lf 14832378013) (lf 3457383) (lf 14832378013) (lf 14832378013)) (lf 106115288719541) (lf 7449862223) (lf 69826438324271)) (node (node (lf 99517145063587) (lf 14228168788) (lf 99517145063587) (lf 99517145063587)) (lf 106115557138605) (lf 51133398212635) (lf 2089087))) (node (node (node (lf 385055) (lf 3211553) (lf 385055) (lf 385055)) (node (lf 129204361715875) (lf 102265856147496) (lf 129204361715875) (lf 129204361715875)) (lf 9445602264933595545760) (lf 141302345490593)) (node (node (lf 10671546515) (lf 3547567) (lf 10671546515) (lf 10671546515)) (node (lf 3691405347) (lf 136352864600136) (lf 3691405347) (lf 3691405347)) (lf 128106595147973) (lf 15638257893)) (node (node (lf 10805829783) (lf 3391859) (lf 10805829783) (lf 10805829783)) (lf 12953526441) (lf 14027448525) (lf 140203773452495)) (node (node (lf 56627600613411) (lf 17046741118) (lf 56627600613411) (lf 56627600613411)) (lf 35738356244511) (lf 51133398294605) (lf 17249067261))))) (node (node (node (node (node (lf 155655) (lf 17249067201) (lf 155655) (lf 155655)) (node (lf 56628540203047) (lf 11275395112) (lf 56628540203047) (lf 56628540203047)) (lf 69823350956079) (lf 68725987057749)) (node (node (lf 1433745) (lf 3424547) (lf 1433745) (lf 1433745)) (node (lf 3288703019) (lf 123156577386536) (lf 3288703019) (lf 3288703019)) (lf 4765294659) (lf 1153045214564941984)) (node (node (lf 12416376981) (lf 3227975) (lf 12416376981) (lf 12416376981)) (node (lf 1482805) (lf 125358553464916) (lf 1482805) (lf 1482805)) (lf 1044949476249747652) (lf 15638257865)) (node (node (lf 14966579355) (lf 3252619) (lf 14966579355) (lf 14966579355)) (lf 1531963) (lf 14027432137) (lf 16040927409))) (node (node (node (lf 1089541) (lf 3219847) (lf 1089541) (lf 1089541)) (node (lf 8486322021408760414342) (lf 15301927012) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 106115691372703) (lf 123709890928797)) (node (node (lf 1712273) (lf 3522857) (lf 1712273) (lf 1712273)) (node (lf 846773498580123812) (lf 128654940913716) (lf 846773498580123812) (lf 846773498580123812)) (lf 55530505183301) (lf 6778806341)) (node (node (lf 10404224882845128286226) (lf 3178841) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 30239992635415) (lf 136354475212896) (lf 30239992635415) (lf 30239992635415)) (lf 129207314768067) (lf 1925227)) (node (node (lf 123708011454621) (lf 3539325) (lf 123708011454621) (lf 123708011454621)) (lf 1548349) (lf 6241820741) (lf 8121032761))) (node (node (node (lf 1630343) (lf 3195149) (lf 1630343) (lf 1630343)) (node (lf 97318121824421) (lf 12215001142) (lf 97318121824421) (lf 97318121824421)) (lf 35738356260913) (lf 69825364451359)) (node (node (lf 29139004465171) (lf 3473717) (lf 29139004465171) (lf 29139004465171)) (node (lf 11745452199) (lf 105565599039546) (lf 11745452199) (lf 11745452199)) (lf 8412670170696942895236) (lf 61029808365607)) (node (node (lf 4093911069) (lf 3260771) (lf 4093911069) (lf 4093911069)) (node (lf 31339772813353) (lf 139654620758136) (lf 31339772813353) (lf 31339772813353)) (lf 14832771277) (lf 8389484589)) (node (node (lf 1351717) (lf 12080021509) (lf 1351717) (lf 1351717)) (lf 95507501207548606221221916) (lf 14899789974) (lf 1925339))) (node (node (node (lf 1679493) (lf 3277077) (lf 1679493) (lf 1679493)) (node (lf 8560118009301034107016) (lf 15436226662) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 141300197744817) (lf 1843297)) (node (node (lf 7822230220957683957892) (lf 3178813) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12953460911) (lf 126456722931776) (lf 12953460911) (lf 12953460911)) (lf 13893165251) (lf 1908841)) (node (node (lf 2214846491) (lf 3506539) (lf 2214846491) (lf 2214846491)) (lf 12953526455) (lf 16040730831) (lf 16040943847)) (node (node (lf 99517413531813) (lf 15301640197) (lf 99517413531813) (lf 99517413531813)) (lf 139100905971885) (lf 12765570287955624935450) (lf 1720444884026638398)))) (node (node (node (node (lf 548899) (lf 141304224751809) (lf 548899) (lf 548899)) (node (lf 96218610196643) (lf 12482723847) (lf 96218610196643) (lf 96218610196643)) (lf 69823216705591) (lf 68725718556701)) (node (node (lf 1433759) (lf 3195173) (lf 1433759) (lf 1433759)) (node (lf 3288703013) (lf 136350717116456) (lf 3288703013) (lf 3288703013)) (lf 5570617411) (lf 6913040483)) (node (node (lf 828750302433935496) (lf 3195211) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 11363446580124630417428) (lf 138552693194836) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 1044949476249747592) (lf 128108608430249)) (node (node (lf 8191210140627843104918) (lf 3449251) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 33539064422427) (lf 6107603027) (lf 15638077617))) (node (node (node (lf 565253) (lf 3326211) (lf 565253) (lf 565253)) (node (lf 31338833174565) (lf 15704580202) (lf 31338833174565) (lf 31338833174565)) (lf 105015911309487) (lf 139103053717661)) (node (node (lf 3422724115) (lf 3260715) (lf 3422724115) (lf 3422724115)) (node (lf 4228259887) (lf 102266795671606) (lf 4228259887) (lf 4228259887)) (lf 112713432342723) (lf 13134550210374361710628)) (node (node (lf 120407194837147) (lf 3359067) (lf 120407194837147) (lf 120407194837147)) (node (lf 11437233557518980268054) (lf 128658162139236) (lf 11437233557518980268054) (lf 11437233557518980268054)) (lf 1053962173263995074) (lf 7181459531)) (node (node (lf 2617548835) (lf 3441023) (lf 2617548835) (lf 2617548835)) (lf 33539064504365) (lf 12544200348022960848916) (lf 140754200363192))) (node (node (node (lf 7379454313395251101828) (lf 3326221) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 97318121824393) (lf 12886089792) (lf 97318121824393) (lf 97318121824393)) (lf 11806208975238779568160) (lf 123710025195679)) (node (node (lf 10182981046450943836164) (lf 3408183) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 16040452263) (lf 123157785346106) (lf 16040452263) (lf 16040452263)) (lf 43435608825923) (lf 13208337187768711561254)) (node (node (lf 6241624093) (lf 3391845) (lf 6241624093) (lf 6241624093)) (lf 66524279136297) (lf 5436465227) (lf 1639378441197944876)) (node (node (lf 29140078370853) (lf 12482723845) (lf 29140078370853) (lf 29140078370853)) (lf 106115557187741) (lf 8120967241) (lf 2072701))) (node (node (node (lf 918828892453732484) (lf 3277079) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 58827831861283) (lf 16644186232) (lf 58827831861283) (lf 58827831861283)) (lf 141300197728441) (lf 6510321745)) (node (node (lf 10671546515) (lf 3277119) (lf 10671546515) (lf 10671546515)) (node (lf 12953460905) (lf 139650862661696) (lf 12953460905) (lf 12953460905)) (lf 1646665) (lf 66527500755017)) (node (node (lf 2080595991) (lf 3342701) (lf 2080595991) (lf 2080595991)) (lf 16711622839) (lf 16040714439) (lf 17114718439)) (node (node (lf 6641602578041397330052) (lf 15704342533) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 9298023808194401697948) (lf 14967070875) (lf 141304358756543)))) (node (node (node (node (lf 1597573) (lf 17249018081) (lf 1597573) (lf 1597573)) (node (lf 127005338443943) (lf 13422362631) (lf 127005338443943) (lf 127005338443943)) (lf 69823216672799) (lf 123709890977997)) (node (node (lf 1187857) (lf 3211559) (lf 1187857) (lf 1187857)) (node (lf 368677) (lf 102266661453876) (lf 368677) (lf 368677)) (lf 13356277955) (lf 7181492323)) (node (node (lf 101165808402568) (lf 3178833) (lf 101165808402568) (lf 101165808402568)) (node (lf 103915996881045) (lf 126458467762266) (lf 103915996881045) (lf 103915996881045)) (lf 58829979639883) (lf 136904835899593)) (node (node (lf 10625612834976808796176) (lf 3187075) (lf 10625612834976808796176) (lf 10625612834976808796176)) (lf 32439015923739) (lf 6107586579) (lf 140753461969072))) (node (node (node (lf 1613957) (lf 3482023) (lf 1613957) (lf 1613957)) (node (lf 57727649128485) (lf 16912539772) (lf 57727649128485) (lf 57727649128485)) (lf 140200551833759) (lf 9298167940976408625308)) (node (node (lf 3422773267) (lf 3244337) (lf 3422773267) (lf 3422773267)) (node (lf 7449468971) (lf 119858981978166) (lf 7449468971) (lf 7449468971)) (lf 125907840311491) (lf 127558718357668)) (node (node (lf 837756402579759250) (lf 3539291) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 105015642742935) (lf 128658296356966) (lf 105015642742935) (lf 105015642742935)) (lf 630859) (lf 61030076801067)) (node (node (lf 3422871587) (lf 57349) (lf 3422871587) (lf 3422871587)) (lf 68723570860061) (lf 14295793812) (lf 140754200363192))) (node (node (node (lf 368669) (lf 3260687) (lf 368669) (lf 368669)) (node (lf 97318121808009) (lf 14228267092) (lf 97318121808009) (lf 97318121808009)) (lf 106115691421881) (lf 140202833862863)) (node (node (lf 14295408787) (lf 3211577) (lf 14295408787) (lf 14295408787)) (node (lf 35737416622121) (lf 136351925076026) (lf 35737416622121) (lf 35737416622121)) (lf 12027628456416746422278) (lf 131407277777063)) (node (node (lf 14832345243) (lf 3359079) (lf 14832345243) (lf 14832345243)) (lf 66524816023593) (lf 7449731147) (lf 61030076833871)) (node (node (lf 88255274414894044026257412) (lf 13422362629) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 139100906021045) (lf 52233044189211) (lf 17249050813))) (node (node (node (lf 253959) (lf 3277083) (lf 253959) (lf 253959)) (node (lf 102816082665643) (lf 17046839422) (lf 102816082665643) (lf 102816082665643)) (lf 141300197630113) (lf 141302345490653)) (node (node (lf 1302679) (lf 3408193) (lf 1302679) (lf 1302679)) (node (lf 3557187619) (lf 125357748158536) (lf 3557187619) (lf 3557187619)) (lf 7047028745) (lf 66527500738601)) (node (node (lf 6375596055) (lf 3342703) (lf 6375596055) (lf 6375596055)) (lf 12416622761) (lf 53331750412365) (lf 17114718383)) (node (node (lf 8412526040113757855876) (lf 16912449541) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 1564735) (lf 53332555817037) (lf 140203773386943)))) (node (node (node (node (lf 1335443) (lf 9482770506747171569856) (lf 1335443) (lf 1335443)) (node (lf 127005875298467) (lf 14630469639) (lf 127005875298467) (lf 127005875298467)) (lf 106115691405487) (lf 139103053766869)) (node (node (lf 663569) (lf 3375401) (lf 663569) (lf 663569)) (node (lf 12684992683) (lf 119858847760436) (lf 12684992683) (lf 12684992683)) (lf 1613893) (lf 7181459491)) (node (node (lf 50031738724379) (lf 3375445) (lf 50031738724379) (lf 50031738724379)) (node (lf 103366241058964) (lf 139652607492186) (lf 103366241058964) (lf 103366241058964)) (lf 113813212455107) (lf 16712016041)) (node (node (lf 15100813471) (lf 3416479) (lf 15100813471) (lf 15100813471)) (lf 11584825526706189451290) (lf 5704933445) (lf 811059))) (node (node (node (lf 581639) (lf 3178761) (lf 581639) (lf 581639)) (node (lf 89464347790445215167578120) (lf 11275477032) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 9371810785588751483038) (lf 53332690034719)) (node (node (lf 10403094675) (lf 3277107) (lf 10403094675) (lf 10403094675)) (node (lf 11879702699) (lf 128655075131446) (lf 11879702699) (lf 11879702699)) (lf 125908377215173) (lf 1892455)) (node (node (lf 1946378261) (lf 3318163) (lf 1946378261) (lf 1946378261)) (node (lf 855785096552431766) (lf 136355146301546) (lf 855785096552431766) (lf 855785096552431766)) (lf 14027432139) (lf 8389484645)) (node (node (lf 11208532131) (lf 1089553) (lf 11208532131) (lf 11208532131)) (lf 68723839311917) (lf 1818822) (lf 2072763))) (node (node (node (lf 1286289) (lf 3522835) (lf 1286289) (lf 1286289)) (node (lf 8560118009301034123428) (lf 15033573472) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 106115691389105) (lf 14967070879)) (node (node (lf 12147990677) (lf 3440955) (lf 12147990677) (lf 12147990677)) (node (lf 106114751783085) (lf 116561118134336) (lf 106114751783085) (lf 106114751783085)) (lf 127007083520195) (lf 130857454854310)) (node (node (lf 12684861589) (lf 3539303) (lf 12684861589) (lf 12684861589)) (lf 101717107974313) (lf 100949364644900102929465414) (lf 69826438291535)) (node (node (lf 125905424130211) (lf 14630469637) (lf 125905424130211) (lf 125905424130211)) (lf 106115557138589) (lf 52232909905947) (lf 69826438225983))) (node (node (node (lf 647199) (lf 3244321) (lf 647199) (lf 647199)) (node (lf 837765199746654370) (lf 105564391079976) (lf 837765199746654370) (lf 837765199746654370)) (lf 9445602264933595480224) (lf 123709890896033)) (node (node (lf 12282159251) (lf 3424579) (lf 12282159251) (lf 12282159251)) (node (lf 3691405331) (lf 138551887888456) (lf 3691405331) (lf 3691405331)) (lf 114912455614601) (lf 136904835916005)) (node (node (lf 12819112095) (lf 3424627) (lf 12819112095) (lf 12819112095)) (lf 136902151184553) (lf 123709085573321) (lf 140203773452463)) (node (node (lf 30239724216359) (lf 139271) (lf 30239724216359) (lf 30239724216359)) (lf 69823350956091) (lf 68725718605909) (lf 17249067257))))) (node (node (node (node (node (lf 286727) (lf 141304358772929) (lf 286727) (lf 286727)) (node (lf 88858040197222780681601030) (lf 12080021511) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 69823350956063) (lf 68725987057741)) (node (node (lf 1695889) (lf 3457315) (lf 1695889) (lf 1695889)) (node (lf 3020251173) (lf 125355600674856) (lf 3020251173) (lf 3020251173)) (lf 5033730115) (lf 9445746397716005126304)) (node (node (lf 10805764233) (lf 3342663) (lf 10805764233) (lf 10805764233)) (node (lf 29140480991253) (lf 126458065109076) (lf 29140480991253) (lf 29140480991253)) (lf 936859236700815496) (lf 15638257833)) (node (node (lf 12819095703) (lf 3375481) (lf 12819095703) (lf 12819095703)) (lf 34638710399019) (lf 15101206733) (lf 16040730801))) (node (node (node (lf 73733) (lf 3227907) (lf 73733) (lf 73733)) (node (lf 8486322024707295297670) (lf 15435874311) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 140200686117047) (lf 139103322218701)) (node (node (lf 1204243) (lf 3162411) (lf 1204243) (lf 1204243)) (node (lf 1433647) (lf 136351522422836) (lf 1433647) (lf 1433647)) (lf 55531042054213) (lf 6778806309)) (node (node (lf 10404368998033204142098) (lf 3227993) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 93694038668630720082395158) (lf 138553498501216) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (lf 981897982156300482) (lf 7449960547)) (node (node (lf 15101075617) (lf 3359103) (lf 15101075617) (lf 15101075617)) (lf 35738222026805) (lf 6241820693) (lf 206716307046456))) (node (node (node (lf 1122313) (lf 3244301) (lf 1122313) (lf 1122313)) (node (lf 101716168335525) (lf 12482723857) (lf 101716168335525) (lf 101716168335525)) (lf 35738356260897) (lf 12913153249393756454942)) (node (node (lf 46732801122323) (lf 3506485) (lf 46732801122323) (lf 46732801122323)) (node (lf 12819226795) (lf 109963645616186) (lf 12819226795) (lf 12819226795)) (lf 8412670172895966150788) (lf 61029808136231)) (node (node (lf 6241394717) (lf 3309923) (lf 6241394717) (lf 6241394717)) (node (lf 66524279136309) (lf 139654889193596) (lf 66524279136309) (lf 66524279136309)) (lf 14832738501) (lf 8389435469)) (node (node (lf 29139809902627) (lf 12080685108) (lf 29139809902627) (lf 29139809902627)) (lf 95509714830349899919622172) (lf 6510256201) (lf 1925307))) (node (node (node (lf 1417373) (lf 3293461) (lf 1417373) (lf 1417373)) (node (lf 1400875) (lf 15704342545) (lf 1400875) (lf 1400875)) (lf 141300197744801) (lf 6510338141)) (node (node (lf 1237015) (lf 3195197) (lf 1237015) (lf 1237015)) (node (lf 106114751766697) (lf 128655746220096) (lf 106114751766697) (lf 106114751766697)) (lf 15503777987) (lf 66527500755045)) (node (node (lf 2214846487) (lf 3178861) (lf 2214846487) (lf 2214846487)) (lf 136902151184567) (lf 13893198023) (lf 17114718443)) (node (node (lf 125905692598437) (lf 15301910628) (lf 125905692598437) (lf 125905692598437)) (lf 139100905971869) (lf 12765561280206010400794) (lf 1720444884026638398)))) (node (node (node (node (lf 9518817198302440767492) (lf 17249050849) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 100616656707747) (lf 12483354682) (lf 100616656707747) (lf 100616656707747)) (lf 69823216705583) (lf 105180088500219139439820828)) (node (node (lf 1695903) (lf 3227941) (lf 1695903) (lf 1695903)) (node (lf 4094042157) (lf 138549740404776) (lf 4094042157) (lf 4094042157)) (lf 5570650179) (lf 7181475939)) (node (node (lf 87970997764232) (lf 3342667) (lf 87970997764232) (lf 87970997764232)) (node (lf 11363464594523139899412) (lf 139652204838996) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 1044949476249731208) (lf 16712016101)) (node (node (lf 1318945) (lf 3473785) (lf 1318945) (lf 1318945)) (lf 34638576115755) (lf 5704933443) (lf 140753462165712))) (node (node (node (lf 1122437) (lf 3350935) (lf 1122437) (lf 1122437)) (node (lf 57727112241189) (lf 16643981319) (lf 57727112241189) (lf 57727112241189)) (lf 105015911309471) (lf 8265136760400524181660)) (node (node (lf 5570207763) (lf 3309867) (lf 5570207763) (lf 5570207763)) (node (lf 7449485359) (lf 105565330604086) (lf 7449485359) (lf 7449485359)) (lf 117111478853827) (lf 128108474179749)) (node (node (lf 102814874558611) (lf 3391835) (lf 102814874558611) (lf 102814874558611)) (node (lf 11437260579666835849238) (lf 136354743648356) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 1679437) (lf 7181459499)) (node (node (lf 2885984291) (lf 3473791) (lf 2885984291) (lf 2885984291)) (lf 33539064504349) (lf 121510330671253) (lf 17181909176))) (node (node (node (lf 237585) (lf 3162383) (lf 237585) (lf 237585)) (node (lf 128104984289447) (lf 13422362641) (lf 128104984289447) (lf 128104984289447)) (lf 11806208975238779502624) (lf 15101321423)) (node (node (lf 10182981059645553156100) (lf 3424567) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 16040583343) (lf 125356808634426) (lf 16040583343) (lf 16040583343)) (lf 56629748359235) (lf 13208364209916567142438)) (node (node (lf 85837127663781805736280084) (lf 3424613) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 35737953542185) (lf 6376005711) (lf 1639378440795291692)) (node (node (lf 55528894308389) (lf 12483338298) (lf 55528894308389) (lf 55528894308389)) (lf 139101174472891) (lf 189122443116616) (lf 8389369917))) (node (node (node (lf 253969) (lf 3162395) (lf 253969) (lf 253969)) (node (lf 10994520702001000833058) (lf 16912449553) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 106115557105825) (lf 6510321697)) (node (node (lf 12282159251) (lf 3309887) (lf 12282159251) (lf 12282159251)) (node (lf 7084346957107568115856) (lf 116561655005256) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 4899528773) (lf 66527500754985)) (node (node (lf 4228112411) (lf 3211631) (lf 4228112411) (lf 4228112411)) (lf 106115288703145) (lf 16040845519) (lf 16040911055)) (node (node (lf 8412490009117514285188) (lf 15704563818) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 9298023808194401632412) (lf 999920078253801626) (lf 17114718431)))) (node (node (node (node (lf 1204359) (lf 17249018049) (lf 1204359) (lf 1204359)) (node (lf 127005875314855) (lf 13422878792) (lf 127005875314855) (lf 127005875314855)) (lf 96111964126363120197550110) (lf 139103322218715)) (node (node (lf 139273) (lf 3227943) (lf 139273) (lf 139273)) (node (lf 499757) (lf 105565196386356) (lf 499757) (lf 499757)) (lf 13624713411) (lf 6913024067)) (node (node (lf 101165808386184) (lf 3162451) (lf 101165808386184) (lf 101165808386184)) (node (lf 103366442524836) (lf 128657491050586) (lf 103366442524836) (lf 103366442524836)) (lf 58829979607107) (lf 136904835899561)) (node (node (lf 10625756950164884652048) (lf 3219847) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 11584834534455804051498) (lf 12470404363979179180050) (lf 1153052362061512880))) (node (node (node (lf 73735) (lf 3514795) (lf 73735) (lf 73735)) (node (lf 57728185999397) (lf 17046683655) (lf 57728185999397) (lf 57728185999397)) (lf 7084410014100092207262) (lf 1826911)) (node (node (lf 5570256915) (lf 3260721) (lf 5570256915) (lf 5570256915)) (node (lf 4228243495) (lf 123157516910646) (lf 4228243495) (lf 4228243495)) (lf 125908377182403) (lf 127558718357668)) (node (node (lf 981871590655615122) (lf 3178845) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 104465954168998) (lf 136354877866086) (lf 104465954168998) (lf 104465954168998)) (lf 663629) (lf 58830516477995)) (node (node (lf 6644097059) (lf 1089543) (lf 6644097059) (lf 6644097059)) (lf 35738221977645) (lf 120960574849172) (lf 2089213))) (node (node (node (lf 630813) (lf 3293455) (lf 630813) (lf 630813)) (node (lf 128105521160357) (lf 14630469649) (lf 128105521160357) (lf 128105521160357)) (lf 106115691421873) (lf 140202833862815)) (node (node (lf 99516339626131) (lf 3277113) (lf 99516339626131) (lf 99516339626131)) (node (lf 35737416605737) (lf 138550948364346) (lf 35737416605737) (lf 35737416605737)) (lf 12027736542807803314182) (lf 128108608413863)) (node (node (lf 10805813397) (lf 3408231) (lf 10805813397) (lf 10805813397)) (lf 11511308769138242404404) (lf 6375989319) (lf 61030076833839)) (node (node (lf 88255274414894044227608580) (lf 13422862408) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (lf 139100906021037) (lf 51133398278219) (lf 16980353213))) (node (node (node (lf 385031) (lf 3440925) (lf 385031) (lf 385031)) (node (lf 102815948431523) (lf 98967321215016) (lf 102815948431523) (lf 102815948431523)) (lf 7121298999747529801888) (lf 141302345490641)) (node (node (lf 1499287) (lf 3440961) (lf 1499287) (lf 1499287)) (node (lf 3557187603) (lf 126457259802696) (lf 3557187603) (lf 3557187603)) (lf 99135754491495030974873608) (lf 57731139051561)) (node (node (lf 6375858207) (lf 3482023) (lf 6375858207) (lf 6375858207)) (lf 136901614280873) (lf 12396576851988690042896) (lf 131407411994831)) (node (node (lf 1368103) (lf 16912523388) (lf 1368103) (lf 1368103)) (lf 35738356244535) (lf 68725987057755) (lf 1153061708313116862)))) (node (node (node (node (lf 1597587) (lf 3162371) (lf 1597587) (lf 1597587)) (node (lf 127005875364007) (lf 14630838362) (lf 127005875364007) (lf 127005875364007)) (lf 106115691405471) (lf 121510733455517)) (node (node (lf 1187977) (lf 3408169) (lf 1187977) (lf 1187977)) (node (lf 11879686309) (lf 123157382692916) (lf 11879686309) (lf 11879686309)) (lf 55530236715075) (lf 106993846205060452603936802)) (node (node (lf 32437673615379) (lf 3391829) (lf 32437673615379) (lf 32437673615379)) (node (lf 846777897163456660) (lf 125359358771296) (lf 846777897163456660) (lf 846777897163456660)) (lf 120410416455883) (lf 15638012073)) (node (node (lf 123708011454623) (lf 3441021) (lf 123708011454623) (lf 123708011454623)) (lf 11584834533905444192282) (lf 5704933397) (lf 679987))) (node (node (node (lf 1122439) (lf 3227913) (lf 1122439) (lf 1122439)) (node (lf 89464347826474012186542088) (lf 12080021521) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 9371810785588483047582) (lf 69825498701903)) (node (node (lf 10403111059) (lf 3375413) (lf 10403111059) (lf 10403111059)) (node (lf 11879702695) (lf 136351656640566) (lf 11879702695) (lf 11879702695)) (lf 125908377247941) (lf 61029942616163)) (node (node (lf 4093878299) (lf 3342687) (lf 4093878299) (lf 4093878299)) (node (lf 104465886920854) (lf 138554169589866) (lf 104465886920854) (lf 104465886920854)) (lf 13758980293) (lf 7181475917)) (node (node (lf 11476967587) (lf 1187973) (lf 11476967587) (lf 11476967587)) (lf 68723839311901) (lf 1818774) (lf 2089195))) (node (node (node (lf 1417361) (lf 3178773) (lf 1417361) (lf 1417361)) (node (lf 8560081976655523119240) (lf 15301640209) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 106115691389089) (lf 17114587343)) (node (node (lf 14295474325) (lf 3473723) (lf 14295474325) (lf 14295474325)) (node (lf 11879702701) (lf 119859653066816) (lf 11879702701) (lf 11879702701)) (lf 13893181639) (lf 127558852591782)) (node (node (lf 14832345237) (lf 3391851) (lf 14832345237) (lf 14832345237)) (lf 12416639157) (lf 14027448523) (lf 69826438291503)) (node (node (lf 99517413499043) (lf 14630821978) (lf 99517413499043) (lf 99517413499043)) (lf 139101174472885) (lf 50033349713947) (lf 210015244632158))) (node (node (node (lf 647215) (lf 3277089) (lf 647215) (lf 647215)) (node (lf 1053937981860438178) (lf 109962437656616) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 9445602264933327044768) (lf 141302345474209)) (node (node (lf 12282224791) (lf 3490115) (lf 12282224791) (lf 12282224791)) (node (lf 3959840803) (lf 139651399532616) (lf 3959840803) (lf 3959840803)) (lf 128106595147913) (lf 128108608659657)) (node (node (lf 14966595743) (lf 3473779) (lf 14966595743) (lf 14966595743)) (lf 16711688377) (lf 14027448521) (lf 9372022478413690945710)) (node (node (lf 56628003282983) (lf 1187847) (lf 56628003282983) (lf 56628003282983)) (lf 35738356211759) (lf 51133398294557) (lf 141304358969569))))) (node (node (node (node (node (lf 286739) (lf 17249050873) (lf 286739) (lf 286739)) (node (lf 88859811084653856798556166) (lf 12080701492) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 34638576148527) (lf 68725987057693)) (node (node (lf 1302663) (lf 3522851) (lf 1302663) (lf 1302663)) (node (lf 4094009387) (lf 126455112319016) (lf 4094009387) (lf 4094009387)) (lf 5570601027) (lf 1153045214564843680)) (node (node (lf 10805747849) (lf 3457353) (lf 10805747849) (lf 10805747849)) (node (lf 11363464596172608782372) (lf 128657088397396) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 8560226109437932765320) (lf 136904835915977)) (node (node (lf 14966579351) (lf 3408249) (lf 14966579351) (lf 14966579351)) (lf 34638710399003) (lf 15101206729) (lf 17248886993))) (node (node (node (lf 172037) (lf 3260675) (lf 172037) (lf 172037)) (node (lf 1384489) (lf 15436144742) (lf 1384489) (lf 1384489)) (lf 140200686117039) (lf 139103322218653)) (node (node (lf 1543675923) (lf 3195179) (lf 1543675923) (lf 1543675923)) (node (lf 3288719403) (lf 138550545711156) (lf 3288719403) (lf 3288719403)) (lf 55531042086981) (lf 7047258149)) (node (node (lf 87421711769747) (lf 3277145) (lf 87421711769747) (lf 87421711769747)) (node (lf 11437260579666835947558) (lf 139653010145376) (lf 11437260579666835947558) (lf 11437260579666835947558)) (lf 1053955576194228418) (lf 7449960523)) (node (node (lf 8265006124671624773776) (lf 3383707) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 35738222026781) (lf 5704818709) (lf 141303956185273))) (node (node (node (lf 9740205138888510980100) (lf 3260685) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 128104447402149) (lf 12483436602) (lf 128104447402149) (lf 128104447402149)) (lf 35738221944865) (lf 15101321435)) (node (node (lf 46732801187861) (lf 3522869) (lf 46732801187861) (lf 46732801187861)) (node (lf 16040452267) (lf 116560715481146) (lf 16040452267) (lf 16040452267)) (lf 8412670172896167501956) (lf 13208364209916567371846)) (node (node (lf 4093878293) (lf 3342691) (lf 4093878293) (lf 4093878293)) (lf 35737953558569) (lf 990906280989769924) (lf 8389435437)) (node (node (lf 55528088969251) (lf 12214255621) (lf 55528088969251) (lf 55528088969251)) (lf 106115557187765) (lf 8120967253) (lf 1794235))) (node (node (node (lf 1679517) (lf 3211543) (lf 1679517) (lf 1679517)) (node (lf 58827831877675) (lf 15704662122) (lf 58827831877675) (lf 58827831877675)) (lf 106115557171377) (lf 53332690051105)) (node (node (lf 30238650327059) (lf 3277117) (lf 30238650327059) (lf 30238650327059)) (node (lf 11879686313) (lf 136352327729216) (lf 11879686313) (lf 11879686313)) (lf 15503843527) (lf 57731273498697)) (node (node (lf 4228128799) (lf 3195245) (lf 4228128799) (lf 4228128799)) (lf 12416639145) (lf 14966972619) (lf 16040943823)) (node (node (lf 125906229469349) (lf 15435874309) (lf 125906229469349) (lf 125906229469349)) (lf 7084401006900703232156) (lf 12765570287405265141786) (lf 17249067231)))) (node (node (node (node (lf 1204357) (lf 17249050817) (lf 1204357) (lf 1204357)) (node (lf 127004935774371) (lf 12885426183) (lf 127004935774371) (lf 127004935774371)) (lf 69823216705567) (lf 105181121531399715324264476)) (node (node (lf 1695919) (lf 3309861) (lf 1695919) (lf 1695919)) (node (lf 401453) (lf 139649252048936) (lf 401453) (lf 401453)) (lf 6644392003) (lf 6778806339)) (node (node (lf 101165808402580) (lf 3359055) (lf 101165808402580) (lf 101165808402580)) (node (lf 11363464596172608667668) (lf 123159932829786) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 1663051) (lf 15638241481)) (node (node (lf 53330676293663) (lf 3506553) (lf 53330676293663) (lf 53330676293663)) (lf 34638576115739) (lf 5704933395) (lf 140753462165680))) (node (node (node (lf 1220741) (lf 3416479) (lf 1220741) (lf 1220741)) (node (lf 57727649128487) (lf 16644104312) (lf 57727649128487) (lf 57727649128487)) (lf 140200551866551) (lf 9298167940976811278492)) (node (node (lf 1812127763) (lf 3178801) (lf 1812127763) (lf 1812127763)) (node (lf 3154468903) (lf 109963377180726) (lf 3154468903) (lf 3154468903)) (lf 125907571876035) (lf 15571132612)) (node (node (lf 102815008776339) (lf 3440987) (lf 102815008776339) (lf 102815008776339)) (node (lf 11437260579116744491030) (lf 138553766936676) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 5436448843) (lf 7181262891)) (node (node (lf 6644080675) (lf 3506559) (lf 6644080675) (lf 6644080675)) (lf 68723570860085) (lf 14765695172) (lf 16712007864))) (node (node (node (lf 368657) (lf 3211535) (lf 368657) (lf 368657)) (node (lf 128105521160359) (lf 13422960712) (lf 128105521160359) (lf 128105521160359)) (lf 11806208975238511067168) (lf 17114603743)) (node (node (lf 10537312403) (lf 3473719) (lf 10537312403) (lf 10537312403)) (node (lf 8781505959783715651750) (lf 126456320278586) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 56630151028807) (lf 13208364209366475784230)) (node (node (lf 10805813403) (lf 3457381) (lf 10805813403) (lf 10805813403)) (lf 66524816023605) (lf 7449747535) (lf 1957999)) (node (node (lf 55528894341157) (lf 12885426181) (lf 55528894341157) (lf 55528894341157)) (lf 103916399665325) (lf 1794139) (lf 208915598639164))) (node (node (node (lf 385041) (lf 3195163) (lf 385041) (lf 385041)) (node (lf 10994736874783114616866) (lf 16912621692) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 141300197728433) (lf 12986944728738600452128)) (node (node (lf 1237139) (lf 3350935) (lf 1237139) (lf 1237139)) (node (lf 3691421747) (lf 119860189937736) (lf 3691421747) (lf 3691421747)) (lf 40136939708425) (lf 57731273269289)) (node (node (lf 6375596059) (lf 3285391) (lf 6375596059) (lf 6375596059)) (lf 12953526453) (lf 8781650092566125297862) (lf 16040911023)) (node (node (lf 8412526037914533249156) (lf 16643981317) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 9298010295745849426076) (lf 1810525) (lf 17114718399)))) (node (node (node (node (lf 1335431) (lf 141303956119745) (lf 1335431) (lf 1335431)) (node (lf 100617059360931) (lf 14227767303) (lf 100617059360931) (lf 100617059360931)) (lf 96114251527134608856825886) (lf 123709890977949)) (node (node (lf 270353) (lf 3309863) (lf 270353) (lf 270353)) (node (lf 11879686315) (lf 109963242962996) (lf 11879686315) (lf 11879686315)) (lf 13624729795) (lf 6913024035)) (node (node (lf 1269787) (lf 3227987) (lf 1269787) (lf 1269787)) (node (lf 103366442524820) (lf 136354072559706) (lf 103366442524820) (lf 103366442524820)) (lf 12175256455500821782594) (lf 128108474212521)) (node (node (lf 123705863954589) (lf 3375485) (lf 123705863954589) (lf 123705863954589)) (lf 11584834534455804051482) (lf 1744981) (lf 140753059315888))) (node (node (node (lf 188423) (lf 3547567) (lf 188423) (lf 188423)) (node (lf 89462576903014139050622984) (lf 17046757502) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 9371810785588751548590) (lf 53332690034767)) (node (node (lf 82814444134824463330082835) (lf 3309873) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 7449468967) (lf 125356540198966) (lf 7449468967) (lf 7449468967)) (lf 117111747322053) (lf 15369535652)) (node (node (lf 1286173) (lf 3277149) (lf 1286173) (lf 1286173)) (node (lf 104465954168982) (lf 138553901154406) (lf 104465954168982) (lf 104465954168982)) (lf 630853) (lf 13355938164155175485482)) (node (node (lf 6644129827) (lf 139269) (lf 6644129827) (lf 6644129827)) (lf 35738221977629) (lf 120960574849172) (lf 2072811))) (node (node (node (lf 630829) (lf 3326223) (lf 630829) (lf 630829)) (node (lf 128105521225897) (lf 14630920282) (lf 128105521225897) (lf 128105521225897)) (lf 106115691421857) (lf 14967070927)) (node (node (lf 117108525670547) (lf 3359035) (lf 117108525670547) (lf 117108525670547)) (node (lf 11215841098488869093392) (lf 139650460008506) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 12027736546106405347334) (lf 131407143297191)) (node (node (lf 12684894365) (lf 3424615) (lf 12684894365) (lf 12684894365)) (lf 11511308769138242404392) (lf 7449731143) (lf 69826438324303)) (node (node (lf 95119098552483) (lf 14227767301) (lf 95119098552483) (lf 95119098552483)) (lf 139100906021021) (lf 51133398278171) (lf 140754468700348))) (node (node (node (lf 647175) (lf 3178785) (lf 647175) (lf 647175)) (node (lf 129204227498147) (lf 100066832859176) (lf 129204227498147) (lf 129204227498147)) (lf 9445602264933595545776) (lf 123710025113761)) (node (node (lf 100615985488019) (lf 3522881) (lf 100615985488019) (lf 100615985488019)) (node (lf 3959873587) (lf 128656283091016) (lf 3959873587) (lf 3959873587)) (lf 114912455614661) (lf 66527500509225)) (node (node (lf 10805829787) (lf 3359091) (lf 10805829787) (lf 10805829787)) (lf 16711622837) (lf 114912858317001) (lf 131407411994799)) (node (node (lf 30239321546787) (lf 17046683653) (lf 30239321546787) (lf 30239321546787)) (lf 35738356244527) (lf 53332555816989) (lf 141304359002361)))) (node (node (node (node (lf 1597603) (lf 3187075) (lf 1597603) (lf 1597603)) (node (lf 6715398561535624495238) (lf 15033171975) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 140200686117051) (lf 123709890928845)) (node (node (lf 1319057) (lf 3424553) (lf 1319057) (lf 1319057)) (node (lf 12685025453) (lf 125356405981236) (lf 12685025453) (lf 12685025453)) (lf 55530505150531) (lf 1876069)) (node (node (lf 50031738740763) (lf 3424597) (lf 50031738740763) (lf 50031738740763)) (node (lf 1499191) (lf 126458870415456) (lf 1499191) (lf 1499191)) (lf 120410282221763) (lf 136904835670185)) (node (node (lf 12953329821) (lf 3473789) (lf 12953329821) (lf 12953329821)) (lf 12819341499) (lf 51132995624981) (lf 203416228479026))) (node (node (node (lf 1237127) (lf 3293449) (lf 1237127) (lf 1237127)) (node (lf 89464347826477860678582280) (lf 12080783412) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 9371806279240076607646) (lf 69825498701855)) (node (node (lf 84672462880915) (lf 3391797) (lf 84672462880915) (lf 84672462880915)) (node (lf 12819243183) (lf 138550679928886) (lf 12819243183) (lf 12819243183)) (lf 7822338331541218279556) (lf 57731273482279)) (node (node (lf 6241361947) (lf 3490145) (lf 6241361947) (lf 6241361947)) (node (lf 1515577) (lf 139653681234026) (lf 1515577) (lf 1515577)) (lf 14832738507) (lf 7181475885)) (node (node (lf 11476983971) (lf 11274616837) (lf 11476983971) (lf 11476983971)) (lf 68723570810925) (lf 1622166) (lf 2089179))) (node (node (node (lf 1679505) (lf 3195157) (lf 1679505) (lf 1679505)) (node (lf 8560118005452542083208) (lf 15302008932) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 141300197744825) (lf 17114587295)) (node (node (lf 14295670933) (lf 3506491) (lf 14295670933) (lf 14295670933)) (node (lf 106114751783081) (lf 123158187999296) (lf 106114751783081) (lf 106114751783081)) (lf 127007486189767) (lf 1071984270166769830)) (node (node (lf 14832607389) (lf 3441003) (lf 14832607389) (lf 14832607389)) (lf 136901614297269) (lf 14027448519) (lf 13503516619794991923246)) (node (node (lf 125905692565667) (lf 15033171973) (lf 125905692565667) (lf 125905692565667)) (lf 139101174472877) (lf 12765570287955625001034) (lf 210015244632126))) (node (node (node (lf 9961593105864873607174) (lf 3359011) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 1053944579064422562) (lf 116559507521576) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 9445602263833815416992) (lf 1153045214564942032)) (node (node (lf 10805764245) (lf 3195205) (lf 10805764245) (lf 10805764245)) (node (lf 3959840787) (lf 119860995244116) (lf 3959840787) (lf 3959840787)) (lf 128107132035269) (lf 128108608659625)) (node (node (lf 10671579287) (lf 3506547) (lf 10671579287) (lf 10671579287)) (lf 16711622825) (lf 15101206735) (lf 17248936169)) (node (node (lf 56628540153895) (lf 1187975) (lf 56628540153895) (lf 56628540153895)) (lf 35738356211743) (lf 68725718605901) (lf 141304358969537))))))
set_option maxRecDepth 524288 in
private def p2458782 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x295c52986731a4a17bc539858b1a52290c5d586350142027c6968839134a32243f08a4b07e60f7423d4bab8142027c19f83491756292a696c9851236028c04f809d0f4a1b8c2e48a4f0a1614342dc849b021a34ae06085aa9a53027c04e835d1a4f03d40894d2580be016c31986470c61348e0e6830e9a431d943c94d1f8e9e1b1a68ec0a1013a0da466e4d1b84361b8268cc21b0db9345e3dd87b9148e295c68ac3fb17f9344e050809d0dc61bcc1318a3a9a2326c447bc44b106f20dc47b4d0f8ea21b1a686c2f70651342e1af83149a13028404e836904c5341e3a886c89a0b17bc2da4d038a2a179a680c3f5065133fe40687d699fb07fc3654cfb96ea0ca25c1c3a3062920864ca88209047208c2508b8296ff2dfc03f4cf985de0ca267bc7370a66145a67ac751193133ce1d2844a99e30d3c17883a5060d2106420805899df1df43c94ced814602843cb4ce98c6a1f9240fcce914cd207640f881c99d70ee43e74ce98e76297a673c07f0ebe215449d897099cb099c13585e10bbe046c09085150a222de2671c703172e1b621f5c4950a7a13121f4c3eb00ca0fa2670c7cf132e20e44d28b6e99bf16143cb4cdd842a09825f3c3e117cd336e2a086ae99b31dbc10c86da99af0d8419a4ca189ce328266ac545097d334e2728cd10db2170c3b7876d01fa0242668c01f09ca1b6436e876f043d333e37786e90b0e2bca666c5450989332e3b7879499930bbc1788aab0f822b02663ccc715ea1bd45434cc78dce1ba453e4cc58f6a1ee45a18cc38c722c5a660c179030a11ea65fc7710afa1e5265ec379034a044a65dc3dd062d32e626f86d8996f193433f4b978ede2e5a65ac7030db532ce0d28bee98ef231c63b87a4996318d46444caf85d611da656c1db0d6132ae105825e9953083419c4ca7842a0ce2483c975120d32963268ca389ba1702650c76d0db1327e3828790993b12d43574c9b83c21ac262ccc5913d5326620087de992f07d436d4c9586ee1eb2649c3770f55324619f87ac991f0cfc3d74c8d97ae265a645c3b917a5322620087e0990f00a401281ff0dde08f2642c6e30e021c34641c9e7179e278a475c07f082a214c4b788ea91cb26544724c8183ce2fa22a7c3a9072d15362a6854e98ff0db460d4c7d89c2142a63dc36d17dd31e631087d698ef20dc4c84c75878e0c5242bc36d05d611d2416c07f105a215a639c3af072d31c624984e898df1d6c3ee4c6d85de0c2a635c35f0f5d31a63718796914720dc451489f9316227a633c189059210ea632cb650f9d318e4d2883912921aaa630c06b097a1ada5e7c02b00522f3a62fc42517f12d965b288c098bb1a2c3634c5b8d161b2a62cc73b13c5315e20c833698ab085436d4c5389c21b62628c2c90121313e38687a8989b1c043d44c4b8c821d5c3f24c4986be1eb2623cc4311e5153e2a787dc91c7238c1e24c4586e21eb2621c99b117d310632385bc987f161c61ec71d0f2d30ee4cd894a98732dcc44d4c3786f61eba61acc270f4930ce38c87a8986313842e04c2f8ea21b3a616c4b70b5d30ae46489a711e120c64188988985322bc436c99310d9309e4c4898b11e9309638f8be298471f842ac87de984301fc092884f10df26544374c1d983a22f228dc51b0931307e5ec87e0983b20e44d287e098370bac23e4c1983ce1c5c3584c17897a01aa60ac35f066d22861d487ce906720cc4504c138f3e22f44d3897698231dac3c74c0f8c6a1f72606c4e50b85302e3e78c09930e301e4cd8998980b205c3d44c038ca216f2600c7fb0f512ffe5b988bc905f20bc4aa4bfd8c721f825fdc6350b792fe61ac833697ef161c3434bf58c9e16f25e6cbcd11412fce32d85c297e3079c3584bef85d611fa5f6c3a507292fae41b88c697d31c443584be787be01aa5f2c987133622fc185492186b60ce241ac835124124764cd891c97c70dd43d74be1929e230a5efc4bb0d712f7631085ae97b71f7c5ecc98517af269c4d24bd5973e26125e9c5f50f9d2f4626786c6979f1a2c3554bcd92ea263244ac98311292f2e1b287aa97930e5446bc83911ad2f1e1788bc58052009c1854bc386ca1eb25e0c4e10b7d2efe26485be977b1c3c5ddc4bb0a192ee637d87a8976f0dc440a87aa976b19443434bb389c21b72481c98312052ec6349879e975f20143278686971f2e3c45f4bad8b16275a5d5c3dd08fd2ea63808ba790261ea25d2c873115725bc4554ba385e20ebc1834ba185de0d0c0ff830b0d9622f45cfc9a712a52e7625286aa97371ff43d64b9987b201aa5cac56b17292e5e3b68090972b0b340484b938d1a1cda5c8c94b171f266c4c34b8d864e1b245c5c8cf171325d44ac494f9066253a5c3c1ff064d2e1626485ba970720840064b81893616ca5bfc84f16fb01645bdc8231085207640e800c96f3003402c881d132621025bbc32716eb26145b9c9a711912dc65b8884c921324245b8c99312252dbe20587de96db13842dd4b6b8402080c5b4c00d00fe20844ca884e96cf213c03f4b65906226725b1c36702252d8607a85be96bf13845aec2150db92d6e0e186b696b312d435b4b5789762bc25aac4bb0d5d2d4e06f85b296972d2c5a44b4d869e2ab25a5cb4b169a079c5a8caad169f0d4c53b4b4d96960d2c1a481e714f52d2e19f831516932d1c556834f15212d1e1a283491529) (q (ReplayFast.packedGroup 6 0x33ac1a08db299df1c343d7481f99de207c4ccc659131303d42de481f9b5e29cc53786590146027c02d805f0bde290c6a48d63103e298c4c487a513fe357a4c4c0a30142027c4c389891336262c4cc89ab0f9e0e8c3c9874f0fbe0fcc2008d549ac7352452186590146027c02d805f1ac6357e3438632903f29bc6a480a301421e4c3cb87630df2207a6a4c6591af2352452985bb09c2357a6a4c8cd0cb218446a48a5a9a630fcc6984d79948636bc53988cd1af2102c6db4d9f8d261d4469f4d799b3e03946bc4d9f94c6290c53788cd0bde367c52583491b6a36de3e38a469b3f36bc53988cd00b6017c40c86331ac627fc3d28989131626ac3ef87511b3d36d645082f71b67267469b832891a323e44684db197121b1a6d7c7bf119927fe37289ff14bd36b63df8a729b3f1f0c5334d798cb216f2677c8cd0c2a186c6ab8a5a919b1964051809f00b6017c466862d0c621f4434348cd99de29ac6bc862114b619644668d498b7613846a448cd9b3e23326d5cbd90fb936a66c487e0919b33bc5358a63119a297c34586e51af2188452d8a570cb236ac6d24959931a25d44ac8da89b5718e46d187dd1356262c4ab8da9970a1b1a6d3cd310b7933be6bc8cef1b4b1ed45394cef9b3e35e43ec87b7014602840418085189a33ba6d1c0a3014235b26d0c0e50b79367e3e88d789b3b34cc3ee4d798cb2028c04f805b00be18bc3438d791032204c5258d4f14d535e632c80a3013e016c02f862f0d0e204c5358d790dc629bc4668a5f0dca298c6cdc0a301421cec3c8876314cd35e632c80a3013e016c02f862f0d0e35e46ccc81314d5364610786da9af3196402d805f0c5e233452f8a6f0bde028c04f86870f4a261c4cd88191332292c4508c098e76357452348cd8cb2028c04f805b00be35e43178687119a200453949bd914230243d248cd9af2016c02f862f0c6229bc32c80a3013e1a1c2f78d9114d6233453189ff137a28fc69687a5130e266c4cc8d98937b17bc32c89bc93ff1b8c3758baa937b23344ff80850b7626f4274870f134926f62498b52919b29ac051809f0d0e29bc2dd85bd09c2139452788cd147e1be44de48cd8b7a0394051809f0d0e36644ce898b119a34b440c8a4b01ea290c2008cf89a5b358c6968a429b3333ac6cbc819149526f65378a6b01460284041805d137a27fc40c8a4b1a9e2fc451d86f70f4a261c4c4899b131626644d588a10f9e291c1d187c50f221ac43a781e10fbe008413e83f3017a0e826c9c36f1b25365622c83149b27027c04e8d609b23028c04f8d8f90261a1a6c6c3f30669362e37d86da9b132f643d24d8789ca16ea6c2c0bd0b79360e2e58a6a9b03172c52d4d7f98fa293a6bec6fd16a935e632c80a3013e016c02f8d7714d635e452d862d0b96293c6bdc70f16a935e640686869aef028c05088071a8935d651d8373147d35ce1fd87de90a3214403f4d718df21aba634c0a3014231a26b5c70f0f2d24fe4a0893e9abf17245274d578b8e294a698c0e50651348604f809d06ee3582676c6fb0d612eee1d787ce9757293c4d2c0a3013a2eea41ccd2114cd19666af89a50cb21eb453546599abe34c4521865914e62eac31a8d63107126966af8d310cb2355c5378a730c6a17bc19f8d6b14d620e605180a119da1b8c3d28985107226946b7c7dd1adb1d3c3c94cfd8d1633f26b5ca4306fa32545258a3f19120ee46b24d698f9e07344d18beb060d357e32c80850102357a6b3c3f3074611d26b1c09f013a0cfc1a28a3f1ac3037c08a4d318cb229cc6ab8a6f0c6a17bc6b08a6b1ac60cfc6a78a4b1a62028404f847d08fe0fcc1d187e11acb32343e74d639ac6358453580a301421e9437187971a63358432c8d570ce634c440d4d638cb229cc31a80a3014202140408985107226943ee874f1abe1e4a6b0c659010a02046b087ad1abf19cc6af4d618cb229cc6ab8a6f0c6a17bc042808106ca0d7c5258a3f07721f3c4cb8839134a1f743a78d4b1026357e2f486609abb1f145334d5b813e02746acc0f506d6044a6abcbab010a020430d86210cc1355623d8a4a977f03945df4d5385de0c1a68fc4c91a3d35460608b809a9f027c04e833f0692349c521465980b6017c32786590f6a18ba6a6c0df0701352e05180a10f2535262e58a4e9757017c02d8bab0c9e19643164d47900e1c043cb4d458e1a1e5a5d5c05f00b62eac2f4862c9a87171c5354d418146027427087070a1534fe0ff86c8975729cc52986350ce6191c52b858b175629ac3d687a9189a298c64a8a3f1a7e35041bf8a3a9a83298c52f868b0dc6073438c8a4f173a252441c89770f3e0bbc6a0482f83fe1e7c364882f12f134fe38a8a3b1a7e35061b58a429a7f0cfc17781ff1a7a0df45254d3d8802322469dc3271a7326ac69bc98b119934ce4d58d299316255a692c1cd060e2f845ce4bab94e6191c52b8a530b1618d42f78bab147e34a45258d3114860bbc6998985107224ac4bb89a50bbe1e7c6928a670e621f72692c7b71a4934ce5298a73175628fc6948a4b1a62290c1a285c9149e34cc3d24d358f3e25dc41c88bd12920c2c2d386aa9a67028c04e86e30a1613842dc8a63197a1bb451d4d31813e0274697c0f506c6044a696c09f013a0cfc6934d298c8e295c529858b1a4a18d42f7834f1a5a20e44d287e107f61eec5234bab8c8e) (ReplayFast.packedGroup 6 0xc40f54db5805e38925d8c53d1b692e5e6eb8dd487d700cc1f5497989ce1b824b0c1a50d1111ce4cd897917610dee5cb837b1432294c20d841d012225845808e07161237dc50c8a5306f6106c20e80910afe0bac20f8b0d07e635b423986e31c0137de1bd8df715320f1c0d28c7a9c0f0bac703496186f62864529841b083a024470589611611382e1bd82eb172e2864529841b083a0244703c71b1c0138162b685610f2938063c785630f2d37ee36e81f519c70c9c69c87de986f1c243d74b9786f620545848a1914a6106c20e809110322c044b0ce510e3a15f426e884f8092142a239cbdb0f490dee175837a88d7124c36e437b86f211ac4278aed06f62c145298a19172e11cc23e817d02f216f2239c84f15da30dc7008b0886f711cc37586e716122c0c1bd88151c15252e4ba8960909f213c23584730dc6294c4ec8ce3079a0f2c1e48b0b00d6252c70c4ce386f2294c50c884f08d62e5c175847502f2338a463c0490229213e23986e314a627644278e5907960f2403582eb1c0d213e7028ab1160a213c23986e314a6276461b8b090dca200c407881916062c345858b011bf639641d183c707960f2454c806b05de12e435c81c3060e231c47c89a313621f3c72dc6650fb939665828473186e2c243728b0308d61b8c50c8a5313b21abc35884af097207940ed802100d604b46f3446b88e61b8c2358e089c7f1b8c7044e199bf22c0a235c2eb186e2c242358aed1c03206471f4dfb867e0d1470c446b88e61b8c6fd846b08e2380272bc3071183262c4604dfb9bf611cc3718c529cab07943584dfb986e2c241bc8473160a1b9458186e314a627646fd847492bb266c4ae4e538dc61eba427c2eb08e6213c3a786e30f1d213e40a8b0910322c042e58e529087393c3ab807f109e265442187430e820162729c803161a1d3c23986e315da1f1458387511c5930de23986e3186d390e2c2868488e70de4721847316020bac0d2847c909b213403f44739c7611cc5844e439c762c2440c8e4288e711cc728c5cb15d9393e3038e4d87821f3a725c2b9056e0c9a724c4131c8f18fc3f04e4582920c22424c05912762122721c4731c832bb471fc5cb160138f62fa8afe9c33386454c4e3b86f620547064e3981ca0caa71bc7150f5d11ce1bc84729c6b068c23d4e3385d61c743c7482190420032718c0e51c5f13242e04b7b80b22dec4584e2d98a62c12715c2ab05520c9a714c1c30d71389e060830891ff265447f4e25817605440714e23837a07c2710c049021538760248112917f1f1413e447385d611cc5828a1914a622fa671c4e108ea338c0be85c292971d8c464c73b160d22fe38584e10092098428582130b7e16ec0798561012111ce7028ab11192252c38b8e190f5e2a6458482ef068a11cc3d28987133622fc70e8cae9c3f080434b86c89c3b294c4ec83a307960f24183806b0386385e25c86b88d67076c35944738e2e386454c8e0515620bbc3d78b09068a1e944c3899b117e01240888113018211cc18581c304c5381e2c187969bfb18e45b8c7510fb9254e2ba8b7100fd252e58188c913b2012470b80490226066408881551c0a2ac435d8a1908e611c47038b090e3a098413181f5037608940e182c312960d1454c80d107421f1c09a494b8d161e946ed89870992266c284894b09361aaa464ce051562286452989d901ca254c38b8e1915320bbc3d78b09068a1e944c289a711920cac0fa8dfc9c37070c1834dfd8e2e03cc02480ef04c2097c16f81db0122008426e8dfc9c33079c63a4e1785d61c7423b826304c20f1c1e481bb03e1385631a85ba92a72c0c3e08b0d1c0a1a2c35d8a1913b2012407782eb0e3a098c13081c303ea06ec010822509b20b0c165850909360fac355873912922c1c4d3875112a61b22709c4d90b75384623887969bf70bac024819f04c607946fd4e0f90321e3a706c71b0f55382e38a87aa9c130bac3c74e078e3e1eba702c36118af03d462b4e039032161c3ca4e0194a6276423a83cb079201ac2c187909bff161c3cb4dfd895e14226fdc06b1bf312e43574df7869e0d1456d8419156137d610a833492af262c4ab86c89be71edc5834df185ee102c1cb4def96de1f7c6f6c3fb155937ae10d833c887306140c485bc886f10e404584369bd3255c4c589ab0fbd379e1d087c5058e09f26f2cb8f060d378e315862900d5189e312862700d53786033806907cd377e27e85be9bbb062421d4ddb8dca1e945ea86ca9bb3108c07883369baf1efc3e38ad69bab2c6c6e9c7c11591374656883a915c9373e01986b49b9b0d1c6e5c2f707ea0c9a6e4c9790f3d371e0ff8b8d8d262e326e2c7fb189931460208c509b870b843b987949b8300bc01985b29b7f0a7c1f34dbd857e1e4a6ddc2f105de2aaa6dcca2f012136de345868d166521364c9884c9b6b12542934db3805e00cc2da4db185e20c1a6d7cb8b064d36b60fa86ca9ac717bc4504d4594be028c0508d4493331d8c3c8491f9316247a4a6c98b1299017e02f87b91199207e6d889ac80bf26645218a6f103e29ac46686590bde16f4072805f1ac628fa6c7c7ff0f5935e62008d489ac71f0c3e38a67148e36b41d78ce108161d446a48a631496357e40a8c4c80bf017c40f8d559a4229aa319c8151889017e32c881f14d6028c04f805b00be363c3194d4985de))) (q (q (ReplayFast.packedGroup 6 0x3bce5b68bc118a615b40c386609de3286465086af1dde12f43cb8be705d2378c3eb4eef99b61622776c7dd0e9e27a45318ae30f1a1e3c1748ee59bc6336c7724ee78dc63b9c4d588310df23ba2775c7a506a2382a774cb35150e0d443d24ee79d36172c37c870f15e93b965f387d69dc716bc3eb84bd17cd3b861b18edf81ea0cda76ec3ab1db7072c1834ed986d62afa76bc5930b22047c5b44ed59cea29ea769c5b101823b4674583089d9f2ac456d878f0db61ac4174821b03d53b363f08a1507f62a445e58a949d1b1f8474683fb15b93b2e0dd86b09d933afc55f4ec7906e26c275fca1508160d0c0ff8ebe9d8b34dc7314ec39b623b060e186b09d7f34e47314ebd8e1a1ac275dc40b170d3ae638987a89d6f0df43d94eb586120e5c22581390152058c759c12501963ac643088709d5f102c1944ead8d261d4448b89a90fb93aae3a7878c9d5312ec38986ae9d4f1edc57b4ea58f6e2cca751c6fb0db13a8625d8afc9d3f1bf43574e9d896a126274dc7dd0e9e3a4c3a88b350df21abc3c686d9097612f474cc55f0b113a5e3f087dd0eae1cf439f83ad1d2b103c2068b7e9d271edc59d4e918196209c4314e8f97862b72746ca150fba2acc3a8836516261c043d54e8b87461f5a744c36b0f593a1e3ee87510e022a82742c12116f13a0e43088449d031edc59f4e7f88161edc55d4e7d8e0e1ea273dc701163d295e52b8019002a005c4774e79917a25f273bc2f1122d39d61be87ac9ce721a44284e71942a39be48b89a89cdb1a2c48b4e6b90f2064a60ec3fb183a25f2734c86f16cd399e7338353069e29d2733ca7b06a22a52732ce6506960d445484e6594ea0d1453b497d874a25f2662ccc51645398e17b83269cc316cc24985be9cbf2c8c2fa8b169cbb197432f80189cb315842b4850a9c4b0fd41d484489c4703841ed83169c332aec39d8ab69c172a0c2e58a7c9c0f2abc50a8ac49bdb2c9c2fa8b1a9b9f2cc43798a8e9b930b1c16581c09a3b08643704d07957a2b4c50a8b4299fb1cec59d4a378e061b62031c06300c218bc6d94a33808600fc2df4a2f8d26341a50eca27143928ae1fd840b1559289e3f08a151bd9288e59f873b166128765618c89155528660188dce942b102c3f04a11959e2ae417b840b072928365988a8f167233f45604a07806200bc18c4a03813a00f24facb1d0bea2c424e0c5b302ba16ba4d3c0fb066d266e0338132932b010c02086e092ef06f44bb499386d62a424c5c1cd1745260e1b58ab693030c6418b82a103d925fe38387ae92fb0bc41a681cd060d25ee1fa8347089125de14c81ea80432764010497593a225d24b7c9f512dd259e4f88966928f27e44a3494593da25124a1c9d5128525064e28940927727a449d493193ca24c2496c9c1125924ae4e6892a91df277447740918062347201ec02d0079009604a80350049006600c8090802f005c0484015802a0242010ca19004125d6508802092df28cc0104967945e00824a3ca37004125165158020928728540104941940e008249dca27004124c65118020925b280c010492b941a0082477ca1d004102260448020810f021c010404380860082020c041004100fe01f802080b323bc02c400d91de003244cc8ef113101fe49d807e905324ec414483f927620fa432c93b10c922e64b788b8908f25bc423482b92de20aa413c96f104d22d64b788b49107260c441482593062092492c983124922364c1888c90d3260c43448619306218241ec983107921d64ca8874923326544b3490b932a242a453c995114d222e4ca888a90bf265442f488593262212474c99311d122964c988a49123264c44848fd931623f2248c98b092121664c58858922f266c6e4485b9336216a48ac99b125923664cd88d891f7269c47d4881934e2202429c9a710a523e64d3892a90ab23e442a40b791f202da470c8f911c1156e4a0855a90ff250443f484b9282212a488c941126106e64ba81b88f3f26043cf490f92fe1e7a47ec97b0f3d23ee4bb879e917725f43cf469d928e1a7245cc9430d39221e4a2869c8b2b24642ca4885922a1652441c9170b29156e488855a9103243c2ad449191f6124243fc8fd09210c0645d830090eb22e418041b9910a06e242dc8810371216644181b890ab221c0dc485390fe06e20a6c875029902de42d80b69097216405b407f90aa01fa423c85300fd01664258058908b211402c482b908e0162006c82b001920a6414800c904f209c0064825904a0032692c6f51a49334e00c8cd299a300646684b6b80722daa6edc68b1bb530be3498c2e98d30d8c6ec44d78ff231a2074c03701d10b6604c82d885af026416b4193812e064a0cac0970329032e01380ca83a700a40e941d5805207520e8c02903a1081e01c8206840b00e4102420980720822269c03b09a5135601d84d4895300ec26b4047805612a2012c025008d033601380cc8aeb026c2ba40c9804e03226fbc7130f5d347614c8e2298e3010c6384cd580663352666c7091a3913a60198ccc8987010c274404b8066130a01ec03d00951626051858881c700bc07142ed81420bb25cac0431729087e020821e897f00cc25f41f3806207ca0d3c09f034d088e0208222844b0104112422180820882262c0330989130601984c0898f00cc26341f1806207c20f6c03103d907be01881ee83d7) (ReplayFast.packedGroup 6 0x1b8c34686ab0e0230cc5508a9709da343a73fc6391d0e1cfc1fd89b1106e26ac4d48e7f05ee264a73fc1c71a6e0cfc3468a3d140a270c47e8f050b26209473f844904520c9c4c94e7f874e1cf44224487970225642438f151cfe3ca479381cd06a20bc437987a5130e310c183898517ae1f841c38f2d1e5e2c62798c1cd0d1631bc3558b670a6e2df2797cc430616030448a85b11a9617bc3cc85e09e5b07341a886f318860c2c06089150b62352c2f787990bc23c82795c74b00b225aa73fce7f1e532cbc78dc7b716553a5e1148e629cff3c9c73f86e30dd21bd474b8ea70f523c6a793c63916323c863db8b149cff307473f8f2116823c9673a8ae89e433a4c6268ea49cff307475f8e7f16823c765748bc3157d39fe749868b183a073417887ad067e352c4d487e11cfe0d947614f15890e2a34764c7b715113a3613788ab10c5121e5c08959090e2a145408e8d0dc61ea454586f10dca29f47798a869d1b18e47468a8b0f5a3b246268a869d930cfc34682f10ea21f744d58d371a521b1c26485bf01ca3abc1b58a769d1b18e43468e8d150e3b247058ee781ea2f02764ce6514ee1e945ec8a149d1b18e43a88ee6890f2e044ac848716322cbc31c8e8d0dc61bcc74bc7a916813a3660e8ae913e629b45188885168231343d68b3706ca3b22442c1cd06a21e944c3898518862f5c74b8db0890f0bc424388850c6a18e45888b170d1a07343d485bb0f5a1b8c264833f1a9625546878c4d1625221624388850dc61ea459686e90dea3c6c57c4885890e221478a89a90fba1d447468c331e373c6c59a4e8d983a1f743a887570fc210342078a15039a1a3479088c3117a253c47c86ab0e7a1cfc393802b09363c742d785ef1d1a178c626811b1e4729845128b7e9e433c843ee874f142a0bc418580c11e3a16c46e085b30c52017c6f184c1092639842dd81870cc21584626879305d22b8a78ac487110a307478a8f21867e0d0c3d68f1d95ce2af407a89890b7e15a463486609e2b073434682f11a953a3e7478ab2910b2cb43d68885189a2ca2442cebf1305121e178859706a23c5431c8b1113b6295434681cd0de61e944c38c3b1886245c3558307061602b439e873f090e0eb444288409e2b3c5478e86e30de61bb47798b289e3b0d4417887a5130e26145eb87dd0ea23c743468f1f839a352a78ecb291e371c0c7794f159e2a1bcc78cc6f715e53c561a882f10b2e1e944c389851876310c5eb87e10fba103c20687571e2a2c4450d8a5515de1a340e6884711f61aac18580ad093a165278ac3510f4a261c62189151e2a172c5794f1586a20bc40e683070e4e0e8c1c387d70bde178a5c0c959168a2c6c5548b810c6a3a041788b31151e07343468f15168616f43d487ad01ca1b8c19f8d4b11961eb419f836b15820ca478bc3f51e113c56598868d05e22a3c0e68dcf06a23bc63d28d4b130d2e065548b45151e2cc45c08b431de23a02789c97b06d62b02778c7a91de21c6457e4ef18f523bc4788c70116713bc63d486e30f5a0cfc5388a3513ee3bc44a88beb12fa3c2673a8aea9de30734178868d1a962554355849b0b6616bc06085ef061622f447c88fb09da1b1c36587550e4e07e42f187531dad352e61d8c430d5635441854b8185e22cc454781cd1b9e0d443d289871876310c1858e8101821a345c086aa92b3313c6a5863512b22c9c50f8b2513be29645418b0f16462a743db83510c82190c5908ef116da3c2458f4ef196460d4452d8a5913be287c57886f70f4a261c4c68c4303722c7c37c8ef11e1f1ac477e8ade9e17262455a49599a9618d46278f0b0c722a0454d8b19162e0d443db8b151e1a2db458986ed0ea21a4c4ac87a49e1b172c5774f0b9a9618d46278b4313ee28d45388a8f168a2c6c55487b706a218dc31d8b3f1dd62db459c8f098dda1e94783c98703722632782c6991e07164448b41b997120bc434989170b26164477d86c90eaa2144412826b038a06e277dc1fd03f22da26a5cc4f1a962d0c5938aa91df62d0c547835116721bb43d2898718860bc478184bb0b6603045ad830a9e073bac5a14efb964e3bec7798efe9e031bdc3d24eff9dd62c9a77ec1c319e13bee37e8eeb8b962bf26a5cc4f1a962c945418b23153a1edc1a88b211dd62c7c3768ef98ea236ae6d587a49dd71be477589ab10621e9477ac6f716aa2bc2775ca5b0fc21f741fd874f15be314c7784d4b989e352c5a08d7b1d37172c57d4d4b9a9629d455287b715463a6c55086ed0ea21a4c773c7dd135634a441886c70f4a13245b08e649d373a6c2e58a971dcb12ec5e084e10b6604042844e9b8dfa38a62e58a969a9738a474d8d4b135634a44188ee515163afc55e8e930ea21a4c5aa8af90dde3bd2772cb551c161bb47754d4b8fc21f741fd874f0ea2352c3c6878f1d860ba450c8ee49d3738a474d89ab106234a43718ee715163afc7498abd1def1d443498ef58d8e3bb62648b609dcf1b8c3878eea9d371f743a8870f1d36172c7534ec38f6e2b92714cee71c520fec1d287e1135626c44608831106e3b0c1a78cf10f4a11240e182330d6a12ec7054ec3874a2a2c1a68ec29dd30e9459a8a871dd20d3c6788233089138a67738e291de63bb45358ef115cd3bb62e58a4f1de22b62714c2f1166a2a1c77685cb06a226ac57a88c1097616cc0608e290615)) (q (ReplayFast.packedGroup 6 0x369a7a9ca8d16822c2c1a88ee5130a2f5c5b78f5193122afa7a4c5330e6d369e6d38abe910b2c2c5468b41110a2cbc7a486e30dee2d5457d4f4996162a341a88ee5130a2f5c3f0840d081e1f744c38c431e6a263441985cf1e923d4c7a84f5590de229c137839b015204927a9ca8d03863d2c3a78a6d14621d443ab8b37109a1be445786db05b207d411c4f518d6e2c2c25d8e9a9e9f1d4459b8f4d8df21ac2442cb4113e629b451886f3110a3d2e3e18b3c9dcb1e9437186f30dda1bdc5978b371dca2bea7a4c35114da28c41fd8eb50fbe1f842ac86350c7e3d243d286ed0dee2cdc5b68afa9e93261c4c88c4311b220dc243c2f107f60e942434c77839a1bcc63b8db09e7b2304792c3091db303042d84d3d83721ee45468b451a7a18d43d485bd01ca3b643868b2e9db31eb47688f2505e20fec4be88bd16e60ca476c4d3d9a7a3b52768c3431da13ad64d88837135223644d588c105e20fec1d28eb49da33a2455f4d3d951a30747924c0f85663082243c309072e112422580a902720b4c065886110a10e3e0548eb283730e3c0dc8aa9153229d454e84870b8e2a92243ca9d153618e454c8c910b8a1ea43d68a9713261c1c1be82f715422a540ff8d3c83730e3c2438b01164e2c945418b0f1e7a2c8c1a88f49163a06e445e8beb17ae26443d286e30dda1bdc58f8af118a63d3c3a78c0e83732c045418b0f1e922c741a8858b14b2277c50f8b2705e23b447a686350c82190c7a5830b03861edc59085c915e23d3c3d28987131a24740dc85ab163e126c37e86b49e972c3c31a8b0115063d2458e83510b1629644ef8a1f05e203142e48af11ea226ac7a787a5130e245c5c086430c823c147a54f4f9e9e2a0a7a8ca8310621e947a7c6e30dda2c7c2708c530ede1b742e086b1037603d410f4f4b8d3620847a58b669e9b2c047688b271e9a1f8450a83f307f62ad47708ade9e9b2c04587858b05e226ac4d488fd122a177c3958b809da32a0c1788ed09e9710343ac87de9da317bc1a885a51da13d261a8858b05e21bcc3d28987122e1a2c3468b1f164217245788f4789c21c0c7a2c7630db13cf61c7848716022c3c2c58f3d1e87313c58e4f418df61aba79fc8e113613cf654182f11e7a22f447d868b189a2c7a79ec97d0a9739d456f4487871e121c5868b1b0a96171c5a14f1189362d6a2a5cb0d0b162a3c2a58df3989e2cc22a5c2f10f521eb41be8aeb12fa22f447d868b1e21121e1c784870a9637cc31c8f3b8b8e2bfa79ac3511dbb0bc476e4df38b8e37ca767c30b0b431e642d086aa9be7121c1a88b0b1a0e26145eb87e1142a1f741fd8ecf1be62c0a767c74f0f6e2c1c3a88b050df23b3a6f9ca1714a2275c37988851be5341e3d286e30de61bb437b8b03160a2bb42708c530ede1b7435881bb16c2087a2a5cd0716162c645a086390a961f8450a8f1d87f63c722a5c6390be2162c4f98a3105e226ac4d489af11fa245449f85df0bc2046c090811f0a963b566278b2e9a0f3b546838639162e3cd479ccc4f16213cd631c863505e21eb42de833f06d60df40728ab315ba28ac1948bff97fe25f2796cbe10615341e3f083fb07e60e0c7968d071e5f3b845734f2d87061eb4744837d14393b564d4891513560bc476a8b09162e162c2f8863911fa3a4e2ef872b1d25152e2478c1d0d1a1a44410800d10f224340c9866f0a5e152c28c4ed585e23b5431c863f0c7a2bfc7968b110f523c8452a8a1b13b626ac69489a90dc61bec3898b1315de1a4c6878a2f122e13342c78efa9e5b26ac460897d1e593b5676a8aff1e5e3cd45884f378b1a163c40e4f358f521c4c799c5c515dd3cbe60e8f2d9cea2b72793c6f517393b5676a8f271e5e3afe3d487ad1d120df47968ebf15593cbe4d888371352245446c89ab11820bc41fd83a5069a0e5c6d8830908960e542248bc5023604840e281cb012e0b4c13788ad1152219442480cb0be6162c2ef88fd091e2094794c7b714513c9e79382f10f521eb4794858b1d5a0df4796cae10df62b8a794cb0315b61bec1b28b051d7e2ac2793c9b1106e26ac69b88c105e20fec1d2834d089236c411483270f521eb438689829dab307476a82f11e4e1eb4794837d0d162b8c73e85c515b13ca61be8ada9e4f26a448b858b1be53b564d482f10d1a245c2c58c1d15b61ea43d6836515623afc3808b04890f29fc2438e7b8b8e2a2a4acc0f5021d121e5408a7f0be2162c76a8639140226fc17883fb074a1f844d589a91a6e23f446c8915072e0e542ef8121023e06dc247882110ce1eb4074833f06d60ca453b438f92b20e3c5928a83163a2a740e682f1090e2c8c1a886f30f4a261c3db8b210d1a352a243c7ad0f52121c5c0c7b71641121e371833f05e22a0c0e68b270d1a352c46589a9090e2b7c1b28ab5142a102c42dc32909db18d46d04487964e0fec3ef87511cf50e3e4ac8b81090e2a7c5538a9b071e1edc551438f8c7229d434684ed154a1bcc1c787a51cca172c54b80f50b7e2f042648aa10ea23674687438f8de639fc54a868d147a28144e18987130a2f5c3f08a150fba0fcc207840d15221d5c428838f05fa071c135885b03ea340e1b18334871f2454793879d05fe0e3c68188249e4f3c1448b8e878b26209273fc3fb06a636a2276c6390f5a1ea474389ab129a34a42768e7f1e2b39d454a44ed8f52) (ReplayFast.packedGroup 6 0xfcc7708a7a92033e240dc8901067e1eb47c64faf8e1a2f2a7c6c1b91f1224041a8833f1f193e9e17487969f4b1d4459a4f8d88163d5655e8e6b87e63b7a4a9c635131124067c681b491333a24558455b881a103c17883af0c7a156a441c72d04dd19ae73a8a0e89ab03042d88a16836b102c0da899d106213545348a410f4a172c3768a4d1dce298226ac3af05e206d44ce88c1061203046d881c31316268449f899717ae20c41fd840d0816103c2e788830f4a172c26a86ed00aa181c0a0866b0b962264337854d12a5226641887a50dc618d44c486b1156d221e4c48ab091072c2455e8ae7165a16cc25d8a0306c6210e07a811089ab2674418840b0f4a172c37684d50cd728245098ee7144913561d7899d118236c40e282f106123b745e289a1127e265c5eb88d7081a103c26a86050cca3e5c5be88410fba0e6c5b388a50eae09ba26ac3fb081a103c26a8b7d10f22d9c0c9863d0ae7153433744d587f6103420782f1075e13543ee866b0ae61d5c3378f551cd519ae4238b6710c63d5406580ad015223f4399839a89ab103420782f1075e18f426a8b668ab72d9c5be84d58e823d520dac40d081e0bc41d78bbb1c9e17bc302883f036a23044188bc51b623b74184898b038a2df4424882b0182240443186650cd6156c0658009015a23f400184d516cd156e2d88b0889ab1e942e586ed09aa221c421872b0fba156c4d7483f875e29a45288c7714ba172c52686a1897616ba34ecdb11dba07145bc41b587f6102c1f9869d036a283c7708a088d3b273c77089c689e712d42d741b59356236c5dd8605075e393c206840f0b9e0bc444186650fba210c0da839b05122124456896904de1d240db8c13131506d63ee83fb081a102c20782f1075e3e5c46188bd106623ec35081cb0e8e0a3c0da8125000e00247d28c6f110e1a7441f8899041213ca7d2c07f10a2221c41e86c309e506d64388873107a22544238c6f09e606d410446a196fa2124415889311622d9c4b4887318de049416c8749000e0734350820904713e5e1788edd061220ac05488730249220e4d588db177618141d78e4f081a103c17886650fba210c441839b0512212441588ad04de1656003800b0b29220e206840b081e02d4092887110e620f444a8883108e20ac0058c6f03963b741478209118620cc279c239046e13cc0124f8983723e245938a8f1be737cc784c351069a3c245a14df38c062eec4ce88c10b8e262c6f98b429f1306e47c48f9715063e7c7d28fab05e20ebc7d387e1135626a44608c07061216945dd4fa785e20ebc0b7839711b623047a1c98b1e853e967cf8a830b9e3e9c7d58a5913be0bc41d78fad1f4a1f7a7d6c2f1075e1d741598b1f072a1c0446d88c11b62262c0e186b116393e9e7cf8a8314b2277c50f85cf1f4e3eae1a6854a9f530bc44ce8997118223f446b8397072a06dc399826f00a6072c09280c506193e9e17883af1f42308c7d2c9ab1352230460388d91eb23b745dd83970c123e4c43688409f430bc41d78847109a21cc7d08bbb0c12182c4208fa39dba0a245e488bc9f430bc44ce89971182235c7c983969f3f2a0c17883af16460d447ce8987130a23645eb83950fbe1ca43e18b209f3b2c8c5418a5b13c21e9437186ed0dee2c7c5788f9b978232847738c5301e603bc668876f002e00fa7cbc5cf05e20ebc3018bbb133a265c46088d717ae0e5c1ca87df0fc20acc31a863f0c7a39ec2e28f971472280453e884710e63e4c19f87b18e321ec27cbc99d0b9e0ebc7cb8343069a39d47ccc98915593e5e15988c105e236c476e83091f2607142ce887311fa22ac7cac73304dd3d8e063830c9cf718f431f86351cf6180c5dd899d1182173c1d785c7145a29a45b3886f1f260d0c7b14f9385e23d6418480c502493e260dc8f8d1f113e463458d249f1f1d145bc4f8d9cea3e2e7448a2a9f133e2473d8a829f131034205840f0b9e221450f89df14b22ad459183511e5e3e1e3d285c90dda2bc47738b1e9e5f0d4417883af130e26146038c4311b22eec79a8db11eb20c2429c81c5018a167c4208845104a23ec43688a50d320494137839a910b0fec20583f30b8e3cbc55e41b9837222143dc8aa69f0b171c54e4f838e06314a7c0c90b16cd208e7bf88fb0d560bf44114f7f8d221a3c4104885837222143dc8b249efb1d445904f75874a0fec17888bd11ae2f5c1cb83950fbe1f840b782b30ab23b46416893d0c8922164428f751da22d127bcc58d0b1e208276ac1bf04f53b465468ed506a23b445a04ed5951a0bc42e38b411ef22ba41fd8f7b12fa3b527bdc8bd18862f5c3f086350b7a3ddc07a8abe9ef3171c73a8b409eef232c4d4832909da1f827bac7b903713dce25f86b69ee32bac1fa8ac09edf3db410d85c30cae369a7b6c21b09ce369a7b5c095013209027b4c2ad056e08e27b3c2b316fd3d96334844a9ce70ca47258e7301d13d8e4c48abc9ec3356c5214ba5824a2e941374f5f9d122ab27aec58d0d3223f2623cc4706113d6e1d2818f08953d6617883ad1cd3031c1844d3d936220dc4d488d91356230417883fb074a0e5c1ca8309089202a409282a71cd122160dc8d3d0f7222145a24f5382fa11ea6d3c019002a0102442c88516162a345a0863506a23b944c28b7305e23d4c3ed8da69eaf0c2409d83969b4f2a345a083511312)))) (q (q (q (ReplayFast.packedGroup 6 0xebc2478b0f0e623afc45e8beb11ae2f5c4d183970fc2174c5dd4ebf8e623d0c44ccb0f05e20ebc5918ebf11322eec7e788bd11ae3bd244cc99d132e20c45eb87a50fbe1b8c37686f711313ce64c3898511b23bd65eb83970ba61f8275fcb23160217ec5dd899d132e20c45eb87a50fbe172437186ed11331d3c5788c53163d1cc620583fb156a2b7c5e1869d961e0ebc5918c77163a3afc34e8beb13221e943718ef48d3b0ebc5918c77163a2c3c75f8db103861a744ce88310f4a1b8c37b8bdf15e11a761d78db1038a070c17883091dba2c8c63b8b1d161e29644ef8a1f177614e43008849115a25a439888990d3a3c143a44731930e1cc43d2489991b2226275fcb2308162ad458085fb177626744188f86891f152c0dc848f1eae156c4ed8a1b14aa3ec47478b171d7e22f45f58bd713463edc3f04ebf8ab6262c79c4e8f8f4a172c37186ed15de3bcc589448f88160fec2478ebf17d6268c5dd85f51d1d3afe24783fb1fae18e44c58ebe9faf0fec2058e8e891f0fec20583f3091e0bc41d787cb07063e242fa8639177626744cb88c110622f5c184898b0182381c7eb8b2c9fb312ec2d94fd795ce2af47eac3630b6216cc2a284bb0c5e280c7e8c1590229381e3d285cb0dda3e842d984bb1c0e3b8456c4fa1956e2bcc7738b289f130fec56e840b1566330e1f98ee08e631b8c358448f85e20ebc247855b13b6286c52a8aff0c062eec4cb88d717ae0e543ef87e118460acc31f8fa08ab717d431c8bbb191a1f82297c6031776265c5eb85c719861f82247c40b07f638b42478aff15622b6c2fa8bbb133a23044c58faf1605123e1fd840d0816103c17883af0c062eec4ce89971342230447c8bd7127e2f146d88f591dba0c244c581c5018a156c31c858b0fba177c47e85530e62123c297800d8a32243402c89fb001914be028852f0cde17140c98877109a28245108a131e2f0dac6fb455b8c062eec4cb88d707f6286c52a855b1d7d38b678b8aff161217d431c8bbb133a265c4188bd70f4a1f742e586e30dda1d3c7168aec9e2f103420782f1075e180c5dd85c7133a265c58b89ef145a29a446088f917ae18e42c58db106121f742ef88fd038a03142a9848f16d1152e2a58a8f1e123e242a58a8f14e227dc59385cf05e206e41d78f171eae3e8c5a18fd1117a2fac5b988d713460e5c1ca8bbb0512181441588731fa60ca47448ac09fa705ac05781249fa32c347d18b431eae0bc41d783091f9e26744cb8d3711ae0e5c05480cb1d122174560886d065205ac0924fcf875e0bc47e6c30901823f2e7e48bba9d4331dc59882f11d413f262f785b09e2f3e242a58b2703722a3c7d18b431d123c5c5604fb38d161ba43554fa3961a0bc41d78c7716623e8c4ce88c11d430c2406085cb1d4216ca7d1c3af18ee2cc45868bbb0bde172c3508afc96af0bc47924899815202b41cd89170562220a2a5cf890b9e06e444c8a8316ae30841a8834d0a962c8a610ca5913be287c17883af1f662c8c7d1899d132e230446b8bd706120e5c3ef87e1184604ec0548fad02de30827d1c2f1075e2eec29c8fa3126a04fc0a483971f8f0c247e1c8c111b53ece5808a5913be0bc41d789011f66265c46b8bd7072e05bc3f04fb385e20ebc5dd85ef0a723e8c79e893511b604fc1cb4b5787f62b7c5ab83511cea2c8a5abc3fb15be102c55a840f12022f0c59149358c1a20ac49b490196020bc41d78c77163a24044ce88c110620c243d280c10dee2d5c2d9490196020ebc63b8b1d14b2277c1788bbb0bde3cf446d88b902920c245f589910f4a1bdc3508af0917314e417883af0c1a24d449c893710da016476e82890e8622f45f5839b132204943d28007001202d437688b911f522667c485cf0372240444c8fb3067e3f0c7e2c33f1476399c73289891dbe196c32b84210032005400b892c9f871eb45454fb3937e28e417883af1eae3ecc3f089ab1352230460388d91b620c245dd8397072a0a140d680a90c0a2114424882b111a22b443981d1024a1cec03c826e9f673d5c5008a3905e20ebc31f863d1f6626744cb88c111ae2f5c1848397072a1f7c0548c0e9ecf0bc44c38985188623645eb8db1072a1f7c1498f669133226419f834306a20d343d68db9957a2b9c53589891dbe196c32b84211b713f0600b89669f7b254c55e48999132173c17883af1eae3ef47dfc2f1075e2eec2f78fb30fc23cf44d54f5785e20ebc7ab483f8b9e0bc41d7883f1f7b26744cb88c111ae2f5c18483970fc202a431f8eb29f772184065483f85e20ebc5dd85ef0c0a3e8c41f8fb30fc226ac4d488c111b22f141848397105602a443180ca9f6719945dd48999f363ecc1a188989f670bc41d78fb315623ee47abce4f133a265c46088d71ead3ee652889d70b9e0bc41d78fb90fc226ac4d488c11a6e301c46c832917760e5c0b586051f2d3ee650b8a5113ae173c1788fb7180e3dda7dbc63d0c7e0bc41d78bbb0c0a3e8c5be884916ce25a47db87df135626a446088d91f2e0e5a7dbc2f1075e1d6415983950e92236c460898a9f470bc47d14fb59d06032a7d9c31f0b9e221c31a8e750fc23ad456d4f9b94a2275c4ec8a530b9e2c241a88fb10f4a172c37186ed15da3e6c5824fb185e20ebc4c38985180e310c46c8bd71776393c1cb87e10c0a18fc7cb490192023e362058a7707f6) (ReplayFast.packedGroup 6 0x301c5dd85f5135620c42a58e8e86ab01f41aa8a01137e28e47c687df0fc2308c31a863f107e1e94705866513122db45dd8a77150e26743608ec4907f3d5c1d78987180e2eec3028f6686ab01f42e38355036a156c7cd8afe836b38b444281b486ab06e403e87cb103611041aa86390a963e2474789db14aa3ec22a5c597036a3d5c2cb81b5107d0d562cb83af18ee0bc41c18a150fc20fcc0da8f890bea2eec4ce88c110620c240608e0680fb06e476189ab118220c403e8b2515062c8c1a887a50dc61bcc58e880f1e1d08b64bb86b080fb01f4761822d16122d044d4891505e20d547db8b170b1617c4749891686ab3b0c03e822d0f722d02116c9ab10620d541a885c71a0d01f603e822d1fd901f676181b91dca08b45458b41162e3f9459a807d069a152a03eca69145a2d042cb89b1106e26a446c89ab1a5223041788edd101e2b9c1fd83a51eb6121c1cb8395089236c4184807d023604840e282330452032c5178e8c9fcb2a2c4d588c10372203c57383a5069a30746d88b2d03863d327efc5f71fc93ba659d868d165908b67728ec3135620c41168a8d06a21e942e586e30dda2bec7798b36845b3b0c7728597037208b454089b1106e26a446c89ab11820bc44078a7b1cce0fec1d28cf1072e0e5422483090516046c09082a705ae032c432c865116d08b676189ab106226c441b88c103720d443d285cb0dc61bcc3768ffb045a2ae4205880f1dd22b8a116c6ed0de61b8c1a88d3711820bc44078fe914560ca419380e5045a2f047ef4ffb935623040dc831f1fd33e8435786b10976070c7efccf11fd13b9676189ab10621ee45468b4106a23b927eec34d1d693b0e1788ec3164a2a0c59183511fba18d44c48ab51fbe3fec5b685bd15e2039437b832916ea1e927fecbeb0dee26443d24ffb9fce2c7a7eec1b90fc20fec7ee4fe582361782298c5e10a62179a761cfe51d862d040dc87e107f6152a761cfe5142a06e4761881b157e0d8c50a8abf1cd61f82798c6ed1e613fae0c180be9e9f030418581c3039a3d3c5974ec383723f943ee87e107f60fcc50a8feb1dbe0d8c2e58fe91dce2b8c3a88ec28327064c7fcc84710f93fde10e86e09feb26245204ff3931228227f8c21706693fbe5aa8ae09fcb3f947f6ccc516813fae4078aac9fd3203c56c4fe58c6a172c7f28a8d15f60d444c48b6d157e2cdc2058fe78dda07fc3d28b751cc53f962e586391fca1ee45404fe58c6a0d447f287a50dda1ee45778b6d16253f9631a82f1130a2dcc3dc8aef13122db45598ebb16253f8e4c48a2a9e130bc47844fe18dfa314a7efc40b1e15303e1788309072e0e54062816f181d3f764078ade9f6f18e457f85c7162d3c261d68e449d9b14e45be454f8b8e2ac22a5c80f15cd123e0e2830a86ab171c53f41b98372123c5548a75153a152c54d85f506aa153c4d589a91a6e3b322a7ca9d153618e47db4355953a2a6c2fa8355153229d4552854f135626a44188c0711422a5471e8df38f4a0cfc7328edf131203d42df8421084615a47aa454f953a2a6c31c8f088a97123c0dc8aa9153a29d42e78df30a9626ac4d48d3711b23b347448a9105ee102c2a78faf87620a241ca454f8816181c3028a3d1386210443687ad05ee0cfc1be8329152a3f4c2a74f15881e10345b34ecd980e228454a87ad067e0d94548840b1cc607fc6268aa08a97123c0dc8aa91be62a742a586050c0e199450a87e11d9a2a44207840d07f62a547d78a9f147a28144e187471e293ede50a87e115220fec5e18a949d5f0bdc7574f1596fa2d9c3808c6f1541152e7448a91081628545b786350a96301c6488f869be7123c0dc8aa906aa2a646f989ab135220c46038fdf0bde2a9478a8a751f6e39fc3d28fdd15293ede37986f71f6d3f7e5528a7511422a5471e87a51fbb0cfc7328edf1312108421186571ea93c5653a86351fba1bb478a4fdd8c6a1e944c48e649be7123c0dc8df315513f6e38786b09faf0e541cc82ff02493c5655086f716da2a5a6f9caa51be6301c78a8f089f6f2a7c3508a969e2b18d44c48a911cca0bdc2058f769be72a746f986651e1328543f08a9107e60fec7708a949be72a9454e88a1152a37cc661ca150fc2330c5484e3d8dc61bcc37b8a9f16aa2a5a6f9ca750c6a26245488e6505ee102c2e58a9716da2a845bbc6ed03fe2ddc3d243559f0a2a9471e8a9d14ea0d5454883471e29152e3e783b107663c221aacaa50c0628f44e1831f0a963edc4d48c070f9e22841d883b3152a0d546f98b7d11a53ede4a987e09c7b3e14552854b1c7a265c6038bd70fc218d47c3c98915220bdc7bb4e3d953a3e1471e8aa49eab28fc00a8019002e2502784ca9d0c7a18fc51e8a0513863c245b38b7d0e823bd2784c7591deb1f0c5514e3d8c06228454a837d0b8a1ec454b4df38e8a3ebc54f454b87f63c52247c1b90a96123c5478f09151e0ebc6f68bbb1be62c344ce883111822c9c6d8898b03862cc471e8c4f168538f63d285cb0dc62f7c57e4df39be62c9a247c54b0372123c71e8a831502156c1f9840b14ee3afe19f8ede9c7b123c2a581b906860d4471e8ebf1de93d0e6038bba9d7f156c75f8b169deb2ad47448b229c7b123c19f87ad1c793afe7448ab29c7b123c19f834306a23d52398c6031c79123e2a581b9091e2a0c5408f8d0ab5123e2a582f10372)) (q (ReplayFast.packedGroup 6 0x38a45528a751e1e37cc4c28b7317ae1f7c10b8a911cca398c0ff8ec4842f1d3c6698aa10ea22a8c2dd85bd09b2137407d80fd12823d5410b82e3084209e41674f0f94ea1bb4762cb6d154138f676187e1135620c471e8df39be62a92669ca3f0e0613846698d190b8603ec4a04e3d954a2a7453a8e3d1d893b965aa8a98928f22140dc8aa7100e22145538a9d154a251c762c5c715313b0e1f9840b1dc22a4275ac1ff1cc53a8634b81f90d913a362d78cc3892a14f42604947910a2a9453a8947153e1bcc7508df3110a2a9453a8947153e1bcc7508a9d155226145eb8e8d19862aa2750c88515522a7453a8a951cfe3a3631c87b91535251e4428aa515522a7453a81b91c522a9454e86a10c362a6c71e86391cfe203c54a4885837201f454788851d1a2d0c4a3834d102a2baa716c5c5164d251e54789471662262c5f589a31776288c3e18dec928f2a3c7468b4314e62c9c4fc8e2d17d6268c5dd85ef0c062c342d885af096a12f406980dd128e01ac74bc1df1d7938b65478e8d16860ebc59382f117460c240608e97161a180c5dd899d134634dc41b85c515fa37dc1be836b1c5a2baa74bca8f1d1a2d0c5d183af05e20c240608ea115d61c347e48bbb0f5e26744d1836b1a6e20dc716cac11c5a0fd474b418f96fa063c1698b669d433a3440a8b429d27063449f866e9d1f1c4c5ef4e8d964e0d442e38fa2910b01f40dc8b45100e221273dc5c515f938b65478a7308a23c4c0c681151bee00f2442c07d164e2d0c4428d078b8e2c32610c6991049221603e8b27151e2d0c1a88b450372203c57583a518ee2cc4610898718862212610c7a50b961b8c5aa8afc910b2a3c5a1835115d60e947504883818216d2333c0a701d106d60e68ed9061501f617881b900fa06d450f89df14b22a0c4038b25075e205456f83fb069a199c58088830fc2308c3ef8fad110a26744cb89a31182235c41b8f59072e112c0b7897b9ff20652442ca59069a287c5dd85fb1eea25f45d18d3d1639220e1a683af05e226ac4d489b11182301c46c88371eb22eec1cb844b0bf618240b18f968ccf0d341fd83af0b2e220c31a8c210b7a199c0728d491e15220e1a683fb075e0bc444287e0836f06dc441466785e217bc2e985b1072e03047e3438f91820c220dac07d05e206e40da83af071e28e4500866714fe180c5dd899d132e230446b8bd712f6156c1cb83950fc2308c3ef816f056618d45b3886f1f26205453d8341110f262453b4667871e06d41d7807d05e206e4683855b102a29ec44387e10c6a16f4072895314ee0d041948d4916e6199c478844a910f205453d8a810b2e3ad419f87af0e1a2a1439d88869b73301c4654d0780fa0e3c0dc897b87f6205453d48878f862a221c7c1b5075e01f417881b9071e36e42ad8815110e180c5dd899d132e268c69b88d717ae20dc1cb87e118461f7c0b786351c5a341c04c8a4912f63fd2443c55b15b62bfc1a68eb51eae1f847dc8635110d38b601b8039065e3fca683c2f1132e235c1ca82b3072e26744608d0700fe211c5b388ad10e63ea42c78f79024a07147b14e0796ca2eea6dcc3fb102a2b6c5158d5186d6171456c88998e321eba2a5cb6506110e3e0da83af00fa0bc42cb854b113218d431c863f1fc635447ab8fbf133a265c46088d706120e3c1cb4d51869a0d0c7cc4d3d83863af244cc597075e0bc444c855b0fc226ac4d48fdd1182301c5dd85ef1f7e16c419f80c1061a07343d7870d15c122661d782f1081e10341fd8a2b139e2924507836b0f5e1b8c38687010e322b845718ad9039a1a2c40f884d113226744a688c10d563544186481f8eb6133c40f8c6e9a0f009c014830c92031e6435548999776393c3028747108122164d589a91182301c7e6483f8df61eba0dac07d037206d44038a8c836b01f417881b9036a201c5188a6d1616205457483fb074a0d3441f86390c7e18f47bd89531eb22afc69e8b6f1eee2364607483f869a0fec1d28c1d0fc22cbc4d589b10e1a230469b88371b6211241148e630d3b2afc297c36b0f5d121e1be897e836b0bc42cb81b50a5e28c44f98b190c72152c57483fb074a0d343f089ab135226c446088d9106e36c41848edd072a0e5c22481c50236048416984868a9701f440a81b88a5f01f440381b8890f032c42e88a5103a3c14137435587f61f820dac07d0b2e06e42e781b50f72121c7ee8354890f29b4518859705e21f8461186350c7e16f40728989157e0d0c1948f771ef62dcc46c88f1090e0d5640a8ae8836b06e403e83fb08161ee457481b5081639ac55f41b586ca202c55f407d86aa2a2c03e81b90f96206c0da8343157a0cfc591852f110a2c5a297c355151601f40dc87cb103606d41a1833f088236e20dacb2315160ebc178854b036a2c2429786031776265c46b8bd7072e0e543ef883f0fc1152e5918a8b075e1f2c178854b162e397c2ad8bbb0816267455e88c10612262c0608fd516590d5603e8355143e277c52c8a8306a21a742e7890116023e747cf840f081a3cba34ec69d113124062cb83510b9e30842078900907f0acc73d435586aa0d44732833f00fa20fc54088859cd6156a41fc3511f890d5603e85c706aa26ac460883117461e940e186a70dc620fc53f8e0b17be2a1241fc07d06aa26a46038bbb0b8e20fc0da8f9b0e6120fe03e83551352) (ReplayFast.packedGroup 6 0xfec20583f3075631dc5de880d0b4227765708f89156d1686406865905e20d441fd83f30f6e1f5c4ee858b0b4228ac57288939126261c3d285c90dda3cc2449cc43122e0c1c34981c310473d3457145a1901a1f5c32c85971e9e1b8c38787a5130e310c18381c30d6e00cc66a9009092638521d5c3fb08160fcc5de840b081a0fec1d58cff06a20bc434f81cd0de61e944c3898d130a30ec6218833178a0c2c7cd80c50b42208c48b889311621a44345900e99ff203432c840b19fe18d47528989156d3a961a883fb07e63a944c387a50b921b8c3768f4f1e793a9640687d70bde1edc1c383ab075a0fec1f982f1188624545e289dd0b1619042f289171dc629245078ea515c93b8e32082f1178a20341d583ad081a103c1f98f4f0e1e1be477185110d263c8a7a7c80d0fae286431382e908f619ec3cb49dd8c2a203456e89dd0c4e0694174847a99ff0d442058cff0f4a172437186ed1f420fec1f98a1920123cf65158f3195b23c1e7738ae299ff20341c383fb07e6261c48a87d70bde185467f8e8b8b16178267fcadd13ba402210bc3fb0372085c4f88a6b16822c24573880d0c4233fc5f388858b0a258210bc3fb03720d4410b8635110a2c2c52989d915b620347838c7716063a2c3ea8be70b0a19fa783cb0b07460eb41d58e8b1606275c50b8a510f721edc57f8b070c821cf474a4e8b901a0fec56d89d914a6275c50b8a5106a2103c1f987b70f722c1c57f87d70c82189c174847b0cf61e5c37186f90f4a3c1c58248858c6a0fec1788e8b1e9e22141a8880d0c423e1c32c867f0b0e16142d88be701822b647fe83089d170fec20583f307463cc210bc35105e206e410b8a6d14a220343108e8b1e7a1f5a7b1c9870f49085e1a883fb08160fcc0dc82171ec62c2c52989d915622b6c40687b720120f7c5f386270b0a1a2433f846908da0cd466f87930da60b2c2b6877ca01320343eb862705d211ec33d87930f2e1d3c3718daa9ec70d441fd840b07e60bc40dc8f4f1e7a2afc7708ae89e7b20343108f870cb23cf42d889ab0182056c3ee83090e9e2fac4c887a50dc61e3c3c6829f0b0a01aa7a7c3fb08160fcc798c531177b2afc57488191f11250617487929253161c5de421786a20fec20583f3074624a44a0821710621e9437b86ed0de64054798862120193cc667f900c9d4b144474a494193e614c44eb49299462285c298c80d18f1085e4d587dd07460d441fd840d0816103c1f98663202a085c3d286f70dda1bcc7b1882d1252173210bc3f308160fec1d1901513561f74497838707560eb41a882f1130e310c10b89411e2a3a5442f85310b261644065848f104125061a8875b0eae154c2f185ef036a3a942758a0319fe404210bc987188630ec1f9840b07f60e8c80a89ab0fba0d4417889412012085c8058cff1e9d085e206840f105a25cc3ee83ab075a0e8c3af8f31042d40565858ab115b6404e4068f889283261c62187dd07460d441fd840b05e21d5c10b81cd061603044a08abf12b22ba210bc3fb0816085c27589411406404655f8ec515d13d8e3ab8ea5a01a3a947538d7d1e35085e7b1900919fe2c64597821715f53d8e7b18b0aa01f082416c8238a01b2cdc5978d7d15f5402e2d890098c42184458c5007a00a0e525c7cb8f061140160d6828504dd400e7e2830ca003191c4c44fff835e07427fdcec117453fe656e8fe59fca2aca7facadb1fca2ac27f6c9350c823a527f1c8db13563f8a7f4c69511f93f9640b8bc29fc70e5439487de9fbb261c6038bbb075e14e462183511e12236463b840f081a3a543208f2f11713f562d2830892b306944ac4fcd94063b127e4c5ff0c023a527e3c8e113453f16090811b019525661b189589f7f20c43d24fb981fe1a0a7dbc4f9092613027d8c6110b613eb63468d249da718847694fa9902e39d27d1c6510c9a369a45dc94f11753e7e0d286829f3b2bcc2e48b029f3700d401c8a211f33073411e4f978b922bfa771c6351dc61edc7c9caf70b922c1a771c6211dc6027c05186849dc71edc4f68ee29f1b3dac0e68a5c9f1306941b184789dc718847714f758b922bca32cc6591ee93e1e017803313b218842db4659813e028c32c86889ef700c401986b69097162c17880c50242212a7bac09f01461a1a7b3c6210b613d8e3dc8afe9eaf090411e82a905b13c862f385df0242046c2fc8b789e27172456d4ef59d8e1f82762c1a51a5d38f61a8834d15cd37ce5b68ae2928f25f458849418f723c82442c63508163d4210bc6110d4106e61c181b9110a2aa453a8a9d128e085c40a8a9507f6250431a8639153638f476288a1180e26246f94ec58bde180c54c85b10b7a16bc2dd80b901e6037408181331e1e17b42b28c709c7b205454a83fb1c7a1f7c2dd84e11de937ce7c383471521250640a8a9507f60ea454e8a750fc226ac4d489b1129a34a46038837114217bc30185f515322a6c71e8a970b5e16c424d80d301ba3c4c4a08ec51e1e2a843d7870d1be62a7a4a0ca3f138a1b8c37a8a9f0d6212d425e894103be01aa789c3fb153a3b147878ef595421d4477a4f0f8e021eba762c33f1d8719b42254e3d902a2a544d48c07114217d454d8603153217bc3508a9f0e763bd26f9c68b1f661b24114822b0891334e30383b30f9d085e4a387cb110a2aa454e81b9154a206c7618e3d0c6a))) (q (q (ReplayFast.packedGroup 6 0x308c768505381ca2fd281dc18d0d051ec640a87b08043008481d8f7b13c9411e3ab884c8d6b00cc01886e30d6940ee0098011001e411c81d505188260ca4827c1730fc141360548122a08f004c008800f0e761f144a2502fa05e278281dc7bb12dd409e1e2882b11cd32be4078cae8043008482380130022003c4b3896f1b82171c4f081a5102200bc016810d006600b40098011001e40ec4a18587204e1412825c0e502193706008800f00263702823c00f0022004c010896f207f202c73a4021939a412c4e4903f0042411c4e2485b88160bdc5eb8b7310b62852010c9f908160bdc4dd89b500460ebc8268021061222f44608bd716e6235c4ce87df142a308c1948e4b072e3ebc5dd8173109a14e409f884080430ebc20582f7137626d40108bbb19c226744cb8d3717ae235c1948c23072e029c0b58e728043004c008800f0bde16940104c0f981e24d2826c02f005a0cfc7a7504b93c240b44f89049902a39d2823c02f00620dbc18c44538632114c18d504591a20caa816c0130022003c81650438f8224aa820c82b11ce0f0a81fc00f002600443de89ed0f6a25bc01980310d6e1cec4f2503d8f4a23ec4c2503b8b92172c7c389e09eb70fe47ad5039881e391a815d02b089540de2278143089140d61088421067540ce0e783b5060d40c62088e4b0fbd40be0098011001e17bc30180219b660082816c5c71b8140ae0c680e5005e00b4086502988020c9a813c5b90d0d40962c3850c9b83370401050238db2408636e876f043d407e030802f005a405280ec68f0d2220726b7c1cd1add406e1bf87aca03307fc11c4843805e00b44215017902e311280ac1150222404e0bc81a6a023031c253c4a709422de2807c6b713c9403647d8996a01703c4085500982fa069a7fec3771ff3037c18b43e587c60f940354ff587ea0ca47f6c8d10f3d3f760e68a8e9f930abc0d8826c9f431e6c1834d8d8fbe07d46c64f898d220bcc48b4f3d86be0cd2798c03b16fa3aaa63ac36f18e91ffe3ff8e749d5715540ba8b6698ef0ca415a832a982f16c42d9815f182d2e667118b9896af1c5c411c0490a1117e637987a4842f005c00c803e807b06e41c182170f96208c1f48819075e102c1f98659007a24a45ab403d8bf206e41c182170f96208c1f488190cb2102c1f9803d156d17e60dc8383042e1f2c41183e91032196420583f30bf22d5e01e8abc8bf306e41c182170f96208c1f4881908160fcc2fc8c77140617245ab8aae98ef06e41c187cb07d220642c3870f18ee265c5eb81a50d0e18d475587dc8bf30d440dc8383042e1f2c41183e910320ebc20583f305e23cc45018f3d0bf22674460883106123c040608893155d3d3e0d281149e7b0fa45588b5786c6069423e8115053e3cf22fcc35107061f2c1f4840b16ae2fac4c88f01155e17e41b181a51e9a04541508f3d82b60fba5abcbbb075e17bc1a88b569e6306e41c187cb07d220642c38c77133a23045d181c31e5e2ac41b181a508fa1a2414f815f07dd3cbe3878bde9e0f190463749dd8c9a31c2411c217075e0fec20583f30372208c4ee89291e5d2776570881913b9208e41183fb08160fcc0dc8f071e5f2b9c40c8f889e0f0fec20583f303723c1c2e48ad910323d3a783c351042e0fec206840f1e6228ac79785fb177626744188f069e5f273c5078a4906a23cbc783c7a50dda3c1a798c351042e31dc4ce88c117463b760e18fda98ef06e440c8587177617bc4b0492986a231da45cc7630db5208e10b83af07f6103c0dc8663125238f45248a0f15ce2b6c4e78c7715c23cf456c8f010dee261c4c28c07188623645eb8bbb17463b7478488b91f923cc40e18fdd103e208a79ec70f09761a842f78bbb133a1ae446081c3174524a60dc8819042e0ebc1fd840b07e624a44ee8fa118ee3e22494c1b91032085c20583f31e7a24a47a78fa11f123c044c38fcf980e310c7e74f899f122af27d0c33f034a11e27c5c2f1075e3c927a7cf89155d3cf67c48ab092531c3c2c388190cb224a401681a50f2e1a2417486230c3e01aa798c53910923fb44b487dd0e4a1d2265bc57f196d3c763e18bb10bd93b8e2df8a198ad231c22fccaf915ea168637687a488d315ac63842178372085c234881308163c72234c5f914320fec2d088131f0e3e2c409865917ce161434484690f5928661fd840b0bf22862752c29d0d6117e640985f91f1535be1858c7997c23eca2fcc813189a0fec20582f1178628244e38a4115721ee43db8ff91576162c34987511d5a23ec47e8641117a24bc4af8f1519223b747ac8b7d0bf214447a483910bc928664098c791fe9221625e8d708c2b19043ee45a18c42189430a88cd13b22f9c56d43ab8936220a10bc3fb08160fcc0dc8217075627c45358b4115ce20342d08be70c4a22122d0d01315790eae1fd840b07e60e0c1d585a114de2afc5748819007b06941b1847d053e0fbc0af815b0d1204542c3803c8b430d441d18c7707f6102c2d0880d0cb22b844f283df143206943138cff8b0a1a222d0c7d50b4128665f3802d005e2724449c1a506c604522d0c2f106a20e8c1fd87b90f6e16845158add15ca162c44945a1901a19642d087a50dc628645f3858519be2ef623686888b43203432c83a3130e26146218bd7060e070c35b803317ce161433f86890c6a11b46b743ab86a2) (ReplayFast.packedGroup 6 0x1e946758a630dda35d2847c6350146027c04e81150226030407a85b9148617246448a4f1356141448f849b0b5542364098658a11702e40714c7d814602746a785c90f4a293c3718c7ca1130d2419650878146027c02f864f0d01412e060904aa10b1bec3d5508386c237d2840c1e1063541fe3ae87dea0fb0eec224507b901a196260fc3fb183d2d7637f8b5ca0f3028c04f86470d0141de2e38a5aa0eb0a3c2245073867a093c19b5071930e261448a8bd70bbe1c9c3ee49a5934a355a49dc93b089520e605180a10e7620e2837c76514cd366e6cd8a6ea0db028404e821506ce0982835c09f013a0d74089448f85e6123a180c827060141a606f85b0a0cf1aac3cd830aa0cb0d6418b506387522aaa830caab15ae367c568505f867225bc19b5043862a3e8e1e783d100d526be48889ae9d0f16447434f7b8bda1f1c0bb814f02653dbe3b6864d0add3db64a688c11f421aaa7b2c5870cfd38363828de584261b6a6f1c80f1b830bac3cb4da79b4e19943e74da7934620dc7b24c618fbe308c4ea82ad16cd305e2c388190d112f9e02c896b0e912e663528fa094670bbc1a08326801f003c5cc43e5801e0f924f4c00f1f45085e007821693cb003c60b49e1801e3db24ecc00f1b4d27460078f6e938b003c6304089801e0222043c00f010d00fe007803e8083003c0204995801e28ca021c00f0085250e0078994925b003c6f14627801e189a421c00f17cd01ae007806a84f714f42924033853209ea017c7b50f7610fa016c34505de37943d2402383fa3da4364402183920bcc185401386c20cea008c3691c19003e010800f138a0d744ec400f801e0cfc4ec400f804200cc017802d002600440078dc12086259c2e485c71286278407a810d004627a427085c10cee1412011cf7b13ca004c008800f2086259c6e0802110860d9c49686f3039a00b42e389e11d8a27443d289871876008c2d38fb2a08700841b589d8a05f1c6c5d34e079c0e2e8a816c5870f2140ae3828c54901320243d443b5876a073c18749bb8cb616f2011cf7b13ca073461d8c431f660c3c1858295076e008a4dac3bd0c021f3a011cf7b13ca26ec0118537094226d4420501f8c861f82807c0fd06793e1e0ce847c9e4311e43c484749b671d443ef4ccf85a21e42503c49d0d1e1aaa4dac9b500460bd4179881c93f315fc3c649f1880a2dfa4ecc843004127560b381690fc127261b18c5692df0b24110493b980e23ca495c1a508e91ad6394839485530ad415443d3836606ac18342a985521122030c2fb0b1e245a018c0a716f100860078011002601844e289c91f0e0bdc49583d312de281c017803100420c6418d902f07461f3c4ce88310d6a0ddc4f848ef819216aa010c061138a00bc018831b07460c6401089d11392403c4fc8401001e00440098f8705ee24ac1e9896f05f20bec3cd8a07137626d401188ef0f9e26744cb89a31a5220c45eb88370d6a308c3ef87e1089611244f882ad0c6a05a40c68375102631346278f2116ce1a1c496893b1042333c2c386cb099a2752477c061138a2724007801100263e1c17b892b07a625bc2f78db313b217ec4778013001e00444e482f70f8e24aa807c00f0022004c4e48f8705ee410a1e9c02f00620f4c18d4f87802600440078f87139200844e883f5125610043e089f89f0f3e1c503c061138a0cfc5034f8780c2271401780311f0e23444c886b5201e27c27c3c0130022003c7c388f51062407c4b386b580c2271401780130022003c018831906e624b43d286f30d6a279280fc061138a00bc018900f86ee0c627eac5fb0f9d3e1e4e4832900c2271401089d1005e00c418d83a320553c8603089c5139200bc0098011001e00c418c8375125a07fc5d489e89db70ed476d4d49876a0c1c39ac28b0891018e3018bba80c3008439a806301e60184017802d13db043480485bc864b1c1436d4063801e0044009832512de00844e889c900c627e4200873513c201840d382ef068200bc016810d01ca0ca469b89ab0fc218e43dc88ee864b00844e889c900c627e42008735077240bc3e78d49134620dc19249cd8aaa1b1a192c02113a227241a0902a80c7008439a8061034e27844e482ef13a20d04017802d0026004400787b50f7e018c4b789d90772180c4f6902d19d627c44ce89a3118234dc41b901f021a0c1c224837f01ca24b411483248e6b27344fc873513db00844e889c90026004400783f520851cd64e482ef004227441a0800f0022004c39a896f077227344fc8bf501ca0ca46a488cb0bde310c6d98fd513b1273601089d1001e0044009873512de0ee44e482ef068226ec4da802f005a10044e6832901ca04340c6844b11ea23c44608bd706121f7c6119051014e39ca4e6c3b9137626d401188cb1a6e301c62188f5135633ac183905708961f843ef8c23052614e40a282ad02d22dfa39ac7b513f2003c0098011201e191c4778f870b1618d401089d1139210041778341137626d401187bb0f6e27344f683a51eee310c46c89151e0a245c6d883950d360a1439a8f20a01f00844e889c91f0e003c009801105de0d0401980310f761edc3dc85bd139a27b447780e50b163fd4346900ea0bb17bc341505b877210041778341135626c482cc8c11a6e20dc18383270452415e1dc84489cd30edc7344cf386820fd467950558fc2)) (q (ReplayFast.packedGroup 6 0x360a6cdcd9b1b5b017452f80a301421c3440a87969a8b01746a24da5860e0c3c6d1c2f50195366e6c08a6a9b3303d41ae83389b03016c6c04d978f8e295a38ac7151acd364e31e8c6e9aff037c1b983189acf0dfc3d74ccd880228ca41cc291051a08e20dad04512b5024e40a8eb680bb01745398093107206d2049c09300ba1fec539409380ba29cc3da809294c70304086483b9076009411f4a3b81ea317a049ca6b1a9e024a466c1ed0635135e06f85b4812723345378ccd00ba29cc39d88031496020c04080851eaa0ee402e8a73119a200c5258a6b069e1dfc26b805b14b6172c527871d1f0628ec53181cd005a024c5214ccd80ba29cc05180a10e7641bc3c844d794d6017453986e30dca135c6cd8a62919b23346664d4f80b6296c2e3805f20d2294a6a3c0df0635350610683349a5b006c0714d0d87ea3432689c37301be231a666ca6f1073017441c8a729933112c22882ab05ad233602e8da48cb30bbc19541b58f6a29ba04fc42519ad02763ae87df056a357202ec05d130a2dcc4c38c43010a020c04086591eaa333453588cd1496016c52d809f013a171c02f8a531a5e34b452182ef19320de40da8a3a9933028404f809d022604540728f611ace0ca202ecccd14d6016c52d805d0b8e1e946968a5280bb19646668a6b119a292c34f805d0dc61bcc51d83791932344a32cc8cd149619646c98a528cb3333432c4d098e8a2dfa61cc32b187208f2666c8cd1496333473a4cdd9a5236b2666c8cd102a292a5afc8151865255e6b287de919b23346ad8957119a29ac5af8a630ea2353c049c0f5012526e6147829508a1024e3728d47130e310c61d809f013a024c041808113720214086811320d603041b38f55076a28ec0e68fb3061e14dc1db83b91e552d7e53588cd00b6296c2e58ee7149d255e46689570dc61a7c02e8cdd16be29ac6668a630dd228ec1b48d09193332640f84ccd96be29ac6668d4114761bd45274b5f8dc61bcc37286f11476298c5af8a4e99bb1b8c050809d1afe29ac37986e51476298c1ad8cdc9aff1b8c6354d5d8d161b224abc95707f6357452349579afe255a6aec7bb1aba29ba6bfc7df135620c46a3cd4f0f49299e0dd81ec92af255c53549fd86a617e24abcd5b119b290c4668a3b068e255c4fe8d1714c6299c53585f9130a2f5c6bf4d1788021a2c37481ff1bd21b22533c957014602846a349fd92ae290c4668a3b068e27f44d588310bf229ac4038da293fb016c52d8d1712af290c4668a3b068e100402d8a5b08821f6405180a1010602040428a6f0e76299c4ab87910f26206c38087a714c607fc4fe89ab1aea1f0c52b49fd8802027c04e8d37065a039408949578e9e1d8c3ef8a6313561a2c37481ff12ad233605180a1119a1d3c4fe8a6b0e361e4264cc0a1013a098c0dd826097c7098c13081bb03e127f602d8a5b148623343a7834917c626145eb840113fa024c4dc8c9914c61d6c3ae8d7f14de1d147248c89109a369c1dd83bd108135fe02d8d1714b535d631c8c88993f125c2614c998146028464f4be38f4a1b943788a631f06293a466ca43014602744668a6b06922f8c4d588310f4a1b8c37286f11afe298a5f1cc991485233652184010fbe1c6c5218401135623345f18a3e98131c6c5f14b7b8c0622824ffc5c514a5233669b80a1013a28cc0fa837f04c11966535907700b719646cc865900b6353c6cb405b80b6294c5bd8a4f119a027c0518681210e29cc3508a5f0c6a196440c8a4b181213242dc84e114c627fc6ed87a503ea26145eb8c890fc2290c1f9833c9813196440c8a4b00b6294c5bd8a4f119a027c0518681210e29cc3508a5f20f629bc31a809d0a161b8c38e8a3b1cfe30226aec73b1ab92dee02d8a531c4e291c5bd82f1147e23348344d21828a112a5bdcd751c4e291c32c88cd0146027c340863516f626ac1aa87e714e52dee02d8a5316f6290c6ba8d2114d6353c83d8a6f1c4e291c1d4809f013a23044188f610f4a045437b836714752dee6ba8d2114d6353c83d8a6f1c4e291c1d4805b14a6027c04e83f505ee2dec71288f5118234dc19480e5021a3d86060830901be28fa5bdce27148e0bdc6ba83f51a4229ac6a7907b14de2334051809f0126020c04089b9010a421c3408a730c6a191c50a8f7714ae26ac60388d91a6e20c44508faf1c563c042ff860116f60b5a690d07b14de35d47138a4707521964466805b14a6028c04f87fd0d0229cc31a85b11ab6290c50a89ab1182348452180830102021406f83411ea9389e83c906d211a29aa690c0850106020402d8a531a423d544668f610b620bbc713506da0f629bc8478d75119a016c52980a3013e020c04080851a9e1a0431a87dd1356230441887a51e021b8c3758a3b14c641b452185b10182037c7aa9093877242461778308a11f41ec537874f0f821f145398a670ea2298c05180a10e761e4437c8a5ea0f3421c53948cd80b6294c30888cc80b7016c6baca4b1032196263ec3bd117f182c3e7405ba10e29cc8468a6b20f629bc22085970146027c04e80830102017402d808500be41e43408a570c6a17ec2c5908f18fa32243f08a4307e60fec07a835d148e04341f88db501c60e8400d88be98fb41ec537908714e64234535809f0146017c34080810106021483c8a570bf6162c8478d4f135626a44188c0718fa) (ReplayFast.packedGroup 6 0x441639d8a8c81431b6c10e80a0a2071c2c36f5101a15e16c287fc1e1063143f610e8431066943ee3bc877b1aa943e65018112a1ef07a435b4e5d9cba170a448c76905c21e42157c1ab055e0a1444850f586f2069408750478eb2411a879c7051bc543c606d8316848f1e942e3833f0b922c745798247150a0d2c1a98ab715c232f66cc80f51dbe31a4498cca500bd091e19f8049048e2b841a48ab71a4e366407a819b0422329402e4247809232f40d280f3118e036c12382df05ca355403584dd0c9a15ec28285450d01091e0248cbd01de069446380db12623b1455b80e50fb209640fa824708ea0f1c1978acc9263078c0ec806b1262160426c84ab0a09091e0248cbd01e63b1402f82c909ba15ec21f850b048e31d2877c5fb0bc91e263c482a2a1db0f6c1ec806aa1d707d40ff8d99156d43a62e58af30b5e16c425b90e781ba01aa766c3b9055211241838d4904522246103889103a100c620086c30d2a00c2147c3b911ea26744d59057089633ac1478c61028a3b3282ec3b911ea26742258ceb031a4172872c719180100c61dc834105de1f7c4d589a91362230469b8c07106e0c9c1948ceb1a920c241e981490a7200c26cec7511b3a28ba871cc071141304e4be868b182543860f086b6a1bf0ea41fd88a1089611242ff86010e6a2df463050dd930e301c1d782f11e722eea4b0c57f12c109e613c8016a1b7063468947878d021e1c34150d987960f2403550d78dfa02821ebc3d707aa01aa86ac51116fd353618a8d4d063541d620c833499cf1f7c6118ce68e6b0a5483a429185221cd2869c34705f207dc81450d1867e0c6473250cfa19e2a143768b28a19f1b943798a86a0872cbc3798a8c80b7016c821400f80b6003a1f2c05b07c927a602d89e8842f016c10b49e580b627924f0c05b13c1274602d89d0938b016c4e2401780b6005a00ac05b0029006602d80189cbb016c72e492d80b624b2313c05b0c4d210e02d8842972b016c5ca406b80b601aa866c2952081432e0e78295060d4326381876d09be1b7a693c3671a4d431e02d861d0c3201aa862c1571ff1430e02d83731a26037c2d981a1063216c42a281e300d543061ae90b581be42d285fc7b50f722c6a85ec2a103e142ee1b38ede9f83016c00c8fc0a1731e6c19550b7956a07fc58f4c33902630ca7d1c05b1f4542d602d8ff90632003c859c2a102be0fb2858c0db19730dbc18b48e390be21e2146c05b06721b7465c86da82e30d0c0ff86e90d160734355894912a22e7c5b988a317d6357436583270656008c11c83070616155c0b8828d0886051c42688e2a15f016c30f862300d542b66998d5ca157217c43350a983fe1bbc36544978aca125c2924bb38e162eca853c0fb067937260ed8dc89aaf05fc6ab4f6f89ce15fc7b750a58df21b6a851c6fd0db542863728aa0a13f193484ec4dd0b75426e3a88aa298a31c7462850999a86044a84bc5870d01425640c8e08a11f1a3481e489191222222846c1a50d0d41362f285df02de4132843c2dd0f253d5621484271ea941ee174847e9bff1c0c6ff507980b62504313507780b61e3c3c682e90b0a189c42187d6a0df0a0c16b506d85ee245c7bb506b93522dba197c40b05ee0cba822c0eb010d40d60dc8a929ec319dc3c94f238422335a77dc0b302453b6e107825e9dab087436d4eab922e39fe4d487e49c4f15a402f4e0d991a0d526d6c7511a2d366e5eb88f90fc21f742ef82b90aa6339a10cc2190381365e39d8aa29b072a4c17b8a909a030d046804d81959a073453c4d7786820d3453b4d5b830a10d26abc0bd0265355602d8015042d354e3988b010bf62c3a6a7c0f30b79350e0d3815500920442687c5090a1615042624cb9830a2e5264fc04904c53146024826094df0b2c02e4a6b81fa16f202ec05b00b900f6181803c80fb0c0c03e4a5f80b60544035403d844e00f203ec7d900f9296e01c8efa8327025c0c94a5393ce3c8a527c34d1db5292e3498d0e948f1dbc7064a4380763aaa51fc361206906de14481b693b30b0c76a49a58aca327a019c1bd0065250e284855f0a19028665c808580b6005400c80171285020e0c3833c81032a2c10a8b3480bf016c628405d802e276202dc05b14b6017452f80a1149e02043898a6b00be355a040c05b14b602046a78a6a8103017452f80811aee29ba040c9a5010a020c0408a3f1eaa017452f805b14b60ee452386b114a6070c3018a4b148631940514a4b948e294c02d8a5b1ab6350a4d2c9a514d636b45254d4f948e355a4d2cd4f00ba297c0508a4f00b6269452d4d4f8142293c02e870f14bd35161ac84250669017e02f80a1149e01743508a5e9757102c7314a4780ba297c0508baa947f0284527805d14be353c53589ff86ee37da050c05d14be3604535870d13fe290c0508c6b147d02866c08a6b00ba297c3868c8f0142366c5258d8314de0ee46c08a6b00ba297c38686b10386016c52d8083010202144d589a91182301c6d88ceb148e17d46cb49ff9b0229ac02e8a5f0e1a1ac40e18d8314de366c52580830102021405089ab118227fc7aa8a738772028a4ffc05b14b627fc6c08d5481470d046a940a19b0229ac6a287fb14e60284051805d14be1c343c8874f00b6296c6cd8a4b010602040428d730fba291c31c8d9688d711ac25f4d8380ba297c02d8a5b1aee))))) (q (q (q (q (ReplayFast.packedGroup 6 0x23328f1d1dd1a3a075c21091b523c5479640a8bc2a3c7347421085bd0b7635548f0c0fb09c6010a8eecd1d0f7e10ec8ec82bf059a023c21b864723b9477e572875115c547768df879310361c643808c7116c1476e88b8b329a3b023468e51d9811e2ec42f68133011631ce63985b0a3af2cf48e1c751166d47061b98316a37f13fc2a08588a35307bc15141338f8e04ca5a6cb4d157a0d045734b4d968e2d322f5cadb06922ac21f5d1810fc226ac41887a5230d04ce8d481330bd616ea099c13307d617b40eb8189236b195c8d5c019002a2652639c0bb2355266e63988e10f3d23368c081b9236a2a4a3d3c7b90f7e4602099c13305920b343df82bf23861e4c40a87a7086e03d419c41338f7246a416482cd0dc21efc15f808b23860fcc3718793230e04cc4668421239246fc31a899b0fc226ac41891d32396470438e8f92a3a72c2c2e38b24a3831cec8e2499b8f7e45a2466c6e309361efc3dc83eb1036470438e899b119947068c38e6723021e944c389851876310c5eb87df2306464456a8aa715d225f4546499b8096131c00e899a82671efc09991bf238210da8e1c4ff0a82131a8e0cf7b0f7e46a416482cd0dc236dc3dc82bf07e6126c371918723821c741b684c7062a15040e191c9238647168e38b02a38336dc1f9849b0dc61c8427f918b062a070c8e991c323a146fe8d485ba9ef70afc16690ed08b215043c9413385920b343dc87bf057e022c1f581d708423dec03380690a8246dc3c9881b0266233632385ec826704cc6ab80bb124223327bdc7b90f7e0fac26284c7003a13fc3c9881b237e3dec34051bf8f7e1ee48df51bd848e2c0a8dbc06700d20fb28d4c4f90926012a0ebc7c703ad43a657083b9153d075e8d48d1d002e0b1402f81d71e3b1ab40e04dd7a38a1f845ec91ca9a3b06240c08f1c83af1f0c6eb8719237a022c16482c51bae070400d91a9176246dc27c8d1d0f7e126c37183f30f72461c0e186351b6e191c2df91b90fc226ac4a686ab163a43a407a81d723a146e61f991c1166146de8db85ec9baf34748d48bb10f7e022c8de801f0036126c260806700d2150409985ed2372375c2d8871b01be07ca8eac73b1665375e0e186350f7236dc15f82cd07e61b8c390879303b2461c323881b0842375c3f089ab129a1aac5668ab7165e475c54f4d1d859a475427c8d1ca3ab46a45d887bf011646f400f801b0982019c0348541237204cc2f686470e021ee48ea4dd78f72375c5a18ac1168a2aa48ebc3af0059475615f82cd0e0a1e4c0f9881b08b246228dec7c72379474e5988b3f16861a348e151d1950a2ca45958ab71b66473e6998d9ea39b2a3c4fe8aeaa37b46a48de86ad23721f0c5d851cb8372463456951c5951e2d0c5548351151e2ce45a18b77158146f68d491bd09f2007c24d84c507d646ec03391b900d2006c09985ed0f861efc00b82cd07e61ee438c80171a3a47128e4c8190f25471e2e38b1ca38b36dc31a81c30dc61c740f9918723862cac5428b31165243ac6ce51c38c6a1aac4a48bd70fc2459e8b38b0ca3831aac3dc894917ae1f848c051bf8f26191c40d51bd803e012c25f86ad0a7a46e68dc91bb831206042f651b9802e017c16281c0a36f46ac2d851b580fa46ce56a91b1959a46be39d8ad0a35b195c2dd51ab82a204ca8d4c7c70f7e195c046808f131210fa8d3c1b915a9469640a87aca3470bc463951a18222044c0aa80e2a33f1a4c364519d960e1a4c58250b7a16e2a0a8cdd0ed23330d6418a5197803e006c2f6813300ce12fc8cac4f90b75464e5a28b3d1b3a2cda8bdd17b160546466db918f8d561cec55181cd1511463673287a4a317117c22d8792a3130dbc7fc518796764616596873b16813e967d28b3aa3072cac3a88b28a2d345a4586518194462d128bfc5650b7505c617781709b6f36dc5958693165145f617282a2a2f7180c58e517986e60c528bbc34f05de2dda8bac541097d45ce59b85fb162545c6033806907dd45be0e6834d047945b640c908ca2d71b946ae8bd50f4945a62e38b26a2cf171c3238b26880f101c2048b66a2cb07f48b1c7550d9133fe40c8cfea2c3108423e515f85d61c14130515d8ece1da46aa42978f261e3415d82970e220bb28adc06b21da43c276dc1d91db545662a290eca2af31c42dd515581f2170a8a9c1e70dfe1ac28a8cb5301be16c42a2892d07ca453e0f1831ca29b16ec2de84e7229703cc6aa514996a62ac28a3c6ff0db53a1608d8e84a207138488151458592087a3f8c65f0fe1429e70c8abe8fe3197402e40858cbe19743f887ed010a087419e90a70b7234728a1c21106794506108833aa27f2c2c89ec8c916051fbe89b90a708621fbc88886e0a2770b7c12c4e5d8032138c72e51398b720cf2192c76b064943ee2728042a14f44dc19e90a721f644b6896803ea26f10cc80751358772112a899c3672263280c086512f81fa108c19e512789ce108c2109126a25b1394370512b842a0d84382828d210544a6211805f06b210846aa8338a24f005c88851258eee1dd46aa51238eda1dbc6aa512185a21e4a88fc58507ca1f5a88ec73b15c1446e4468844a23320cc11f51178e762ca288ac76b10061fd2889c35b1be9444627284e7002a010a887c21d13c2170a10bc7730ee2085a886c06b221712f42d7510995e62bec883c73b15ed) (ReplayFast.packedGroup 6 0x338437c87110e1e49ec3e186ad001e465c5d8922b037248f4569522b8f7e1f0c670870f0df21c4400786ad24f641a48cb51f1963e2b2c9158adea32f1b8c25f91970c6a191c8f881b923c62b4c77ccad114f22b3c54983511df147c676f8359236e47c28cbc4bf00ce47d48cb85ed1aae170c19e84c3011e0882949c6350d054a463a88a4b145e1f7401d82b50aaa05d4768528f958a0fec56c528d960a171c58f528b8fc24a1e9439228a51301746aa833aa50f1d4493e52858b7a45fe2b484c298e73bfc5a14bb18c8e31cc8bf8bb0a507191c9135281a3ea489a920c1a5248102f605e803e97ab2f548304f719ee22b5a93fcad51596180c563527d959e0fec571527b8f8602345d8865b0bda05fc2de527988022b0a93bc67708f549d60dc923ca4e710046d3527181ba44025bbc2f706962dda937c2790381004e01f8041002549b6554834f15d549ae1ad8314a4d30a7c1f752679e7e2dba932c345171d498e0b68124a4c30e6c1cb82b104dd497e1dc8ac287031d943fa410b8702042a92ecd3711b5496692c8ab0a4b70bdc55e4b8f971e1e9292cc3f515b5495e3018b1ea4ab2b345b78ab6a4a72b3c50a8ab8a4a32adc54f83450611493e086811106f2069a926c1e30629492e32385ba87d70fac8c34ce18f863382924cac308022aaa75aceb513552e460dc8ad3159a29e468e8a93159e0d445c85247875e0e6a922c5bf017302e44ca4b7788162dda5c8c7a517223eca6c1cdbb1b05490e0ff8abc9fe33fc419b524186de044a8e5c40b156146568b38b4299c31ee48ca864719c1470e0d28c1687d70fac3d29229245e26145eb873b23861f728dec76f05c647227f8cd551fe22652466c359119933863df91950c6a003c24d86e30bd2490428084f909fe1c0c38e8db716c246048c3923723961e94834833f098a474c2df806708e203fc8688f21074646f45668ab722f6460c67051bd9c321cec1a58a88a1a328748db89ab062a253469b81c30d5646f2238c7a5067e36dc31a8115062e4024238846d0f261d3c3ee89ab129a34dc86891bca48317a431a86e30982012c8c092410e0a195c26190bb230e48dc3d2833f0b6241a42df80ff22e23c845a3cb47169a2a4291bc98517ae48d491b87e0a483012c2f4923fa0d2233291ecac50b962b2a91dc3eb246e48e656a840b157d48de70c840b236148d656a8b37167a2afc919c75116dd48c65668ad11a3a1a3435541778bda1a040bb8c72a45f2b341fd8ae0a45b2b541fd8ae8a4571d446b9522995a20fec5725195a32a330c26080670a8a489e2f68d570b7948960e68aa6a4470b8c3c952218c2213a27f3cad516822a3455f8ae906960fd47f350d18e761aac59d8a89038643442fc521f960e48762e38b20a43747e43e7873b1ba1003e3e3800e8adf19242b752198e1a1c642605217858a0afc1515215955e484e2e58ab4a4232adc1a28a9ea41f171c541520d9b661d043ac8a52a41706146aa400f8f86003a904cad317762a92903c34b16ed481656585c5158947de30b806a801f47dc007520395f648062e58b24801f479c00751b5960e46d458651ff8e9e1b828f8c35d06294786548909b16dd46d66d98b0488bf05740af831a88a702348da408986b60c62007c7bf0112117c2d691e10976184435683f30e221be438691ff001e114c21b400f87e6184425d91ff0a8a003c8f851ff83722b445678ad314f22b5c5498ac50ea20d443ef8bd91e0147c6308861b097616ec261808d0abe47c222fc089232a335222ec45d08be1a1a846c805211947f61ae8318830306140c080bf010d47ee1d783a915293f9e56a8abf166e2d047f38a8ca3f32b344508ae09d6b34dc41887a515a62a2c59a8eb5157947868f091f78bd202228f9d0ed062d47c621d881b1b7b0b346de51e1811215148ddcfb70b7546d6047843e81131f0c044518b9f460c6a7bdc03f00861702766c3490f4902263e380889baf34cc6d94d8587a63b32007c359001e0c52099cdb3159e0bc41d78fe2811304cc386808883af2cf455f8b371b3e2a32044c7bf236a04cc0eb83f31b0a022431a86e30e221be43238dd7037236ec549408983ae04cc3df91b51b0a1efc8dd91b5087e023c166808902661ab47bd83152316191c8df4d85a37610fc0478bb105920b342f68d850e1e455a830cacf20c229e26c2c6e11b0a43ea8dac0892376075c8f08421236947868dd808903ae10848f8919523c247ca8fac53d092a12fa8f0c5bd23c216ea8f9cd5518e2170a8f8d1bb222216ea8f7d0ed063502263dc8088a3db399c3d251eb95a62a941788396811304cc38687bf011246ec21d82bf059a023c32391bf10361e4a044c089237702345d891ba81131efc0eb843b011e2ec42f68d85011147a617883a5072d022621d808923cf124c2dd51e383722b5a5e3cbc7139547665728db315c504ce3e381329b031d443f241338f7204ca68ecd81152531ce63985ec82671efc68e813323c610fc32391d8a137426c55051dd95820d1455451b986b22602099d1dd0f7e04cc68e81d723c610fc04782cd057e47648df918b0f26205431a8d1d087e0b2416691e7230e16c48dc84f9095a16fc05c8088a37336dc15f82c9011e0fcc24d86e318e21c842df810104b2070c8dc87e1135625343558af30b962c728f3c7050b621b84249804301b2)) (q (ReplayFast.packedGroup 6 0x28a460752ed931a2e245678a7915a20d443a892eb94964ba66d592e789923852099d18d131a26144188b8917ae41840998aa315422a446cf8a74826704cc972ca8725ca2cca099cb770ea204cc5b7803d14ed4b9601e81329b5f360c59a8b3b15162a9455e8ad30686367c0ff840b1b5d4b0e9618b42a5c71dcc17182cea5c334dc51952df8ee21e4a96ec7710fe94b6e2bc8792a5b3172458652d7885a10ac00b52d583fe367c1778b8b20514b4e0f286b6a5a3431c2d752cfa3ee1a0a8adc36f22b53f0600a8fc0a59b431c72091f78c2647da259c41b09654b2e4e48e64a5930efc3e752c783d2462a95fcaf50b962c7a959c84d115e0b62956c00f252b18442d75291838a0bcc0fc88529cf72c3473d8b26a513399c8f6898510622f5c9215283a52236ca93dc1a50f0d495e6d98f92a48747643ef909b241a36cc5308a2513ce0a3c59b520d94ca28a44f5828f167945de59b8a8d16822ba455f9177154d479e4ea920ca37715fc22e4177966a292c59d404b82ee2cc2007c00f0a8a479c02591baa47f2b9c1dc8aa4a47728ac7b8410b9406042a91bcc692511479e3e392570096479a918c1ff233d46fe3c08686a32b2d0c569900915cd434633d847a9df329fc0ff8ab09ca32a8c6758ae499c3233458e4c458d261b2a5e1caf70b962c825c8cac514fa2bd45578dcd15b12dee57a85c9160917a6705834b2429012e2f4800f8096124c00785ba919b1cec59047a78e0e280a280d10715e513fe55a86031561131e94a8b20801f1ee400744b385c611ea007c04b0f861f1c323800f0e321c6c380870d0c6a007c24d86e3096613fc2638069236e07b43df918119c24a2c0dc89ab129a48c227fc00f00961f0c32387c709661c0438d870d0c6a124c24d86e30f7e2d848c08db702ee287469989ab129a41a48c744b38e021c6c38686e3102a1efc8c08bc3188a34cc0dc91b088e31f743a892ac801f012c00791e687d71cec916400f8f721f0c3df87c70c6a012c37184b30c8e0fac25687030e3a003c3d3918725164a0c4d5883123a61cec93d400f8dc6126c3df87c309661c0c38e8b91095a12ac27f85010926003c876865b0b7e23345b09181172218d48c38d33246e03fc0cf847087d7191c02587c70f7e1f0c259800f0dc62dec40d83eb0926195c32d91bf256600621f5c49b230218d46db918707d64a2c19f89ab10623b7c5a3906921a2131a5bdcb7b1ca13afe1a58ab09ca31f0c8c38e41a57e39025bdc7c30f7e2dec382923e96f71b8c3e187bf230218d4249801f0e420bac32b865b00323c8c8c3923b067e16c42df9069020203fc96390bd256e09641a281f51576367455c44b38c6a003c37186ad095e12d425986f90e22191c8ca8ef9251626a46038e5115a62d045848ae716f62c8a728d28b135620c47288ebf0f493be677c8ad316762cd454581b91b3a466c9214ef99ca2466c0dc8ef8919b18d437192c91e422334381871d06de2e42466cf210dc64b1c3829181067e233491d52c99032192423d82e300314b1e371872105d611d419f836124764602945d28b0fb94b1654c81cd14fd4b0e55e840115cd4b065708c89156d4afe2e392bd8b922bc295dc5c9155d4ae639d8f92a56f2a7c6cbcd97154d2d465a892b586920d2c53d52b38ede1e4c15e86e0a5631cec8bd52af8ac215b43c952ad95ca322455d52ab9b2e2a7a954c20b059d4a9e54387511511488e3b9880324454a9655d840115c94a8e7338daaa5432cec5958aa315122aec0e6802ca53f15a42b686e0a53b29c451a8b31151e2aa40b88ac0a44b4894546529b95c6100455c404b8f8e012a8e8cab715c210048e85299878e462270cce1908024a5e570873b15c94a563018b06a4432d045468b3715d21d449105283965a2a145709183244149ee59d8ae513fa2a2293acb891b3d48861a98daaa4332c2c7fec5c915f5012e3dc804a9763282c5228acd14f22b3c0b88aaa82ef48bc8e8404b97621c040bb8bb10096495c3df86e30e321c6c90c8cc300ce15147fe90490f86460491386570c6a130c2df80f5143a06e44d58d2920c13ff690c8633236e3ff23d3c7c30f4d05de5d8804b24ae488438c9219198615040bb404b9762495c38c804aa4bf2adc20591d0a4af1c345d84d3b881634ec5b741778c8e05da91aca751a7e2a428cbcb29150e2b8c4be8aa098f3073463c897c9b7336e44504eb5a4ae2cda670c37706292ec63dc8ce10df21efc5d885450bde338435686e30e1e1c4466a85ad0c223ad45698b3515162d0c5a081b923de2b9c4508e0d133a34dc6e68fbc9c1b38344504eb58c22187475a91ef24e9459e2dd90c18992292a75ac5ef218206e475a8ad5130e301c63950c18bde0c6c18c83a3067e1e944c38c070f9e43047f35009914232346b94eb58f4a0cfc5a380f5131240240874dcd83fe3732639c7cf23f62a4c6758ac297ab47ec92f8a9297631ee43df8ce10dc61f0c93d870f0df21c448cb8eb5176231cc5ea92809a67075c699923497ab2ec483481b917aa463275ad19719c21c4437c870f0f861efc37191671d6a4a065698b3b15162cd455e87512457367c6998b6e9d6b459c8fa84bf00ce4a0c7288635244d39467288acf15722a1c929840b06963ad2728cb771b3a42dc2e38e5096ef2b445448b771575459e25f80671686459c94051978f7e) (ReplayFast.packedGroup 6 0x1e948f3824687d71f841f987dd0eba31bc4f58a2914ca261c60387470e8a0e3457285c7164220641f5833f034a305c23c861321d90fae5328a2913d631bc3f087dd0eba301c3a38745071a259c572438d98fa27c2115c009166602dc6db86e3045618d454482470f4908ae31a8a89048e18d44c68b89071a2a24371822b130a2dcc4c68b8903fe1b2c718832c871b1b8c3ed8d56848f0d2c115c9891575002605b800916521cec3dc8b368013090405b87210dc6091c00487b9220900266db84eb00121ee46db838d06a61d443ee8d9d135608ac4a68d290e761aac0eb8ae909362d4c322438d869618d439d8f5080131ee400441f98f762912004c7a5130a2f5c6d9898d1712292c4c38c3b179e1d448b581f903fe07f46d58303001211046c681750aaa25740ff81fd007201fc42888ed12061054244838d122d00262e78d8d02ea15544ae8039148621444818489122e0fac39e80088913155424584d2871b0bfc1c68a5b09122e4a6c6c73b14d90fae1c183ea8013242c4538008848f02dc54282410dc6091c607c00f16a5091e581824721d628ba5adc81910eb06945fb424792b62e24468898d048d145e4068f6484831ee4120400990ea002428b873711071cfc7e4451f9f921cda120c0b70dc6147c2208241146229b459b8b2f167a2a348eb8aa706a21e946d5916b131a26140fe81ff17122f5c6078a4a8483147c22080b71b6e1c84371888316562ccc5518a89039a0d443d2898d171220cc0118987180e1d143a389eb14ca11042758d570e9e2d6c5908e4f1092211445b883d05b200941204d579b564b9c3634883a22e220c18f8db70e761d4452e8a21150a2a7c1a887a51b5626344c28b8917ae292c8b28c0f9b6615540ba803d11d5259e2e78b5b0e9e259a5adc8190b0e191c4a091f70cfd259e3d2898517ae26345c48dab0d8e1f7c2aa817525e5220e88b918d131a2e246db87510e7616a65428d3f156d147e05b8db70dc6173c94491ed130e263461d895d1712147c5368b37165e2cf49168ae92442475c5178a4b244a0e0c201873f0aaa290c355873d114e242c2418fc90a2e2e4a28fc6e3016e47b44c38c43180e30ec7338db70a3e16a45958ae515462a24728918f077207342f7849b11060c3a2d4c6e3016e47b44c68b89222e1d4452592e72545147e37180b71cce47b44c38c3b180e310c2d4898d1712445c51781f50a3e4a241f9893d81ea0cf22d4cdb716562b945518a89160e39448c783b9039a16a4187451fa3da26345c4928923a24a9439d81d6816f02dc3888a8f0f722d145a185cf172e003c371851f155243dc96880b716861c3c96c451f86a22d6c3d241778ea226744cb8d2917ae04ce6c6919e823b136402140b78f8e04cc56987b90f86003c37187110e1e24f4976921d06b243dc05b8e23218e4bdc03589c503c2417c4b38d570a3e3a742dc85ec816f1b8c00787c30f7204cc3e38ad30e221c3c49e92ed151648741ac8af9166a2cec3a88693168229a451689ef16124b945918603181e26ac4d489b11a52301c750916502ee467c3e78cd3099a133c0fa83a307621d044228339062e2df4420882501ca03045b38f3705fe047405b4c0f8ea21a4c3ee87df0c7a0fcc6078955180e25747a487cea5cb04cc3dc800f0dc61f0c3e387110e1e400449e521d966a1f0c59d87510f8e2b4c5738d73135634a48cf8daf83ea366249ecb41127a36ba8f3cb070c8e4872322c359197a474a099c00f0c8a1c4438791e702654b3640c83590b0a1e2c2bf90ed225211da8f3d0f723cd495e8948336a3cf4b342d78e410c8e206496686830cfe068c2c2806aa3bf2b142e48ac6981f0cd40fa8635170a1b32099c7b90f8e1f0c37185cf026629b46078b368c8b4be43dc87c70f86003c37187110e1e191435b81e925a21f0c97d91df0f721f1c3e192e525fa4a1c4c389851322301c5eb8837236a308c92b8b37150e2ccc1d48c7d06a61d0c8f3844aa5fb2b3c3a88ad0a5f74bec97e930195b64bfe2e48ad8a5fb35cc4d5883125cb1e941a992e4a5f71f1c3e18acf15a22b0c53c8ac506a63c04699cdab131a18d45c491668c8b191469952f98e221ee43e387c30dc64a24387813324594bde06c85b4a5b34b6457e4d01958e35cc56d416b85ee47a4680816b015e2daa5adcb5b130d03b6076803ea5eb166423952f38b8e3b425adcc4316b54bc63d292ef0b96172494185af0c222a741a28ab4a5df2a5c1a28aaea5072a641a28ab0a5030bdc903523394fe172453e4b5b96b62e8a8a4c3af05e20e527a4c3b107660e147a48e94927b4a04322c6450f4a24f41a58a7d1c16172453f8b778c2241a249ecaaf0b924522322c5cf131a26144188b8917ae4184919864516662ae417b840b1fc626145eb8ab905ee48cc1a58b73130e23642058faf07664a0a322cb771b3e1d443498a4b1b6628245208aaf0fba4594267840f105a24f42e58644a4672a1c544923314ed4a0e5308a2513ce2ccc55c874105ee41445b790471081303e59e8a8d154e469c1a8866325061e92099c133181e2a4c976d00103714a0e4c6898517122f5c9414c0f8266303c3d2835125cb40047054c0f8b9e261c4c689851062301c62188d917122f5c97681b91776198c29c92e5181e28e49418a88981f0ebc178803d1e6a0d446d987df0fc2308c5e28f0914ca))) (q (q (ReplayFast.packedGroup 6 0x4cce1788603201a2eea64fc379193d4cc604b809908a14cbe0549260a51f40346394d798f7235e279fc3fb1ae63cfc8f452558f2e38042c451678612349690788bc95ef2cac57b8d25151135e68b38ba722ce024c92a837722ce1ea492a87fb251e49542de80e513120dfc8f19035037249fc5618d7915554cb655f8dcd15194cae55a8dcd1505205e1358cf68f67205c3d9532983ce49aa993c75108e626a43ef5325853a1e5a991c7fd0f514c861bb87aea5cf0bdc7f68dcca51f0dfc8d3528791fa0a3a1c7c38f051d497e1a08f76a4ab459c3d75243951e3abc53b4dad963a2c9c5418adf164236b455a52058a861e5a8c8c6ef1509459e3dc804a81f703ec82f416b87ea05aa89fd2551661445e1108f3ca20f129457e505d9a720cb2624c1bb0081012e3e1804a94474814563404b80121c3488b8009009620543df86e314462b545a28b3d23ae2ba46b989ab1a52459a511c04b001e002440988150f7e1c346db871b0e321b8c82e85af0bde288c2dd84c9243626746948a4b15ee2624991404b80121c3488b804b0f7e002438d86e318922b5459e8b450b7a16ec3d680e509920cfc525895b11a23abc8838abe98931b8c00487190e1a1c6c3df804b227e36dc2dd84c90e762b440dc8c490c664c8c57b513f96622b3492f9107989206e282ec0090e1a1efc38c9181227e4b9c4cb8bd7220e417457b928f1b65441e595922f1b65417639d85c51641012e95680090e1a445c004870d26421efc6db871b0e321b8c02585bb189213248c087ad067e44fc82e8ad515f62cbc5468ae9154e0bc41d28d24a0bb36dc921905d2322441a82ecb2b15c22a7c9178a4b1a524172921c949129a2f5c5cf9243250e1b1a025c0090e1a1efc6db871b0e321b8c2dd84c900962b5457d8a8d15d24c1c55f404b8096441c0258db70e764c8e5688a8915764c1c57253219f5200228c8c4a52321472e8e58ac6a63f426c554531d95ee1d4457e531ba3062cc298ccb070ea22c3288bcb33222e2cda98bc29d054211ea98ac343154906d617b81b4a627236c1cb4fc1884e10a47e0408983ce02225d2c44908960a9c0b18ba493e327c456d53118a9e2ad2987ca9f0d162a82986c17b030a044a8a5d14b0b794c2e172847480131efc00452f9a5f22cd2984c773084e1fd2983cdcd171642a275acb051d6a43aa982c60316094c0e92c92fb958e3be47318ab0816f0f3c05b52f99b9a2af297bc2f7122d4bce3b98d54a5e30d444c543238d960c8c47d44c7898e2cf2976c08d011e1dc421a87f4a5cf486c8bd873b098d4b965428ae11b9a2ada971c1a30d094b461bc847c9853049461482d6a59f109c97152b981de00fa952cf7b01de16f2688cd111b654a8e16181bf04494a56571834f15414a2656585c7158d49ee4c48d991dbe195c32d805ea2b32d4c8349159231144ee105913a84b3024412c5221868a33e290ec15502ae0c5a682c0ad01951e266828cea84eb132462d40098f72002205bc27503ba1e22004c009168a02dc3e18a22a433172457e4be18d562f840514f5383123d4a907c2f111f53d8617187691ec1480e4658326a3cf0f7c3eb51d5a1b2106c23d4ecf9876310c7678916a31f17245284c0f87e60fec2058ae7181e2af2004c7b90011004e1b08d41134e004a7e4c3a5069e112267ecacb05e22a72607c84306c232ba441c6ab0a6e1d2a004c0b70f86461c3e18883016e002438e86e3181e2ca48c18af316561f744d58d29149613242e5924b1639303e004871d181e48649569202981f1f0c8ea86e300121c7444187c30f8e33f44d588310f4a4ae4607873b1786191c9074cfd8fba1f843a892fd08162f0c8008aba979f051464c4b4795260d5454a4a4383924982466c747179d220e05b8cfd0c6a02dc004871d044e1b8c2e787c31b6e479c4418a5d14422ca48c18af316562cbc46687a50b962d1c58e48cd930e26344c2895d17122f5c5178a4b1b660ad42aa8a43099a05d442888a71216225467b81b1040a102c3a18fc89107479c3e180b71b6e18d4004871d044e1b8c2e788cd146229b459b8b3d15f6475c44187a50b962c945a3c61124f62ddc4c48b469107261c4c6898512ba2e245eb8a2f149636cc15a8555148613340ba8851114e242c44a8cf7036208142058882919b479c3e188cd0012003c37186350e3a2d4c8c7520f95462f0c1a7861124f62b92466c00f0f8e1cec3a386e3130a2f5c4c68b89130e301c5328a2913d62ccc5688745013a4a54466863d0c7e334c5bf51e7816e002438e8f9d0f86002438e92b92431463e4c492f0a31b2a5c882c5c9153143de1bc81a508fd43ae56788a115c541f63a787de80131ee400480b719fb2cb45a087c319f93fc64ce828f071b100c1c64f5186b20cd27a4cd5d03ea0cd2718c42d08563f026abc7c5159d330666085bc9a43025c04c844e979f334c74a4913922615d24f8c5c715bd259e9078a7e920724643a542ab9ed21f7c15582b5047123b61ac84dd09b244a44d38ff0917f18f431f8b6716fa191630383bd0f9d07f60fe875d1ab9151e41b873489a7250403581a3259d1056309854687d7264441b8987180e0ef469087ce848f00ec01c86ca80131f0c004424185aa41f2115c3c1117d002605b87210dc60904004822b181e2a245998b2b1b6e1ee4123898517ae2c1c1f58b3c848f) (ReplayFast.packedGroup 6 0xb7e0ec913b002d03ae0cf88c6810f1c740798087286603ac26e8d5481d750cc16f8c9f03b203bc26c85b91ef5021e04383790092037c06d80ff05ca02e407584d90a110b9600f81d9193632ac00b84dd1a1d03ae05c84ab21da01ac1729436810f0de4024870b2872021c6aa84df0a16158c62940878e160de40248edb01d606140cc8087118e136c06d850b0a121504876930b00d550e610982df04c150dea1a826108ea0ccc1125435811e022c16f826100be11d2a19c3790092231c2858509033e1504a18d0ed229e01aaa17c1d9041a097a710c0eb03323882a16cdf5042a0a32a15c8451d0e24d2a14c5630ada1a1aa13c4bb138150960af85b0a84703841bb90c5022950862c58b1aa25b03bc89653b1961a4ec42d74c8d943a3234639505987721004675828f20b2268aa0fcd37051d2f6e2008bdb1d99507626481f50d9d05960b381650651441e58691071661506ea008b08a8332fc451e5417824a4982871c5ef21c54aee95d8ab0a407454c570497b88e6480a09cc163027225ea4a2c7410e86211200cc019002a005c4a254158e5a0e5264bcc97064d4b460cc92d09d63230405140c99d620322a09c6f90db14dce9b98ab0a823083c192532ba6562c7aa07c125035a0e6aa06c803070106fe0df821ea81707fc11f5409993e06ec1125407824a0e6a044c0d10111501614c827ca2f3079c8bc540386e64d42a00caf9094a2cb29ffcb0515b62ac458186e51d993bf677e8aa0a7fb01249a853fb8d6207940354b4f86922d3a8a0c33f2282399a9fcc60318e54fde58f86eb15e14fd69e38af527e71bc459453f18b922b129f7c3a512514fb69078984a7731c2c9dc410988f6042423b53eba19e1e929f4c2e705454f9e2be878c84bb012412e53e58e0600226efc3670092377a9f1c98723d949469c692509f1b28f47c68a38a7c34b9456653df80be4e547db86e0a7bb2cbc7d98a8ca7b72cbc62e8b36a7b32d345a48aa48d671c5c35953d78862450a9eac1e504b538761bc8e1c97cb2f943d253d3967a1a3459753d198e21aba931d26307354f3e3ce8396a79b3bbc3c85019a78e1bac3768bf114f9110e2219018a7970b9c0f18262a7934f0c55353c78dca1bac579526988f249a423e41df83be1ac2122c2e508ea091415153c59cce2e3a9e1cad523d22ba29e0c2e70f21494659790e924a14efe37886f314f94ef61099146a777136c28153b984261b7a9dbc191089546a613f91a8a7030ee49c053b5834e05540ac85b0a7670ddc5a993b1801e1eba9d7ccc30e714eb61948c2b2269465e8cb8acea7571ddc6f253a98d621abc0f58069097d4e9e10a8369051a37d24bfc37712fd487690e81a6a74b0bb43c853a39a6e33e29d0ccd9002d35966b287dca73f2ba42008abea73b15a42b686d8a7370b0415e86daa7330b0c16386daa72f1b5c3c85395a716017c5ca86daa7271dbc3c740418082010c36e53919bf201aa9c7c4e70b754e3654f82ef156d4e2e36e8a6f0db14c7636d856b0db92e6e1bb8b9a9af34c7457a4b919722191c3e38d78a2bb457439c519185de39ba663ccc715e646445945389857a1e3a9c3c29f0f2d4e1645e80a2a7072754225538185de0d042a54b918f7e2e429bfc2e30f1d2e468248b90a6fb4c64582537b902a313a9b7c73b26d327ac5148a6516fd3ad64f18a2114ba2dfa73dc0f506d64da476f4ddf85c208441304b918f8e35e431a936f0f72377c9bd93210e3239ec50e89ab135234dc6038b9126fa3ad459b537d943a26ac69b932b0b8a472c56d8a7f15620d1c97d532b95964cac56f532d95aa4cb4574537b98124dbe3e38d790c6a377c3dc9371234e478c0dc903526de29e4555905b14394dc638d8d669bbf4ddc6ef9370a6f31e5c3c682c105d94ac64ca80ef0b7d131e3e792b1098d4d2617783b908020d047bb8c071886245c9a487cea69f07c49a7537786d24d8a238c47125361f8293cc3291d5e49e29bac59d06114dce56d8cf915314dc650193709bbf03d41b587af1bbe4dc693d80f506d603ec8d0536f83722b0a6ebcdd714954db61a0834714e933e61a08cf8a6d7124c3574ca981ea32a29b4c05f0671152e2a587cea6cf0df46fb536585f620929b1c71b0f5d4d860f486b080b73e8c02d831703d2036c035535f8d6e003c358535d95fa3c5c560535b86d238da9acc70d0d5d4d2e177834126964a1a9abca7f069a2ac477c82ef20511c7e38f8d66a50f0bbc2008341250d4d561b58898a6a70d1c8144e7185ee39c29a8c1e719364d3e131825f057a08921bac3751c6d4d3640c82e30ed21e3a9a5c03120514d262cf83089d230d04051830903923a429a3c807189d4d163868c00a6870b443cb534185ca079464f533f897201aa427c587109d4cf64208845103a22340628309061a0d340e8533b87f247a2927c049249d03ee00d80faa163198c03e43db87b642c28a8c37322a143be2c590ee806300e40184c618132318201ec7d900794ace04c92b2a5ab0d3496a5079903241e299cc6e501393d8633c8f6083fb1ba40fe51658d26459265ec35d19794cde899810ea0ef206483b49d1843a274293dc35d24f54a4634b9290a48f0bc492353358c9e2622247c351091d278610e89e0a4770e0c91d51e7901e479a984c80326113c8e2108f22969b0c0c5a64cbb86b232ea13dc49504f5)) (q (ReplayFast.packedGroup 6 0x2b8c6f98bc11da73284a264c418f3a03bc556858b0b8e2b7456f94490f8631048ec80e5135634dc93c421798861e7407786f10dee172c7898ae114f62b7c5748217101a3b4c54a4f138dc603bc37886f715c229ec10b8ffb152913b62768eae9da71ee456e87b715ca310c7898ae308e6162c7698ada9e27310ca248f4d15b2070c18580c11ece3c4a6adc04928cd2e166f087d6969716f43438179002d25d60dd821e842f1b8c4ba40ef969203bc06f8aad256a35fc0f1910115be2d2c10b8b8496972d240778aad256a35fc0f18b4a970b172c56c40ef95b6356c5c287c701dd2e165c28ada9ab71ee45c2c21725fd25d63788bf115c10fb606f8f66842f2b741f68aeb155a4ad45a4821715d21eec7b887bb15860bdc3db8ae512ea454456d858b11fa39c44d5863516da476210bcaad16924ad460c8ae10e762b943e287cb067e085c56d80ef8b8e03bc56f4217a186085a5a5d0c720d10fb63e087b501de0fb24bac6930d1a480c57143ed8f7e2d2419f8adf0b8e2b6c10bcff901be41a42d9854502be18ba077caad256a2d2419f8ac305ee42d456d83ed0f7e193c3de8add0b7616f4572858b099203bc079897515c6515c349847312aa1b2c400821703ea1fd46ad82e118a24bfa4bac64f28a50fb619f8b49155a4ad45a583ed0f9225d4328864d148e005a4bac5bb0b7a139427380ef01e625d40ec820f24dd0fb6620864701de03cc2dd90fb09ce076410781c1002e0c6418a827101b60fb25a5caeb067e2d2485a8adb155a4ad4a2b8b4b15ba1f0c3238b851ef52d2e55692b5067e2d245718f7115d62ba456182f70b16521c4d589a911fa301c3458fd515c20e8c5a554878fc218d42dd85bd216a2b6c2e48ad90e3a010e26c8042a16b41a45a985452169521657186eb15d62ab43d2898517ae2dcca4291d90fc21f1431a8ac31b423abaa42cae315d63dc43e28ae50dd61d446994b8b9b3e2e2ca384d438392001c0108307028e3ed2693c049131203d4693817d1a8552065738adf1062520457085c70b962b6c56c8b5509761b8c38b8b5323d9520641885cb15b21a34572868b15c652043ba8777002e520e0798bc0a903172c56c868b15c6314c371870b0f4a4ad47738aaca8ff197c32e8016a8fb00dc01c8659141151ee3ee82b90fc151e61b783dd08f1306e1bc8c1aa8ef10cc00b494795ba251c54053e19a6e23f434593e0887b023c21e547586be0c5aa39d3212042366407a82510f561702813c30b060e051c14a9026a8e30d2c0ff8baa8aab31bc3ad85550d9951be3cd82f305ea209452d88510eba1b22a36cbf9037151ae29985e4a8d30d3c1474c1185d6200c3828c10a8cf161c38e850aa8cb20443eb4e0385d61c74701546385d6206461f4ec78fbe3b1c82b4c1385e2304aa30c6351429517e0349378a8bb23ec4cb8ceaa8b710041a082ef071d46ae06e81a10219005e00b91aaa8b31f1459e4f4b9e962c62172c5410a8a1a12021c04906e603cc07782e50085515e3718ae30dca1bac57093fd15b1515658686031689514e382876b0db2139ca28c4e50b7a513e07980ef274200fa9c9d39b272551362dc81872715512e9ce938b030e16fa90ec3a31fa9404e1bb942301be510c08881151016404a810c3771ab23b7c0bd921c9d474084751414f80921abc35884af03b607944ca806b01de033c05f814f021934ce69987a4a8932f047c180f32245302e60587a4a88f29543df8a70a88b16c42d984bd0c5d510ea1193b316a641a42a2862ea8831f1459f543f8c723832a1ecb450c722c62a1dcded168913fe27f8abea8732f5c6ba54378926408aa19c7012641131e3e184c6a4931f145905063955a418c55f523b8e9e37ba7b8cf7124764922a04cb1116321cec58a53cd95f6129459751558b0a4de27f5cab308022b7200ac01503c23d3200ac701002a3fac9b58ea29fd7502400a4ccb95d217ec56d4375a476398a188d39b1995010604782ec802b1c040208ca106220dd49c5801514de13849cd87910f1e204c77743758e0232841ba9361176e022c07c82ed1fd6300c7f093cc86231c0402086db0dba1dbc88880f918061c041888f0e9fd703e436b821f1fd64552a04c7010d5e1dbc5f884930dba31ac10f4feb83123052188cf4d1942078418880411fd64e2c00a84e10ede4e6c9e64feb81f23fac2de53a38c9e19fa623c2ef188d027e108809ea72f1f3c299813d21994c2e6448401274626aa926cab50c722aca8afcaeb15522b048498b4481af035c4ca4c47874a311c6794def9bde49243ef513b8bde16ba7bdcac315ca2b8c91d8dd69dc749340354edb9dc616f274fc08d030e455a710c6290981385e40387a89aab2b0459c81ff0cb1354e0f4806a972b13342678b6896bb354c58c8b250be22c2a3d5c4fd140514267c482f30e92141e34d8916871f0ee41c744ab8e121eaa16fc709274d091670b806a83e331545ae842317290176024837928720bac8af8c9f00ba06640f8829905424c3412241f18092021c175837922be327c10782df00d607c42558c49095e3a7a255c379019e388216fc0690b0607c425c93970a0d04761bc804928120982043c08706f201240888e1d01a2066408e84ab05be170426c8f7a895704740438ca2823b012408e871d1cb104760438e1d033201241bc811101a20b7c08e80870b7d) (ReplayFast.packedGroup 6 0x52260bd8179067910f6046843c893f208424f8b7c9fdb0bdc7f68e6292f31dd44bc5191a3223222a12c189002d4ec606e94249bdb17bc9d88dec973b0234047843a860b253448f88fd173a0c142d54c3786fe30daa43c15300d5521688685b109e6035aa40cb3915d62b045478dcd15ad445e1af905f0116061488b54678eba10343ef52e390324b8aa2bc7c3092e1ce2781c6951e05514e2148427002d514626d84ad0a0546568ca8b40a89b1394a25c5bb0c9a4f162df944d0b754436857910ca7171ac435781e9097a01aa95ac0e10c4616c292ed44b0b7547ee37e9123a73a4e2a88ec639160143765988b1d0c722c423bbc777002d430e20e8016a11f44a48894ee386da388c8768ee2a0e341c43db908f10361c141758f7b211e1d8c3c886d90abe3e0c2c44f7b8ec601a43c8853b1ef5423e3828763168641c484790c30b0a1e42861cb4320e23c4c560881915d60d24382880d10321f0c45c81f50ec61b645a28aeb1582125c3e2873915ae3dc413282f707520dd492e8394a11f20648474f7b8f8a3dec39c508f8ec61c1436d82d11e26423a838c7630e0a1b6c789907105d62d0c168908f95822bac1a481f515d62b043db87c5168a2b5c7128c2b06e941c6382903d8ec61e3a7f7c7051c113ee686c841d08f53dee4ec88b89e27085438288b89da72c242fd8b169cdf1dbc3b680169bf727a42e14bfb83fe376a26fc4df146d085e5a08d651685053e32e865f09c24ee400b40f986ba3b7a077c0ef155a085c07c8add0f7e1f0c3dc87c715d62b945748ac31ee20bdc9938ae31bf62b64861837503ea053c6f7874f0db64294371908f15c1053e55680ef01f22b743df87c71ee22bac56182f70f862b943dc8ae9042e4c9c5718dfb15b226ac46088311e2503e610b80ef155a053c57487b70f761ed45728ac31ee22bac17b80f915b22fec6fdcf8309c21c0c698c74f1bf503e6556814f15d21eec56182f70f6a2bac7b887b715ca085c07c8bfb95c64764276c6931cdd03e6556814f15d21eec56182f70f6a2bac10b80ef0f4203e43a7876f0eda2dbc00b89ab135234dc75780e5122e300ca4040f9829e2ba43da8aeb0f762b0c0778aad09da3c0453d8a470e0a328436d86d9002e07d4107837521f634dc07c89ab17f62872276caad029e2ba43dd8ac30f6a2bac077898517ae2dcc2768a1c829f03bc5568a49141e34c457287bd0f8a2bac5618f7105ee053c56c948521861aec3b1837503ea429457086db0de21c143d28a7b130a07ec5eb905119cd053e6988ae5029e3d1c571414f955a34c457287c515860bdc3de8f71042e03bc9038a7b029e2b8434586e52079053e6988ae50f7a1f147b88ac315d6053c64090dd152934c610b80ef155a3ee4698899d10621e947698adb0b922b64a248ae30d261bb437288fd14f62b841778c1915293b4e3718f7b15b21bdc3758a7b15c6291c6508ed318813dee3718f7a9f731f2c2f78ccb1f722b64350911c9f731c8c3e585cf0bde332c2fa8adf0b6237cc3e480ef290a44742d880c1155a1be46508fb9289a19442df8017272a4e84523939921f629ec06c80bb0dee2a541d082ef07464f127dcc6f9188137ce4008bf50c9e3ee2698c21701de2ab45248a0f139e1cec3e78ae10e861d046988aeb0f822b0c17b91fb190229ec6f98ad90dee1e944c38915122e3c1434d872b1d0a17926f9caad0f822b0c17b82172406053c5718473130d34c63a087230f96173c10b8aad1492273c3ec87c9070634c456c8d7b0e1e2b6c357849b029e261c838891d0c6a16ac0a38b6d219a2b8c1778472829f1c3c6fc80ef0f4a51240a78d3395c61bb453d4d318fb2085c07794850df232842e58adf188218d43289071002e3c045238a7a98833284a2885ba842f03bc10b8ac30f761f1c56e87c115d61f145728ae918822b64a428d33194234c42de8df30dee29ec5238ed3802e19448634df381de1e6410b8ac30f822bac3e28ae50f762ba43e38add18822b64a428d331a6216f431a879d155a292450789cf0f4a36ac4c289910e9e1d5c3ac8bd716e61b6c82881f510a23a1c39d8ae10e523d340e188549a671be488e4d3181de085c56187c715ba1f0457587c515ca310456c9485155a292450789cf194251342dd8d310de21bdc5708a7b148e005c07c90fb03b63d32698c0e50f3a1e944c28bd716e6414463b832b03ea1b6c3a791231b5603e432090fb10a206a47434c418b162b6c6208ae31be62f043818ed298831d447f78d32842f1e740778aad0706085c57587bf0f6a1ef456e8ae90b162b6c6208ad924062b8c95a8fef0f4a261c4c28c0716e6514c56f8bf51a6249ba7f7c6e30dca3fbaa29c5f51af6486a95ac21715d61fb43b887732295480e3b58f829883085c5758c4107e6480c571876b218e49be400864f0fe9480e62083f3042e2bac3cc80ef0dd61e944c68b89218e347e400864f0b76347c3fa50c78b962b7a620c21715d61ed457490c30f7e2b743de8ae50f3a03bc5568a49141e273c7318329188203945718bf50dd6080456f8e870bea302c1d98944a18703bc46588d118862644789cf130f49310610b8aeb0ed61ef457287b515d203bc5568e6303ea429488e421781de2ab410b885b130928ae2768a14842f28ac1c1879d01de2ab43d286e31eee085c56c8c4115b63dee5aa8ae10dca)))) (q (q (q (ReplayFast.packedGroup 6 0x280c33ec67d192947f606f91fca9970bbc34583430dd23c7aa5fc6e903fe22744658955135208e482881fd0aaa4aca7ccc1ff06861ba47cc4d69868e35a20c7c68b03fe0d1c3e7899d134634a441b87471a7e316c22584490aae06440c7541fa83e28caa5ec34705de52f2808d011061d2de62f085df027612145bc47ab81ea0dac5b094bf0f561ebaa64c07900f61d7aa5fc3370226044498680dd034d52f60e68e56a70b0bbc0e688fb270935a61dc82ef1ad119f61bb9069202619f46b04c6598ca0c1a72bc28f0772395aa58c4e5278934c600f84e51d45314e38384e11a62314a87dc36b13122d84a5889a721f552c65b084e71312062473d531da72a4c749ce8333221d43ee87d85b91bd54fe60c49394a6331c1c98c53e181be40527becb1f1efa2c9a9a9ce6f0dbd4d1e54a8401155126ee07989baa63352c4629529d89ca1b62189c15b05420c4c1f344ab86fe12aa91ac2ef20b30d3482c455b8816156a86ac0fd0b81083e1078bb2a18318dc2ef50a995d22b6c9fc8ade95ef144c86a4807900e3a2457b503f837229e270bc2f1121d2bde81f9235207e42a457b8e170e321c6c3719347100e2c0c5768a7f15622b6c3da8c95161a2a64a619356a153201c73a8af71c2e1c0491a8b049d93102c7f64af7a07e2bda6ecc625108535de6ec8016983b0fd47f64af78f6a2bda5d8cbd71a292bde70b871915ee1c049a3871b2632201c3dd8c95297d2bde57b880719292bde4038e89268e385c371871b0e021ee49a98c1d26321f2c57b89e715422ca45128ab915c62a1c59c929b05de12943dd81cd0c862ec49f09197074a236c45e8be1072e2dcc347812121812bde70b871b0dc64d1c3e58af715c2283c5248a7b155a2a5425281ff068642a41ba817095ef4d1c70b86e30e361c043dc9353183a2bdc54f8a851aee2ada57bce170e024c6438d93470f96129457b8a7715221eec6098bb095ef1a2c70b93190e364db457b8aa914ea10040ff8fed1d912bde70b871b26da1a2c252870126321c6437193470f960bbc94e89bf14722a3c32084010f3e243c46888e10f760c9c5d883a502d61edc57b84cd0a2a21fa94ec2ef26da07fca618dcd20524a729a9cb1115022acc5898b1b15ba2a6c17781ff26a54c663dc8e170e321c0438d86e3268e201c3ce94bd0f6a5084a6294c72992532ca6693190b162acc0ff903f192a2b74a5d9353868e530c8145319a99a385c38087b9297a532c3da871b0dc64c6481f8adaa6332ac4a6294210f3a1e649a988cf17124c6469f54cd900e3a2288ed11d15fd532e589858b16095326577858b15d9531e588858b16055316540858b14fd530603480650c5a479aa5ec8071d1240fc91ace17268e201c64a87ad183a18d42de85bb020616c42d986291f6d472e8e58b0c9e3736dc48b4c1d9c2e1c0438d86e3268e1ed460e8a9f150a2adc5708b291aef2cc496a8f1a983b385c38d87010f6a35dc5508ae3150e2ce43dd8c1d159d430620090d319f2209c753c86b01d135de70b871b0f6a3a9c91a8d7714f62ab40ff834306ea1eec5614d778f6a3a9c91a8e170e3635dc3dd94bd155535de70b871b1aee1c043da90c10f765202860c2ef1c2e1c6c371840119f22e1c07287bb14f21edc5448d81135634a486085bea46b385c38d8a7515222a546e68ec98f762a4a753c68b1c2e1c043da871b0dc6233c5c48ea7155248d43db909a9d4f385c371871b0e021c643da8ea71d9242a64678b891066232c61d868b14f62ab40ff90a9039a0d0ca60823c9d93232c6218e170dc61c6c38087190f6a3a9c7648a7712fa1eec5554ec99a6e26ac3da8e170e361b8ca618a8f08021f943a88ec8a987233c5c48833119630ec34581ff215207348b794c189de3eca753ca9714fa2b645578af515fa4b5475354bf95e62a5c5628a7d15b2304c57a54bd955a2a4453b8c1d158152ee54d858b153139e69078e78a9730234045877ca96f29e41788a74a96b2b741fd8ac8817f02fc4ca54b3885211ea07bcad705e22aa201fc0f7007d5086a108b0c9b03102c6c053e19b0623049f09196a7130b2c9c454b18e0e13845b6856d278952be5228a0b00fd52b60d2881908fd27466cc80f518d227426fcc70f1bf152ae33b9222a5970b8c213847c883310647338e65067e4b2c53c81b92953109476f52cba596399aa53cc07122a1f3c2f083a3022e0e82237c79108de1e324b0ca890e762a1220cce671cca0cfc40c81a512c2106483dd07b0c4d10660d291611bb2005c2bf89610bde29d454694a708f20fcc2128419151e29e45dd899717ae1f8431a916ca94f2a340d291611bb2005c2bf89610bde0e8c76f83f3084a115454791c921f31d3c4ab4961834a45844b0801701e2069460b90f8a0f70f7c83d516185c64582a52c2c1002d528e0d2880f06de0f7423f82e90c4e525aa50c39d29221792a4fc91112c5527608d83969d731fdc75c4fd181b63f424d7c9af0bbd526e14e82eca6331edc98c549981b6526288fc80d0c4e447c9bc549986ba0c5a3a6c96b0e99035606a8994a92f0f74a32549399b64de28bac4f722e9194e3299492a6a729fc5588ef926a552566a98314a927195400b54919222237aa47c569030e005aa46c8af1931522e344817d0cfd312600f801b18921b4c35854738ece1da400b4c6786d63b7c6cc8c6728e5) (ReplayFast.packedGroup 6 0x4dfc00b450785f2141a6b3c7cb25c6359c8c352e3a4ba138428084e509ce16f42e485cb227a2c743288e6f002e4e8417080d30f1e480633985b0a3ef172c67051a58a8616226cac4e509ce513a324ce6f0f2115be28e8b2b0e8e4da228ec7430e763ad2269c8190afe15bc32489410a3a365220ac819082a134a6cac06b23ee4b8a648d1a512c2324490091870696429c6ca80f8a5b743b422a92da9b2b46944b09201230e0d2c853951f1b2a03d489385be9b2b32448d289612402461c1a590a72a3e0cfc07c8d9912de06ec6ca8d9901f225bc0dd912901ea548c22a8314aa4738049578ca30e41548639d874714ca2dfc5995201a092547a648d1a52a3e25849558351230e205464851a5aa3e0cfc5469201154e0d448d29186a4032a34a8f9201214e0d2c3199186a403547c19f91e5230e480440c80f908b23fe48e95201aa3e480489453e78842108c00b5129a25203e2900d5212402547c8f29187208603d46cc8ca303ea18d42b693e72325548651d951ea4032bec501951f23ca461c7629200aa3f0cfca8f8a8d15d20d4c1a3834d230e429ca8e8aa6aa3f0cfc4b095212a3e2b82a90c961067e1cec572951f86a60d1c1a69187214e4aaca8ec89914065462a8dc0df1d12508c4099014aa3332544099020aa2f2064876847908ee068ca8ac2e900d5544e32987f4a7cf1c0c9f355118ed61be47a688032a1f42949c4897482ff543c0bf801aaa1f02f40bf8134aa1b429490d54b3833a52caa85d16d2446194a61ec2e7187954262728c6f8a8a13024e6cc6f0eb62732a83c28d066949965498a2315a62aac6c19264aa0b0d14a81c2ef20a154063ad8bd09c8b0bbc1a283c11c8a302aa7fc40128d153f632184050fc153ee0d2881918353e9e7d38626a4ff0ee47ea4d699f4e42ba1b2c3650f65288e93f8a23139629145058701100e2b54a7e8ac31ad200545498c0115ae53fc38a923514f135a65118d6928662a4a6b4d4fd144653fc5668ac3100e2b5493f8d6929f553fe51187010a5e2aaaa7ecd5f14453a3e63281c31d1d52169c581e903c25212a7dcc3714f149fe93f8ba9144549fea7d8aab1596201c56a85f515921efc56b927f158e288ca198a930e0217bc4e58a4514161ea42d888150182516c56154fba1f6288aa7ac1bb03d549fe2cb94fb0cc617c4a7a927ea9f7288c5d48acaa9cb2b443e18ac8a49713849254e37970e1e6c69f4b799d823192511cb7914461c4c71b8b9115922b1c40394e515aa17ec78b90e516be2b5c9908c8ca9f30fcc07c4a2394463e445bc4a239c6e288a7c8c70d174d38de5bc870d0a5e2de43868c0116f23aa471b8f91299a2a4a7c8c80715aa2de43868acf1c6e29e455581ff01262b5c55589cb148a282c5618f711cb938de1bf8e3716f32b345bc87b51f222b52a7bcedb0b653e4639d87bd15a12de64038acf29ee2b247c891e516f2319e4098e8896f32de49bb8a7896f32b545658ad70c722b34374874718ce089c56a8acb0bea2b0c5668a4514162a4c68e8bd518e60d34632899d132e1d143ce82f505e623047b688f916f20c3a7c8cacd159e4dc453c86e9155653dc5648f91159e2b5c56681ff29f218d431c85bb0b7a2b2c26480e51026316c3d6895512b60cfca6588d115260cb480b8f70a9f32b3c55581ff1f222b5c56694f901ca16fc2648c5b12aa2e24a6589ad152618cc50e54f9a0922b3c55581ff15ae2b0c7b88a1d068e4172a7bcacd100e2b543e191aea9eb1ee45644f9197223e4456b8ac71592162c5678acd0d16412456194f529ee2b2c31c919115264c842e28719158953de5618acf0d16272c5228a0b100e204c56a8c95250e2a4aa7ad04915560dac744889926e2204c07d4f91a1ca2b145638acd159e1ffc4038ad50ff630043d6871b067e0ddc1b58a7915262f546c18f90a7674ecc5c854f38e2e4d42a78c713101153be0e494c31f1153b60d2836308f953ae38e8dc2a9d31c3c3c654e78ab20ab442649e99b32262410889e8a9cb53946198acaa9cb18e48728ad6a9c7337c4218f4d0fae079431354e18ca203cc618438d98fa1d04420838d208e1f7aa46c1452919537e3ae91fe96ff1d1499c8b7ea3ff100c3ef50838c6a16e48ff87dc83e31bfc0f89082a9bb0d9c69354db85ea031418554c38f321e74767542d81ba1abc25e84b5285a01aa7e3cfc7229152c6270944aa86f3d9c31080dd09e64434a16c1df01a5507e04694b120894eb601f8127824e02fa8a0c3612859443e2d88f7389e6034a5bcc02716f103ee87d80fa9cbb0d04a0f4c4785de4eb2607c6f529852e2e1a08c4696931e8401e4375863e0dd24cac01f286d1fc64038c0e8a2f1bb45c54433a2822d22098c6210a2d036606c8994825b04b44ca4127824e2652097c12f1329033e067899481a7034c4ca40d181a22652071c131132902ee05d8994814b02944ca401d803a038a09ac01d0269006e00d8134885f332c56e408981f203d46cc8425086610c42178e5d00be1fc4651910f1ee6088404489949ee707843da8315236e3dcaa6cc18d0d012d8e0248b62a73f4e7c5a25347a68e2a42a6bc18d08a152163119484a9ab07840e05173a2e62c12a69d455164d269e4d38d411329035664d80d5062d4eee25793baa343037c65d40fb81ea0dac50180fb20424682a68c64d1311533e32785baa99b)) (q (ReplayFast.packedGroup 6 0x302c09e85e30bc212342a987270a3228a47c044138a4e07ec00b81610f96502400686e30e0a324438187a5130a2dcc5eb86d1214e435431a9115230218e43208ce11032067403d856f0c02302c1d1847b0f161a1a03dd03108220bdc3ef91b10eb201ea0fdc1fb19c21c0c28d41fb8eda15243e59409001a1b8c3828c910a4e1e944c28bd7130e245436890a721aa2064a89918103f651ec3f084130ade1804605813d0bc6143c7b741fb8afe18d46c38f6f0a5614fc33f400d8dc61c143e58c910a4e1e944c28bd707e600343e0841d230239bc00b87e10c6a07ec39d84d321ba20642bf8d871ede1e4c29584610a7e1a12269c6e30e0a1f2c64887030a02149c3d2800d0f82460420e8017130a2f5c73783f30fc218d400791f7082b15fc2698565082907ee37187050f96324438185270f4a26145eb800d0f82460420e8e6f002e0fcc3f080e716e61b4485386bb14ca01ec72240e78f961b4485386431c92502467084e709a501ee81882ef25564a647c9400d87e61b8c38289610f96324429387a5130a2dcc5eb898711b21b4485386bb23620bdc3ed8a2914ca003473181fb00f6339c8c0407b96561d1c1f990d50f961efc2149409002e15249b483b329390036595874713d646c41f987cb214e43540b0843f0f7e50243d2811f00f60bdc4c3898511b224545b98397073a398c19487cd076606c407381730bc61784246800c8fb71f2c85391b105ee0fcc86a87db23021efc2149409002e15243d28987130a449c46c891516e6047c1948397073a05cc3e6872f0bc5449e39d8a5d13c628843a182f7130e261446c8f0516e6398c0fd81f70a3a3a141d983968fb70bdc1f987d90f4a10fc4c2883102c22f5c5b98fe3184640c41d9851c8a4f1f2c3828c910dc61b4485386bb21aa0a9429383f30836109c8c087a5130a20c45eb8b73184646c417b90510ade01341d98fe31c89149e3e587db0a4e46023edc76f0e06140493791f68a4f0b8c04787cb0e0a324437186d1214e1e944c28bd716e61f6c72484132a0a33843f092ab103246f431a86430b0a361ca0490ed0a4e11ec3e3867b0346489a3edc7030a021f6c8fb4e459452339a3edc7cb0e0a324437187a5130e310c15286d1214e43548de85850fb615bc72292ab06de545a3edd1bd0b0a1f2c3828c910dc61e944c28bd70fb21b448538c23224e102c3ed864128121f1c8d7913ea24f20643d2898517ae0b8c50a8dab0eae2b440d291d4a1ab1d143a08b2a8da31b44a8c87cb21aa449c8c0926f19c246cca86c5cb230d46ce3fd80850fe9449e5b084e521aa543407e833d042a25846f591272a3243ec07e8337067e1f2c8c38f01130e301c07c8c6925564a5c1dc803d236604bc05f87c701a650247ea913caa1b4354a868b60a24f43545b091272a1b278449e5127a1f6435407e833d042a258419b833f2a321f2c8c38f01130a2f5c3f0863514d543565b084e721aa005c0c48a6aa1ab2d8489383f30da21f2c152821d086210ac8c086db0f961c1486a8701230d43563e58c9112c24a5c36895191e02261c4c2899107d6301c5eb88372a1a308c3e68539270615ba199c3330dc137063268651002d1b5e07685be8da31b44737951d19c2194486a46d18f961dac8c08dc1230e39bc07e874f2a321b4436b8339067a0cfc1f987df135620c43d28f010de2359c542551d8f9637048c385cb2a31370673780fd1b824aac6018ce125ca288c216833d0dae16faa8ccee70a014fce5d49186a5bf13a433f48cd8e761d145148a6513d623345684d41a5be1cec5148a651666350456852df944229745948acd1a83519c7684bf9a78e4fca28dc5cb0a01138e40192de89633b8c791836117f2350407e80ed002e138c258851aa98f1e3c700877ca5cb531c60092e4a98f4dc44b082f1075e1f2c64894c7281217d463281cd0e0216a2a63d3710606198c3df81b8a5cb4dc418186630371417e3e58c91219e302a729c7fb037137061af8f0e8f571b8c6e090ce8b531e8452e89e314421f2c6db8e53214e16a471d871b06fe406c57087ab0ff62e44a639181250e4c849554e538f960dac3d5913d172250242fd905f23ca394c8748c092a39417e1b595249ca71f2c8c0931b12a635922d4c9610f96461c59490a71ca607fc1be83770b524aac4c190e52301260e57087cb214e29744f18a211c3239722d4c7cb230e2ca452e89e314422cac2d48c4320be0cfc1be837f06d6260c1bb8ae121d2258466392ab271a29cc18491d108e6071406091810f7e1feca0494c71d0e25143d485b30b6204dc2a28fb7299e18ba82fc5a90f96461c5948b2b0f562e44a63847320be394c604938ca0bf1eac07a93711406417c6ac811102aa34b431995188b531f2c8c385a9135225543e5918716522cac3d58b9125ca40bc80d87fb230243745b852e596521f2c8c38b2b198e28bca9345a992aa232c5948db706fa0dfc1b58cc70b524b9498d87c11445394e3e591871ca6549e8c095258ff61eb2729cb290f96429c8c387ab1722531c6db89612306394c40a8b5f198e34fc4aa8c95271a245a729c7cb230e394c8e847ab9e1e1f2c3d687af0ff6204c40a86e30e3646043d591d0aa4706e451152e385d242ba4fcc8191cde27e4971544f9032513c27392e326fe353aa8fc4292229513e2dd937f9032193432892e39cde) (ReplayFast.packedGroup 6 0x3fe406f8373063625840e18443240d24ee49d87ce82ab13ac0aa92ab18123254a668813227a171467041558ac600342d486e70f96055485380e7252e36dc50c849b094a1aa489e8a7326e216cc4618961018220cc5d084ef1f31286607392970772158c00685a90dce1f2c0aa90a71b6e2f840e687aba6e225820d3ca1916c1055627580e726e226241b580f51406044c088817d02aa069c40987ac8ac31f1c511451ba55a2e9a244d27b2555039e3e580912092461a048c0e719c2146c2b0800d0ac61224372931b219e0bac37187cb2302039c6708b77214e1eac08e8c9f010e01241bc85c7011e022c048938d04c244f402f8a6f255207d485e8ce3081646c41d08823017a2fbe069811090471364256882296ef122400690cf0dc6215e024885689131f2c0738ce109121e942e38c91227a1c748ac804925560d148538857931234bc6ef8e5902fa005a244c5610f96460427580e719c211042b1800d1b6e316486a8987131a26146038b8917ae091c6c98857165629743a18b71145e36cc525863f056a3cc44168cd3120a23ac2448321122d215e0738ce10f9615848c085631b26301c0068c590b8e44f48ac92ab1c9e548481c8e492362272485347ab810e48422b0c5612612200c00687cb16ee1eac42b87a519220bac38e89890239215e006880316ee1eac2b087c12362039c67087cb0f7e50242fa8987131a301c5c487cf17760e8c955909d2612200c2b1800d1b6e1f2ca2980170fea1d3c36486c703ea132489785c3214e05e469f885712c12dde2b093090afa452a2b0c0e719c21f2c3df94090bea200c006863516ee15c42b0945328fe0b8c3b9878f0dc61c74648905f0f4a0e8c4c78e9308f52dde911947e91ef1d0c5b88db31e62292a3f9c00d1b6e158c1238c5921aa15bca90916516551f6e8578f648f0b18047264563801a476a246c5ef1815039e40c800d0f960694246913d01ce21d43688f9f22da140403482e90bde15fc5fc85630fb6306c87b93e7074643b4853878518151f6e006850117f21e843e58c910e42302c3c794c707460b3423d45638f96123489e881901ce3e7c43a800d0a022fe48b6857f0bde1b4417481a52612005c21494b318360e8c6488c0a81cf069440c87a1001a158c32982e3084e306c0734563801a20640d285630c6a123489e87a10f9646043ed8c911b561d3c3f98689119b250485747f3903216142c3857f0e42280c3c782e905c601ac00b818723551f6e3e59181001a20640d285630c6a0bac60d92af21ee0fcc9f381890fc2429c00b89ab1b7a20c42c287a521da1e161a292aa891b069440c800d0fb612342b1c6e3219e1eac60d8e090ac60b343f9877c891b1f6c31a81a510321f2c32394090f0a161ca859181091a265c4c28fd50f4a0e8c19f8bef192112362c585fb21aa1f2c5eb88f90fba1f84a3d8e8b0bbe1d3c0b685531c0615bc648848c8fb7206443a87858b921402368d0af1f3d039e91187730b0e1c843c7407b8afe138a006c7cb001a461c073881319c201ec8c086d1102a4a5c8538701186e1ebc4b08377255606e482d8a231aea197a073c7cb001a31348c3407b8f9600348c387010ff601ec67087c114464b9464992aa80f71f2c9f9800d8f961b44853800d252e039c8c087c123620fd4006929700f61f2c07391810ed61f048d886d1214e0bdc1a4878511ea34dc4188ecd0dc6325a3c2d29719c21f048d883490f0a1b8c3d2898516e6414c686478590021e3c1688e250f8246c20a2c3bd0fbe255c4d8814511ed039e00692970da238643e590a70692039c1f587850a023b34371807b29623382073c00d0da201ec67092970f96429c07389ab10623b343718785296214023c2c00d252e1f2c36890a71d9a1b8c1a486f11e02258492e8d951acd197e3e394088acb0b5c22740e7801a1b4470c87df0e9e4a5c3e590a71912308c03d8ce106924354073856f0c8627540b99409188e3e0c95585010b922ddc89e40e7801a1b4494b87cb214e322431a82a501cd14ae5bb940881cf01ec6708527271e005a03dc5cb00f61404a418e6e801b039c0068ce10b96520c28045278ca2353a006c00d289d134e3438415833a20643c285851f71104e32a951e81cf39bc00689f919c201ee2e58f830a0100363e586d1214e1aec37187050e06324429387a5130e26146038bd716e600343df800f230201ec209863509a62994595852b1cde005c2a480e7082a391467087c7119914ae2698a650f961b4485386e30e061c1464887a5130a2f5c5b9800d0f7e460403d86bb02c2391420581fa89a71f2c36890a70dc61c0c3828c910f4a26145eb8b73001a1efc8c0807b1062435439d84d302c214ac2b787570f8e44fa295c7cb0f7e46043e391b108160bdc1d98fe289a7104c31a87cb0da2429c37187030e0a324429387a5130a2f5c5b9800d0f7e460403d800f130e301c86a8e6f002e152407384150ade338466981fa88271f2c36890a70dc61c1464887a5130a2f5c00687bf230228540fdc7c72361003600687cb0a4e07ec00b84132302197c88a44138826149c0fd801702c21f2ca0486e30e0a324438185010f4a26145eb8987122a310c3d086d1214e1aec86a947b1b5628548d8848d0ade01c403b875713d62cac3a385c9108a44f494c92ab25420bbc6a187cd1d0e366a246c04d0c02))) (q (q (ReplayFast.packedGroup 6 0x20046e18c3f0ca60b44a6b868683f7039c94b87cb034e46043df83bd281218043e7899d106215442b181fb0dca0554280800d03b21c7411389a3106e230409b805319c2171c0c88049227a326441188b1111615bc955864506ce429c539938103a203040d492b913d9191602490151a4e0304928456f86e64f822a8c7a303f7055428087cb001a039c94b81a723021efc1de94090c021f3c4ce883103b21c7409b87a5067e0d3c95580491102405467080df0b8e44f20d3c0e7252e1e840aa85010ac600346db87cb034e261c4c68985180e2e245eb81fb0dc6002438e89cd28122584a7e89b50fe507ee0aa85010ade33842c381a7132220dc4c28bd7131a2e2407392970ac600346db87cb0aa2258464890cf03f627343f9840513aa1f7c227874f199d07ee3e581a7130e301c0739297077a1f3c30094090c8a0fec0fd45518ade338444085508c8b15bc67081a701ce4a5c3e583eb110232422b7c56301ce4a5c0d3898517ae537c4c38c0721aa364c2ea86450add17562028e468aa3158c0739297034e26145eb94df131a2e244c3895d001a36dc62c90d50baa1b945958a5d23061d0c6d98b711ae6101432f88410ade3cc445285510a3e30ba32fc0e7252e158c2ea86e51656069c4c28bd7130e301c6d9922f0f960ef43e786010cbd17561138563034e26145eb898d171200346db89cd0baa158c0739297034e26145eb94df132220dc62c90d51a420fac39a8b7d0ade22c44ea85648bab175411386792556069c4c28bd701ce4a5c4c68b89001a36dc2b189cd29be055428090d51c3210141fb856f19c2231e1de8607181519e60d3898517ae039c94b898d171200346db8563139a091ca6f8991106e261c603883118b243541dc8ceb266251a4202856f109a014ca4645d5834e26145eb883101ce4a5c2b187cb06ce0dcc8538e19255633d490641a782aa140400687cb03b21c740d341d999224faa0d3c1a7227a171c67080e7252e158c0068db718b21f2c44087a50dca288452e81d906ce0dcc85392ab250e1674a2d41d9834e0554280913d0b8e33842c380490a1a213c26c84c500d2019c00687d90baa010c95581d90222044c696867913124d3a0ecc1a7227a039c94b800d1b6e1f2c07a9349214d010e26c84dd0092010c088811301a2066c0ec8cab002d22060aa850101ce4a5c3e5833f06920d3c85392ab07ef0124a178587109e143424980d101da04420d3c1a70f4600342b186e52306297459586ed219e1b8c3ec87a102aa140407387cb07ee206ca6e87430fb2039c94b81550a02158c0068c5921aa1f2c8538e1919ea05144d88b7d106e22c444094c705a2415c22790db255522060aa850101ce4a5c15282e127120b5c628905706e64aaa2eac78d0f2e142ca5c856b29490fde3d185630dca003486786e307ed14ae3288a6a87ef055428085870cc62cac2cb80e70092143425684b707ee43a42ea83670a560374069806b041a0b9c62845d581ce43a49558b2b0e8600348c18a5d14424a5c2b18db718b243543e590a71c32260c9438957028a0804a15452b82aa140442785870fb2039c94b8563001a231c0c681a11a2201ac70c93c11bbe15ac3be43f781be0dcc9e59100834f039c94b81550a021f2c3d2833f19220d3c38e92ab1a26012406f90c527964054857906882ab039c94b800d0f9613ac0aa918717f2172489e83f70f4a3b340d390a687ef1f2c0aa91870b9244f42e58ce107ee4604073929718b2261441885d517ae01b4039840528d21f8495586430a5517562b180e7252e1f2c0aa918707ee46044c28bd729be13ac0068bf91b6e26345c49501048e261c60390d50ade01341de87cf0c02181ca048ce11da2191c4c4847087ef175467083f709d600343e58155230e2fe40739297266a429c76687c1130e46c417b8f1a8bab1f2c0aa950c88871b2c15b86c687f310149c143f78f96110c2f783f707f246043df94090b1617d489e8ce1091337cc2d843f981ce4a5c3e58155230e13ac0068bf9214e3b344c88837130a2dcc5eb898d17120d243ce85631b6e435470c950119ea414481883eb0e6a4da21fbc4430f960fdc89e858b0c0650248008ce087ef110c3e685ef0f3a13ac00687cb02aa461c5fc80e7252e43540d387a5130e261446c848923622ddc8c087bf281218042e885f50baa175c67083970c9e20041f983f707f216ec33f926f0ade13242b8874f11012dde8d880e7252e1f2c0aa918709d600345fc87a5132220dc9988db70ac626345c48247130a2f5c4c38c0718b2540486f928b07f6369c9c18d40891313ac00687cb02aa461c5fc81a70f4a26145eb898d1712110c2b18db70f824604a80865f01ce4a5c86a86010ba251ec3f084050add110e275800d0f9605548c38bf901ce4a5c22190a7091250242c5913d034e302c1d183b9255628661ae8ff8834f1f2c0aa918709d6039c94b800d069e4aac4c481a716a51226275800d0f9605548c38bf901ce4a5c50c8c0b069e122250cc0e7252e0ee424444438f3a13ac00687cb02aa461c5fc80e7252e158c6db8c591d9a0d244c6898518162e245eb8b73077a091c22194090f7e460467a89cd20a25484595444381ce4a5c3e58155230e13ac0068bf90692302c3ce858b227a039c94b83b925560e8c3e58155230e13ac0068bf91d9a263441983490ac6) (ReplayFast.packedGroup 6 0x22ae34585d7122d1e9e60383651f962942384c36514a2310c60383af05e21c2452a87cf0bde16c4060830d03864d7a384cf430bde17d452c8709069e29241a8834514722e6c520470986ca29446218f8a86cb301c5dd85971886180c2fd8a5914aa22ac5348b910e1203041b28f9114b90d96621902f1472262c4be833f068629245208f4f0f4e0d92384c597172201c4037806d00a2025c026804f075e0bc4184830d067e20fc75a81cd14721c2416f8c0514822e2c52448ab8bf629543018a5918860ebc17888ab0b3e3ffa455c8ab05e20ebc2fd8a550c0629646218ff9018a3ffe1848345200229027fcc2f1122e01bc036804d11b23fe443888a9024a06dc9234ff985e2245c51c89fb136e013c62183af111a3f8c6d88cf1068a29245208fff104a1a5c7c48ff89fff1a3c34a8ff994ba07c45304fe38d4a3ffa455c5fb288e1e84037806d009a236462183af05e20d4401e83092292468c062859f024a245c43988ab036d3f1e13592909f0318046054f6f85c620640d28dbd08f93db682685aa9e6336644b78ede9e371efc32f837f0f7e4d8c32f4ec78dda1bdc57e8d7d16713a4e32f8a8f06a22d0a747cac106962a3a741c705001139ee1d692609c9b43fc95c4e478dfa002226bc9ed09ad391634882fd11f538e6a1d87cf1689386629580169bd3034c2d948f78e8223da5bcc2a102b601aa0fec1fd0eba100c6f445818b0212e4286467d8f7627fc51194f10371049e82281268cbf197c5bc8aa913fe19f25bcc807168a197c33e84eb26ba0bbc5bc4ded81ae16c25f0c1cd069a0ee46758c65133a1d1c17a82f3118240447b6465f900e46045f0865f0f8a478a32fc65f0cf934b606f89e48cfb280c33e8b611ab226240be85691cf519f633e8807168919f633e904915d519f65018e19161a19f45f091e31a5a1f2c5608a031c322c3433e8aa917c237b437d8ca10f8e4f14a1d8c411b2a4e043308e2d818205f40864ded96621ceca204d2d95822f845018e19161a19f45478b3903fe2aa41a1904915d634b42f78ded020716bc2d881031db534b6177938119d603044ce85b31a6e34b270ccafd17c238b2626d4cb12a92f866198c4d299a2f845544d2f8f8a00325f0cc4d17522ce45d3870d16621a2c54781cd18662bf43778807168a204c73a8e8915d62b041dc94cb17c222744aa8f9909de2832626c813189a37cc5548b9128422ce44098c33151e3e445989107039a1a2c7d989491d1234bc5604df3902632526c7d2712219361e3e28a229acf1adc2d781c30bde381a43dc87b032935060ce8fb896f33e445af871318022bac5bc932115512de63898c0107720d0459388070e263504a2a8b789a8335042f786a09a830ee41a08e8e9a630bbc7564d2f85de23ea696ce391db5053e0a78b6c9a27162c23946b591b21ad2670d3b501a60432655cadd0bea2ba264bc37728464f82649cae3144a29844f38ab9253652f262cc6fb1a61311e46c8c07075222842eb839a981312843554ba1877e0a4c7d04b9b81ea14ac4c48a3f0c9a005a169c34d05a6100c3ac8ec696ef53f442690470c29279618c81e913ca0c5a5a5c0cb000e4cba4f6c92d07c624b40f4831b125a07a42d686b693d317d496449b589c22f0407991fb0b75260e54b85cb1539258682e8d74910332a44f4445d9f2211723fec60110891fce166920a88bb1ff422e93230c9e1dcc3b88781169511765cd8ba908ba19e63da8b370f7a158a22ec67908ba49ba33cc6790d16258499188810f82288c3f98a91152e2a5438d8a75260e1324a6747f3a6461c6c33c896111021fcc5d487c1100e260c3de8f1b1196003499649838f7e1ff43e08a2313061eb419f858b0c9e49bc5fa85bb25da0fcc0818c710b664beca628ab115b6303c576498395de2acc5408add181e37324b0c719264522063fe8e888fe71ed433c87bd0f82288c1788d9688bb109c21480170ca615fc22e8d8e8f57003459746798f6a2cbc2d4c7bd0019154676a95128a0307fc60e41fb9f8e2eea006c7cb02aa14040ec91870aa21f2c0ec918703f6460400685a90e76299451480e7252e31642008679255652f43d546798f9607648c381550a02197e38c93208aa31c6429790a683f71f2c0ec918702aa439428041d98f96003407381fb03b2261c60381a723021efca04865f227a17ec2a8465f8f960034073929703f607644c88837130e301c64881a723020554280865f19c2161c400867925560ee467585ef0cfe1a24329818d0ee6448422846798cf21e8e2f790688cf3037c3e581a72302197c670880102aa14042c3800d03f607644c68b891066433c64889610ac636dc60583a3063628640e190a71a7e07fc3a791210471197e3e5800d01ce07ec0ec8987180e069c8c087bf281217d42a8c7c1243507ee0fd87cb034e46043df940902aa140407392970ac600346db8c5921aa1c742a88ce10bea171c89e88230c8a197c1b992ab0cf2377c853467999d626741dc834905de4e0460588fd18ca02b4372829301962974741465f85c2022c0248c5104164ae484c4645a8fe42748a5455182aa140438e87cb034e46042c388011b861e343298771002e1f2c0d3918110020554280858703361a1a0fdc7cb034e46043df940901ce4a5c0aa8501001a0ef430087cf133a268c418883703b21c742a881fb0b0e)) (q (ReplayFast.packedGroup 6 0x2ca405486970d2a209c414887310c622b42a88b4b9faa032a217cc07075e1f3c0a48539004e0d9446c82f10e8e3e24415884910e6218c4568b4b24c217ec2174b8b8cc624d2217cc0704560ebc3e788d905e2167c0628917024a05b42174551881a103c0db9406885f45248d1842f036d122660383af0f9e180429c836511b20bc45c584888a1340148a444899316245a0d7d3bd2a2505e61b28c07075e1f3c30085511289006603187bf06ca310c60383af05e21f3c29c817900321c8c3a1800d035e2e845e28ba306123c244a2805912d612242848c0514363f5450b4c0585e2154457f859f018a308448b45098e8614e400285090aa2167c57f4ba190020c0c19f835108320bac388807b0f1e1dcc00b84291f0d154629c836511b20ebc17889b71716245a0d7cc0702f20ebc3e785ef00c61efc3848c4305e23b4c7928801067e06947cf92cb0ca505e603187bf0e12323c0bc87bd16761d0c99a870906ca23641788abd07ea45248d1826b180905e66478179180e0ebc3e7853900c620041b288d918860bc41a78cf1122e2f141848f0917422e640d7884517ce1c8c23986990e5a00341ca839b07e60fd40548825144a28243b586f90aa1323e0bc8c07075e1f3c29c87bf06ca0bc44e78a0f15ba245c4db87bd15c926de34d8743136d05e660383af0f9e17bc03188010f7e23641788c8f15ba175c1cb864f17ea0fcc9d1868324de15fc0bc92f2991f301c1d787cf0a72018c33187bf0e120d9446c8c4305e21224769834f19e22f141848f090526167c49a8845142e2e2a244cc07075e1f3c2f7848900c5311e58185fb1621295e3b986530ee2295c00b4b69945a27bc5b44c05945a27bc58b8f050e823a125e5c6f900192eee40087f528a601ec2bf82e908c242bc3424019803216a24fdc41313f10066031870918860ebc00c81c31b621ef440081a506062cec1a8834508322aec2128c1a8033018c40080190852109c00b865300f615fc23086868033018c40089fb261250343fa87710032295e3588801033a46fa4fdc64f00c527d63888e0892730d8c21293090fea1dc491b406392721efc3848c43180e0ebc3e582f10f9e17bc5ae89f51cbe018c4fd8b0f1e4a1efc1818351068a0d3c20c8ab319561c4417584251c123804968877314ad27ee3df8709180e0ebc3e78e5f0f962d745e989fb075e301c5e989df143e1f3c30085970a720d9446c8c4305e22e8c18482931092211445688611716245c0d78b4b136f2364782872d136d2e2e2eb8e87035a491a031c7bf180e0ebc3e7893913ea14e41b28c4305e2018c5e98601143e277c5c58ba303860a4c4228be71e9a200c58f8adf08e6311c1358e8697170ebc603806317a61f3c3df87091cbe27ee19f8345069e2ad4a548ade80c71f2c3df8c07075e1f3c3848e5f161e018c19f8345069e2acca548caa80c71efc60383af0f9e310c178830901821f2c03149b79d0a0e6a49cc69f0b511c2649c87090b51262e149911b1fc524e649c800f180e0ebc3e5865f205e38e2455c939001e301c1d788ab16363f5458648ab9272301c3e5845d115524e60078f1a8f6712f492a470998861c343d7833f1ff5018e2f785b116b9003e007870900c61ecc7c88ae08f67003c38480631026310c8178a7b13160d0c7af40639f52003e3848c43075e003c56f881500c62c7449c8db11f561eca49cc1cd0f6738ec54140638e12003c9bd8ade801f003c3868ec1001e1c341d78c43191e36c2007cc07075e1f3c2f785391c9e2f4c031870906ca236462182f1001a1c8c3d98ae11622278c40a8be705263ebc186840b01822adc2da800f17951ece603800d0e460ebc3e785391c9e2f4c031870906ca1d1c26389db15ba212441588ad10c61ecc0e68e3b15011ece2cb88d918860ebc1788b4b0619131e3e1800c885f01e40924063980e10bc5c889390f6626dc2638063102a2c741be9084898f10bc603869f0f660ebc3e584c6936f1ecc49c842f180e0ebc3e589b70d3e131a4dbc3af1722310c58186fb0d62070c6d8833f102a42123d9c939085e2e441be87010f6524e62178709180e1f2c181838321522ea45c8442f8e12301c3e58939085e2eea49ccc071f521f2c455cb5d17751c261788c0719d623641fd87090d3e003449c8c4312fa468c09f85391f5e1f641b28303070622ac2e79371137e24d4331903e9157301c67588d907f6452413287090d3e00344db91a308824dc434f8c4305e20c0c1c189471156465a4dbc4410e021d8c45c8f4528ae01a47bd82bd26e20bb249cc441180e0ebc0318fd50f86310c4a3902f161d1c266038ceb11b20fec8d1813f0a720bc47d7836518860ebc3e58709178a2e8c1848849038625a43a48723001a3d3449c85970b3e2e4499391729273301c17888d907f63ebc675853906ca468c09f8c430e122f1442489690e922e8c8a4872d111e06b40e8822700b224e43d3cc0719d623641fd91a3027e14e4178807d122e198c2eb860c8e130cfc1a6870919de2a12384c33f26c50d963d38a4906ca29443848a69012e310c6038ceb0bde26dc51c85b101822e2c9bb8a40936f25f41a68a5d1a7a2e8a3d3c709209229a2384cc43075e0bc43d380c100a201340378071009e01b43848eb5061a07244fd89b711b2301c3e7873b03b21a9448b87c314aa175c74388a924c1) (ReplayFast.packedGroup 6 0x29642dd85bf0ca244943d286e1131a07d488c42b1850a1bec53486fd149a17242e58a5114b21f1406f90691ece16ec52289e50bde29b431a864f06de29c47068a4880671b4c10d821d01a2005c29087390f8a2764019806923350a1636a84c90dfa293437d86e314d20a141a583511482366451e428594d2025404d8f01131a20cc4838f6b1e2213d213dcb4523ae4f6a13bc01906a23d8a0dbc0d90b6105e60ce867b28e6472209fce4716a9030e06186010bfe2122061c7cf077a1d1442440b580d642bc61640ada6e2197a00cc3af05e20c0c62188d906ca1c2400c80ad038600a408b8b43146a02d45478e9303724bc40e283091662030409f81791eb204ec0618b0d072e491c76381a51fb20ac47d88afd14063d3458d810d11262ce40728ac11e0635540ff8409104a233c5ca88a9171206dc3654179827e310c1d782f10032045c05a870916862a3c9788b31015a071479a8303037228d401481c306ca24540bc8277108a3a1c48b89b717cd09de2e788191d260c2406085ff0e8214cc59f8277161a50842ef86350b9221d457e42779fb2280c35b84b5034a043495c80f3220209dca3982e922ba47242ae827a82f3310c00c8117016a1c245a18a8f25e22cc405681c326be2c6a09fc7090606006408b8b43016a06e43318c43075e0bc47498309015a2a3c0e28f3525e228d40148365180e2bac3e78539029220ac5f3893702f2167c3068699267902d600c8709022e2d0c1818227027e02d4142926d0ff902d609f82270032045c056802906ca236460383af05e22c9c5e987cf052614e4415898b10e6245c28480b5000e06b493142858032045c175813f0e122d0c056836511b20bc418188190e9247745d093e707e638048a491a31d0606b41428b1b02420d5a3a4c019022e02b40e1874917d22cc23a4c019022e0ebc05681c30e12310c17883090e9202a4060881905d604fc1b281cf03920d5c0d2837929f6380412d805f030a043a3a4c3af05e223641cb842f87e653ea1abca3500523a0c388870516362cc459c8f031f1d04fe00c81170e122d0c46c8c43180e0ebc17883030f9e334c09f8f09164e0e5c93691dd07e62e8208bc42f06ae301c1d780030f9e310c18190b11cce01f408b8828885f301c1d7870900061f3c46c8c4305e2089c217813f1e120e5c19f8e6b169910be6038003075e1f3c29c80ad052600a41b288d905e220ac4c58873122e142420783fb141e10bc05a8007281d142660383af0f9e02b446c9149234606b42eb80b486af301c3848003075e1f3c29c80ad052600a41b288d905e228b457383fb2292468c0d6813f109220ac4208969126e0d5c48b85d71e6e02d411387a689134294006435785261a94396874880071c240018a2d015a00a41b288d9180e0ebc3e782930a7214241ab9149035a122411381cd17ce1cb42cfc0ad0052301c1d787cf0a720a4c1b2884100320bc41818179122e06e479b8b8a8913301c1d787cf0a7202b4149802906ca21143848a2d05e2262c24480b5122d0d5e0568029180e0ebc3e7853905260d9400185091056235443187090882310c178840b007a262c1ab8309122e167c68245098e12236462183af0f960bc41818383026e181c09f8f0916460e5c19f8819034a0fcc9344003888223646218c07075e0bc43e780030c0e04fc7848397067e0fcc76f85508007301c1d787cf0a7202b4149802906ca2364178882b108a2124439888d115a2d2c03e82271316245c001842f016a001c0d683950736103c09240b5815a301c14983af0f9e14e41b28029109222b4422888d105621cc46c82f103a21cec93080b5024a01e40b685088007000c0398005143e07445e9873b282d2d2e0568029180e0ebc3e7853905260d9441588731082236417883030cc620640d2811713161ff448b841918360fcc8a491a3035a02d42eb8935024a01cc79b48299e121ff61788365015a00a460383af0f9e14e44c589170526198c62183090b3e24d42178fcf142d045e0568c0705260ebc3e7853900520d9446c8c4305e24bc45a4835123460c247848be71052167c08b442f815a301c14983af0f9e14e4014836509121ff208bc5d7126902b662182f1075e0c34013836511b2301c3e78539029210bc34f80ad022e20ac5f3887310c6245c3968395073605b40548b4b024920a638488d905e2245c01e872d2291045e62182f1075e0c3460387cf0b4a045a2a8c30306a210641a28ba2822f310c17883af061a23646038289073602a408b8faf02da0fcc21787cf029203046d887cb060615441a88cf1068a1064065885d10da04942e78bd310522e8e55a94fb155920a64148adb16ba2e8617588d3903253b2414c7110d621abc0ed84b50d2b03b405f455198860bc41d7830d11b2301c144839b01523ebc3e781491b6200643848b4308160fec065885f11a600f41ab40ad98860bc41d7830d180e1f3c0a4836511b2167c056855105123ebc1cd816d0bae3aca2a8c0ad0b3e052429c80271f6910be62182f1075e0c3460387cf0292009c217859f015a032c60383af0f9e14e400c836511b20bc442e886310da20ac3a382891f5e2cc41cd840f0bae0492217c2f1122e301c006872318860ebc18687cf029214e40138db100321c241b288d9060610bc5968a2116622f9c1a8921105123ebc20c8f130736)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x340c09a8a3c82670d5c036806f009e01c40268051001e294c3dd87b7148a4da43a88133149235cc5ec869882670d5c027807100a201bc026806d03f228f43db9369006629a40078a530f76291428b8a410ea21bb41ac850903863dac44d8bd7173e04ca284c3dd233107e6036806f009e01c40268051001e294c0198a690dda089c1818699131a20cc7b58f8d0a12070c5208357044e1d2452c90b103f11d260078fdb0d6e26244ee8b608d3300cc534806d00de013c038804d00a2003c2d08a528c1b1ed453643578c1a0d5c536465f86b2197c49c460d806629a4538806d00de013c038804d00a2003c52986ed0c1a1a643d2465f8ca606948b0460d94e200cc534860d147a1d241a583530cbd1d263068a3d132220dc4c6883314e201b4037804f00e20134028800f14a600cc53486ed0132025411f81f503fe29046a28a4926620ea42cf460d94e201b4037804f00e20134028800f14a600cc53486ed04ee167e3e08a448a431edc532451d931235640be93b486af1ed453840338066147209aca4907724cc2019c033149204d41ab450980da01bc0278071009a01440078a53013202541a1940a86af2d7c036806f009e01c40268051001e294c8f28a4103fe28f41778343102a026404a8a4d0dde08fc44d8b9f16e60cac07285bf0f5213243868c5b1d6904d60198a490f96089c09a8a4d1406405c284413586e21ec2019c00f044e026404b8441006628f409a833f068e290444c8a032a3629445c88a5506ae3f544d1883729f211321abc34714820cfc00782270746342c79881ef8376366209ac033147a003c11381ef266234841d183a907e6291409a8a41046f10043e08a70826b342ca3a8f3d182a06ec110911701720b0c1d087c702a204d20f7c033147a01b4037804f00e20134028800f14a6026404a88f5113e07bc37186e914ba3af463581c3148207fc11b41ef913e28f4036806f009e01c40268051001e294c04c8095047e07d40ff8520806701b4037804f00e20134028800f14a6089c181834d07724cc447a889f00663ad43748f8c80670ee41a6933111e6301c47a889f0f9601b4037804f00e20134028800f14a61c346758033149a1bbc7608f6a806717bc61986a117222d72007c04f00a201b40378071009a003c75a860d14d21bcc0f781c30b3e00cc536800f0c1a29a40f781c3009e0144036806f00e2013475a86f306ae0d2c1a98a4114920ac465d4033809e0144036806f00e201340078eb500664dba306c033009e0144036806f00e201340078eb5009e01c4028806f009a01b49b4873b0a39003e3068a690df62e9c3068a690eee07bc0e186d5002a28f400787488eef005451e833f069a421440a8a488e93296436a8a710132025411b81f51b161d3c00a8a3d100e29b46af8a4907724cc447988f1180e2f5c72d8cea801f2964538880714da2274603800f148a1f1c6af8a551916292236ac6fb18011a661a8834b06a628f432fca4114762922306c60d149a1bdc0f781c306ae1be40f7833f06a20d2c1a98a3d148229240f481e118d2456c7378cdb0db211bc357831709260342306c4e1044e07bc37e86dd146e39bc3b7897501fa16fa190d4e11cde3f820f7c32114d207bc51e8351009e01c4028806f009a01b47a68eb5039a1bcc1ab4321864214764038a6c8643013c038805100de0134036803326d201c4037806d00a20134676851c83df07bca198a6883df07bc19f834b06a6290452483190563157452c81f3197a29320f7c04f00e20144037804d00da00cc9b48099012a07bc0f98a4d05623ad4379868d0bf2261c4c68991106620dc11f81f503e6293404c809701be36645288a410b8e29649258a550b16245c17b8321148a113c63a8a4885631bf406d9361272107ce2e482b083df07bc37186f30d6229720f7c03303de29b418d83a307ba292461a933083df013c038805100de013403693690e761832019c227006607bc0f98bb714d20a1453494b1149a280c2e48a5106de06946b042858aba29620f9ca4903e629a41a9828514ba3d340e183570dee3d1c5264285813229240f98a6906a602543798033050a27f20f9cba90f6e07bc113897f149a280c28441ef83de07cc306cf4d14b914f63e289d884770d442fc41f3947a1edc53681f303ea08ec44e83650c1908ee0e68099012a08dc11d834d06a21bd45248a6916be29320f9c033117107be019822712ee14f40f781f3037601a43b194570dbd18363e28a44892f125c357453d844e25dc29e80330d5d14f601984978ec61f0c39c853d092e3d122cfca3d06a20d5e3d28bcd1ed50a164c68833047e07d445c4033850a00cc1ab8a5906a60d445248a3d0abb171c8ac8a5080670a1419f82270e0229a41a9834b06a229245208a3d18d206943818819259a4584501916d002e224c019929e8a1329642e2944314a10a1614283578e0229a2142c2850dc6089c04c80950a1226344198f8d047e0d5c0fa85219b322902284c04f00a201b40378071009a0a142fc8eb486af0a1437182271f1a3dac0e183570dc60c6c1d187c50f7a29143e187b714e20bdc52a8a6d08161e9479c8c0a86af1b8c04c8095047e07d414282271f1a25e406f8a510b92171c5268a5909c253843bb86e08563037c5284285850a1bf437d8a690dc60ac451e8351149a29a404c80950b96) (q (ReplayFast.packedGroup 6 0x206c7948039007630bc5c489ad12a62dc20ecc7bb1415012e02587fb03b2288440a8a0f146a00e401a803b051a316c4ad88a311a245bc6668a0126ee2822146c6e70dd2284c38f8a0080971fec51a81d9144200e401d8a05102a204c5078a1f051a1d44514804b18b61b9c3748a13184a2802025c807146a1aec01c803712b62e2446889ad0f8a282c1aa8d15065e18d450d8a09009631aa146c68b007200ec3678b89135a35cc3ee828d144507660ec87fb146907660ec8715100e20541b8428d8c720a321b8c7d9007200ec3868ba70372288c1b8859f985e14863e28a2886e31c345d38a1f140a283c5188955180e33ac2fa828d8f8e286a0ecc1d9146a1c5422e8a1f13fe284c50190130b8a285a0ecc1d91026287a0ecc6bb03b24ecc50d41d9807200dc38687af18d60cfc1b88a09141e10044b0413f97be07944964135801e17d43e785df0bc20a54299813d17cd02661a78a04812f28843718039006a1c6c500916f141e2054335409585f24d92023c48511fe242c28c873b008d01c61c387e080df1c0c188406d842a444c1ad828c80a32b1c56a8fd51591013e4038b16809b51fc8a6400f809a29a40078a3906fe0134534800f26c628e2026c04f00a201b40378071009a025c75a80950de229343728a6109c21b8c92e4095812e04d43d2898516e6026404a87bb03b229b204ac04f00a201b40378071009a025c75a9369012a07d43a48a41026a29145d58a710f6a363204cc1350f4a26145b9809503ea1d2452087c50f7a29145d58a70812f1b6c524813f001e28e4388809503ea1d2452081350132025c2908a710f620fcc22788f51a6e372c2cf45218db629240078a390e221484a0c47b190024e24a89876b1d96089236dc13f001e28e438880950e92206436d8a711c124e243b582250376295a36dc13f001e28e43888819001e28e4175809503ea1d2452081351c1238043cb874f14de105452282f71a75183642185308a4302540fa87491482183420092e111e90d961758e030596047209fca59001e28e438885c714a2172c5aa8a4c813716148794095801e28e43d88705113e148452c87b10e9229040078a391126261c4c28bd7012a29748a394370e9e2fc45368a3d06ca29143e08a7111361f7a04ac893131a241c3d8852114b24974264889f027e293404a809b0de213d424d86db12d22f7453649698f6201c4037806d00a20134027876326dd224e09f8a4d026a01c4037806d00a2013402788931d6a1bc43d248938f62148452c800f14724974273889f11260de4a7d82eb10324fe4368d3d50da1227e09f918f1499224e524852114b204fc526918f0e9229044498749148204d40078a390132025c22788f511e234dc5eb889f01ca48840f98a3c913f2fd42de87fd14e11ec609f8a4d00e201bc0368051009a013c52986eb113e1ec444f813f149a1724528852114b225a44bfc64f17ea423498480f30afe005a4b4c00f14720de40d28749148204d453882eb295a235442190d921da29b45228a3d1b0600647bb48d58c3e33fa44fc52114b21d24520889b87e6003c51c94fb112629223fec6350fc118363a48a41026a026404b8401089d148609f85cb149904fe09f8a61001e2ecc51c423781ca30c209fc00f14721ff438e823714b214843fe8a49046e296409f8a710e92290409a8099012e264441b844f07ea167a290c1350b8e1e9452886e516aa297209fc749148204d43d0807100de01b4028804d009e100469088f117ae171c6ba8a5114aa04fc44d4237801e28e438e8a490e92290409a8587046e29b43068a71080234844788bd719ea1482306ca49001e28e438e85870c1a08de09a800f147208dc47a88f311e234dc4188c0717ae1e9444f8a711002370c3e08653148a358c33f489f8dca29743a48a41001e28e420087df0d8228cca0c42378e92290409a8099012e113c712823691270fd411bc237148920a617588288ffb003c51c88930ff91ec63d88a4891373ad437287b18e92290409a87b09127003c51c82eb0b962934414c37918a11ff6a318a588f633b346138d208e931ec43a48a49026a003c51c80f50a56262431a864f0c9a29c400b914307e63bd469047b18e92003c51c8a590b96537452647a7903238023bbc57f0c9a45b23a4c00f14720a1607a90bb0b7e26242b493e6826b003c51c833f026a29641428a49069229042e58d2714990a1609a8a59067e003c51c8285147a0d1452085cb0b8e293452880f519522d8402484d917dd0a1609a82848d3317bc6b689568abb161440c92cb0852138c00b43578eda423a158c81905d626145eb87df07e631fca8b819d28e6039c0fcc71119bd07ce06f8d7f03c6440209ac33f001e28e409a8a4906920d3c5208881147904d619f800f147204d452685c914a22e6c5208345147a07cc83492b50c3e50c209ac00f147204d45208345010e28f209ac00f147201247624133a0f6305a019c63516b5003e0198a69001e0d4c524834b14820d4451e82b10aba256452c400f80da01bc0278071009a01440078a53013202540198a690dda04cc53687a5131a20cc11f81ff148207d44c88837012e04d42278a4906c6366462b8a3d04ee291209ac06d00de013c038804d00a2003c5298099012a00cc53486ed026629b43d2898d106608fc0ff8a4103ea264441b83f31b32) (ReplayFast.packedGroup 6 0x232c38485608097000c41f8a248007012c00180730dc61ea2039c04b000601cc3458c4f144101ce0258003007200d4123895b114601cc51080750132280404b916f1d6e283a04cc075048e256c468804b01320cfc1b4947c8133012c00187ac80eb28140018c95009501ce0258003189d012e5168003007200ec0258a35013211043de8a290d260dc42cf8a0900e6280403a88cf17121b3c365874f1c7d01d65048039006e0cac17b888880e701d401c803500e600dc376824712b6228c468823f047a0a2c16c88af11d20cb419582f7082d167e1b194a886e30dc4500834b06a2282451d8a0486e3000c3de837114120d1450287b519020034518437181ea0dc449c4099945a012c51a8a0f01320d241a98a0914024cd43664099945a012c51a803900761acc50f8ddb144219ac4c68b89013228243668a010dda167a366ca1f29ba076204cc98516e61aec01c8037063e026437186eb0dda19645098a01140a0124a01466b807600e433546b3941e28b40258a350006193c99a87c11412282c1fa86b30f6a28c2359c03700720cb469b88f51196301c50788a1075217bc81d844a8a43197496e4371947e51fa04cc039006e0dc2025c04b1412026450f8521068a0d241a58a05141e280404381d88a4300e401d8ddb1442171c2e58a171af6284a04cc04b1412000c35d8039006e026429086e30dd61bb43728a131402288402486b30d9a0cb469b89ab20fa1e32366c3f3080253ec50746b394120cfc1a294f3140914860018039006e1484467898d065e282c3d2833f068a0d241a58a05141e28041e38cb28a43000c01c8035007620cc5c48c5b0d9a28843a787930f1a0b443888a01069608fa04cc04b1412000c01c8035007615c42c2858714261bac27d8833120e2e2404c84f518b6172424d8a21142e2d4c85786b7140a4b4c0e18345047a280227dca09007200dc467898d065e282c76687a5141e0d141a581a521b2281463d8a0081331bac01a803b120e13d42e4849b0b5e285a025c0390132012c27d8a1f0b8e285c4c48b61097618d426c8b531bd22814359807d16aa282c37187c51b3a28a227dc04b01ea329470c8099009613ec36d89530a411b6e37186ed1bbe2802290c0031b561d3c219c58729d1012e35d803914261bac2e585c9143e285c4c48b610a5618d43268c7108662d4c2d78a050bde18845188c0b1b3a0ebc0254099807200ec51080991426172c50f89890a5619342198dda8133148419f898916c2137476f8189013113ee19f80f500063294219819b0ca2044c34384fb0b8110ce07a8003002e026407c84331a060af4a764099a7ce017c5078d990131148601d80391bb5012e2908a0a800b0d2c7f94003800a000c502804b145a206450f85c722b2285a0ecc5cb1425074e2e58a1e800b000c502804b145a00e401d8a0f000a28c40ec8a090692376c51086db0dc61bac3768a13140220340f38bdf03a51b6e507804b145a076450483490db507660028a310ff2001451881d9009628d4516874914021bb40028a31141e00ec1fd8dd71e511d260018a050e9228840028a3103ce1f4c9354749800a28c45078003140a012c51680390076376c19f8353140222048a881d3943e171c50b4005941e000c502804b145a00e401d8005142e074c6ed833f06a60d245008a0911020a320e9c0050f96283c0018a05009628b451081d3067e0d4c1a48a0114120224440881a83a7001450b81d30e9122263e08a0a8e93003c0018a0514421d245048005142e012c51687cb141e00e401a89b3007628d440d88890f4a261c4c6891d180e20cc5c48c7d048e30bc3cc8a290f86320450d8a010bf63f5411e883907462f9c0e1831b0a6e34aa444c003140a012c51686ed14021fae1ad88808e93012c5168003140a1b6c37186ed17e2280236dc04b145a00e401b87a506e326344c28b8916e642e412341d3809628b4400828c800b012c3e58a0f000628143a4800480ef4224686840114161f0451a4005809628b401d80391bb628841b8898d171220cc36d88db0006281403b8075006a001403987b114021bb411f823d048e0b543cd869303a628a4444888f0f7a1f1445294af146a40141fd83a907291ec60f38d7e8e93283c516833f06a60d245008a09110203e44c487eb10351b6e0258a2d007200ec69488310db628843728c5a8db7000c502804b145a0dc41a98349140228240f391fc86e3012c51687a50dc61bac1b84003809628b40018a350f7e286c40088030ff2287c5078a310bea0d3c675899d10621b6a2cfc2470d261ef4514428d8b8e287a001c04b145a0a345078003068a0d4450482851401000e1468a0f007200ec40c880f143e28c436d8987131a000c5c4859f14151b6e01d8039009628b4335cddb14421e942e385cb0dc6285c1b8cb5514250a360258a2d007200ec1a7828d143e0dc4406866b145230bc3a88b89131a26b43d287df0dda0fcc85d8a008cd7012c516834f146219ac4c380190f8a282a335c03b0072012c5168ddb14421e9437186eb0dda1abc3588a131402076c2c384af112203b42958ca5002d0dc61468a1f007600e40258a2d069e376c5108a0928fa232c4688c4313223b34371880d0d6228c40e18a72851b00ec01c804b145a0d3c22087d90cc6206c146947d119e2e246178f28851b11043ec804b0cc6))) (q (q (ReplayFast.packedGroup 6 0x102c757903120a21564739807f016202bc45689171be20e741438f94800b1e843df80370076021c1b7819f03324f943e381050992138426c84dd002e0b8c08380d11936433c3d2898d130a2e245eb8a0d0266160c3e18791000a4182099d0ed00d6077418a410786de47cc0cc84dd002e0b8c3d093e506de160c7088316820b4f9408385830a1604142df410786de43b418b809181fe16fa03bc5c101fe0c5a039c7b907ba45641b787b5101e530418b915b0b061f5c2a2807328f236f421c802e80e7066408380ff0a0a16f426e866080e3034418b404b872a0e7409e8fd2806f012c01b8647012100de5598091001e012c01b8abf00e600ec03b8c0b07464624558858b0f4a26145eb8987122a301c4e38303088218d432785df0bc22b04038939681232d6c0254077809606942f78c16809700dc02585ef20d213fa025c037157e00ec0398c0b0746012a039c08714ee1b8c37980728097012c55a403787ba462455885c7006e2ad2025d1890a9d00ee8ac804b069600ec988407386d22ada025c08722b229fc2e38a8300770dbc01cc58722da3dbc6e04037834a0dbc4088132800b1d3c5b74003800a19ac03b8a31006e283c0258a2d000628947a38090800b284c1238a1f0a4e284c1238a1f0072001400b40398006289401ac64d271d00160018a251426074c1238a1f006e283c4fc8705140239bc0f88a3500e620640258a2d14421bc401a803b237a15c42c280050ce216bc24d8fb709ea3fdc48384fa800b012c5168a210de200e401a803b000a17e44c68833120e08f435484f483e300dc5078003144a104c327938f03b34c2400b41d39426012c51681d30006289437c81d900e61abc25a8f4d110a284c01b8a0f13f207c4035828d01ae4402146c1c303b607845008a05009628b401c80350dee0d4411e8bcd1e0107c601b8a0f10320ba41508f531f3d07660398003144a1be435785ad03e217bc7a681c3110a01dc5188037141e07645058e07051a28120ecc073000628944428a13006e283c86c8325103207620f8c037141e01cc0258a2d067e2794502835103e22802192c5ef000628940398f4d03861be44428077146200dc507832513f242bc0ce82e926c211fc7dc8a05067e381c50543259426076602581d31459026e92a87d705d224b203bc09b143e000c512807700e635f41238a12813700dc5078073102218843eb807700e600dc50783df07c2443203bc037141e01cc03b8a1f0c4220443eb884303b22804001809b14490766510804b145a1bcc03987bb14161edc514868d064a28141a882f1039a07646a5889c864b01cc03b8a1f0c4200dca4b8a0e80ef00dc5078073009628b403b832514020d441a58a052342282203bc077140a1b34a3e88cf106607645008325809628b400186cf14490766510804b145a1bcc7cd4077806e283c1ee918900e500de03b8561141201cc0258a2d0006289401b88d1132227f47668a210dee158a03bc1d9140100de0258a2d0ac228241a48039006e01da0ecc073064a28140ec81f3143d076603980df06e6000c51281d900ea49745a9906913ca5422367c5cb00ea284a192c04b145a1584504834900062894a3e8d3713561c141928a3524ba365465885bc864b000c512832504260132192c003064a2892359c085131115860258a2d0ac228041a986cd143e14ac5008003144a2d8435980f513c20cf437c931c8d9b012c5168003144a172c7738a128d6701cc0258a2d007200d451085f90de626344198f9b047a28140e191fc8cd701cc0018d7d1449158e6be8a128ac3000c51284d581ea0d9c65344ab8ca239ba04cc2eb0e0a538a039ca17009628b404c807283e3000c5128705009628b40f88a09068a2fc450240998006289404c80751401105e17486268133000c512804b145a02643798a210dee26d4509437198921b72050ce6f01410da66fc828da6c2456a04cc04b145a000c512809906960d441a98a09140a283c07a91291b32023c273821b1bf608fe7738e408133012c51687a50006289401c8035131a20cc11e81c3013228147a68f9a813308fc504803500722634419823d0386261c6038003144a026450783590a1228c414689d114350a3650b8b831fa9026604c8a35051a282c4c28bd70006289450b804b145a0fec3ef874f1f0601ca146c23f141226145eb8099146a03e40018a2507e610ac216801709ce39bc19987fd0b8508fe01a8039131a20cc11f82d1130a2dcc04c8a35142e012c5168037065e19641968a0b140a0fcc2008a0f078e171c50f836f1255026650b804b145a026414642478096172c51641d9809628b40018a250e16076204cca17009628b40018a250c9e2db40394097809a1dec6f240758e16138492e40738b92284a025c003144a01cc73e8a130096288401c8035006e43ec64a8a09140a0bbc2558a0106861bd40e68c3880e7201c51887fb146a2054507804b00062894a198a0500e6286c3e1856280e7204c50f8003144a00dc31c930b21f62822025c04b000643ec512404b800628945dc8003144a1bec0258a311012287c0398a1b141200dc3fb880b146a283c03a863926162812025c07314362824025833f00ea2814a3e88cb180e310c04b837d141d025e675927f212617bc26a40758006005451240738006289400a87b91462012c19f8a0528fa) (ReplayFast.packedGroup 6 0x2dba516c5bf145303947574a258dda29f2510cca11cde3b5400b4a1f968e2aa23a6c0590e99286e3dd8ac88cb30d14177875b0eba26744cb8d3710622f5c3d295050d821af4232865911fa21a405880e8942f072c1df802c942727dc4f3875113d5283e5a18b3122d62ce2505c803084a1fd2504c05111f528166698a018e861d0414c49e1897618d45918b4116aa16ec2d985bd1c8e1c5c26c8b17017218e435b8b4303c21f045528ad31ace03d44db49dd9fbe23a24e8c5e70bc61aa42fb82da936f39945459315157926cea6588ca931713d42324969876e4eda4b0cb9f16e638da412c92f133a26ac2f085df142a20924a2c341051e34dc3fc493988f20a62099c3e10531030e62381d8812b04cc594400380060252007c00f018524d60078b689257003c5f3490b8006003ca7f48f7801e23da483c003001e415247fc003001e2dda475c00f00062f82474c00f00062bda45fc00f0006539a44fc003297d226e001800f11d5224e007800316fd2226007800329792146001800f1cb9213600780031cad2126001800f2469063e0078003031d0e36001800f0719127e0078003093d211e0078d42908b000c0078b949083000c0078d08907f003c001946e905b003c0019468894f000c00784a69057000c007945a871f000c007838e904f000c0079058904b003c9cb4821801e409a09cc003001e04e240ec00f1289202e0018e909013003c79547fd801e000c94347f98006003c9a547f7801e41023f6c003256505ae007816a8fcf000c0078ff08fa7003c0018ed08eff003c00188be8063003c0184749801e000c6734407801e000c20347098006003c742428f801e000c14746dd8006407236dc003001e411a0b8c00f000605c2367c00f21991b36001800f1b351aa60018e868cd7000c630456380063de22b0c0031e6d153e0018f7e8a7f000c0078f148a77003c0018e948a17003c49a41938006064a282c003001e39ca27fc003104d13f6001882089f7000c0078ed689eb000c41244798006207223ac003001e2d9a232c003001e21421f0c00f000621321efc003001e20b2192c003001e211a03fc003001e01fa18ec00f10550c06007884880b3003c02c42db801e2112167c00f16f90a660078840851b003c52d42878006003c6724273801e2daa123c37d022108f698f8ce283e3003c0018a9715f6274c53e8ad9246a2aba0ecc00f00062a7c55b938d13c62b845429059165d04ce5508a8719262cda083c003060104169df8f19150901c65968b09166a1a2c2c5807082031cec5978b0b27a64f3435540918e7214fca2b4077969e26f2039c703296101c65698ae715164b9c55e4051a4b62b4a01dd253167100de38e850280132d0c5698b35165a2af43458e70800b0dbc01c800921da021c01d803722b201cc00283c71bf20e8ca248b5d219e1e944c38c070f9e014458c8b0b166e2cbc17b858b1cd900261b7831500ee01a4043836f001207b425c807109b2126429d8505020e0c5a004d159000a00dc01d808706de007c0f081bd0376024465c81330012132426e81d9020a198420e818307410026867863503b21e944c28bd70b7e03fc08080091a1d0766967947e826713842df929f0dc203cc3f68660816f0664079810e812306f40f080b700ee019c00280370076021c2de8d4f0b7605fc26484e109ba041400b841b074101de09985bf03b2001403b809101e6198472c8101197107662dd8133800a01dc04880370076021c1b784c909c2136426e813303b2067c03585bd01fe4ae40ee831c83b30dbc0f88c9b020a16f4079801708360b8c23a413386de19842dc81990312043c23a80db2a2902461b780b728fe109c099819f00d60b6c0484133a8fe109c1b7880308f102de2dd8d4f03b101de099819f033201ac03b80b70b76076626e81d8816f067c035836f28fe0b6c21380918fce11da03bc199000a00dc01d808706de1c0c38782e9012211dc05b8661002e01dc20d84c9020902de26e92af00ed0246174870f0e0600ec8ac86e30f4a26145eb898d1712261c0028199033e00dc043836f08ca1dfc05b80770c6a19842b3809105321ce46db8247047a4182123c2f7142a508448b409181220c7211ec3a102fe16fa05bc77f0e1e1c0c26484dd020a005c05b827304460b3a099c36f0266136426e84fd03e2044c08a80f301b6005c03582db03ba485c23a41338dc6456401d87a5130a2f5c2dd836f0c6a0024a3f84270fce11e2004cf2107e61f848b440058f424f941b78005026643b403987bf0012091c8d680170f8e00dc01d808728920b8c23a83f3050e1f0c9b085bf219e08f407287a505f233ea143d0f100d5091e0798bf2847b433c3d2898516e62f5c4c68b89130e4184057918080131efc01b803b010e0dbc3d084c909c2136400481f119361f1c0824133800a04ca0f8c0d103a74ae408741338f8e51242c187a127ca1efc01b803b010e0dbc099810f03a6140c26484d91c9a04120e9c5830f424f943df803b010e0dbc24d84b90f86433c6db83170f4a0c642378987130a070c3a78c3b17ae1aac89f41338b061e849f287bf1bf20414264850b020f04042df4105801e000c86787a5130e26344c28b8917ae2dcc506810505ee2dbc50a840b015e41442ac80071ce504165678acd17f629e2057c00f0006236417b8b6f142a)) (q (ReplayFast.packedGroup 6 0x1a966978a228d3b1c64056859717222e2c31c860316be4c846978c8c86871a2c1dc83bf155a29ec1778343039a245c44f43718e3e1a7438384e11fc20dc4751469d8e0e13847a2800c8c6718cc38c852f0c661c6434e932115391a763198719180202b45af8adf156a10043d7833f13be0bbc428871f18a642da319d0490b2e18cc54e869d0ff6371480d80fb0f82288c99588ab11951a762cb80ad0d3a2ad49bb80fa8d3b18cc54e8adf13be100417783412692214442680310d4a2c7c58e8633153a2b7c4ef86d5015a147461b8ab5150610045d146338c661c34990463395be165c58e943317222c7c5c5868b0b1618cc9b880fb150636b455a90b7068e30746c346338ff6325216fc3b30a750b0e3dd8014809f201c00ac04f26320052027c0151866005438f869d060618cc5c882c3164a50f4585804f0b162cdc5a291a705be3ab4a2c42df85be1a7600a871926422a9a16fc0150e320bbc34e4247a9fa51ec23a4015802a0dac4898a0301ea3b7c5b0898906724c34713410185be2e4200acc21002a30dc546401598422afc00a863316164f3457d8b2f044e1bd45018c2505de0734123895115d21714592810110261c0445c81f517b904065978b3d27a622ec0804bdd802a2cbc0e6834305de0b0c5a290291196233c48b883327a62f7411c495195f618cc7d48bee848f005459781cd06860bbc1618b450c662c2c3cc858b29861aac58c88cb12a21f1c5f58a23061625f475780c115d203941234c15982a0652612caa72866308655f80150c662c2c9e68afb05862cbc5a28b371722013c2c585c5164a244c5468c211be62a9a610c1ff0d160d0c764817092272bec3198b0b0b8a40bc592454d8a9a244a36ec6dd0d55244e1f08912982b0c9443e4c0f8d16313469f4633a6e218cc1b58ba793122d8407a8edf172b15a419c8a558312017a4d9c0df23fa07bc4c04713a15e16da319d0490e2618cc4d989bb8e3253324d9cae9151a2afc59b81ff05862d1400a8b2f154e333438c8c0f15f51c4e3808633957e2a3400a8b2f05862d1404987af15d24e7c19f8377154e48941778633166e4c6457d86f51eee310c6a5897d17f64f4a319c2ef13662e1a00aca55002a2a9c389937114061c345d38b2505862d1487d87af1abe2afc19f8ae905de26ec319943d1aea291498589ab03ea039446090a51cde3d340e1830b1c5a16f24ddd0fb18b2357c3868ca1002a280c5d389bb278a4e846ca8ce1275129569b88a8d0e1a2e9c592871315f60b0c5a28b370dde4c843d78093154e0cfc1b58ae9157e0bbc96a8a551e951c4e78b8713174e0b0c5af8abf273e27fc55382ef0e3e2a341618b45164a2d7c57487130f5e0cfc0dc8ad50f8e2e5452a8c53166d30163e08ad48fff33cc6158d0c858743943ff41bf858606fa5fdc7c515a92fce0dd82208fff1fec3d487fb1d121c34597871b151a1ffc6e28b370f822ba43fd8afb157e4cb46078c95154d2fbe59285c51615125624a86ae914f229c23a4be7818a031c49c4bdd85a22f72088c0d325720442075c0dd01d52f965b684e10cb6448a2bbc3510aed2f3638e85830a1903ae1bc80ea96c71d3c62e456f80920dcc043856f20d1250e02483730adf3f442b74789860222da2bbc6f3039a2f92130c3b9061e3e8406086ab09361e2212fc0f116c5083602483670aee01ac4a184ad04be08340768bee84bf097c14e82608aef12dc2bb850c974303d438e884f1bbe2d8c0cd84dd002d0fde38e83f69717013c5d088070f7a5022027cb8b144602b49b88a8117422c443d089db009e2c645e68add296a2f9c54d81cd05e20d344264be78c6637cc5874bcd8c662c3c5e6901715352f363198b0f179a2e2c51187a1009e2c641d7937115022e8458884410c662c3c0568fe5039a0bbc1a1830718861d1c44f4be1a39215fc2c28d41002d2f76380903c979b2ea458946338cc64dc45c58a230372063c57f866326e20ddc3194b8b8f42013c58c8b7f17421cec588418f971602b458c85970cc62d745e68ab317422c449b88a8113b62f7456e8feb10922a6ca198b130dd2345c3a28751031e2c541d48d8697bb2d7c7994bd98dd23b3c44f4bcd8cc6165c9b8836b1d121ebc38c881501f520f641e8464976f42b43ef4bb396de2daa5d0cc4f1742205456e4ba1989e2e543fd80ac8a3b3c5c9ad8a030a3a03ea5cac44113b62e2c58c871515021c345d08b95002a2a6c5d1852f15652e8e82d88510fbe07d43a790a4972b1c3438a8a8117162c6458993210f5e2a6c1b58b94974314bc7f54b958882276c5598feb03fe21425c5c7a1009d2e0e3dd8b1896ff1f1458a4b7d87c228025bbc5c915dd2dae232889504092da60cd90450219026e6bd809a892f1be424b4b678a761f925a6c8bf05312d2e4219464968f210c8be4af7a39e360204dc80f110a1be4421860d013529c638185870f1929b6135847894d33a643c64a65811a022c261801f044929860c48e2694bb3a7c76d46338c6622645018c9694b719848ab413f8e2e04fa52cc717027e1a8252ac1ff1489294e0478771274929461b9914e949b09ac3844a4989ca3a72020d37924aa01042c446b9897a1ae2522cd751a7240a2520c1e517bd28f675287909477218416d4a39a57204324f2c0df06ba279251bcd53233510c62189476946b04e42254a3197b2) (ReplayFast.packedGroup 6 0x13744408b1b18c2005c6ef8ab318ce2b741b2882898cf242c4608d37212616743fc4c618ca203cc0cd8681021a057431848818b0e200432794eb17ee066c00b432197162c5c62987a50dc622041908a81009201d41b98b1326a231663728b1086432e2c58b87a513fa1bb458883211625315ea708e6e91032e2c58b80f51b3203e41ae8881194a2a0402f86ed29c22c4a629cb8b162e0cfc1a98349150222045594c4f96da2bba61bcb8b162e17240028aee96cb2c443df8b3084fb09f41d049bb9cde435a13ed39904f905ee175847718f638240bd8e6e88871a2c62d844316d51fee2ff8c368e033d1c006437f8a9603047ec409381260dfc548409381262d944dd871b01250dfe049871b01261c34181837f100e429c3fd8813189d024e04987ae86ff0dfc3d4870d001a1c043de8ac08e03325480d800d0e021f64627c1b91b0d1c0664a8a911cea2ab43d4870100212d96558810106ff201c55f40938f52024c409837e8e0f50b42d8437f8f7e0dfc1bb87c703722aaa04acceb16ca0252049c807157e4dc453b8ab3138e024c3d787a918022ab419f837710262b045488ab5249a17d4383899d132e23045eb88f9012a34f40e68ab6812b0ee46328e07061e1e7417985e10bbe359409d85530129135e25e84d697ff2ffc97c4c4d8e9e39bc75586351a9d31267a686f903d2447a623cd13161130e637c8f4d0ed6543a61bc92f28d52eb65d686a887fb080c1fe8326986b264441b898516e60ffc0b2844a82cf11240b384509857119417d8c2790d203a2612c3530dda07fc3d28b7521111b5e27087031a32513436b4c218692100460e8665191130764d888371d8516de58f85cb29ba2bd2263c5b7098e2cd22dbc2270606110486785b718864f8a2dbc227219e2ca41818441232e30741a685f9130e310c61d81cd0bde279c1dc8747060e3e8418782f305ea1aac0608149094e126c2db8b04898f11040088807163e2cdc2fa84c7171530763dd8b36982f1f1459940118022013a271c4270852005c22a84e297bb0ba47dc4ba385de31da106c20d1bbe005a5afc3590b0a15fc9f395169327172c6bc495199fe2d2a489c58720f2305a462c2eb21ed22ae0d2862111aa479c38fd0e70b611b564c28b7317ae261c5d581f7015d18ce40c89f48a372a1c5b88a8883b3091c42f8ceb133a23041dc8095000e0bcc0658308812b33ac4cb88f90fc21014a3d83b9048e119443786a90bc21a742a582f50245004622e80ad06061f2c7c881d9002240bc04a401183b2279c7c8845d015a0c0c0f8927d102600443d69197067e230414741f18f8a22aa0ecc8131d124dc47c88c33198e1b5440987ad0f521174056851b171607642f7810283b30ee418187cb19d607c40ec899d180e25343198c8514ee073438f48ab9f22003244fc99d135633ac3bb8601140120f676c882a8dab3e4436a48358802214236ad02f020211745818b9115fe1b542ff8601015a2c1456d83b913ae0c0c53f92c5069a07f43a3831d0532218c3bb89ab118236923bbd4fd1e0e0f8238fc34d0d1626744cb894d118234a45eb8a07060e2734a7e883e8dab11740568101160a2e4457f8adb0772275c1818ceb133a265c4a68d2917ae53f478386d5102630cc57686e70e3e004453f92c5069a3194503883e8e3f11740568ceb133a34dc080902f26ad1b560808f9116051a8e2008ab08a03029c194430580d24552080c3051be60402078c19b01e2044a252c777002d0d0e18588bd118a23ec41a86a30b550c161828c6702010c160808fa90187040440985010e3e1b543e5859708ba02b45d4901b1722331c04a80c317161a2c2c585fb06861f3c0f8899d094a0c12280c10115222a5438f883d0b2e204c5d4901b17222a849878a7526da52ec2808d86907b003438fcf9102011c663e28e508dab30cc080463385de100492f447189fe218a0f5c02b004e16aa012c83d00490406080934503d50d7e3e08dba83d716a4080413589ce0ccc2e141078e12041a00fc01f0985040609a91e5026a165c080835f26ee226407d41018c6604d408085c526aa2a5a080c1eb026a18cc30180ad0daa04045c586391c1a288c1dc8d650f8a4d5423841eb8c66180c05686d502022e2c31c8e0d144634bc38081350c66180c0568101171618e418f93a703d61d3c6b283b913263c3a0f5c701026a165ca0990a504361abc2499175147a07ac7a64101826a165c5c887c72866288c08081b88dab18cc6a881348d4b18e45eb88f90fc251ec6c985e102da226a0c7c763001904d60c78135015a18cc30187cb0e1a171438a8093264207c234ec0a90276048a2a6c9770741063e824818e88e317146bc418f826a18cc2cb860308e2063c2a68c070d3a1f1c7b88a23172202b45578ad905ee3ddc1a09433152d1a762e28632824b0494437847488e311c405685c5155e35d456c44718c0626a4603854d08e22e2a2a6c5970f9e2e443e3943317a911c630180ad0c72171456c8e0d0d490dc62a6866e826b18cc38f83710e3202b42cb8b91171618e4301869d0d3e2d7c6fb833f2642323423886390b16180c4d589a91a6e301c48a8fd50bbe178414a8533027a1c1c36a8ae3139e2a5469881348dab18e41dc8401138629d45508b87026a1b5416d4707952233ac55646d58a2a000a238c7c508e11a7631983710d39)))) (q (q (q (ReplayFast.packedGroup 6 0x2c4c22a8b148133206412f874f17162c5c0f78a9b06ae1b8c37b86eb15022c4c175876b013239bc3cb8b1b1632067420a8ac9003226a43ef83f318350d5e5c58b1706ae107e58c88ab1f2d07e617581f886af107c58a881904be1d3c5c58b1703de2a6c629845516261dac37c89f9163606741ab446385de40c222acc5317162c5c3d2869318a6097c3a78b8b162e07bc54d8663130e26344c2801917122f5c564919f0d8e133c4358dab0fbe0ad60ba82b50fa5107e40c825f0e9e2e2c58b81ef15361edc3b2876328e62c6458d8b13033a314c37583578f4a36ac4c386350032134c564425f83de2a6c5c58b1706ae2c6422a86331502097c58a846d16261bb4231425f88aa18cc5408b8b162e11b458986ed08c211b4589825f083e11543198a8106ae2c6440c81ef153611045c58b17130e26344c2801917122f5c564848916361fd4a8992230cee12ca244c6ed22ca1a4c4e68d9f1b662dc40ba889a88db097c20f84550c662a041ab8b19103207bc54d8b8b162e1be44fc878d0f1e161c2c282e915de01ac37b8277159204a42a68f4c88ab0d5c58c800d03de2a6c1ab8b1916221154231c461130e0064158445597162c5c37886f315de380c540441f86ae2c640f78a9b083e161486c8ac90032261c22a846198a62e2c3d28b1688ab107c2c38aef04be2e2c58b86f729f62a0220fc3a306ae2c64629881917162c5c3c687930dc611b460585ef0d110d5e12f8455083e0d5c22ac819108618942c28bbd0f25107e2c2881920ee2d2c3c590d086af20641ab42b18f8a2b2212fc1ef04be0fcc0f78a9b0cc62e2c58b841f1636115458c82b10afe4f9c2148ab3159236ec00c88cb13525414818890688b7414448342b18562472222ac2b1239211542c2884288ab14c457f8b8b162e161c5bb44298836430a20fc2b10852109c03d801685630ac415f81ef15362e2c58b82eb0afe161c3c58a81002e2bbc83b841d0dee2c6413b8ac888271edc58c42b185620afc6e04357a0f21f5a158c46108c61a1a0f7c81918a62e2c58b81ef1636197c55982b115020d5c58986ed03fe1e944c6898517122dcc209864f0fea50343a7919f1629104e1f9841f1cc62b221abc2b1103207bc58d865f18d61ef43b5835705c6544c22d8455062a25d4244435783de2c6c20983570f7a1dac40c8c6b17961e521abc8190afe161400b90ed2612109c1719276856320640f78b1b05d631ac640800d0eca0ac4649857f28a6325a158c1ef16360bac3b291c883df31ac6298b8b162e30dc5598b5f06ae1e940f782eb056247220f7cc3703de2aca1abcb5f06b220645c58b170dc60d5c54086f70dda1bcc5778b13162237e418889bb0846545a1abcb8b162e0bac63b83571626320462c4c37863e30dc63f8afe994f2e2c58b86f70dda1bcc5778b131afa2c4264bc2eb06da11da13ec12d04f90ac61b682b0992b367c5894c93a1da16148e44c8f9b8245b2642c745059d31de3718e0e866725e468d83331bf531aea518b1883df07bc57f8b8b162e171c63b8b0e83df0d642208d2d03dd314e12f8c6b18a62bfc63d8add18ff069446a90ed231131ee5c58b1706a607cc540455d8aba43b2629cc6b04be314c63bcb8b162e17241598aee85631d3c1584c5398d6097c6298adc98d7097c5c58b17161e31ac540835306962acc63b8f3b03df2b7406f91fd03de46e263bcb8b162e2c3c12f833f0b8e34b457f4c6b97162c3c58b8f3b161e2e2c58b8f0d0ade097a630c68b139a224a4a1c94320d1097e5c58b1715360d3c1a88345150231846358ab315ba31d4075825f041b1c74106425f8332097a63acb0f17163c3458b4c6b97162c5c1a28ab306a22a041a78b9b15b931865c58b17068a2acc1a88a81069e2b7457f80f5147e3184634cdc1131131865c58c35962e30a62e38b0e91030baca56486b87062e5a3ffc3730e2e4ff2159ccbd000904e65878b8b162e172ca6e8aee812f2e2c58b809716360e0c22094b5046635cc1d2834f06aa308c0928139089504961d282f111ea23cc46088d906120e548f482b302de02a409d812482732e2c58b809716360e0c22094b50466308c6b983a5069e2754630813911e61124156890682730e9417888d9072a47a4159813884670e94178834f135626a44d888c11062236441b8cf106121e941ca91e908963524224823302820a9c0b180a91851025e1c180970c6a22043278b0e84531bb45894097874a0bc41c18b8b162e0d3c3ff8c6915660fd404b8987130a264461a8c4316e620dc67883091b9634346a48449055208a4053886a812f06345c58b17069e1e9463086e3161e2004343858715de1bac37b8b13012e2a02634c7ff031a0e0c5c58b17069e1ed458c8019130e1e946308b0f10021a1c2bf858708622bbc3fa86eb0ed62c4a630c66911011ffe1c18b8b162e0d3c6308b0f110218d42de898901ca1ffc5594c6197162c5c1a78bf501ca1ffc07a8ab2928f22bc16b488197162c5c56483a5069e110444087a50b8e172c3718aff15de251c45e8bd706aa2c6c32287731f062c4c3728b551621251e1788b8b162e0c240608fd91622251c3728075162522065648987130a00645eb8b1906aa1ed458d486b81d20b5c45a886a909f1a5c27a43658f962e2c58b859713b61e942e486e315de012403a8b130dca2c442c3884f0b02) (ReplayFast.packedGroup 6 0xa165598285131215a4894428596c22aca11bc285150108a66298099161e2e2c58b87a50b961b8c3728b1116aa2bba0f7c099161e2e2c58b85cb189d05ce5e08f0c8133026426940e18e7a0a6204cc22915362e2c58b80e101322b742e48aef0b0e0c844c38c0703de2c640b98b1b10d620049d18d63159105ce0708b8b162e1724577809915ba0c844c88837130a2dcc5eb83490cc610043ef8c890e9e3e0c58994df120e27540b9844f184a42241688a8103ea0dcc62841ef81c22e2c58b85c915de026456e8321130a2dcc1a481ef0f6a1eec58d85bd14522b22114c09915ba025c5648b8301322b7404b8ac917162c5c1a480e103de276c2e48aef10d610044858c671a6e2c4c11b8cf881c3026456e80e104522a6c1abc097172d08a657f822901c22c6c1ab8aef03de2e2c58b83810f4a1b8c3758bf50b763654589438181c237544c38c0715fe08a40708b1b0f6a0e045888b1901322b7433189db1142142c1fa89e515650e065c58b1716322bfc11480e1163620041ab8aef03de026456e866313b61a7c37887a5130e301c2a38ac91142142ca0483f30701151e070886a8453026456e8b8b162e0d3c11440e181c2134e55981ef13110fb644581d0834f211436540e181322b7457f80e116321eec564809707da2a6a070c09915ba10045c58b1706920d5c5778aff03de276c2a38831105a2a6c2dc809915ba2e2c58b81ef15fe0d5c57783490c6618942a3840107d626344ed8831105a2a6c26983bb1712069c4ed869f220203840358c810a5a22145408c951255134e5c58b1701322b74200834906ae2bbc57f866313b6142c269454797162c5c3d286e30dd63104589450b9322151c285462597162c5c04c8add08020d241ab8aef15fe198c4ed8ac90c4a025c17b8a9b0cbe1e944c3850b11b23eba32fcb8b0b722c5a319c6330bde0a045c58b1701322b74200834906ae2bbc57f866313b6197c588850b0f4a1b8c2d881df1ee5142e1f585390a15197e37887a507d61d1428546339716026456e831f06ae2bbc57f862509a60e8c1dc8a9b0c66069e3e281a68c6707a46408d4c89a72e2c58b840106921f3c605899d13461b8c3788ca70dd6230441b84d3162118965c58b1701322b741a4835715de2bfc564809707522a6c60585b98de2329c58887b115010d9638b8a4086af2bfc1ab8d7b16210d5e0f78aff02622c646298b8b162e02641ab8b1315ba198c4ed86e50f4a0d942dc8c0b0e8e1d142f7850b1eca0fac4008b1b0f8a52d22dcc09903de2bfc0988b1906ca2b741d482b086cb1a7c00641a79716069c58b435783de2db2114cc7b153507be1ab8b1918a6193c58d809915ba37040f7863506ca1b8c1148ab31fd632244d589b1106220dc2dc83b9153618941908aee8c4b314c5c58b170dd63c045898a47150116e622482d104bf1e3c33a879084530d946e0825f01ea2e2c58b9143067a2a0410e822886cb314c5c58b170c9e2c6c04c8dc104be18d43d28dab083e26147f594b517ae1f1458a875116260874841833c86af097c1ab8ab306ca03e454d446d983e1e921b2c09908da2b721abc09915ba0d941ab446d812e286a1b2cb8b162e026456e8349101a193c58d81ef0c6a32243dd89ab159234dc4188dcb0f4a07d42a6836519022c4212fc64f1b820b240f7863501322b745c58b1704be1534588846d1592025c54d90a516261bac3768aef18322a022a6cb8b162e1bcc37286f115022c4c8818aee88db2e2c58b809915ba2c6c31a8dc104be1eec58c842b15660fcc3f089ab136220dc46086e308da2bbc37b86eb09a72a042698b1288db18d46e0825f0dc60afc0f7902c84bf026456e8b8b162e2c6c1f9825f15660d2420fcb8b1b522c5a12fc09915ba0b242158ac9012e366454d41ef8ada07bc12f8b1b0ee6194a1abc7bb1536025c564425f84be0d5c5404365950202645c58b170dc61bdc37986ed15de2c44589858706b73d34992937886af026456e8b8b162e0d4c3a786351b561bb42558b1284bf026456e825f1592025c54d8c810e9e2e2c58b863501322b7412f87dd135620c46948ac9012e2a6c58883571566444c1ad8b130dca3d221abcb8b162e2c4404c8add1d9a1b943788b1300e62bba12fc35704be0d9455986350e9e026456e8feb0fc626ac418846d0dc626c441b88c10ada107c3dd8b192812134e5c58b170d760d244ed869f099e2fc454d44cf877221441778d8488db2e2c58b80991d9a2b7220fcb8b162e026456e87d916261df41608ecd17162c5c3758c3f15dd0d965c58b170fb215b43a7863518a636ac371835706ca2c4c3be86e50dd62c4457791431b92161c2dc80ed095e140a1b2c215010639ba1abc7691b81097e3f48b1b0e9e18d45c58b170fba26ac418880d1632314c3d2825f16221b94236425f97162c5c4068b1918a61e94339809915ba37043b78b130dd61bb45778a810d422bfc1908365153507be16694248133206404c8aef10ea2e2c58b809915de518c54081ef0dda2c4c371937e83df2e2c58b81ef15360264577946315020d442c3825f0e9e2d6ca8586351b562c6a04ccb8b162e02641ab841e88ab20647218b4a86af2e2c58b8b110de2097c3a7866318a60d5c58d87a51b5626344c28b8917ae1154236c18f162511563ef81750de21a2c99c89cd0fa50d5e12f876b0eca)) (q (ReplayFast.packedGroup 6 0x1e844ff80bd002a2d7406189d714fe2a6456d82ef104e1f0415c40bd9d7219f205dc7150202046400d8155160a3be453f8aed02aa040458286ef0f8a2c1c3e387c1015a44746ce401b803612d49ac401b81763a5c00d806b097a4d6200dc0bb0f8e055408c87c11d52006c03289c114ba1c549d880dd140616c4880815914b604541be843d074206f475e40bba57205542de85bf0ad23aa4261401b82aa006c05d80bd1fb253da00dc1510f8e05fc00d81830b7905560aa93712866057c24386fb1e821ac425e89770a5e0e8428081df14be521c2d8450182be4dc4a19848702aa1bec35889771e8212d429783a10f761ea43e3812d0a0114be6508439272914060bf80bb0b7a4804a2244878f8a121a0afc7c502be121e00682c282bf50cc0aa86fb1e821ac425e8b79054243641eb815f0b6107c6656812781ae049a0aac15502020b0a0aac2c30f821f2c0aa8adb0f8e025c08c8093015a07c45808b5d1aea26a4603943319d62a620aac48715da205440380150f8a2ee40aa43f195b62a641a0937312d20efc0658247a15603a20ecc8670ccd06fe0df91450741057e0af83f082330464161415182a2054c2d841199a5e1c34297409599d60ee41a689971aca2f5c47c875703b217842ef8095048e046428a81c509f91186178811f11fa4c4a209c02700520c3a190ca2315a50ae60568b4285631454288893883df1cf416d41398b9601d457e40e7930a2f5c07388fb0d162ce493e8bfc81cf264441b898517ae261c621858b0d5216442c988b309fa13fc43180e715ae2bac1d28c990612064406540e78c722ff43ee927d0eb6091c29f8ac281330d3c81940978132025c58a409988260c8439180990bde1894a04409981322c3c5c58b170b962bbc15c8a9b08262c6419080e715ba0ee41a781ef19d6302c6538a81027201d455982b10cb22c4a223c7df183a255a158c2b91536039c56e841316320ee45c58b1703de02642238b0e812f025c158444795663fac6108956883f02c4282400b840a06c40058cf68827025c50d42b9812e2b243dd82b8877f02ac28042b997162c5c04c8b0f1e762e2c58b8099161e039c56e81ef05723fac58c8ab30692025c56489db01be41a45a985ef0a8a3e8c8c5837f03862a046538461083e302c4c3898d130a0eec603883317ae0aac3bf874116fd0ae604b8ac917162c5c0738add06ba104c54083530572016c1df8b190642286406f8ca7097a0e8c24685b4877f0d7404b8ac905720efc02d42b9812e2b243dd8b11012e0ae4564409797162c5c0738add012e0d241a98ab31502104e07380990271025e2098b1901ce2b745c58b1701322c3c04b8a9b03de171c2e58aff15de15bc8348a8113da18a458883e513fa286436a8ab285070fec335844710de0b3c1418fd68a170d741f294992929135e10d8981181a0342057cc2305ee02bc00385048827039c56e81ef07f602645878c53050b0ea46d387e1183a38320f7c321050a2c440f78a9b01be02645878b8b162e172c7ec8aee877f2e2c58b8099161e135c79d435781f210c407a865d19450a165c58b1701322c3c1428f3a809709bc025428581ce2b7485f8b19050a0ea41ab8ac8850b07bc54d8b8b162e42fc58c8c53050a2a0437987a318150dfe06f91c0850b2e2c58b81ef01322c3c2e5828486af42fc15ccb190d3e34ba142ca9b013215bc57741ef81ce0d5c56e413f85ea13d2073c13f1626039c0f742378c7e53243ee4173839a0aaa073c0e7030e04fc0b98b1281cf18d404c8237163204fc589837f163619842a484e7077e2c4414286e31e8a039a142c13f1716026411b8b1918a62c5c1428a9b161e276c230841f1b56261c15c8c070e8e1d14727830112e21cec3af43bf81320dfc330856d027e2c4c0478b8b162e2c3c86b8f0c86ff04fc5898b8b01322c5c587947f0ef60dfc7f08f0c86ff04fc589947f0ef62e2c11b8b19050a2a6c58b8b111ba600641d789871252118454082130a9905ce04c8b0f171605cc58b4237827e2c4c11b87b5050a026440783bf0cc20dfc17587051c090efe4078237031205f460d87b5050a02641bfc1b9143508de09f81ef162508a60a08308827f08a458c87bb027e2c541148412827f0c841428a9b15920bc45c58b17027e2c4434586e504522c6404c8b0f06fe26344c28b8917ae08dc77881cd039242fc3a88a2f28ce40e46c98bb2846f0a1454d8b8b046e2c5a1bfcb8b162e0a1454d87a5046f0d141a8823715650c862858afe827f2e2c58b8099027e30a457f413f86422b241148b19050a0264312813f0f6a06e2114c285153602645878b8b162e314c1148ac905e200641d785c7130e2bfc23085b90b961b942f78aef06fe2c42114cb8b01322c5c1428a9b161e276c2858aff0f822c6c11485b9130e26344c28c0717122f5c7278d930c662c443a388931c920efa319c50b15fe08a4312c099161e2e2c58b85cb0d422bba2dccb8b01322c3c58b84610b961b9457786a11621151e70992b8845317bc3e0850b15fe0a1454d8229077f272455942299636026458783bf1c9226ac4188228877f2e2c04c8b0f162e172c57782291716026458b8b0f13b6261c4c68985180e2e245eb8e4f0f9e364c1df8d7b11262c42285cb8b013230d2269c41120fd0e0636d8b6e850b0a1418f8b8b162e0014190c09918e9) (ReplayFast.packedGroup 6 0x2e245b98b8b0f82360a5c5ca7517160fcc3de8aa30c9e49bc88a874f24622a825c5d05306512e0e17594fb00f63d525bfc7a50c4906d60ff81b518892dde3b88a0a969f162c8068fd4868f2d3c33483470e192d761bc847f02b6043a5abc0f516c22e544c44b4785e2459a5a1c21b2a0d2d066cc82c901f11f260d086170d011f1e7338851136e2602000c2f3000115263ce854882f71c140bd46fd9446457a317c6fd06d1173e2e7862e8cc3173c3e446318b9e1982316c5cf0c6114a62e7862c8a4b173c29440e38b9e149204bc0e3012d186630c80968c3b187404b412b8256025a30dc61b012d196e32d80968c97192c04b46478c8e025a30bc617012d184e30980968c23184404b46578cae025a291c523012d1ee63dc80968f871f1c04b46998f86025a2a1c5430d3125163748c0e908f10044a2404386e6010a000c001108d0c8e5cf832288c70d14231417b86da05ea59dc5f5287d0b7e1d882de966b2f94779445988b24b6a596c3631aed2c8e9ff8632806300c441a4a0d941e283258dc71127f52c660348b46962f009c5f340478a6e011a2a8c34f0aa12c561ae8f309627150ca2f43f786ba0fda42bc71d10ad127e015849e9623204483d405d8e160172253c02b094d2c3e8e9865c96131c2c8a043418682424a57fc80529652be61ac925695df1bf49dd44df8eda137a573c71726812b761b6943095a71c746ef4ac98dc6406255ec76b21492ace3148c2c954b13ac5fc47e98f7a1fa254dd3f70df52a2e944832095034a542f94a5fa5de196252ed2110b71296e941863294ab2f0c33a4a41a3be0c8251fd1dd057128ae7c98674945348f41904a23a4da0ae250dd0430cb9283e6e782b89413382c38649ff892645d2077c0ef0ced106620c870c93df12bc5ab49c19cde40aa4c0c981069e27044f0d0c715b1276e85d8a55127127463db928a8bdb17b404b49c19cce537442849bb9cce21444c089b793123704108c2111271260654e8e6710a25374714497592ea2a62083c71d1bbe200408349759af62a5a4b9caa70cba0d3c574456b8ad629bc3be82cd067924e607a8367067106c60d88ba4926b1e443c682e30cbd033e95c80ce857f0afc19e4899866a0d641b081b8822f285408b89a8802300447d2488b80222ffa43ac011188d21ae00889e090a300449ec4827802226da40fc011141d206e0089184902b0044504405180220142409c011126900260088008901700447744807802246523f4c01120e1085e00882168fc70044a0d47bf802250023d7c0111c611eb600892f88f5300447e0410b8022042a3d0c01122ed1e5600892c28eff004491f4769802247aa3b2c0111fcd1d8600892088e6300446a6408180220202390c0111c7900f6008803c8e3700447de471580223312386c01115151bee0088b228cfb00444f7467780222b9a33ac011167519a60088abc8cbf004440d465d80222d0232cc01115f118ce0088b088c4b004455245f380222cd22dcc011165916d600887208acb481c555454d947e1084a36444d802211043de8b2316822c2415c86030b8a2be47a38b350f8a2b4c8ca8e0d07f60ea445085590eba18d4334863f133a265c4d183e1131234dc46b8837115e014497c844d20de0e522a4c5df0bca05bc77d452f954e17d454e451d81b206dc63785b28a232a446458ab48a03080470f8ddb0aae1d82243c5930b160bbc01681c90d5222cc64c81911015117639a8564887b2c7c59b85f521d50e66a6e8e4086fb00445a08ad5165e4fbc546437780222b4c5458db925f101c6008807080c7301c3df809717aa2f4c56580631539057e0af906886d70f843a3811b05310b0e0089186819f033c05f420d87be25ca0f7d26f0a421dcc00b410780921c741b387bf0b0e194c07886870cfe14340ac8545041a18c2059c0b30a2a1444083417f802227bc5698b3b0242046c158415f96a615141bf8d7f22a23e8c85941558f762d1209cc6a903dd046659382b90f4a473437281391671040e17b8ff482033a3439c404f81ea2d844c4856927ce0cda008d0490021006e551897d1511005638480ac802300546e2801b144604040089371037100569b88011002a04040274015a1ca300438d8014820350cc1bb889926e2005207dc7bf012d02b64e885f30bc5024e3da82b8809f006ca9140159406004400d8a23100e0054080804f0e1a03ec5718b05150e279c3d79345015a0464049810305ee17bc413944315410466008851c81f7201c00a80fb009e4d14008811881f70404008801b14462b6c5808a7f17221cc4450899d1a6e373407d8092809f201c00a81011406004400d8a23009e2b6c5808a7f17222c145818731114226744608d3712fa373454c90210125013e4038a030022510c02741518c7a207a061c11f0731013e008801b009e030c81a404f8022006c511804f1ca61eb2027c01b1446201c00a80191352232c3d0833f06d6024c51585a905710046027810102a22b6c6f98a99175200420a8c8130f5a0cfc40987ad02a20dac049415190261eb48178c331752006c511804f08ba02b417b840b1eee040c60385ef299a31ca08cc01b144653340dc40c38f7a030c3da801481874d1400640bd837a501200dc2c3003634ba05dc9150562177a00dc0bb26ce006a05dcf9101760b0a00dc01b1f221c543e381190126))) (q (q (ReplayFast.packedGroup 6 0xe74090811f07c20a948d481a90d520ac45c9949f0bbd005640787d7125a0ba431485ef0f760c843dc871505721cfc39e868d0df619f411882550e1a07341c88307118622f44a588d711f20054289872f01850e4619f847707e610d212ac2b90cfa1fc421a42318eae1ca44dd9491018502b631987bb06421ee438a880f05721cfc39e86fb0cfa0e8c3ea83dd0c4a0bc412a874f0eae1ca406188df122202b47f7870c81870e6c1ca811b0a7502b60e687270e521d643ab82f10e7e1cf434689bb0bee0b3c14c853b08ea030c08f88db015a23041c8885904620f4a12ac2f10c660ae439f873d0d1a19f421a840d0816103ca2486690cb244ac38681cd0dea0e4412a88db125e11ba1c8c94d11821aac1d5830c84ab0bc408d8391063a23a4431873712be2304801402f8d3e0b0c319817f0f760c843dc87150cea10c415c873f0e7a1a3437d867d0be600441c9802f07460f74421862505e20954334843507e6103420784cb1c2e23f4488895f1fbe23a439b83910bcd132e39f873d0d1a19f42c885931566196437384cb12aa54046ae81f5051a335c38644cb922a257426585dd0bae0052265c91511b211be1cd872f04d602b221ac7e51d5626a42c888d9072e29341ca42559b02102c4d48eab093a23647828593053229b41ca402f857217cc3dd83210e2a203c33a87d7125a18a4174802f011a022ca5c94c712821b8c2c4871d0e1a2bdc5968668805f203c3eb892d05d217cc12a808f1c021b8c4c487bb06421c54334802f15ee11dc1bc870c84ab203c3eb892d0c5217cc3dd83210e2a1a7c00b8255086a1c343748af7131219a221ace3314de20a212ac2e9101e49542c485b50f2636f465782c704aa2c621c9c69f058618cc0bf87b9101e10c41c987d7125a0ba49578f530c610e4e34f82c30c6605fc3dc8431057200442f987bb06421c5440786750df619f41d188431566196437384350c62022c0c394b9031211bc70490730cd2360420589ab135212741c9446f8be60ae433a870d0b6a2bdca63866908ce0cda21ad2af0af215b417585b508dd05fe34f82c302fe1ee21c5c6250cd22144848417f8d3e0b0c319817f05fb1eec19042878d520b6a0bfc6fb08620ae433b843508620ae433b83fb0df619d439f873d0cfa05fc48a88d90c721d5c3ac87290e4e26ec2fb82cf08ea047c2f3879d073905fe265869f05861f444ae891508620ae41c186fb0c7219d439f868d0cfa05fc39b826b015a0e2c143417f922a236421882b90cee0fec37d86390cea1cfc346867d0e5e294c7ef817f0bb20e7417f82fd056105fe37d82b90c7219dc1fd88d914a624541c185e102fe3aaa265c6770cea10c415c869f05861cfc39e868d0df619f43dd87150f720c841fd84cb0fae17bc3bc88d9122a25744dd80150e5e294c73885e10cd205fc1ca83a514321892529c79d0bba0e7200ac7370bbe09ac2c8801493771d5c3ac87270bc6047c08d813289971eec3dc871507461f54143d069050d030e39480c30db5127648a88d91fbe046c9e7439392ba245446c873f0d1a12743ce82ff05fa0ac439b83930bcd127639e873f05b60b3c3468395072e1cbc134826b023e1c243548475093a132c2484287857219dc19083fb0e7e1cf434686fb0cfa189417882870ef223641ca91e90e52175c7554779857219dc19084350df50a1e1fd8287086b26a468a428785e2236448a839523d20a1c13585910e1110c634f87b5058505fe19082fd02fd0b2648a82c90a2a177a164c915122e3a2c17e8708826b17ec4de408580de021407c41078ef2504c2b4855f222a041a042c4310ef2021409a41678cb217143194107a2a61be49b08a5280df26ec54e81070f821dac0378167157a504c93784e708620b24293843482cf1ef40b345678ace038a4ddc1070ed618942e58f83152d041e3de810702cf2a7c3da8d96820f2a840378625138603ec3de8aa30f822a4c0f787b5154e26ec5ea8107153235ec54b86eb0f4a302c4c289910bfe18045b988370e860b3c0b349758d260aa48b148058d261d4c5e84167916221e4331806f152a201464c819500f20b5c0b3427f8e220b9c0ef878f04fe07949f4427f858e09fa402c06f152a373499a8a90820f01bc5538bd50c4a2a5454987bd15461a4c07d85fb169e26f46c186ed0dd629d40838a96884f2454283847303ab0bec158854880df0754312842700de2a7c40287a50bf21b9453a885380ea2a82402c06f084e200c2cf833f104e0bac024871d197e327c5f18f55054211da037c4270e1e01bc54e86250b8e3b92213c06f153a38a431241d58b3e2a440378a9d0c4a270c07d8987131a26146038b890f7a1f0455187b51526360c553873b17a600346698741052a2074167888d084e2a5c32a8aa10d261bac23986a904d6387c10088530ea6075420392068cab200c3b58fef2a21109e3de8aa301f6480c6bd8aa11a262a620f7ca9d0c4a171c2e58974835f10949848a0b002e1d3c07e900f283a170a037c06f035e195453541af900a01bc21281ee80df201431284270af62dfc0378a7528c62a5c37886eb153e2a843b581ae80df1894213857b16fe201437b86ed152e2a842c3806f0ca644522bdd4fb104d109e21386531eaa2014312857b152e15fc27188c5104e29d437b8b7e8af715ec8464b7f95222e0c5bf898d130a) (ReplayFast.packedGroup 6 0x4e2a094c6f9144203b40458661072102f60528097002a16e43ec82fd1afa221437c8f4d21b2327465084291dde09f4094812f017a2882094cf4d0df2077c0de93a100d604a41d0412fa0460c3405ec08b025e02f41d0430d9cde24d4888427d8df205ac58d8cad04f90bf60528097002a025433a80110f8617cc349865d0b721bec6fe89ab135234a42398f030b260bf43868d7b0cb21bbc69f843a85fb17cc6fe89a9180e16e433e8c810e2218947278a0108f206a417e8c9d25721abc06984bd0b62521c05f42fd80d2019458d40a58f76029419080150b721f642d885af20d2037425e8b1b0371029604b80150b7219d4052809b0be505ae37f8e54814b186c0b589ab1a5202920b5cdfd0df502963e887510d2624b431586291af62c6c17486590e1a495437784310d8e3bb43344097802a16e433a8677012e197405285f3002212644d589a91a6e34a446c87bb064205ac4f686290c56189458d807c82d705ac350865882d71a4c33e870720d21b8c31286c7145e201426484cd02d62d8433440a5812e197400a85b9012a1eec6be80a5125a18a47a686f9053a1f4492a40a58fb21ee405285b116c2262407a84f301a6139c6f584390c6102963dc87150cee0c840528625074a0fec37d866910a2289c52289a903ea23641ca82650b6213cc2d787071e3a034a052c0df13da16c204bc015012a1bec33a867d0e861d0405285ef0f9a17d430382db10c2223433b85970cea16e433e82fd0c4a11bc2f98693093226ac4d488c111fa00641908d0510560c34184866903861c845ac81d10352034c04b869488df35ec3ec87cb0cbe221437c8f4d24aa0a7438f40a58cea1d043a18677002a16e42cb80950cfa0bf4312877f19d626744cb88c117ae11bc3868711093217cc4428f4d16361abc0e181db026e12d418680a51f760b6a24ccdb316e2100438d446f8cee33ac4cb8bd70cfa1c844248c650e36070c5b88f4d0be50bf66bd86590fb21f2c32f86770cea1ec417e870d0be6004437789e50cd21e541a38dc685fb35f48a98f4d110a1be417e40bb8f76197204ac0150b7202ec3198499012a279431282f109ad025624c831f002a16e405d863308de19dc3ce86fb0cea19f415c871b16c227944c485690c4a276c178870d06421f0c3dd865d0bea025224cc0bb0c6611bc00a85b90cd2014417786250f62037c3dd8d7b0f82197c24acb53097a462c35682fd83d2010205dc0150b7202ec17e87c100a10bf637d859705fa132c31242fd8a12088e3da865c81770ae400a85b90df6171432c89b5002217cc237879b0cea02ec16486350fba26ac694822305fa4ae495884c909ba30bc24a866905de07fc3128c190e191256a6e8d99067a06e43d7832085fb26d42f984af09b227bc3578b610e1a1b8c69f8668844726d40fa8223185e132495884af092a1262164c5470b79088e0fa86e30e2e36744a9822281770ae400a85b90df6171432c89b50be619d405d81f503761ac435b86e309f238546ce40bb802a16e437d85c50cb226d416485f30cea1c3c0d482b90f3a1bec33e81df0d5e1ac425c81db03c201ac31281b9026e0bbc17a83210cd203d419e83f325ae36cc6518657135218d42f880ba85930ae437d85c50cb211bc00a85b90cea1d0c32e82fd059219dc2f98db3136220dc39a833f174e176642887ff068d0bf615c867707f60bf22bcc2b10a5321b42a445098f3a1e6c99984d78f820c82265c35d011111be00a85b908de132c190805105e2189464086330df6171432c80f91b321c3c3178c9b12dd132e4e4866905de189400a85b906de016c23786330df637e40bd446f802a16e4237832100a20bc41b18d2d0c4911be94c862505de10ee4e4866888631b8c37c8430886b00446b240158d3e0b0c00a82fc8863367c2f943d38df60eae31c83938b163ab21c8c3870b790b2637d85c5005f512432c40158d3e0b0c38a86750d3e0b0c2188015059200ba1c3c65b0cae005a1c2c35d01f22d046cc80f51bba135a164c2c90df61714773865885930ae434686691ce209562c587b8805f19d439e873f0d3e0b0c2188015005e0ae434686fb0cfa004406187b882ff09ac0bf42318d1a09ac0e4817f840221520bdc5c50cb1030e2c585f111fa3aac497840d081e27742ef402f87061a7c2cb867505721a3433e879d00a20bc4312802f0022030c40783dd20ca0d6428487d70e2a1ee42f7815d0a520b2403489a90fca0fcc7a88caf14cd030e1788625070601441c180ad81f22d0421d8ddd1a9d00be34f82b90d1a00bc33b879d0df619f438a87b906aa17c416489a8805f0e0c02882f10c4a165c40783dd20ca14243eb817b0f720574294806914ce366200ac4310d3e0b0c33a863302fe1eec190802f015a005417880c2802b1a7c0bf8633058619d4218802f015a0054061d1890c49005634f82c302fe203c33a8431005e02b43eb85ef0c661eec19087b90e2a0ae439f873d0cfa00541d6829901861d5c39489bb0db614ec499811f11c20e72061c80f0fae24b4174862901861c14a249254818719f43dd8321075a0b6c181880f0fae24b417485ef0f721c5433a82b90d1a08c406188dd11b2252c4d487370a262d9a118c7b904d60e143548eaa81870c8433a80c30a262e4c4b1894b122226b42f183870fc9030e33e82db05320c8433a869f0a76)) (q (ReplayFast.packedGroup 6 0x74435c806b111e04dc18042df864219f445e88d7072e0e5408d872d04d620743548814835719a417787430d3e19f420088351056213414781c3035634dc7a685f31a222e1c0a0821383a2223440e41678cee1ed431085310f760ae42d78f67097a0c4c0ad83e516363d3435886250e1a17cc37192d4814b18848858b4a80cf025c00a80a500ce01a488640a5812e029400a81670d6e0a845bc871282cf35c42f988190cd231fc46286b70c4a1c3441380d585de070c0d285af0b6642bc060931706160fcc45e8b73170d029604b84bd002a206400f80a501aa0ae4109807b15fe059c00b86ad0ee61e3a109c81905d20b8c857806b0ca6068c3414167903201ec57f87a9002e295c23d94ab0fe9035625e81670be6206432c86690cea004406a828d0e1a1bbc6cf895b171223444d686b105be0bf42d691ef0c4a209c1778b8707e6084a17ec819034a11ec34183f319d10b7e40c82e90f1642bc4e281a30d110a3640c88c481ab1f6425e88190d5a035417589f51636531c1668e3481ab1ab40e187d90be612f425a88190cd219d438686ef03fe367c4ad88a301aa1e3ca6382cd0427069423d40d585a20ba411c806b067e03544134167897a12d437c89f902ce188c85785ad1636077c5018b6882cf27e40ce881926fe1a0a052c015012e007c05282b90c9e06f40b385ba837b1be44fd416798e21dc45dd40a5897a183432e90ed0c4a436419080191352232c3348a150c6a368440c8669065e3abc0fa833f104e1c4417586d0812f007c00a82c311561ed415c85310c4216bc04ac7bb0c4216c406080df06420e8c33488511bc20e2c26088bd09262dcc516401f802a35ec16185b9101a188429887bb0b0e16bc2d8815b064212dc25680b516960f945bc8c3d05360a7c33b862501a61c340e087970f261b4c4454015812e0ae43da80970572007c0b388030cea005404a80a50b7206f43878213046b0bac110ce091c021dcca2992d1002d084e2dc870f0cba03ec319858b0be61a4c10986250f82167c1908827102a1ac41d788bd1c35084e2dc870f06d106f600f863302f61bea00fc097057203ec37d8167002a16e43da865d0cea200c04a80a50be61a4c33e82130c6a18ec31b87c110d60c8413e86590e1a1bbc00f866903fe06f48b286c907c21d3c3948a0514021fd44cb83b307e62f220dec6fb0cba17d44aa8c070379007e9848b77002e44dc07e8221003e170a109c097057203ec37d8167002a16e43da865d0bea200c33a80a50be619f43e083211af61964109899d132e34a447c827d0e1a08d42cf866884fb35ec38882eb0f661aba11ac6930dde07fc8b286c9100a1c9c2f182238236047c5be42138b721f0407d86fb0f6a19742fa81bd82ee1d820b3c097057200540978095014a059a0bbcb53096a2d4c83485450b9e117c0a981e1019d059e07d86fb0b721ed432e85f50cee059c6bd87c106ee1c4464e8cad25724a14958416781f616e43da87c102ce1c4464e8cad01da4f5ca3f85bc82cf1bec32e85f50cee0c841d4870d13ca18943908c6503863cbc5ac815196c245fc4c4412f812e0ae41118015012a025c15c80a5025e16e40a886250cea025c15c80fb014a025400a85b902ce05dc0bfcc9b162905de3128bf10b71059e3a186fb0c66162c33b85f30d2619f44878917169e244446583a3077a28048bc86690c6617c42c5867d0e1a0d1c0ff897b07fa0ffc1f088e92181054637d870f02cd04be07d86330cee19d42f9869307722d3a052c0150b72025c15c812f0df23d3455e876b0d5e504c0a8855f0149054651e8791048653d2097c0150b72025c15c8303010a041e8a986f91e9a2af43b586af03c2451410f9413020e4e6c3c880a589ee3bba04bc0150b72025c06b80a4824f1be44ca86ae81af18cc37d85c5136a1962061c6ff0ede084c17086df0f2227fc35740bd8e2232b2052c095012e030c3e18321002a16e404a8097014a030c33a85f30d26004431986fb017a19743018c810c4a1d8499983af133e163c2c68d6512ae252c31f863d081a035a05ec0bd0c65035e1ef8813121a205a061c6750be60f4c31940a58be6025c3198675012a1bec052832107561f0a052c70d0cea17cc3498011012e18cc04a86fb0cfa030c0528669081607fc3dc865d0c064c9c4ab8b6f2456338c1d989b1046a28040bf8560814b19d404a80970c6602f405240c38d2619f42c586390be223f43cf8eab018624bc207840d05260a2474585df02421454289828d10aa204a05ec5f30e2a0e4c3dc40a587061c3400887d9012e18cc04a80150b721bec33a865d03721d04301880706b2029435785c50cb212e425790ed01aa28da052c5f30d2619f4371870f0cb205440bb8603140a1f3c16f8db3264e26ac2b08d291d41025e3ec8095002a16e433a8097014a19743a18741017a0c8406b85f30022049c37187110e1a06e491589e50cd1049e3ec85f30cba1bec6bd86af0cb212f4093870d03721bbc9c58e23067e04a41ac86688253102c6e341278be619f46408b1b0c4a04dc00c82cf135236cc6c9853e81af0c8432e8d7d110a1be464e81271dc60bac58d8cad0c4a035c00c89a90df232b46508a471dde005c3c893ad0e9e2dbc33441279e9a0c843ec812703c206e2093c3210fb21be464e81291afa1be46508eef193a408c0dc830d024e) (ReplayFast.packedGroup 6 0x162c00687430bf601ec15c80a30e1a030c33e8a0110da04a40498015289e19d433483830b1617ec15c870d0252206433e85f303b207fc21390d912aa12cc51786ef0cb210cca14877c825319f437c84310be6109c4aa40c380f60ae404980c3002a2064051870d003e18cc33a87cb0b1601c43348137025217cc34981ab00d616140d281d90dc620bc1778625078e12cc64741d98b0a20643cb878d05c652e400b856d22d906ae09b806905d218b40d281aa837b161c6b541ab903247547dc94c717c2005c3c092af0d0904a609b80150126206400680710df227e40ce812917ba01aa094c093002a003437c89f9033a20646b8937f05c9030e00a8819001a19d433e874f00221be44fc878f0f1a058417485850db601ac09b8a008127028c03d82b9003e18cc2fd8675001a162c03883830cfa19dc3ca8347012600443938d710936030c5008c7d077a267449d891f028216aa061c7590db623fc32189ae81271e5433b82b90bf61d0c2c586690cfa024c4ab87df0be60ef44d589a91ae2280448f8d37122a141c24d886d0b560efc158904c814701ec15c800d003e18cc2c580710cd2005433a867d0e22028c008872522a6030c6508625002e1ff4094867681470034388807b0572007c31985fb00e2005405191530186328400b81290f2a1dfc4ab41298e222064175819d19be3ee2051c00d0e2201ec00f86330bf6162c0388383002a19d42f9809310320bac66f90d90519024e15c87430cd219f433b879512ae1f7c1de89a9140221b4213407b8f8201c600f86330cd2005433a867d0642014403880930586197405180fb037a162c2f98693121e244409481ab05d601ec3d494fa835718cc07d858b10321c3441786ef0cb2161c21992230ee2005c0ce8bae82531d4c3aa8727044643ba051c675012619743a0874300a20c8400f86330cd219f415c840b025217ec0d589ab01460ecc5b78a15184628043ac864307c106de05485aa82530ae404982c300e20054190801f0cd219d432381b703b217cc00881290d5e1b8c388922b0e1904a615c864703b200442f98051064219a433a81e30dc61c44356870d02520cfc413831503cf43b42c2916c83c7191c35881a510320b9403582e9262e1e3c16694c683b3206437c8d7100e627e40ce82e51636334425f41b7802a191c0388819036d04ae09585ec836f068c30b868281270144190801f0c6619a433a81b70b72202c3dc80930b160762049c40b0125076647e89ab0f3e238439f873d0cfa07641ce8395027a047c14c87b507020ae20ecc1e3012506de3e58071002a0144190801f0c6619a433a867d0d3e1ed43dc82b90b16102c0f381a5042606dc29685390a6e2d2c588833f03b21cb40f1c8fd1356078a0ecc40b0b1619f4933839d0242047c5b789ab1352247c69b8f5d0a0e16ac19484fd03b1084e14082950512189c1ca845511b218d473f41e78f6a0ae43a780110df241da0f1c72916dd06de2c5874d0bfa046c0d588db125e0e7439785e4817302e42de41ab8b163d7447e869b0e5a1cac38494a08147236c4d581b680e301c442886250cd20c8433b83f5003e18cc33a80a30586197434f801911e626a40d580fb0b16006446587430d3e0e9433483f50cfa28cc0fa8abd0be61eb43498201241e2d1c45e80c7042629ca0d5c65d0cee19a433e82b9051e36cc46084ce81471ee4190867700e218941d288510cd20fd4028801f0c6619d433e858b0356078c2f9869310ea20542308b4711fa3fb44aa88bd018e236c101820101460e540e182930e52079c39e86a7162e0a6436384d107c1079e5f485b883c706ac113801f0c66162c190867700e218941d288510cd20fd402886750cfa1aec3da82b903c639dc90788fd1fda26a445e88db01460e5414982af0e7a06da0f1c3210cee01c431283a50cd20fd4028867510161cb47a6839503863ac446d41ab803e18cc2c583210cee01c431283a50cd20fd402886750e1a06ac0e885f31e9a070c05188bd11ae505490741d18d264b9a0d5c70d0c66162c1908677074a19a42dc880b270901c633483210cee0fd4028801f0c66005433a867d03560b0c2dc880b101a1ed43dc873d0e7e0ae42c588fd122e23ec46d89ab1196252448d81b707461f5c2f7862703a21c341a3807106ea07d40f181c3053a3c9c6ff865883c7162c18d80c10b56313465a87be83a318cc17381e3187e0c6c3f18d2a836f0e5c1ca811f02361ca413482990fca19041f041ab8642007c319867503563d340db8c810e1906ae0f3870d0642007c3198675035606de334867707ea17cc3d6869325ce34dc2c589ab01f636cc15c41ab802a06ac03986588357007c0f380151892049c6b886f903c213ac25f830510024ae433080978c8e16f200fc015012e06ac00f80678df252147a6401f8356019c04b8015003e01440e881e903c242bc27981b683a3320439883cf07a2271200fc67503560054334809700ce059c32e8677003e19640e883210752320433483f50be61c341a387ad0dde07fc46586b5171907462f986770cb219a4640870d068e1bbc0ff87c10be619a433a82b90f2a00445c641ab8cea0054334809700ce059c32e87410e8619dc34f867d0c4a1dfc42882ef03560ae407d88010f820c841f483f50032232c16f8a7303863d342f987ad1b961c34100871104fe))))) (q (q (q (q (ReplayFast.packedGroup 6 0x297c2e58a9d04aa02044138093068a01bc554870521361c7442882eb04221d3c19f81a5239252b446a93b100d60a6c39c8cc3134a16bc33885ba84c737048a54211904e1c4412a882701021d3c42882eb0f1e2064144408184aa098c4138093068a01bc5548aa710a20cfc1758289010215ec40c81a5295a0fcc46a90d912ae17bc9d885af0d060fbc6e0829b059a08449d7800c8513209c42882eb01260d1454e85cb14be1c7441480eb2892208c64f811d0376022c134d2b901a6493a131c82701260d1442888ab101e2a742e58a5f04af093c719425594b6024c1a28f8514b602042e48a5e82b7012470e824d022a005c845815b286909360798e1c84431dec9de416f80921c5c286409390a2209c0b782eb0e22024c56088030441024e1268a5f0cd2172c3348255157e209c0b7885105d62a4419f8ab50aa22064a56809307e64364555801913521f7c3a789f484ab1f64413885105d6093452f866915220cfc1318ab50aa2069414494ac83470f241e5910c82df093452f8669067e05bc428882705d652b4909416f8cd22974548882710a20e8c12b82eb0e0a2ae43458255156a15440d2881907e609a451f8289157e068c2f785430f9e255c86c89970eba360c5558bd711ae23ec3f0839702de176c48341a39032069454881a30c6a1e1a0d1c3f30fc209444d4841b03450a2640c8843079a37642c284531b7a509422a426990a2514c2bf84e284af093452f866910a2209c12b8de3108616149094257904e2144175866915220cfc55f8255156a15440d288191c020fcca298429147e2aac12b801913524a4c3f042638b9619a212bc3a30bde2c4455f90f90f1d0956334824d0b96297a128cdc10d05064e4ea8192849b2144413833f01021c74414804905d6098c0dd824c849f20a438e82eb059604743b6805c849b2ad402486690b8e2ac441181108347006455541978e3a0bac047857d0c920472059c5c714b5020641388510af62d6c6ad8a611051007e18183510831005633a801f0146068c04080f1002a065c32e874301662622125c7c3064102ce0cb865d0be619dc18f86750cfa18d43278dc10c8e0ae40088b71135626a46948c07122a084c31988750b1617ec93f88071d16177c21580b3294e06cc15d82c7233e1b8c12f42139af613cc0a842118e220b843c741978cea1ed415c801113121ed415c86770f760c841fd85f30c6a1f944d589a91a52065c3268222832f20343dc87bb06421ed415c87d710ea0bc431283e519020c143718daf145d03c60d18015058603c4326857f101a19fa078c1a30586005440687d7003e1ed404080a30422005c3be80f107ca0f8c2c287930f1a0bb412b824d1242061419a40f18102005405182c3101a068c3eb8211003e1ed43be8197044603c20cbc5870f261e3414f871d05d903c6040801f002a0b0c1088017034620343eb80a30fc609a407881970f7637820cbc29f00d624e40cb815b0492092c80540f1802a028c04082c3034620343eb87e304d2007c3da8211002e531c49c824f04a203c2108c081003e005416181a3101a1f5c051825504261f8c1088269901a16e42f986770e1a16d418283d707ca0c8463c8624842720342c38dbd042620342c38dbd057a24f212ac01f002a0b0c04081a3044720343eb8f670b5e056c5b08c71016a161c27c9386843b27fc6b841d98df214ac737902b1daa005c2bf949b0f21020604082c3003e005429581d882af005c7378ff6810300540408633003e028c0d1880d0fae088c3dd80838b5e14ac00b8e6f03b228847fb8fb716823782040c2550346005440687d7003e1aec051808307aa0a841f1829f06423d3431285b91016055c38680810e0a0d9c12d41579cf219da041c5970346005440680a30fae088c33a801f0746020c2c385850cb201ac1eb83e502ae056c190862505e20874134870d0e423eb42dc86f91e9a35c4a7a846a84d30d9c6fa87f3205508762c3821d04d244cc19c42698662043a10ec33d042a44c2041c1a3002a203400f821d0f261e5c73786d329121a140c48082843b0054051880d03461f5c111821d05c2522c00b421d802a028c40681a3003e4de417687831b7a087433f91391fed088e047857f0eda1e4c3c6829f0e0a0bb20d1c015003e53440d1405b86ba016a0fcc0f51949068e2f780a3003e00540d186730ce207e430886210c3e42bc16185250cba18d433b86750c9e370432882b905ba07643c987970be6004416382cb0dc61a4c5b889ab135234a460386c719d613243128e9d0b7e535407641f9802a068c33886730c6a17bc00f86330c8e193c6e086510b1636f40fc862705ba084e3c982cb127907e66de82b90146007c33a82c30cba07642f9801116e2201c4d494a7058e0a5a0f1c06900ca18b20ecc6f9144104a640c87971c0219ec09441ab8c26185c03540a38146068e4c4801e82534f9c23d40c39622254205dc8190b0e1c3c6fc8797082e2d2a051c015003e02ec21080a28177370400a40a385c6234a049c81903f101c637c89f8803f01c400f87c280f7191c341401f80e202ec00f86330b1601c41c18669002a19d433e800d0e8617ec03d82b901461c3404988190186280443681290356068c0ce89f90be607fc2138955145e30bc37784c90cb2161c3cb850305d24cfa0d5c6750cd2007c03883830c66) (ReplayFast.packedGroup 6 0x39e17886a90e1222a473d82da81c313245b140a78b6638842d840958f6a025204cc47901c1025605387bb012a2cc40aa80f714462aa456b8aeb074a020c08c898718860c2406082b919e2072404c91e3044e2c9c4fb85b10c36512407340958f76029c04181550b2e05f433b86250b720c8437d83fb0f7218e43f089ab118225f438694dd003a02520bec7bb014e055404189810f72088c1238ae1158606e413989ab10621e94372817c84e7537450e424782aa020c05387bb0f72088c13989810b2e091c4d589a91362230441888d9106e2f1c3d2834505e20fec1d28cf123d23f241848395035a04841538fc510ba229423c8f0520090d1656685f90dca29e403a8ace848f055404180a70f761ee41118247143a3b9c3db836a86771324221427393022a7c5498a1f037226ac41887a50dca214a123c981163a2b2c1aa89ab10621e943729449163d088e4c086350c722db467e8adf163a2b2c54e8167163e1b9434587a5130e236448b85db23d105f603a8ae2814f020c0538eff0571029e3dd815501061ee411186770cb218942dc83210df6029c19f801d069a1c3426a8b6101ea26242f984c90ad218c468a86e70d1606244d58cdd0675029e0aa862506420bc433b83a501061bec2cb809516c203d44c485690c6205f499b80c106122ec445e40958c7219dc19083fb0c4a0e9450e8669012a26ac4d489b1261634dc24e8837014e09cc7ad82468447020c1118330847b432c3a542238b2e055404187bb0f720c4c4c0823d04460d1454b8ac5216234544d584d5106216dc9e387a4868b055404187bb0f72260411e85cb04450c4e4c0823d0446360c7b88a1d135626a44d888c11a6e20c446c883706621e9451485cb020a2a5c5798aaf044e02641d291e91f920c247e28e2b10ca0b5a11ec9810c72277c67e8adf163a2b2c54e816703820e943d28987130a264446c8bd7106e0e5c7e4844b0242176c335854f1ced088e56f8acb038211b20eec90308e9070658e86f115e1059e0ee8ade82632b7c6448ab4812b19dc1c58669287222f2041c0950106188436b909f0445020e31085af0f762d84a6884930986020c29840958f6a18840aa8095101a1eec09885870d1206840cd85310b5e0f9c6df829b054212b47b392af0f26034c53781c0812b18843db823d0cd20ae433a85af0a62059c04a423d82aa1eec6c1801d0c4216c40608531074608f45548afd171e1b8c3789437166108f631085b101ba14c43dd815507ce0a6c18983a301823dc43db8d83003a0d1427987071e9a034c37181c1171e07d411e8a90868b05543dd86210b6214c46f085af003a13041a28493153e2a4454b8a930b7e1bc407287a516ea3aba1a2c7bb02aa360c406801d0182037429883a31b7e2e3c18486e3117a1e3c5eb923a82ab05541a883e483bb2c9c1fd8aca82ab1edc3da8345055e0d1c3e580df14323d9c1bf8d471af6070c834861b125a07742d9849b095a0e4c95c8bc1219e0ddc1ce8b3102aa52045ba8118873b433c6db8bfd18c647421c9c7bb1ee10e461b591f116410e063ce85e4868b1ed483489ed125a186c31082af068e037c50c8345020a1eec1c087a51ee226145eb8bfd1dd50e065938adf163a2ad45418acb0daa27f21bbcb2715be3df45ed8ab486d718e494543698d5211921a3c34706a318a48344347868e0f9450c4347a2a20b721a2c3e314a10ce61a492148663278433b42dd868e2d4433b42c5834a235214ec6391b550a4e3da8b3e84e70efc065426b867e013c00e425b863a24da049c613035643b4174817908fd020646c8f050bfe164c2eb82db09ea01e6135839c803b2144040801d0f7a028a00ec2dd104e2144175809301020cfc51f82930f6e197418685f306622204a7d83a3003a297412d91c90b0a15fc86c86990cb21b9c3458625064200644aa950111960fcc177867d06720d1446d88df11fa24443a2858b0c6609cc03c875d053909ce2c8835104e605843218017058a1ce42878cc32276178a139c27308ca309c1974351823e0daa1a2c625064200644aa9501119619f43b49149023e099414e87390eba038c232848110d209cc074832e8673164c090899a84b753ec44082eb28e61d9c3f98651083a02dc2e0916d22e22de4532878104b50076a7d8819034a0c34175871113ea02cc9a687a728e61fcc6e080b70b822d7400e84c2866302041498a3f0662024a19ac4110eba080c5db40b38e2202ca198c6fb0f6e197431287c50642156c34c430d85d61c1417083059e8a3dec74c899885fb139c36c42e18e0a0baca7d90950f4e39bc3f98c0285bf203c22b8453087e1f5c8d28dbc85bb209c42882eb01021894049833f0072017438e824f105238cc37d811d2546082c401880f147e197412680a2858f0064835424d8e721f14190855b0a46006495c89a928c216f20adc71d15ce35ec035819f02b506660cc824c857717ec34c4259a5460962157c7b700290a7e3de8014853b387c36486c70406211214bc6a91fd213d2149c08100290a266e08288851b18d4144d44d2549095619082118f8a00520e9c7c50641065e34c80148167327465680d303a5017602e808d032d02064138093068a02041d1833f10a20baca568a9d0166209c04083a3067e214417594ad0511020612a8289104e2144040874f212a024c1a288270e3a)) (q (ReplayFast.packedGroup 6 0xc8b4402b84ea2d041c340038036020c4f8801b0106471411f801b0106000c0fc85c7047e006c04189fd00562a0c0e08399156907067668075038107e64fe8b01058229fc0fc8399156108fe00d808313e2006c0018083243e006c4c28bd716e20c442e38b1f003626145eb8c89010608fc55a4311930a2f5c00d8b711912020c582823f15610b065818b0526fa1b946d58bdb06a60c4455841f9991226ac41885cb13fa2bb403a8a7e8007006c04187b90c72000c015898517ae1eec1c8402b963a2c7c3728adf13fa0b02001c7b90c72006c58e808316422b7c31a800300562ad40fc898517ae35cc3dd8aca83f327f40fc402b88020d243ef89ab106200aa001c639163a2b7c32186410eb20f7c2328905047e000c55a41f989aa2a0a001c6bb1602277c00189fd03f22a0a001c58b0d1a261c4c789170006128428a887f0b9212a213acd9901ea07d413a85c280571e943718c40805300ac013802920ce270a188c39914fd0b061bb8399150507e603a8e4080371edc00a87b700350766604883e82ab0bc41d2900719e101ce93e8acf15421d243ef82ad1f91006e039880d0106006c58681550b9207640fc8afc82ab006c0418b0d15d601cc59882c116721eec56b815515520c445478c790b36304a1c9cc4326ea245a160c01b01062c3403981d98b921b5c57e401b80e62034041801b03b20b0456d85c915b207e62c3870f03f10b06406801b0f7201cc0ec87bb01060f2c1c9858b0b920eac1e786e307aa0f4c1fd8d73135226c441b83d707c6161c0fcc4330f2e52e416081f9002d0f8e54b8a2b0d2639da1ebcaa115ea3f242c3934287a72b3c5208989079237045698a78879f0f3c4c6898517122f5c6b983d287ab26145eb895325150f4e5688acf1b6628bc1f981f512790f2e039801b03b21eec4068083158e2c149be83fb1a0226ac4d88831106e0f2453f8c8115321f1c7e487a505a21bac61f8aec87930d4c2d041d983b23d3200dc7bb0f72006c039808307260f241e583cda19e2e849fa43cb8b1636dc1e583cf130e0f345518e7715a10f3e3e387a4879b26345c48ef687972a845408acf27da1e921e4cb03160a4df437287c71b1234021c9c15500e50e2e3f590ce82ab03e41ae8b5680db1b946eb401b80e6020c3dd87b90dae01b498086d7063e05542c584d5020a47b44c3898511b22f5c00d8b2b159a2a7c9178d73074a0bc473b87330729006e621858b27e2006c346920f068905564eb8b0716062b1c54c8aed0d1a0fec3e386f10f4a05544c387570eb2310c46c8e7719e247a40e484fa80db01cc3dd83850e0a01b21a2c5c9152d01ce3db80730029099e3ab850480e71edc03941d197ae2dcc08f8def184653f4a6f9279064e119410086c50d861b045d68322823f2f5c5b994fd020740c43a4407381061eec7b880730f72047c5758b0d15822cfc56b8b390692162c17b81d10d2623ec3cf8a8f1fda040c45e88e104020c4434f8c8115520e94678817d168e0e54333826707da219a188c083161a20342e48afd0b0e1c746ad804909b2010c28684c509d22e1208fc0730f721eec7b8808306220e2c08f8ab115762ae42c586931b6626ac41888fd0f4a360c3768c8114ed047e0778311071601cc3dc87bb1ee2203433180830726360c1a287a50dc6047c2c585c90756338c6f789ab118223f435f86b11dfa2b3a1d5c74f086635e208fc9d7160e2b1c5828a9926fa46d41d28f3f19c626ac688811b023e0484100829710f50e4e188838b00e61ee43dd8c81068a1e943719361223d0d167b88987130a2f5c5b994fd1bde02bc97e431180e61eec7b8808306222adc5588abb15721b946eb8db3099226ac41887a505ba17246ad8aae86230c441a480ee862301cc6db87bb1ee2020c3dc8311164617243d2858b20da0d1456243119ee2261c4c28bd7236a37bc2c592f725f901ce3dd8f71101a020c3dc807315d62c345608b3f15ae162c1c9831116610e4e1a4868d02063fb407281f50b922bf438184e1186219449a94073901a020c03983118df235c4650944b04c627fc188407996da12ac15340738f72020c03980ef25760d2403c87a50dc60414650839280f30d2435d8987130a2f5c5b98def143a308ca7e80790f3640c43a4868d1f3901e603c858b122e0bdc520407991b22c1c563875905ee119448b8bad0bb601e21ced0a1153d0e4e52382628717007464082dc86ff142c58a84b921c10dae323898886a3012451c434fa17610ac634434d8e4226dc3864347936e399a199c6470b750a9e27093b91b822db2139c42b0f5e1dd42738332848f0d246e542298b922bd2111ca7d136e2aba106c663120d05ae106875e82ab340455889ab10621e941a9834f14fe1fac54c40838f6e020c00a409585e20eb411440838f6a0554041809502d62a5457587bb158601f41118a5915b1088e0b58083218d05ae04a8d7b0f76088c0b580830f723bfc04a81550106260412388bd130a1e9451486e31d8233c2123c15501060254123863917ae2742123c98119fa2b2c54d83a500fa1e94388898718863b04183413f85e604fa111c223012905ae0aa8083012a35f444286f9193a1eec51481b902d632b458d892d1bd9088e0aa808303dd05f608f933a82330e941788c4311b23c0c48b8cf1061247a41ca8593023606b427f88631a09) (ReplayFast.packedGroup 6 0x2a841ce930f15522a7c4e18aa701ea025c0538a95068e01ee3d28987131a26143a38c0717122f5c4e694fd18fa224a017c02f053e00bc31986250b72512411d801d00f605cc00a407b8b72512411d866905de196438681cd046201ec3cc859d1e5a3c9a03dc07b0b7108c600186690572197433e823080f7000ca24865905de1c340e682510cba20640d282570bde17ec03d425780061a3c348865d05de1d1c0e68745162e0d0a128c8bb1e4d08ee00186590cba19f426a80f50e1a280c04b86f51d8a17ec475867684631e5444486768187000c7fe402f8006030c54c8b03161600bca248aed0de2049e3d289870e76006458387c5158d030e0018127018600bc2e4944902e62bec57989d314fa071e37981cd0476261c61d8c07188653bc3a3822b0e8a536c14c84a70db905ce3b1870527563644144417188c605cc53b412780061724a249108805f1f1c00e802f003d030e2e49449152d02ee3238b6c814b000c3d5402f90320bac1b083d71381008e95b8003804600bc05287b7002a00bc011800301761eec5208003004600bc12b80bb0186071c91980c3005e000c01180bb024e1edc3da8a2b02e2172457e8aaf0a2e2bd2093c12719aa35c20e3c023000606944a8402f8006008ca51802e82e32c345588517160900be001802311561edc00a87b9018600bc0e381710f6a2a3a0e3c02f0f6a2cc20b8c02f02e2071c14982ef0186007c16f8230838f030c0b8801f038e0a4a118c7b51619071e3dd81c682e301bc554402f8006008c40880c30fb200bc53f85c914fa161c0d291c304623764313907905d250a43be8dbd08f500be017817116562c0c12887bb159909460118517165208c47ba41718f76008c001802f034a0c7c6c18171160e2b442c5840b14562d6c48982310c6a1d3c6db8eaa82e30c7c6c1802300060694379801d018611043468171039a0b7c4eb8ac70a2e2c141188a0315da0944157889d11962eac75781f701ca2eb408688b3018231b4461894f0e7e1aac2788f56855f07343468c3b18861cfc3558db10616128c1d68a3b1a09094648b88fb119622f4757904b061508c600188112386161c3818fa682e31a3418f801d0fb22a6454981710b16102c7f685c903ea2a5c62b8cb4805f008c0618003034a00bc53b83631622470c7e6402f8046000c0d2802f156e2c0c1b18b1123863dd2017c7bb0046000c0d2802f15760d8c58891c3145500be01180c3038e007c01741c78046000c0d28811005e071c558836322c22c4412841c785be17246c182f1158a029e1b18038805f000c0d28a9115320d8c2e48b1123862a5a012c6e90dea00bc2f94023804a0e9c011409b838e08e2012c7b7002a008c0018257079d008e3db801504ae030c00180230f6e1eec05387b5013635ec0128171055e3baa0b8caa915462a4453a8a930a2e2a82012ca83156a2c845658025164d029e01187bb0f6e095c0618e41262207bc90f8a8b0f6a26d48b482311506009628b8b1e8047095c06181710f6a1eec05385cb206a008c59890b11599008e3dd8d830f6e1ed400e80c307ba2b045478a0f1d022b5c57e81cd0d1a51246a58b39113a232c4aa8945170e008c7cc8753081200921eed0b115a229e468e868d0de63bc2053c25702e21eec6c187b90f6e1ed400e80c3163a2a0c55a8a9d164e2c8456581cd0de6102c34685171a962c7c46589a928923abc62580e50b7e16f427284e70c6a18c405387e502c203042828c6d0b2634920b8c7b902e20f4ea248e4082e30f4c3da8257003a030c3e590cf07ba1c8c2e3931113ae2a645818a7f160a0bbc0dc93eb258a07fc0b88577131a00b429b88331072051c40443dd8186341c2e3827487a7095c00e80c3163a2a0c55a8a9d16020bbc5c082df8b160734379868d1a690abe8588a28846308c48b44257809e000a118d0b1151503fe79a880881870f4c06180ff055d026639f89910462026207fc00305d6203c1bc825701fe2d5c00180ff08721ee43dd87b5101e114c31882df0b7611fc63887d50b5d03fe001880f08ee11f442187d50b5e16c42a080ff0f2611a42df42af8006203c12b80c31c820aba12bc85704ad030e00181a506f2030a1ebc19d084611f21e9c00305d6203c3828a471942005c620818925a104561b7819f01b604521e7c0051c810f2e4da8e4087572d045f98d98874f000c1ee91888723102c0578b6e86ff1c2c59a404f86c6013a1bbc07515e50296052800286231bac57640e990ce11d40748ba285833c0c427891680071ed4001412f921215d208cd311069227c2041c7632149000e3db8002803706441d3844a8007006c041812f0006006c04187b9023239048b4921f073203d44da837f130209d42e38adf15063df458f83c90dda26346d58b890c6a38bc5254275960229fc9be8b050dda0a7208cc7b90006006c0418e4122d2487c4da82c113ae2b6c582919d156208fc13a85d90a2e10044d48a7f0232306454c42c18b8e162c56f8ab51efa2c7c2008bdb0fbe1a4c37689ab150623f460c82ef03dd09d68b48e41136a487c4eb8b0115b64df4582919d156208fc31c85d917b61bb420089ab135226c453f88c11a6e257441b8c1903de3334177919112d235241008593175a0ac4454851e847f2c0456d8d75156107e63768a7e838349d44c640038036020c097801b0106))) (q (q (ReplayFast.packedGroup 6 0x1c0455341b380064d1c54a8a911552270c55386bb0f4a261c4c28c0717ae2dcc3a38c890fbe003c31a88970b7a03948448329056e06cc103423b9782411473741c78006033417584410e0a01f45488aa9153e270c553800d0e8a26643b18571212a2a742978639038e1bc41bf8a96838f1e946058985131e2f5c49f8a150cde050c36740cd819a049e001802f154d040e2059051020503360018a9f14ea17e44c28bd70de601f455489c3154e1aec0668a95268e1d1c0e394fd006a308c1f58263054a2102066c003153e29d42fc86f300fa2a445548aa7003e00343a38745019a049c6054231a8f6172c1b84127800611044e18aa7024e0ecc0ecc7c51525049e36a86ce819b000c53a8a9113862a9c2cb87cd0c020b6c43080cd0daa1f14932407d80062a7c553807d0de6049c53a407d80062a9c03e81279e26003203ec07d024d071e00187a5130a2f5c54e85d5131e24fc553852f0c720a745fe873b181651ec0b584450ae501f60018aa7153e01f43d28985001a1cec34c8bd7152a2aa435d94fd006a14ac00b82a50f8a1d241fd8a9280fb44ac03e8127a06a000c6978aa6818f0b8c00b407d80062064553800d0ec629c47e640238b160b0200fc1c7003e0a7c00f863300461bec0bd801f00460ae4063801d00fa1892063c003003e008c06381270ced071e001801f0cee008c093c44d0029031e011801f0df618cc0bd801f053e000c00f8625004618cc06384410cba1bec2dc82b9024e17cc03e8669038e1c3438e82eb049e01244148379023a0964105824d0029071e3458747039a2f6203ec857139201f4190405d96120172093cf470029007e011801f1c8102964e48aca803f008c0528981003a049c00f8a98824f008c0528981003a3e1400fc857003d02960018023024e2a645818b0b014a000c5858b0113ae071c58286e50f4a261c4c68985180e00645c48bd716e61d1c7278a8b1b26224ca8285d51562272456d41c780062c2c7a388c8824f008c8e3800300463e1409385c713e22c941dc81c7164e03eca2485fb163e1b9460541c78006171c4ef8b2513e2071c541807507322c7c988868b05de038441541278006008c7c281270b8e2c9458f85a900061a2c37285c713be2c948b487a5038e261c4c689851506301c5c48bd716e6215c3a3822b139a4c44a818892824f000c0118f850b8e01d459289df038e2a0a017c6990019008e0118625005e0cfc00e834d006f20640d2916118d100be00180230b7200bc2f9868b0c66189432e867d006e19643f186e703b219dc09382ef0cd226dc07a80970e1a17ec47541d9800618cc2f9868b0c4a197440c80c703b21c34a7d88c507e60e8c1c988cb0462030418488bd11f61cec2c586990ce908c687a895901ca0ca433440c785e20bbc21d8320806f00bc01185b90be61a2c31980c7006e1ba43869463024f000c312865d0cee1dfc07083090a9622f42cc88fa81c316942ce945c806f000c0638587004600bc2dc85f30d1618cc312865d024e126c2cd85a70b46245c47d8955132e22f4675830b0cee07343868e0301c200da093c003018e00bc01185b90be61a2c31986250cba049c0ecc68b039a3ecc6b789490b3a23ea093c70d28c61dfc5a786990585031e011862505e2095203dc3c10c16031c2a54023805e008c03d8b0281d315fca29407b960a2a640ec807a814b16a4586407b80061b940938b0a8047000c01187bd0f56008c3de807b001a030a03dc0230f7a00340018587004603ec40087bd00de2cf403d864f0f823d943438ad502b20bc431682df0a8a2a340248bcc80f7000c11d806e804701ec7ba800300f62cbc598802f1652278c011858701d21b8c86780491ab6143426c84e923862b8405288cb17422adc3fc82298b3a20aa052c003165e006405282058f8a2b32074c003165e278c11887a5130e20c46038019159a03a455b890b15c220645ad81a50c8e37047ea83a3096503a60018b2f014e03d4570927f012d01ee017802301d24fd4061822900f61e940ecc7c7003a2e6c00f407b930e26344c2801917122f5c5b985c914822bf4603822b0e8e4fd461d8c830d1627344499505155e03d41a789c9012e007c03d8ad881d3008c017858701d2081437190cf0dca1bcc0248d5b17422ce44f381d90a1a136455c88c109d2470c57186a714e50816017802301d208c41028b390d1627dc3d289871876301c00c94ef0e8a1d1c1158ad70532158448b82ef05ea2b04253834f1fba1aaa102c231005e1e944c3898d130a20c461d8c0729de2e245eb8b7319061d1c11581c703b21a2c3a29339139a0c0414c87e71126225c2b09505040a245c6ed84c91ab652dc53d89c914ed07662c38a870e3a01246ad8ba10a1a136455c84e91216470c57140e980062d1459b80030d161b944f982310f4a261c4c68985187653bc5c48bd716e627340ec89170b16163c2b1864713122afca8280e883b3000c34589cd05e20bbc0ec8ad5157e272407a8ae929fa025a118c2310f8d08ee4b98231a8c6007a0ecc2ef03b2089c19d8d5a83b3000c34589f3151a48940ec40338b0e3d943448f611b81008e1a28003153e2aa4017839d15422a9c4e18231003a2a443d28335130e26144188c070e8a2f5c01186990bf6162c7ea8295006631f43bb82988067000c4e18aa7152a00cc41242318006) (ReplayFast.packedGroup 6 0x4fac4c38c3b16722a3c0e68fb3219e301c3a2801915ae1d1c641898d171220cc22088190f861e1416788b100663d5c2da8afd018e13bc2958a0c81ff02ac0aa817500524fac4c390cf0032007c07f81b3180e00646218c3b039a09840ecc7c5158503fe9f58987219e30ec641898517ae26345c4881903b21a2c4e6825128e603fc2da80c684a3301c3a38161033a194444986830f0a1842063c81928e61e343c7857f018d07669f589870032355a0bac15502ea07620bcc7a5130a2f5c3bb8299077a3e020bac0ab155200a498790cf15421e944c68b89130a2f5c4e6933914ea1d1c4c8883716e6270c0aa838328e22a440ba8a9517aa0fec1fc83eb108105d600f852b28e63f3407fc81901fd055600680aa829f1aa44594033806642bc30f82e901fe05e47dc947281ff161c46680328157000c0149225151a2a9c8678663003e165c9f58987131a261461d8c4317122f5c05580030e462cdc54692251f6614dc5538bfb000627cc0aa80fe8157000c59b8c3b1f6614dc3458b45139a02748eb8b3d1b561f7c69f873f02ea2d2444d80ab0fa500a601487bd0006053c3d5423385e22fb210ac0030429053e0a785a90051053e001802900de1ef49e9823328221c14128814e842b26149078c04829f000c592876b042a1bc40a78afa842b000c10a8c0480030004354421580061e944c88837130e310c4c28c1115d21ef459e873f2822089c4f980fb05e2483c1d28f05090e2afc10a87ee84a31dac937803517ea507c9ca4233800600a40378a8d024a30140aac3ad125104963e0800313e61ef459e93d30e7a1cfc18e886300de2a342fc8985003e165c56a82f1241e01f6682857680bb261c00c8250805b000c5748ad5245a0552014c003005a2d14014802e805b00a4017807d005200b402e82270f86015e0018ae913e62b5491682f1074a08cc6b98355184604947e483f908960ab445f88af05ae014c02b8d491f860a0a11dc401099d083e001825880bb00a4016805c8413000c74d405d80fa1f0c017800306fa2ba2016c003047600b4597870505d6083c104402d805200bc11d802d00060172016c1cb000644ac0168abe8477000c014823b04b300bc59742518f862b3211dc23b005200bc00181b9005201f450d922500061e944c38c4315aa27cc2208699167a1cf4128882084af000c128c2ef049b272455f423b803e00a40e3c6111032191c7cf40298052071c11d8b1d0b960dda11dc00304722cba107c00303962cba0e3c0030052071c5a287e90019071e0e38029003e165c1078239001a3c4c38087c5062508e60b9800c84632b644858aae841f071c01482eb0e0a072c104c701040f0c1400641cb8e0a00343b19094838f000c014801f038e072c59282070de2512457d420780061e944c28bd717fa0fcc9cf83671be9072e00182070de2072c57d420780062ba438282070c6a3102103c0030f4a26145eb8dab19121d3c8158abe83971c142c39451041e08ec15341c7800644ac55f802d00bb2c9402e8e9a805b000c17587051032518c84a879715f61d3c73786f1082a1e945188ad4805301f4014802c8297014c0e582d5149e0c3c22882f5032a238c065402d80062cbc006802d00062cbc0068a8504ee0812014c07d0052283c0a5417184c22baa0a5c003168a2a3c39d8b3f04ee03363e28ad6808b53f40a5402980fa007c2cb8045019a0034014802d9e8e0412014c7450e8e1aec3d28987130a26444188c3b180e310c48a801917ae20dc3c2802906020b3c14c88b710f221b401683b9051e33aca7e84030bea11d43208dab0aa605c40ca8c9882e3073469183070d3a1e742f3402d8e8e1d143d28987180e1e1418088b7112e26145b98bd7131a20cc6218a7b038e118c01640cd8006011403e801f0b2e27cc50d8a8d244a2ba43d2837d130e26144c783831876310c48a8bd7127e53f410380cd02e202ac0c881270c7208c2103c0550a6e14e429986ab20ce1e64348868f209a179443880a909e90336001873f28b102ae00187a5130a2f5ca7e8991106e261c48a8c43187627cc0668171076e2e6469183070d5602ac09d81410f3a0bcc1c0844b0bc212142018641131505c600194fd13e6202414c814b8db647fc47f40cd800627cc09380cc808b01f435d801f0b2e110410387a50296261c4c689851876310c4198bd716e600a4022800d003205c40d9802d8e8e1e944c38c070f0a1d1418088b705b20b6c44b82cf0e7626145b98bd7131a20cc62181cd038e08e4016950503ee1f3423a86a90c821b32022c0030f4a261c61d8c43005226145b98bd708821aec9128abf05de541402281b9164a208431c873d0a6e14e448086cc808b000c55f87a5130e310c636802d028e0a544c28bd716e654142318a8d131a20cc22086bb008a1cf459e87490f8a48e2103c00314361c04082414b863e110403e86bb003e165c3d28987131a261461d8c07188620cc5eb802902961e1400687470e8a00641808897116e06cc0e3c1cd05560b6411c8001041106ce3e28a788297000c0a581b913922b520a5cfcd0293206438191c30b0e35a2022c003188630ec2cb880906020b6c34688b70d563d5c24d804502922bec503813f10420abc47d41498e064092093c14902960c3a066c25b0c1d01f609380cd044e01f454f81c70366000c54f86f1152e)) (q (ReplayFast.packedGroup 6 0x11d442f846516e6263c4c3859700b21e74682857700fa10043ef841f244101f60018175157d016600182cf122e0bbc17a813f157e127c5b08533099221fa016c003245a36cc016404b80961b943d289871886301c72783c115be302c11e81cd024d012e37287a50e8e26145eb898d171220c4630804b15be1014416404b8dca1e944c38747130a2f5c4c68b8918c2006431f85d516e20764572400180960004074805900f903367258203103d01f600186e50f4a03344c340598dca1e944c380190d1630ec60387470052320c4c28bd7131a2e2448a8033003e165c3a289cd025e393c63082db00b218fc7248861121a1f845b883f302da055403e8d2f15a22aac0b88a7880fb1e7403e417186c2269c24085190d3217d42f1415580661b943d28029130e30ec641868b180e1d1c00c898517ae26345c4812f1c9e318431f8e490882245c0b887e107e61f0c0aa41718bea1a920aacee11b0504be37287a5130e006439d9249159503ae30386390b22178c33785190b9604ba074c033153a000437280290f4a261c61d8c83180e012c0748cd31a5e2a4a074ca9d15521b943d28747130a2f5c4c68b8918c218fc81c8dab15261f1498f4001809600cc014801f167200044c387a527d60de437193f505d63144411819901d6327c0dd82688003007c2cb802900662a84603874713ce2c7c3a28e4f01d2310c16d800100321f0c56740e9803e00a40198aa1163e03a437190cf02234fd407fc2eb10ae0de4414882300920474105811081d3279c3d28987130a301c00c87451c9e1d1c56782cf12da1f0c5eb86390e7617d411b86cc8097000c22080330052007c2cb8aa7166e2d14372868b0f4a261c4c68985188625745c48bd716e6273404e80e902e21e74865804b070603fc0aa8abf20a20c941ef807f0b2a2434456826d049a1c8c37287a5130a2f5c345898d1712273404e8b730f3a41441ef896b064a239c43189871886432c3a58055078a3414184424d80062d1459e91d704f6122c67b41558006055459b40ff80061b943d28987131a2e244c28bd7013a1a2c4e68b251bfa03fc724824c8097000c59b86e50f4a261c62181710f3a432c4c68b89130a2f5c04e868b139a2dcc46c8b2515aa40e4192807f10e622b412b8abf24722eac7578db317fa0804025425780062cdc37287a5130a2f5c345898d1712273404e8b2520720c944c38171044e25742cb831f00161c8c07f859502eb3bb422140ff8b2203fa005c003166e2734232889507be243459e91d71bfa002c517417180062cdc37287a5130e1a2c73b891715aa0bbc55f815586c241d40fa916b0f8a475a074c00300522cdc37280330f4a261c6218c3b154e27cc22092250372469c9ee853704ae2082055c00305e23012019c0330f7a003400180ab0066200400f802900de19e43728ae901d2193c5fa87c10b76039456a84c905e20e940aa88cb12aa343462d8abf03ea24e20aacc43061203042d885b32202187c24982e7187e1302074c00315d21ef459e89f30d161b9403780fb151a03a43ce85910c9e1f042dd8ad509923c7c4be83a512aa22f439e873f18ba235c7e387090e520e6a074c68b0dca01bc10a91ec815700cc3de800d0066200405581a529f6193c07486868157000c019802900de4894055898727d502ae0018a8d0f7a2cf422086790d16310c39f873d27d6000c59e89f301f6261410a879d060e20841d68fc7050d00ce00180ab006600a40aa81710dca1e944c38c3b190605d4128caa9019b0064066918082eb1b943d28987044e05d411e8a9500321f0c561423d8dca1e944c28bd7131a2e2404e87450e8e264441b823d13aa10141f5878908b908f6372868b139a0274630807f077a22dc5e78c0a82eb1b943d2898517ae26345c4809d0e8a1d1c0ee817915861cec3e28ae482e300a40aa80ab167205c457188f315420ee44d483f9001a1c8c3e2807282e300a455080190e76305c567415582e21a6411e8aa913ee055434581710e4600cc17588190156007c12888cb173623140d282c529f605d45608d8307460fcc56b9221064e039410090f516ba03040358309050222f446b88fb0e8a039e2c880e684a300640ba8ad6847b05543728171006602ac014801f0f4a261c61d8c830d321b9434587a5130e301c3a3898517ae26345c489cd047a1e144498643085e1f8211ec1dd02ea2a4a0eec6e50f4a26145eb898d171206cc1d98f8083671d1c372868b139a1d14449853b203d05560198155130e02ac0148aa10066007c00c8acf02eb206446282c521b105c600680aa82ab00a43d2946327e903fe0018c4318761a2c37289f307be11944b5813f122e432c35481c9110502ae0018029166e1b945a28aa7006602ac07f86e50f4a26145eb898d1712261c34c800315d21c8c34586e5139a027446c8c43154e53f403f88ad0f8a00b207fc003166e1b945a280ab0006518c57d869900061c8c59b868b0dca1e944c28bd7131a2e244e6809d16e6261c6218c3b01fe1aac503853702aa000c4f983df08ca25ac09f823c81ff000c3918915166e1a2c4f981c902aa0c9423280ff10e61aa402a8539122e39dc299854882ab000ca8289b7157d03fe0e781dc8157000c5a287a5131a2e248eb92e904f500ce0ba8155015600a4867801f27d6261c61d8c07188603fc54781cd02e2) (ReplayFast.packedGroup 6 0x20c45eb94df0f86227c92441cd803e06e40598149000207343d280e70dc62d520e6c7c51af61f0c4c28bd70c72264c3ee414980522f5456189cb159e2b2c53c86ed0792302c4c689850c0e17d45c48bd729be23dca7240b3800202cc5938d7b1dd502ce00f81b9088200040598d7b0f8a052458f8a9b16422a0c3d2898d130a2e245eb8488829300046bd80e7000211040598d7b0f8a26145eb898d171229542e58a0909122bd2073c7a50b9628243768af4816735ec514401f8166049400081491306000405981250292007c067c20900fd007e00080b3024a05240e680e71452007c0a484bd096a1c44656925505ce01ac09680ce839b00040598125029207263888b6126d605420a4c71109761a84a13836517be01ac5e68253240902ce0008149097a0de458d819f0165052600f800081cf00644c387a51536172c57e8af50043081c557401f8e221aba003cfd90d4203042f7854a8003000400387bd01e1001e073800700020ae431285b901d219f400f86770efe072200fc021000216e4074801f03961c340a486f50cb1039e0108001000e16e42f986e70cb21ba400a862505721c340e980e90cfa0ebc07394630ced072612a80e785e200641fd88f313521f8482b87df109a0fe445f82ad039a073c4a340078002005400082b90042000431285b901d219f434c80e702e61c340e981cd0032381c01e889d135218043f087df1846001c3218f6908e9039e00080e90b721a643a287470e4618942f9868b03c61f1431280e90cfa0c843b082f11c0e26744cb81c911fa235c07341e38b7217cc07487450e8e19f4300800703a61a2c00c89551352273404e853b203e11d2010c001053e000431281e3135200820f1c0e90032096419087c50ce9008600086fb004219dc15c862504aa03fe2ea80e90cfa0bc400c8d7307f60d544658559071e1c6c1df8504804b1cec33a4021800216e400f802101fe17cc2dc80e9002a3d1c01281e30e1903fe37186bb0dce1ba432c80ff0e19081e00c88cb058e1b045d5411781d200644d487e1022e0fcc00986688043000400a87c5000216e401085f31e8e000407483210b7200842f981b903c70bac38282068007000c0f14177800605da141c0030cc109ee00185ce84ef000c316426d800624d2134c00308990986001843c84b7000c5f742598006206a12bc0031921094600194d2849b000c9cf4237800642d210bc003100d083e0018216840b000c665420380061bf20ecc00320c5075e00193d2835f000c8c9419980064f0a0c9c00327910646001932c82eb000c3d041718006475a0b6c003161d055600181d6829f000c3b2414d800648e209fc003245904ee00191b68273000c50d412f800627ca093c00316790496001865e8237000c55f40e980061972065c00315d1027e0018aa68133000c585409580062cda03fc003164901f60018b4480bb000c57d405980060fa2029c003165d00ce0018a8c8053000c56a4021802a0ae437d87230f8a000c34586250cba19f4190801912aa26a44e6809d207201fc23a88ad075e0bc43a380071c9e181c4cb854b18ca235c09d8a42800f1d1c64240018006000459785a900060004597800d003e00040108ae1000e198c59880291652165c019898713521e94a6f8aa50d321ddc49185cc8067000c0008b2f00662a7a010c00300022cbc0068007005200045948021000600045978a9f0f4a261c019c019040900868679463278d001e0018001165e2cc40148b29153e2c740038ae121d200cc2fa8ceb1816301c8678021278d00ce000820e8043000c5708b1d165e26a4a6e8ab724e64b02003c001163a00a4594801f000e1b8c86780ff278d001e001844100022cbc598802916522a7c4f187a5130e26144c78c0717ae24fc7278d93000e0a7431c85f513d237f43ae892b0a6a064c33740078006000459787a500ba2a7a000c029000219e400180010f7a1a2c372806f01f600cc01487a5130e26344c88c3b18862e2441b8c83001a2c9459e82150e7e1e740038ae900420edc0c88975060e11440e681c9029e0b5a010c00301f61b943d2868b0f7a08544c38b3d0e7e310c6028cf1039204e2003c003003e00cc00080fb00de1b943de87a5130e00345928c4310621f0456a8007026e17dc1d680950236053406085b30b6215142e740078006000407d806f0dca1ef43d28987005230ec641800d0d1608543e08ad5100616442c9879d167a26345c4812501322afc212809f0a4251fc0d74001800600cc0148001000e2cdc58f8aa116722b8c1dc8021219e4fd402989a929ba2ae494d8da71911014e0018b37180e00646758acf009717d43e1402180062cdc57183b9163e302c2638c21150e16dc55c4007800600040198029003e1b943d289871876320c00382511689001e00186e50f4a26145eb898d1712001c5538a9d152a1d1c2ea88c718c1001e001804b164a2ba400386e50f4a26145eb898d1712027434589cd0baa0f844578475123211944c88837130e310c61d805300aa0edc0c88c99039a3ecc183874b027e120c52540078dca1e944c28bd7131a2e2404e868b139a175423a885f130e310c2cb80072196368c1da40078dca1e944c28bd7131a2e2404e868b139a175423a885f130e310c2cb8059000e032c01040598dca1e944c28bd7131a2e2404e868b139a)))) (q (q (q (ReplayFast.packedGroup 6 0x161c04a80cb027e02641d2858b037a3f2422582d1031a1a0431a8ead024e51cc12f41bd91ea23c441888fd17ae1e9435e8d728377007c01e800102ce06e41788d7b17aa00644c389a90f4a06ec31a83550fba2b8c56d86bd169d06ee38785870d02068416481df1bf201aa0dcc0011af600a456789cb158e2b0c5ea85fb0b16302c42386ed15562e8453c41678b0e206433f8dc105c606f2087c63529b100f600f803d00021be404bd44b1b2a025a025c9eb039a2aea01ec7c30096007c000803d16722c3403e82b915522b5c00c88cb130e172457e85870e1e043c57583c9151e191c4c480490f922b042c0806b1b96079417381f504b9043e58682b90b92029457e403d8096007c331803d0c4a17cc3198321021e035e0748019135223cc1d782f10cee01ec1fd8d7307f2112c611875d1829015ea3180fe807b012c00f803d00ae035c0b3918c833f0fac4de8985132218240c1cbd7106e1cd46d9892a82cf007c025803d00ae035c5ea86470cc61a645208019130e26a43d2928b1312059a02bc647013e015c113898902b5035e00f8587007a191c5ea80d715422a5454983fb0d32426c55190091a2205262f794d881af00f45ea801f0c8e012c331869901ae067c3d281750032060c47989a916662a1c571927d05a605220cfc987131a261407f8c071886047400c8b8917ae08ac5e38acf14f22b44a6f86ed11ed035e00f80d70001059e00c89a911960bc47b881671572308c81895050fa5035e32380d68307081c376888682eb2b0c56783c914f1059e00c89a911e6081ca338aad02930fe448340d78b0e37e43e48b1a807b012c00f8001014a4634000801f014a012c05e8001003e029434c88190882191c02580d7140603fc3d286e3148226240d282f100320ebc34188cb135217bc0d5854b05d2030408680e5248600f483e878e81ff261c4c6898500322e245eb8acf14f2122456840d785d60004388801f10323824a6382cd29f502f60618098814b20643238f65037a0ba40d5404b803e012c05282b90f8603a433b86250cfa184419082f107f63b641c740a58f86029205cc6ed0dd629f2059c0bd221d0296025801f0c2200042d88647018226246c18f71014a02f40598aa114ea481c54840b3829e2f546c18b8f0dc6077c6c740a58c2213cc32380b90b61012e0e3801f8096029400080d7003d029602586fb057203fc31c80e90bea000400f86f9110a35f4052877f024a083c3a78182814b0ae405286fb0c4a03a489586690ab602ca052c0a5014503fe02586fb057218940a4867701fe092a0a4c04b021f1a64051404b8002007c35d869f0096052454e807f13be2c9c56f810f02ce2c0493f899d1346390446088371dce08ec55a4167821e052403f8a9d00962b7c1dc8b2713be007c0008d7d15e2059c54180a50dee3c045908c0b130a0b4c3008bd711fe28020b3c001003e043c0ba804b02922b7c59389df00fe2a7400f86bb00021a7c565816700320a3c47989a911821f8411d86351e15052600f80010796007c0008d7d1dd6000400f8d7d029208220c1ca6928250526000801f1afa2214087804b024a1be4650858906b617d431c86f9029205d637c8885163632843e28a470a4a005c52481f082932f546468d650e9e3152087c01f07a6000400f8d7d021e06e43e18a28821f007c00086f9148e0e1c620408f88c6541436d861507c1012e00f80010796000400f804b0372023a052c49712ee3d32047cd7d110a1be45148ca121b249742148d950f8616f43188183045a0e82025c001003e0f2c000801f0df2221458d925d06f2067c06e8d95021d007e00f804b0372023c0598148811f007c8b4808f009606e400f80010d3e02940ba8b1f153a01fc5658adf15060ee43768c0b0bf61f0a0bac0010d3e007c025808f0b8e02920adc24d02e9029654c809913ae2c045828adb14fe0ee41e486ed130a26446058bd7106e181c30286650cda2dc44dc892a811f007c8b4804b0372007c0ad81bb163e2a7454186ed0f4a26344c2883317122f5c5b98b1f15061bb403f84410b92029455a90b709a6541450b8555011d06ee00f804b0372171c0adca99160a2b1c53f86ed0f4a26344c2883317ae2dcc5808d9314fe1bb404c84410b9627245588ef909a6541450b808f87c21fb441d404b803e012c04781498cee09a400a408f80020bac31986fb0e22171432c83791052327c024885703760894047815b09722f32025c01f22d2007c0258149163e2a7456f89df00fe2c041cc8ab5039b08a44234149803e012c2e389f107322a6404c89d7160a0ee45588401106a308422386c11815047604c8019158d012e025801f06f6171c000838305d61c4472080a506f20474127808f04da160c0ad404b80962c7c54e807f159600644c387a51536081c42b8ab48097000400f81ef1516012c08bc5c70131012e2e38019160a261c3d282071c82215c558401f8002007c074862505721bec02581b90642045c3bf80e90f861f1431c85f50869045e00f80010c4a012c0dc80b381660c82025c6fb0572012c33b825501ff03a400c89a901fd012e15c804b01671f14051404b8df60c840518711193a045c31c8698803f007c0598149167201f45938aa915d62a3c8f183b90dda012c6054149803e06e40598149039a2c7c54e807f13be2b7c54183c9130a) (ReplayFast.packedGroup 6 0xb401e801f000235ec04c858b037a1944224844b033603cc0c986ed006626240248437021a36d40c5402180b200c401e801f00021a7c5ea802113862a8454a83fb00ca2a5c375817c80cb0fec00085870e1e35ec54c85fb1faa40244d1874f106e333c224402180b200c40168161007a007c000869f00ca14ac00c88f31ee200844f38ae315720a3c460823a804300644c380210f4901965ea8663000213ac6bd8065003226a447982f117aa2c14571927d00e617ec5a78d730e6607ea032c01913520bc4a338f07064a249c2e685fb1faa152c4ce89a1004e038a02cc031005a00f400f80291526272c561805903521e94418852b1ee20a3a02cc1b9152500c6016808d003e000440c803116722aa402b8afd0b922c34162865101e614ac6c785c1158201942618c7116362d6406a8a8e806300b400f80311526016454c805706890166550819d103200046bd8a970dd61e944c286510a562dcc46a86831522188ca388b1b14e900c6016801f007a00040188059014e026402b80c2814f03fc02bc19d1032015a02cc19d1032165c6bd8059012a194446a86830c4642bc1748b1b014e0e8c66040a79406047401940598032261c3d286e3075e35ec178819d1032194434185ef0a9603040ae4031833a20640188a4100af161c5da403180522b3c0ce8819000235ec0d487a50ca2261c3418c070bde42bc05387ce805b00f400f8663005a03a433e8625057217cc19082f100320ebc47989a90062016433b80d707f60d54a7e8d730c660e3c426913508920a4406081c302820b4445f829922020a8c2ff826503f500c6000801f0c4a015c074801911960bc42f982b9021e1c44018410f8e1a280c75d8ec50cd1015e2f982b90cc61c3c6bd863301ae00c60638014805b00f400f80010062015c087807d005a027a08ec2f1025e3b1408d94711196310c46c8f031b620c246f881c5024211c47e2402d812a017437580290f4a261c4c28c4311b22f5ca338f07023a032c01694fd114d047604a805d0dd61e944c381290b920472094c09500ba1bac3d2898516e626345c48029215e06ec1d181290e22280c01994711d8a046a094c2e91032031c094827f02a906ee04a805d0dd61e944c28bd7130e23641788b8f01820574388803316921f7c3f083950e9e05c431a8265012216ea087c057006217bc00f8001021e270c5548aa115262a5c37587a5137a060c4c28a9515462dcc40c94730b9227d454c8a75215e51c44a08a910ce22622087c057006217bc0878b3915ae2bf41d786eb1815043e02b80310bde007c000810f17aa302c37181a91d82381a0d4cacf0dd62b12087c5ef021e0bc41d7854b18160304371815d16f62564010c6eb0041057640c90af0b660ba43cb8e010ce2455a087c5ef159e2b1452086eb215e302c053c2e9074620640d290f7295a11ec53c836307e6360c2b24057800200c42f7805700fa2aa40878ad680af007c0008d7b0e1e00c401e8057025e027c04a802901320bc42c580a7019604fc1d281bd089611240c682d103261bb40198d5b0092137426c8581002e09dc0ae83510416076c12e41938b160bc43d28b8f130e26140628e771e062f5c34b84fd0cd5029e6bd80990b160bc404a870f018e05c40938473130e26a43d28b6f0dda029a02bc01f000235ec01885ef007a015c5508a931532162c0c98bd5152a31cc6059009133a1bb435e88fd14ea2e846c1419380022a4c4e1870f0bde031c55181830dda518c53a41838f4a302c4c6898507662e245eb946711ed015e0008057021f3b7470340e3803226a4a338465124a21a41d782f10cce17344258b4f0d2e0a5a053c0a700720de453b4057800206e4567870f018e015c3d286ed28c629e202bc44100ad00c6087803d00021a7c071803113862aa404f8aa115262a5c54a86eb07f605f63d289bd130a26441f585ff030500c60878031167201f456b8afd00321bac7b1403181c6043c01e8031025e02540658029027e017417886eb0f4a261c4c288d917ae064c0be8f0728ce0d542ed812105821192018c0e3021e007c0188a4101ff2dec00c89870f4a1bac3768207044500c65ea803d000216c406082131b063dc4184854b117a2fac5eb88d7143a174c2e891a30f3e2b3c4e58ac300622aaa071c10f007a007c000881901fe2aa45508a93152e1bac3d2898517ae44142d885af09e632dc63884bd01c606ec10991e081ff007c40c810f007a000407f8b3900fa27dc56b80f715fa00641d786eb119625542e48b0d09e632dc0a882c50b62130c0718017158202cc88780c103760a9454781a9167e2e1c3498b47100a10241b440ff821e00f400f800101fe00a402e81c7039b172404c41c7903216c42d784f3196e31c425e80e30376049c279809502a202cc08d8517006503fe00f8819021e00f407f8a410032261c4d481a50f4a1a0c3718635018e1f746bc85c926f903fe40c80010b5e13cc65b84bd002e038c07f41bba8e61ce413c924481ff206422081a51b1e02cc887868903be09c43c086e30e7203fc3d2410f803e00046bd8587007a059c0dd8aa9013e2a4c54c8a9517aa17ec1fd8e0d021e24ea0ddc001003e059c6bd803d03762ce403e8ad701ee2c345758bd5003217ec5a789bd11961afc3768375151e2e8456041bb8002007c0b3803d037206ec1788d7b0e1e)) (q (ReplayFast.packedGroup 6 0x1aa46828341091e29ea031c5111559001e0008007007b01fc08b8d7b0411001e0138017003e01bc000803d15722c7c57182ef0772172c2e38af5000e2c1201ec027002e007c03787bd007a487c34980630f82007a031d31105de03ec5ea806315162d3c46588f324b22b6c5808f5b0bea0fc42a5403d80021c441138027003e005c03787bd0b2e35ec35784bd163604dc06e85b10bde2954349835f0f822f54031928f1816152c63288cb11e606a43758d0515b22abc4318e2507fa22d414582d6804f007c00b806f0f7a03ec00087c101ea01cc01e80cb024e02540148033074a1a4c17886ed079208545c7858b018202647ec8026807b01cc00f87c100de03ec0008063130e05d43d286e3007a2c7c9468b5501cd00f637180b90dda2a0c5aa803c80e70004a6e81c8804f39840a84017803e1ef400a801f12fe005c027801f00021954013804b8132171c03f4027803e1ef403787c1002e487c02787d9199203ec000802715164a3401e8ab5003225544658693007a2a0c85b86ed06562efc365403d875e17d42e381f91815009e40187110469005e00f87bd002a009c0008d7b002e033a013c97f003d005e000801f1006009c37c8ca1272651fca8f8016804f000400f806f10061f046bd8a290032261c13e92bf01721e92010cbbf0655007e0008021004e007a018c6f9043a1e42013c6f91942009c0458262804f1be46508017273639bc12f8c4080430084108801f0a4e009a016c0fd085a0cda013c02d004200f40008027167201f45548aeb077200c457e86eb0f4a302c4c385ef0bf6310c58682130b620304101403180fa2aa457583b9007a007c0008d7b161a17ec93f8c0b133a1bb44608a8f0f8a2e8459f8ac104061a4c17780e0804f0084013803115422a5c37587a5131a2e2455087c5263e4bac5514031804e00b401e80010062012c4f3809515c62bd454383b91e021bdc60588310bde17ec1478b0504264a6a025c031004e00b4010803d003e0004025805d02b601ec0e6404b8cc601cc02585fb25fe0ee460585c9144901ce6c7828100f61f1404683b900e61bac3d28c0b130e26142ff8c4317ae104ca6f8178811b2b6453d8aad15ca1bac0e08f0080f7363c5b0898901ea084c3e2856b1b8219c433990868063009c00f8031000201645bd4031804e00b4010803d003e000401880cb00ba1bac3d28987130a26446218bd7106e537ca7e877710ee22bc06582270cc60d3c02c824d0236026422e82ef1cd20652039c9d3155e10041dc8231106220f441a87a50bde1b044ab403180020d3c02c80310b1617244e98ad9108e2aba018caed00621bac7df40598166187c3118b1a804f00b40108383007a00046bd80271386027c5508a95153217ec2c5805914ea1bb41e48c0b130e26141dd83bd123a24545eb94df1e0e53f4032c17908ea14dc299886f1ed90166013802d154200843e2931f15461a4c01e801f000235ec54c858b013e17ec54a89c30b0e2e846ad816f15224d1c264849b19ea4c9c4ab814513560bec17c83bb103a13d41588490804f007c0008d7b0e1e00b4010803d004e01644f38095160a2b8c54385fb10922ae407a8ca5002e10ac19e898905960af412f40598002007c01e802d004e008402c803302b61bb407a8ca5002e10ac19e898903ea18d43e281ae80b3000400f803d005a009c6bd80210cc6012c2c580590f4a1bb453d89bf24fe211c4cb8a7717ae262431a87c50a3501662fd8383130e26344c28c0717122f5c6758a7b09121c62025cadb13ae29fc1dc86ed0792302c4c38985132217fc6218bd7106e537ca7e814b02f1009e6bd870f0b0e13ac33182271742356c26484dd002e0a9444880271666279c04a8b0515c64a6c55c85fb07720a3c177882b1276255c69b80c502ca099a013c0270132093408d81270b1636cc17784ec804f01642fd804b004e271c9c089ce8097162c032927f0096211c4ce89970d2634a447e8bd7185e0bcc78394fd16d501962c58ae5155a1a4c177807b11fa1e7c4d588d1011e280202ccadb13ae2ac42e68847106a248c2c98591040211e2018cadb13ae242c558402d804200f400f802d083a00c4328819d103203cc8b68683031616140a98276806319440ce881911aa1a0c9718fb8805b00b4010801f0002016402e803103990166010801f1032069425282e3096647541d18cdf19fe1b8c2464031834600c485782e910320694a5684b308f6005c6e091ba8063068c40c8cb70b62005c21482e3021100b600f800100421c3c40c8167007200b486c8467240900b640c8b5b034a12cc6e04021807a007c016802101d219f431282b90be60c841788019075e232c47989a9006219dc6b983fb109a1d7422482910eee22bc16b852b0f5900c601083210c4a00b401e801f0002015c0ce881901d2006446582f10be60ae4328803122da03cc08786830b0a0bac5ae8276806319440ce88190be60ae429588d50d0619a43118ebb16361c32010c02d007a007c000803100422ce403e8aa915ae03dc5758bd50032261c3d283c90dd62a3c57e8d7b161a17ec0cd80f30092298c2a54021806200b40b0803d00b20084097809f012a032c09f82f100ca017437587a5130e261462188d91e062f5c67882330332519c78381ad0242262a032c021013e016401880cb074a0bc409f8095025e) (ReplayFast.packedGroup 6 0x11d442e896505fe13f43a584a100aa14e4477402f8002004c0058077005e2ca45988ae1159a278c9178b030716029e0cf87a4805f01dc005802f16722c3456b8aeb0dca26f415d800c805f01dc009800b005e279c5678ae324fa2c141e6809d87521e944de898513220fac3048bd7106e1d1c1aa8d7307f22d34224402f8dca1e944c38c3b190600bc04e409f937a4bfa04ec0770dca1e944c68b89130a2f5c99c898718761d1c641874500262b0c0bc836a81370bac015c00116be20641ac83d70056003203bc003002501be000852b11da0cca017c1dd005d00aea3987928027002c025800b0026433c9f589871876301c641806f00ee026c04e8001131a2e2454581dd005501be00591c5001645a400990cf27d6261c61d8c83130a26345c4800b15164a343a38bd700de001c0ee86991ef9004e00580130731027656b8251137a2baa04dd17b23f101de58f930521d5004e009885727e9004e0059169001647140058a8b0f4a261c61d8c83251a1e944c38747130a2f5c4c68b891e4607740038387160216ec00992bc801702740058095005201f4019806302360534940400b813a433c3d28987131a261461d883317122dcc64180a700162ce4a408ac115ae2cc45478a0d08820bdc34581ff0e8e2e1c066832b1a7e245c2048557091602c43f68465013613d2005c0a7013a433c3d289871876320c4c28b7317ae2364603800b143a00bc04f803100ee2ae487583a90ba637c2005c0590015029e04e8062813f433c4c38c3b190626145eb898d17122b3c5668ac30e8a4ce43a38178813b00040f9800a80ef273c57181dd15c1016663f8000806300640ee8ab7227e102c057400b803a002c047807727d6433c4c3898d130a263c4188c3b180e24545c48bd7127e320c04e8031159e2aac56b8a7915962b3478387451b3e1d1c7248bd31aea17d431c8893028604f402c409da19e4fac4c38c3b190626145b9898d1712301c04e809f16722b045938b65151e283434582f70e8a334c3a38d3f170e0b3c2ab8406813f433c9f589871876320c4c28b7317ae26345c4809f16522a14a388ab6813f301c3a3809f163e2ae401d874519a640e417b90310c7a04ca04fc747000e2a0ca388ab4813b000486793eb130e30ec641898517ae26345c48acf15562b5c5658acd0e8e39246c988930c0e302c1d183bd23122b0a047c095005201f4029807f0236053437287a5130e26145eb8b730fbe40e40574077844e01dc00f808f000215bc9fa408f800202363d189bc80ef002c03b808d005e00c4371811080631e944c28bd700622cc458e8ab708162ff2018c7a5130e30ec641898516e62f5c4c68b8900620ec41d9808f16722b0434582f70e8a1cec066891705b60c0435489710a01023e0ee8b1f0c7200ea046c00100162b8c5708aeb139e2ab4372906905ee17bc04683b3181502363d289870e8e26145b98bd7131a2e240038c6120a22ad203dc00101be41a430e861915b901de00e8acf13962aac56b8acb159a1a2c37287a50e8a261c4c68985131e20c448a8b8917ae24fc3a389cd1c92224c3038c0b001a1cec0a1813d0d3218e402cc0eb1049002e02c809500fa014c03f868b0dca1e944c6898517122f5c04e800b00c501be37287a5130a2f5c8b587df03ea0fcc44c400b80fa00a43d2898517ae40e44c68b89130e257418f8227001601bc34c8d15019501be00087a5130a2f5c03e869917fa0fcc258405980b2018e00083ab23f90166000805927ea00bc51480310746286202cc56f000100c63d28c0b131a26142fa860117122f5c58f89df164e06cc58e401f959e272c56b823d1599007618180008033103c80f40178f8a049a001c9b71d8a03d45018ca527ce3b82000c00100061ef400b87c70029005e00180010b3e0072001c001003a000c00c8625069a000419f80168033000419f80030f8e005e01b801c8007000c3128001003a0cfc4c48b610ad2005c31881891dbd005e4c48b610ad20e1c00b872113b61c3200bc0f513921534190401389b213749f38012800f301c669903918c1000e000826b13010006000829f003d000600f8007000200c400f806f002e0064065800710021f0401483a501561ef4093864f01f6000404a869300b202642c5920f0b9222f402e83070e1e3d945fb81c30006068412240598032025400f80070f8200a43de81270c9e00046bd8bf5266a16ec02e80e50236132437581b500b200ca00cc01f000e000400c80318ed61be455e8ca124de017c0c28bf48033007c00388010f82005c5ea864f00de1ef407d8001266a360c0188063148200644c387a514562dec3498b4f0621018e3878f6517ee17bc00181a118ca070c1224031803e193c40087c1266a4bb45ea80011af616ec02c84c318e24f4407784f30b661b8c2f780c100ee4992013d39b0061001e0038017003e480c3598e410002007c3b594130df2365494e9203009a022c1108cd9276a034c08540218bea2c02003c01f002e01bc3de8027000e018c065811b024e025401982ef0dda07fc1e4898d130a2e245b980211889018e0038027002e007c03787bd01f6018c90f931113e20bbc1dc928d00e71a4c5a78b0114fe17d43768c0a80c7001c0138017003e01bc3de80fb0002165c6bd8a55257e02e48f68987180e310c3c2806305de2f1440e847310c2))) (q (q (ReplayFast.packedGroup 6 0x2c342fd89bd0dc61bb40628a8e8027002c017800700463dc40098acf15c62ae41d482f7003e2c142fd8fd5169e40244cb88d7023e1ccc508401f800235ec57a87b1150e1b547804013805e008c7b8800b000e01dc046803b0752007c00987a5019a265c4788fd51142275c5588b07236a1cd430082f713520204993401f800202341d4869f0e46320400f83c914ee29fc17b8fd503a2265a01dc001000e00bc0118f7100ee00ec046c08d000101de01780231ee2001c05380b100021a7c6408d7b00de1e9403b898d138e274c4df8833190d02c600080231556272c053802f1ee2002c0038c811af605d453c806f158a26149038c2512c22f5c3cd879d05f20bec191875d29fa2112053c001005e008c7b88007011b2b0c55682f7240e320453d40238002002c017800700462b3c571808d160a17ec4de86e3016502360008ae3190235ec03789bd0bde084a011c00b005e001c01180a7011a02c400987a507921b8c06292a714fe17ec80440c597e20002058c001000e00bc0058023014e023401dcc81007502360008ac3139e2b9410281830dd61bb456c8c1914f5004e1fd8987130a26440098c0717ae20dc4508f071b660064a3387350a724da2011c001001600bc003869f0e46320405380230076007c3d286e302fd007e1fd83a9130e26440098c07106e3f5445089d7003d00ee005802f13962b1c0ba8a790bf6162c4c3898510621bb4605891d17ae0eec1de8f0729fa537c0bc83250ff614dc43981b70245008e56189cf15b629ec102858b0dda302c3d283b10766261c4c2883112562f5c3fd8f070032519c090838900461192018c9e50001002e000802f000e0234058800b16722b5c586836b15823dc417b9207151e17243ff8afc801700bc0058ae3159e0ea40468b05018e3dc405886630c8e00ec4cb88f121d6112c2e485ef031a425c57a400b805e031c7b880b10cc602343238699018a1bac37680cd132e23c400589a9006229045158d79155e2b64576900905ee4bd2018c02f1ee2001c2c380d301aa0ea401888a081ab00043ff8a7a81a700043ff8a78801737bc6d991d90eba374400540cd97ae2dcc6f78db323b21b0497e82471575031e1b580b0818b00bc003869f0f4a26344c28b8917ae4a2c0628693145e36cc4e682b4818b48a45688ae513d601da058c08d22d200bc04680c5018e02c437680cd01a6259a058c08d1c8200bc04680c70f4a26145b980d32656171c05840d380021ffc00340c7800e031c37180d501a6033206ac17f0001034e60c8000818f1a6401783d50f49023600080c1005e001c0638b3900022b5c5758c81151e1bb404640c7800e031c3718b55019b00040178ac90189031e01780c5014e3dc4003869f0f4a26145eb8db30fbe1a6497e8a1300ee2b92062cacf15c649f41428b1e814f00044f28006805f0004017807d005202540038c810066029c04c804b018a046c28b81270b92015c02e40c5805e029c001804a805f00bc0539169161a486415980008183184483440b9a4820002017c001005e001c640806f000a000401786e3000e02ce640817e813b1bb455c406f81722bd437b8a86805f00bc05387a500de001c04e8003015d02c658291cb25f5015e3878057018d02be00087a5130a2f5c00c836f007202c495d409d8002261c60383cf000232041ac80af04ea3f541d1809c815f000464080a580020d6407c912907561d9c22c8314805f1e944c2806f015e198c01780a7000e02941b592ba816326145b98bd70722261a057c001014e013c1e740a78126001a037c00700de000456786ed190229e2037c0070f4a261c603808f158e01bc7ea83a3015600041ac9329013b0eac18a406f811e2a2c520806f0155024e000836f1a59023e8ac800080ef1e944de89851322004c5eb88371b66007e39a85391255004e1fd83ea80170fe410640078026002c04780771ee2001c5948b3115c22b344f18b03014e1b8c86793f50b8e2c740498000800f004c04780771ee2002c0038b39161a2b5c5758ac10d161b941d482f7169e1e944c3898513220fac46c806116e620dc3a3873b072a0e5c0d88e62800f0004009808f00ee3dc4005801f000e279c5718b05013a1b8c86793f5251a024e0218d5a8063052422540078026023c03b801f1ee2002c37287a5130e26344c28c3b17122f5c5b98c830e8e4ce40188007016200bc04e8aac803f3dc456789cb15862aac372801f0f4a1d1c612898d130a0fac5c48bd7209e3182047c01300160254014807d00a6023c04c811b0d161b9433182f70f4a261c4c289170b1600ba03bc01300ee198c0498b2916622b344f18ab7015e261c4c28bd716e600c401740af80021e9400293f4805f102c17b8bd716e600bc50a409380ee004c00580af16722c3456b8ac10d161b9417b87a5001a261c48b858b012502be009800b015e00040028b7a80772b3c55c840b05ee2f5c5b9803b005f40c4611802e815f01dc05786e50f4a261c61d8c8303ba024c00640b19562472c17b845a815f004c00580aa812700043238819034a0dbc0498682815700040028a4080ef0004009800b079d00be82887d2802700bc005807d0052004c00180cb027e007402980950dca1e944c28bd71ae605c46d9868b131a2e244e69467132220dc4c3891d013204bc39a86990b1600643bb8e45122e) (ReplayFast.packedGroup 6 0x2140b99153001900de0278019001604940008037000e2d440429153031e01760008705253a3644068805d0276470202ec7050f1a0bf42c44037800e01d45a840198002013c003833f00323a3c0028a0300ba01ec40c81a5006d01ee000804f079e017e0008007067e08da02ec0330696046a00cc0010016013c003833f00560f3c00c807a809f0004027800b000e0cfc014cedf16822e746ee80f5181a017a005c00b0052001c02e8b5100c6022e5a8804326020d2495d40438002356c38e804280c707cc000405d80ba018a042c0cb0692046a031c119000d0176000800716a2250c19c8330809b0d4c53f404b80022d04634403f81960d4c0194029801602b4000401b82be0002005c01b00520174005801b019e00a600082b302da000404380630009006e000801b1032001c19f8029006a3a3c00281a5140600de08980f3094a0b8c23f847d074643b41f9854319fd00d6001801a8053006c003833f005200ae00094fb110200ac0c4843f21da16147b7402b8002079c440402980023204175802b00370004003804f003600142f4401b80020f3c8348b530a8a3b8a005c0010b9231fc04c40078052006c0058007007e017400085c90b96026403f8b5317ea00d41318d8f096a4ae40f48271043100a60058029000e006c359811b05ee014c07d87bd03ae480c02e86f10f4a261c48b858b013200043b585cb16a601fc834804d24de00d430f808b27bd00be07c80008037001c00d809f0506002c00d802f00ba073400386f900922214035861d001d00be003802f1e8e0a0a017c0070176001c00d8d7d07a5006e005803f00ba073400580290096032c03e8053007e017437887a5130a2f5c4c88837027e001c00d802f10b6046c01b8282805f0304000401b80fa308c1aa8053025e01fc31c85d500361a64093873f0e7a00ba025c00b010a026402580c2810b0164005803f019d00be14c853b0119002e003802f001601c600e8001010a454c0838801187100be003800b013e0a0c000800b007e001c37c8049005e454c04b8041824a524c020403b824a0102017c001000e00fc00586f900e2326c017809f01420a0c01d40a1807e3904038c007007e002c44286f9009201ac03b8a03014100ee37c86af23ea00ea017c0770df2200c55e802f014d00ee37c86af00922064038864b033a00ec172806a814f4e4c10f40a1822a000204fc6f90092125c4ec80828017002c006408d8db61f7a00cc0010e0a0db417080df188202dc9ce8630801f41a4000400b80161ef434c803f001e02340828a4100322bac09a8b0c80331a64005803f011a04143d28987180e003c5208991106e26145eb8723000e1aec00c88a12601006600c85fb040a1f3468083fb06aa11242ac82ad02d50236007800702e6027a007c00700161ef434c8723007e1aec0468f71014204143d28987130a264460388d917ae2dcc41b80ef014e27dc56b8b31151e2b041d48747001e0bdc73188ad072a0aa40fb826e814f37bc50e8c2329fa18d40b585bd056e0ab4072832d03b21122050c0010f7a1d8c38281731172364494e81250f1e0364124824306310236000800b0f7a001c7898384806f00043b180350a56055c272851d04f20244080400b8d32001c3de800b007e0c340828037013e1c8c3d2898517ae2dcc04680ab015e4862046c0070d762c34563808d156100de000800b06b200dc04fc03f1c8100862fd802080bf000407c8d990436017c0688180811b0bdc0814077a2a60002025c001000a3b9c0034049a6c2000201fd449000d00ee0d5864b025500be000876b06b2317c50590fd030e523c891402380021c0c1ac8b431e8a137c05084db007e2be2003c03b012a012401986ed00ee012c06580070f7a049c349802901f64cd408d819125ce233c2c58b89013200bc01140498002320403b804b0076001c024805d00460732024c00106e620042c3871d1ab60124a75850d09264f2c32987db25bd01de03b804b0076001c0a780630102096c02e408186ae000203bc03b00fe0824000807380fe15bc08b404b800e25fc01d8007019e00042cf80048077000403b86e30076012c5f8806e80970004003803b009601dc03986e318320202039c077009600ec00387bd0002001c07d8177011a4a340398c191c8101ce3768a7914f62a2453b83a905ee01ca03bc0b1014e01dc025803b000e008c00f8b7b000e03ec52080b30bf6027a059ca7f1562496494040b1800e4cd4053c00100ee00ec00380fb02ee3902046c00106ba03ec0bb808880ef0004025803b000e1c3c60c8077010335ec2c3880101f6193c9d18bf71626056413b4077800200ec60c870f0096000400380fb0f4a261c6038261130a2dcc0bb817f2656171c9818a8a8097001c4bf800106de00ec003859f000a34b4720403b8b52001a011c001004620043278b530b764bb4638402f8b0e20043228dbd1a3d008e00080df23fa2864150910080270004175836d034a53ec2ae8880801700041b78236800f0004005802f0052001c011801300fa02640658095003e00cc1e4804b130a2f5c6b9874f0186000438785870d5e4d843588791095e078417682bd01da0afa011c001001600bc00380310025007e38880c4802732040a7400b8002002c017800700262ce456b801f15823dc417b920719022a3a00fcaeb0062)) (q (ReplayFast.packedGroup 6 0x18e4012802d0c66162c00480a5000a1bec31985c510ae1962016c04d006e003c016854504f5009600280250065013e0028014809b00140cb4041800a00cc2dc8699004900ce00280e880630104018803309aa086c0f64001870a0002023c177000101164a18000808728640004041a3fa000201fd299000100f63988000806f2d4c0004035a2b60002019cd99000100b61ed8000804f326c000402181be000200ec31b0001006e18b800080330f64000401783d20002009c36d0001002e1ae8000800f0dbc0004005800a1f0400340058002002c00c80050df20082002c013000e002c00c8035017a001c005801f002600cc04a86ed00fa00140658017079226345c480368033004c01e800a8027001c005801900262bf400e85c9006a2c32009c0010032002c00f80130dc601bc010800b003e006400986e30092006a009c0010016004c37c801d0043008464d86f919420a249e2876f004d0086033800080370014020401380260064003800b003e1a7c00e802d006a00145a887a5130a2dcc5eb898d1712006c56d89d714fe2bb45588b05004253f426981ff21a62e1c3cd82fb034d006e2e4801a806b000406f8b531b1e12f4963402d8002001c005801f06ba0eac76f839f06290076002800b0032049400e8e4080431a8c56d401d8002001c00f800501be125200cc001001600140038383183235ec00b8b510032161c0098021003a27dc5478aeb161a2b0459c81ff0b1617ec37683c91816261c4c683bd122a2e243e28b3f08e6467c50087270a51008600080170e1e30640248aef1bf23e8c03580db210204b40df90c90042428c3f980be804300047d18de721450076000801d00260064331800b18320014003801716a235ec1c194491a6600842c585fb005a00d401f89ab135226c448f8d37180e245441b81eb18fa1cd43e280430dda434c599874114020c74436887d008a113c11781d5205101160ca816902c63a2a021c915000e0e0c5438a8908e6141c50082fb0af100fe000800b1832001c00b801d006a001401680131af600842fd8d330032161c3318b510e1e0e0ca7e8c230fbe1d3c3e292a714261bb459980450eb221dc23a886f007e268c41b8241008e010c4cb4047999e40da021c8f916e60654474844f0a9208bc814403fa9fa1d0c1c64035813a29da016cd3308024a6c3768a76804329fc3768b04803b0004002800b1832001c00b8b510f4a26145b98bd7002635ec275869f2892006c56d8a7f15622c14a7e840109a62e1c7838c2b1849006e00e87a5130a2f5c4c38915180e24744188005000e0e0c2c585fb03d63f5414a801b29fa31f40108c23071a24ac3fd85370a6616ac82680a9019100863d28987180e31f44c28bd729fa3f5414a858b0bf624740f58915000e0e0c201929b1e0e019200dc01d130e301c7ea82950b1617ec48e81eb130a2f5c48a8831000e0e0c5568ae3005a20942698f0700aa190c23a88e5078500660058d7b22d2000400c800b183235ec00d8a7f0dda5124582401b8032002c0008c190b8e26d454186ed163d0066000800b1af6001c00287c30042306400b8b510f4a302c4c38985052a24746038bd7047e162c2e381eb13e204c4a7e8641071a1f1490f4017800237e402d400b802e006404c80c3002e006404c800500a6002c01f80330bf226145eb898700fa04e406580350036093408d8c23008653f4a24809529be1a2c612832500c23a9a021c005007e00cc2fc801b131a2e24a24869902a900660008005002e014c005803f006617e44c38c3b0272001c06f80190b622d4c30f849b2316070c3e281d70d55006600b80cf000a005c029800b007e00cc2fc898d171201f409c8007006a0064a2480378f8a055201ac001000e1f0c002801700a6002c01f80330bf226145eb807d00fe2ff41f980f9049900b600e8295000e0e0c56d8ae3155a1fdc2c584d31e0e20940a3813d0c8616ac2f2804708e9006e003800106ba366476f80f5005a24c200cc00123fa286415083d10169005e697800680271f0c003400b8002002c00981f30132030c00380130016014c01b80168027002c03f8209000201cc005c001001607cc00992d9003208e49fa4019800226dc0f98227000a022c98082391f3a1e944c38c3b16f6320c11e4013800200d4005c00b1c82001400d400b800200144a1800b22d200040028943044e004c4f881190b8e277c58e8075003100de000807d000a0fdc03c8d5b049a0254264806c806b07cc0214019847a2c7a009c001000a250c1138adb13ae2c0c5588349047a01d4582400b800200144a18398800b002c0098001000e27240024013940600040039299078e39040d28819017212cc07984a480170004003929906de0f1c04388811c81001e00c8007067e00d40098b5100be002c04480008033000401a8c190f62006401b8013000e17249808349155d00de00985eb000d00d6009800b000e00dc5a8804d006a1724040930106a629f2026c001006e001c0098b51067e26ca01bc0070026006401b8084803300043f580130732006c009c0010026001c00c8001009a001c19f8d2c809b002c00980070f7a095a009c001010e017c00580131c8100de2d4800a805300a40004035809a2b6a00cc035000a00642e48a7d06962aba00ccebf14fd002e00c804f001600dc000800716a2) (ReplayFast.packedGroup 5 0x12000c03880050002002c026800900061be401382b9000e19dc146800f0029002e002800900061be402480a3092e14f40414003800a0a7c00280330006003415c80010012002c33b804d0b7203c439d817305ba003c32086430f8a00140198003001a19dc33480010c6601342fd80090d760c840288217114205ac4ce8d371c95003e00280330c6617ec70681d2801b00cc00280f10012002c0e587630f8a0c8440c8a7114061ef415c80030cd2013400086330172005c07981f5094a25e4370912d237a09e42c294568017001407880010c66002437d85c51e8e1962001c005000619dc000800901e21acc1348005001600bc139802880070014000800901e2008c32c86330006171437d4007800a000431986fb02f6512400440018002002437c80491b1e00240008071011e000400486f9009222146be807700750006002829f000a00543e28005001a001c15c867706420004334805105ba00cc1fd800f21c63dda000c00d000e0004004400d80c6001400687c501e100360028033000e011437d867706420ea400889a9180e00345e986988023001415c81250012135491d805c800f001c3de804e800f001401980110cd200fc19080590df6001c01082b9008217d431c8a151352301c3e783a3003500460048043003200c2004c005053e001400a87c5000a00cc02680090642004431985fb002619dc02788a1003e09a44ce870d1a6e012c3d64013800a00540028009003e1c3402680110c660c8415c85f30026000c02b8669140607fc00bc0331032001c0d280b901ca03cc19784a511960b8c603921d08fd004e0028009002218cc37d817b0e1e37e402480348023001419082b90022004c33b8d73135634dc02780050cee0134004801f0e1a1eb4023801d0a5651ca008c005057200440098009003e1d3c02680471b1e01a400b8b59003a00f414d873928ae009200ec0091b1e005c5ac86b700d2013410985ad003a0a6c0488739004b159c2dd4013812600260028211000a00940098663064200242dc82b9009600cc00286770be61c340fe83fb075219a416e87ad1a2e232c69b875b11b223d451a8df0804b001401980250c66004c00486770642013c1d485f30b721a2c4db8051169e1a62012c06300270024027800500660c8433b82b90df62cec34c4009801200141084009800a004c386804d004a18cc2c58321001217cc2dc868b0572000c3348051081607fc48b8fed11960cfc19780e50072280c05c40138012004c015809b0065009602c8009800a16e401287c5000a16e402686fb0572)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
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
  have Z294 := (m.upC 6 0 [2, 38] (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z301 := (m.upC 6 1 [7, 14] (by decide))
  have Z302 := (m.upC 6 1 [7, 22] (by decide))
  have Z303 := (m.upC 6 1 [7, 38] (by decide))
  have Z308 := (m.upC 6 1 [2, 14] (by decide))
  have Z309 := (m.upC 6 1 [2, 22] (by decide))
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
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z447 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z527 := (m.sepC 11 (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z592 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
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
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z656 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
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
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z871 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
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
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z960 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z966 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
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
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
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
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1269 := (m.sepC 25 (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1343 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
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
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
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
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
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
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1771 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1819 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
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
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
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
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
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
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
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
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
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
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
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
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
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
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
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
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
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
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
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
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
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
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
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
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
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
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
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
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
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
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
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
  intro h44 h54 h58 h59 h64 h76 h107 h120 h122 h123 h125
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u12 := (R u76 Z527 76)
  have u43 := (R u107 Z2170 107)
  have u108 := (R u44 Z2223 44)
  have u118 := (R u54 Z2753 54)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u61 := (R u125 Z3105 125)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2458782 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),(R u120 Z3298 120),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z913,Z3945,Z913,Z913⟩,Z1541,Z2339⟩,⟨⟨(R u71 Z301 71),Z3479,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1057,Z4039,Z1057,Z1057⟩,Z1640,(R Z2483 u108 108)⟩,⟨⟨(R u76 Z555 76),Z3644,(R u76 Z555 76),(R u76 Z555 76)⟩,⟨Z1237,Z4115,Z1237,Z1237⟩,Z1841,(R u120 Z2678 120)⟩,⟨⟨(R u71 Z726 71),Z3841,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1423,Z2048,(R u120 Z2891 120)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3319,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z947,Z3965,Z947,Z947⟩,Z1565,Z2367⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3512,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u70 Z1100 70),Z4057,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1701,(R u54 Z2542 54)⟩,⟨⟨Z599,Z3713,Z599,Z599⟩,⟨Z1333,Z4142,Z1333,Z1333⟩,Z1890,Z2697⟩,⟨⟨(R u76 Z778 76),Z3878,(R u76 Z778 76),(R u76 Z778 76)⟩,(R Z1475 u89 89),Z2126,Z3052⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3372,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z977,Z3985,Z977,Z977⟩,Z1587,Z2396⟩,⟨⟨Z421,Z3566,Z421,Z421⟩,⟨(R u71 Z1146 71),Z4076,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1742,Z2601⟩,⟨⟨(R u6 Z644 6),Z3763,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨Z1376,Z4165,Z1376,Z1376⟩,(R u70 Z1944 70),(R u54 Z2761 54)⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3906,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1500,(R (R (R u107 Z2221 107) u108 108) u123 123),(R u125 (R u121 Z3144 121) 125)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3415,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z1002,Z4003,Z1002,Z1002⟩,Z1621,Z2432⟩,⟨⟨Z466,Z3596,Z466,Z466⟩,⟨(R u120 Z1196 120),Z4095,(R u120 Z1196 120),(R u120 Z1196 120)⟩,(R u107 Z1780 107),(R (R Z2646 u113 113) u123 123)⟩,⟨⟨Z686,Z3806,Z686,Z686⟩,Z1406,(R u71 Z1993 71),(R Z2830 u56 56)⟩,⟨⟨Z880,Z3924,Z880,Z880⟩,Z1523,(R Z2299 u61 61),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3302,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z924,Z3949,Z924,Z924⟩,Z1546,Z2346⟩,⟨⟨(R u71 Z309 71),Z3488,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u54 (R u6 Z1067 6) 54),Z4043,(R u54 (R u6 Z1067 6) 54),(R u54 (R u6 Z1067 6) 54)⟩,(R u1 Z1653 1),(R Z2487 u108 108)⟩,⟨⟨(R u76 Z565 76),Z3661,(R u76 Z565 76),(R u76 Z565 76)⟩,⟨(R Z1292 u58 58),Z4120,(R Z1292 u58 58),(R Z1292 u58 58)⟩,(R Z1849 u108 108),Z2682⟩,⟨⟨(R u71 Z732 71),Z3860,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1434,Z2059,(R u120 Z2903 120)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3325,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z952,Z3969,Z952,Z952⟩,Z1570,Z2372⟩,⟨⟨(R u1 Z373 1),Z3521,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u7 Z1116 7),Z4062,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1716,(R u54 Z2560 54)⟩,⟨⟨Z609,Z3732,Z609,Z609⟩,⟨(R Z1345 u59 59),Z4147,(R Z1345 u59 59),(R Z1345 u59 59)⟩,(R Z1902 u69 69),(R u54 Z2704 54)⟩,⟨⟨Z792,Z3882,Z792,Z792⟩,Z1485,Z2135,(R (R (R Z3099 u108 108) u122 122) u123 123)⟩⟩,⟨⟨⟨(R u76 Z187 76),Z3378,(R u76 Z187 76),(R u76 Z187 76)⟩,⟨Z982,Z3989,Z982,Z982⟩,(R Z1609 u64 64),Z2410⟩,⟨⟨(R Z442 u12 12),Z3572,(R Z442 u12 12),(R Z442 u12 12)⟩,⟨(R u71 Z1153 71),Z4081,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1746,(R Z2616 u59 59)⟩,⟨⟨(R u6 Z651 6),Z3775,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1382,Z1958,(R (R u54 Z2776 54) u56 56)⟩,⟨⟨Z854,Z3910,Z854,Z854⟩,Z1509,(R u44 Z2237 44),(R u125 Z3155 125)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3425,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1019,Z4009,Z1019,Z1019⟩,Z1625,(R u44 Z2442 44)⟩,⟨⟨(R (R Z496 u12 12) u43 43),Z3606,(R (R Z496 u12 12) u43 43),(R (R Z496 u12 12) u43 43)⟩,⟨(R u120 Z1204 120),Z4100,(R u120 Z1204 120),(R u120 Z1204 120)⟩,Z1795,Z2651⟩,⟨⟨(R u7 Z695 7),Z3816,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1410,(R u71 Z2002 71),(R u120 Z2836 120)⟩,⟨⟨Z889,Z3928,Z889,Z889⟩,Z1529,(R u125 Z2305 125),Z3245⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3306,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z929,Z3954,Z929,Z929⟩,Z1552,Z2356⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3498,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u6 Z1074 6),Z4048,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1661,(R u57 Z2497 57)⟩,⟨⟨(R (R u76 Z577 76) u108 108),Z3686,(R (R u76 Z577 76) u108 108),(R (R u76 Z577 76) u108 108)⟩,⟨Z1309,Z4133,Z1309,Z1309⟩,Z1860,(R u120 Z2686 120)⟩,⟨⟨Z755,Z3864,Z755,Z755⟩,Z1442,(R u57 Z2081 57),(R u120 (R Z2908 u118 118) 120)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3333,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z960,Z3975,Z960,Z960⟩,Z1578,Z2380⟩,⟨⟨(R u1 Z383 1),Z3546,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u7 Z1124 7),Z4066,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1724,(R (R (R Z2589 u113 113) u118 118) u122 122)⟩,⟨⟨Z625,Z3739,Z625,Z625⟩,⟨Z1353,Z4152,Z1353,Z1353⟩,(R u6 Z1914 6),Z2712⟩,⟨⟨(R u1 Z804 1),Z3886,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1490,(R (R (R Z2166 u105 105) u108 108) u122 122),(R (R Z3103 u108 108) u123 123)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3385,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z987,Z3993,Z987,Z987⟩,(R Z1613 u64 64),(R u107 Z2415 107)⟩,⟨⟨(R u76 Z450 76),Z3579,(R u76 Z450 76),(R u76 Z450 76)⟩,⟨Z1163,Z4085,Z1163,Z1163⟩,Z1758,Z2626⟩,⟨⟨(R u70 Z664 70),Z3783,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1390,(R u7 Z1973 7),Z2817⟩,⟨⟨Z868,Z3914,Z868,Z868⟩,Z1513,Z2277,(R u125 Z3187 125)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3445,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1031,Z4013,Z1031,Z1031⟩,Z1629,Z2463⟩,⟨⟨(R u76 Z506 76),Z3614,(R u76 Z506 76),(R u76 Z506 76)⟩,⟨(R u57 Z1223 57),Z4105,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R u44 Z1814 44),Z2661⟩,⟨⟨(R u7 Z703 7),Z3824,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1414,Z2011,(R u120 Z2840 120)⟩,⟨⟨Z896,Z3934,Z896,Z896⟩,Z1533,Z2330,(R u125 Z3253 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u120 Z3310 120),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z937,Z3958,Z937,Z937⟩,Z1561,Z2360⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3506,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u70 Z1089 70),Z4052,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R (R Z1687 u105 105) u113 113),(R u57 Z2505 57)⟩,⟨⟨Z587,Z3703,Z587,Z587⟩,⟨(R (R Z1319 u89 89) u122 122),Z4138,(R (R Z1319 u89 89) u122 122),(R (R Z1319 u89 89) u122 122)⟩,(R Z1875 u5 5),(R u120 Z2690 120)⟩,⟨⟨(R u76 Z771 76),Z3874,(R u76 Z771 76),(R u76 Z771 76)⟩,(R Z1452 u61 61),(R u44 Z2118 44),(R u57 Z2926 57)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3341,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z973,Z3981,Z973,Z973⟩,Z1583,Z2385⟩,⟨⟨(R u65 Z396 65),Z3555,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u7 Z1130 7),Z4071,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1731,(R (R Z2593 u118 118) u122 122)⟩,⟨⟨(R u6 Z635 6),Z3749,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨(R (R Z1372 u89 89) u123 123),Z4157,(R (R Z1372 u89 89) u123 123),(R (R Z1372 u89 89) u123 123)⟩,(R u54 (R u6 Z1925 6) 54),(R (R Z2749 u113 113) u118 118)⟩,⟨⟨Z814,Z3900,Z814,Z814⟩,Z1494,(R u107 Z2214 107),(R u125 (R u121 Z3137 121) 125)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3408,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z998,Z3999,Z998,Z998⟩,Z1617,(R u107 Z2420 107)⟩,⟨⟨Z457,Z3591,Z457,Z457⟩,⟨(R Z1187 u56 56),Z4090,(R Z1187 u56 56),(R Z1187 u56 56)⟩,(R u107 Z1774 107),(R (R Z2641 u113 113) u123 123)⟩,⟨⟨(R u70 Z674 70),Z3789,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1402,(R u7 Z1978 7),Z2821⟩,⟨⟨Z873,Z3918,Z873,Z873⟩,Z1518,Z2285,Z3211⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3470,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1043,Z4034,Z1043,Z1043⟩,Z1636,Z2471⟩,⟨⟨(R u107 Z513 107),Z3620,(R u107 Z513 107),(R u107 Z513 107)⟩,⟨(R u57 Z1231 57),Z4110,(R u57 Z1231 57),(R u57 Z1231 57)⟩,Z1828,(R u120 Z2674 120)⟩,⟨⟨(R u71 Z717 71),Z3835,(R u71 Z717 71),(R u71 Z717 71)⟩,(R u76 Z1418 76),(R u120 Z2040 120),Z2849⟩,⟨⟨Z902,Z3938,Z902,Z902⟩,Z1537,Z2334,(R u120 Z3292 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R u120 Z3299 120),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z916,Z3946,Z916,Z916⟩,Z1543,Z2341⟩,⟨⟨(R u71 Z302 71),Z3481,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u6 Z1060 6),Z4040,(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R u1 Z1644 1),(R Z2484 u108 108)⟩,⟨⟨(R u76 Z556 76),Z3645,(R u76 Z556 76),(R u76 Z556 76)⟩,⟨Z1269,Z4116,Z1269,Z1269⟩,(R Z1846 u108 108),(R u120 Z2679 120)⟩,⟨⟨(R u71 Z727 71),Z3854,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1428,(R u120 Z2049 120),(R u120 Z2892 120)⟩⟩,⟨⟨⟨Z35,Z3320,Z35,Z35⟩,⟨Z948,Z3966,Z948,Z948⟩,Z1566,Z2368⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3515,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R Z1105 u118 118),Z4058,(R Z1105 u118 118),(R Z1105 u118 118)⟩,Z1705,(R u54 Z2547 54)⟩,⟨⟨(R Z601 u5 5),Z3725,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨Z1336,Z4144,Z1336,Z1336⟩,Z1895,Z2700⟩,⟨⟨Z781,Z3879,Z781,Z781⟩,Z1481,(R u44 Z2128 44),(R u44 Z3072 44)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3373,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z978,Z3986,Z978,Z978⟩,Z1589,Z2398⟩,⟨⟨Z427,Z3568,Z427,Z427⟩,⟨(R u71 Z1148 71),Z4077,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1743,Z2607⟩,⟨⟨(R u6 Z647 6),Z3771,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨Z1377,Z4166,Z1377,Z1377⟩,(R u70 Z1946 70),(R u54 Z2762 54)⟩,⟨⟨Z845,Z3907,Z845,Z845⟩,Z1502,(R (R u107 (R Z2222 u105 105) 107) u123 123),(R u125 (R u121 Z3148 121) 125)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3417,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z1003,Z4004,Z1003,Z1003⟩,Z1622,Z2435⟩,⟨⟨Z472,Z3598,Z472,Z472⟩,⟨(R u120 Z1198 120),Z4096,(R u120 Z1198 120),(R u120 Z1198 120)⟩,(R u107 Z1783 107),Z2647⟩,⟨⟨(R u7 Z688 7),Z3808,(R u7 Z688 7),(R u7 Z688 7)⟩,(R u76 Z1407 76),(R u71 Z1994 71),(R u120 Z2833 120)⟩,⟨⟨Z882,Z3925,Z882,Z882⟩,Z1525,(R Z2300 u61 61),(R (R Z3236 u59 59) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3303,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z925,Z3951,Z925,Z925⟩,Z1547,Z2348⟩,⟨⟨(R u71 Z311 71),Z3489,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u6 Z1069 6),Z4045,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R u1 Z1655 1),(R u57 Z2490 57)⟩,⟨⟨(R u76 Z574 76),Z3663,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R Z1293 u58 58),Z4121,(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R Z1850 u108 108),Z2683⟩,⟨⟨Z735,Z3861,Z735,Z735⟩,Z1436,(R u57 Z2070 57),(R u120 Z2904 120)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3327,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z953,Z3970,Z953,Z953⟩,Z1571,Z2374⟩,⟨⟨(R u1 Z376 1),Z3522,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u7 Z1118 7),Z4063,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1720,(R Z2565 u58 58)⟩,⟨⟨Z610,Z3733,Z610,Z610⟩,⟨(R Z1346 u59 59),Z4148,(R Z1346 u59 59),(R Z1346 u59 59)⟩,(R Z1903 u69 69),(R u54 Z2706 54)⟩,⟨⟨(R u1 Z795 1),Z3883,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1486,(R Z2142 u58 58),(R (R Z3100 u122 122) u123 123)⟩⟩,⟨⟨⟨Z190,Z3380,Z190,Z190⟩,⟨Z983,Z3990,Z983,Z983⟩,(R Z1610 u64 64),Z2412⟩,⟨⟨(R Z443 u12 12),Z3574,(R Z443 u12 12),(R Z443 u12 12)⟩,⟨(R u71 Z1155 71),Z4082,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1747,(R Z2618 u59 59)⟩,⟨⟨(R u6 Z653 6),Z3776,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1384,(R u7 Z1962 7),(R (R u54 Z2777 54) u56 56)⟩,⟨⟨Z856,Z3911,Z856,Z856⟩,Z1510,(R u44 Z2240 44),Z3158⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3427,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1022,Z4010,Z1022,Z1022⟩,Z1626,(R u44 Z2446 44)⟩,⟨⟨(R u76 Z501 76),Z3610,(R u76 Z501 76),(R u76 Z501 76)⟩,⟨(R u120 Z1207 120),Z4101,(R u120 Z1207 120),(R u120 Z1207 120)⟩,Z1799,Z2655⟩,⟨⟨(R u7 Z697 7),Z3817,(R u7 Z697 7),(R u7 Z697 7)⟩,(R u76 Z1411 76),(R u71 Z2003 71),(R u120 Z2837 120)⟩,⟨⟨Z892,Z3929,Z892,Z892⟩,Z1530,(R u125 Z2318 125),Z3247⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u120 Z3307 120),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z931,Z3955,Z931,Z931⟩,Z1553,Z2357⟩,⟨⟨Z315,Z3500,Z315,Z315⟩,⟨(R u54 (R u6 Z1076 6) 54),Z4049,(R u54 (R u6 Z1076 6) 54),(R u54 (R u6 Z1076 6) 54)⟩,(R u65 Z1670 65),(R u57 Z2499 57)⟩,⟨⟨(R (R u76 Z578 76) u108 108),Z3689,(R (R u76 Z578 76) u108 108),(R (R u76 Z578 76) u108 108)⟩,⟨Z1312,Z4134,Z1312,Z1312⟩,Z1866,Z2687⟩,⟨⟨(R Z760 u12 12),Z3866,(R Z760 u12 12),(R Z760 u12 12)⟩,Z1445,(R u57 Z2083 57),(R u120 (R Z2909 u118 118) 120)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3335,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z964,Z3976,Z964,Z964⟩,Z1579,Z2381⟩,⟨⟨(R u1 Z385 1),Z3547,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u7 Z1126 7),Z4068,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1725,(R (R Z2590 u113 113) u118 118)⟩,⟨⟨(R Z627 u69 69),Z3741,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1365,Z4153,Z1365,Z1365⟩,(R u54 (R u6 Z1915 6) 54),Z2713⟩,⟨⟨(R u1 Z806 1),Z3895,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1491,(R (R (R Z2167 u105 105) u108 108) u122 122),(R (R Z3104 u108 108) u122 122)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3386,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z989,Z3994,Z989,Z989⟩,Z1614,Z2416⟩,⟨⟨(R u76 Z451 76),Z3582,(R u76 Z451 76),(R u76 Z451 76)⟩,⟨Z1168,Z4087,Z1168,Z1168⟩,(R Z1768 u43 43),Z2627⟩,⟨⟨(R u70 Z668 70),Z3784,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1393,(R u7 Z1974 7),Z2818⟩,⟨⟨Z870,Z3915,Z870,Z870⟩,Z1514,Z2280,(R u125 Z3188 125)⟩⟩,⟨⟨⟨(R u7 Z292 7),Z3446,(R u7 Z292 7),(R u7 Z292 7)⟩,⟨Z1032,Z4014,Z1032,Z1032⟩,Z1633,Z2464⟩,⟨⟨(R u107 (R u76 Z507 76) 107),Z3615,(R u107 (R u76 Z507 76) 107),(R u107 (R u76 Z507 76) 107)⟩,⟨(R u57 Z1225 57),Z4106,(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R u44 Z1819 44),Z2662⟩,⟨⟨(R u7 Z704 7),Z3825,(R u7 Z704 7),(R u7 Z704 7)⟩,(R u76 Z1415 76),Z2013,(R u120 Z2841 120)⟩,⟨⟨Z897,Z3935,Z897,Z897⟩,Z1534,Z2331,Z3257⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3313,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z939,Z3961,Z939,Z939⟩,Z1562,Z2361⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3508,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u70 Z1091 70),Z4054,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1693,(R u57 Z2506 57)⟩,⟨⟨Z590,Z3707,Z590,Z590⟩,⟨(R (R Z1320 u89 89) u122 122),Z4139,(R (R Z1320 u89 89) u122 122),(R (R Z1320 u89 89) u122 122)⟩,Z1879,(R u120 Z2691 120)⟩,⟨⟨(R u76 Z772 76),Z3875,(R u76 Z772 76),(R u76 Z772 76)⟩,(R Z1453 u61 61),(R u44 Z2119 44),(R u57 Z2927 57)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3351,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z974,Z3982,Z974,Z974⟩,Z1584,Z2386⟩,⟨⟨(R u65 Z399 65),Z3559,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u71 Z1139 71),Z4072,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1733,Z2594⟩,⟨⟨(R u6 Z638 6),Z3756,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨(R Z1373 u123 123),Z4159,(R Z1373 u123 123),(R Z1373 u123 123)⟩,(R u70 Z1935 70),(R u54 Z2758 54)⟩,⟨⟨(R u65 Z821 65),Z3901,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1496,(R (R (R u107 (R Z2217 u105 105) 107) u108 108) u123 123),(R u125 (R u121 Z3138 121) 125)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3410,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z999,Z4000,Z999,Z999⟩,Z1618,(R u107 Z2421 107)⟩,⟨⟨(R u76 Z459 76),Z3593,(R u76 Z459 76),(R u76 Z459 76)⟩,⟨Z1191,Z4091,Z1191,Z1191⟩,Z1775,(R (R Z2642 u113 113) u123 123)⟩,⟨⟨(R u70 Z676 70),Z3792,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1403,Z1979,Z2823⟩,⟨⟨Z875,Z3921,Z875,Z875⟩,Z1519,Z2289,Z3231⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3471,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R Z1051 u69 69),Z4035,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1637,Z2476⟩,⟨⟨(R u107 Z516 107),Z3625,(R u107 Z516 107),(R u107 Z516 107)⟩,⟨(R u57 Z1232 57),Z4111,(R u57 Z1232 57),(R u57 Z1232 57)⟩,Z1832,Z2675⟩,⟨⟨(R u71 Z720 71),Z3837,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1419,Z2042,Z2850⟩,⟨⟨Z903,Z3939,Z903,Z903⟩,Z1538,Z2335,(R u120 Z3295 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3300,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z919,Z3947,Z919,Z919⟩,Z1544,Z2343⟩,⟨⟨(R u71 Z303 71),Z3483,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u6 Z1063 6),Z4041,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R u1 Z1647 1),Z2485⟩,⟨⟨(R u76 Z558 76),Z3651,(R u76 Z558 76),(R u76 Z558 76)⟩,⟨Z1277,Z4117,Z1277,Z1277⟩,(R Z1847 u108 108),(R u120 Z2680 120)⟩,⟨⟨(R u71 Z729 71),Z3858,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1430,(R u120 Z2051 120),(R u120 Z2895 120)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3321,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z950,Z3967,Z950,Z950⟩,Z1567,Z2369⟩,⟨⟨Z368,Z3517,Z368,Z368⟩,⟨Z1110,Z4060,Z1110,Z1110⟩,Z1707,(R u54 Z2548 54)⟩,⟨⟨(R Z602 u5 5),Z3727,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨Z1343,Z4145,Z1343,Z1343⟩,(R Z1900 u69 69),(R u54 Z2701 54)⟩,⟨⟨(R u76 Z784 76),Z3880,(R u76 Z784 76),(R u76 Z784 76)⟩,Z1482,(R u44 Z2130 44),(R (R (R Z3074 u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨Z141,Z3375,Z141,Z141⟩,⟨Z979,Z3987,Z979,Z979⟩,Z1590,(R Z2404 u43 43)⟩,⟨⟨Z431,Z3569,Z431,Z431⟩,⟨(R u71 Z1150 71),Z4078,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1744,Z2613⟩,⟨⟨(R u6 Z648 6),Z3773,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨Z1379,Z4167,Z1379,Z1379⟩,(R u70 Z1949 70),(R u54 Z2770 54)⟩,⟨⟨Z847,Z3908,Z847,Z847⟩,Z1505,(R u44 Z2234 44),(R u125 (R u121 Z3149 121) 125)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3418,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1004,Z4005,Z1004,Z1004⟩,Z1623,(R u44 Z2436 44)⟩,⟨⟨Z474,Z3599,Z474,Z474⟩,⟨Z1200,Z4097,Z1200,Z1200⟩,(R u107 Z1786 107),Z2649⟩,⟨⟨(R u7 Z691 7),Z3810,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1408,(R u71 Z1997 71),(R u120 Z2834 120)⟩,⟨⟨Z884,Z3926,Z884,Z884⟩,Z1526,(R Z2301 u61 61),(R (R Z3237 u59 59) u61 61)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u120 Z3304 120),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z926,Z3952,Z926,Z926⟩,Z1549,Z2351⟩,⟨⟨(R u71 Z312 71),Z3491,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u6 Z1071 6),Z4046,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R u1 Z1658 1),(R u57 Z2493 57)⟩,⟨⟨(R (R u76 Z575 76) u108 108),Z3670,(R (R u76 Z575 76) u108 108),(R (R u76 Z575 76) u108 108)⟩,⟨(R Z1294 u58 58),Z4122,(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R Z1851 u108 108),(R u120 Z2684 120)⟩,⟨⟨Z739,Z3862,Z739,Z739⟩,Z1439,(R u57 Z2072 57),(R u120 (R Z2906 u118 118) 120)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3328,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z955,Z3973,Z955,Z955⟩,Z1572,Z2377⟩,⟨⟨(R u1 Z377 1),Z3524,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u7 Z1120 7),Z4064,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1721,Z2583⟩,⟨⟨Z612,Z3735,Z612,Z612⟩,⟨(R Z1347 u59 59),Z4150,(R Z1347 u59 59),(R Z1347 u59 59)⟩,Z1905,(R u54 Z2707 54)⟩,⟨⟨(R u1 Z798 1),Z3884,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1487,Z2161,(R (R (R Z3101 u108 108) u122 122) u123 123)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3382,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z984,Z3991,Z984,Z984⟩,(R Z1611 u64 64),(R u107 Z2413 107)⟩,⟨⟨(R Z447 u12 12),Z3575,(R Z447 u12 12),(R Z447 u12 12)⟩,⟨(R u71 Z1156 71),Z4083,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1749,(R Z2619 u59 59)⟩,⟨⟨Z656,Z3778,Z656,Z656⟩,Z1386,(R u7 Z1967 7),(R (R u54 Z2779 54) u56 56)⟩,⟨⟨Z860,Z3912,Z860,Z860⟩,Z1511,(R u44 (R (R Z2245 u12 12) u43 43) 44),(R u54 Z3178 54)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3441,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R Z1025 u5 5),Z4011,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1627,(R u44 Z2448 44)⟩,⟨⟨(R u76 Z503 76),Z3611,(R u76 Z503 76),(R u76 Z503 76)⟩,⟨Z1210,Z4102,Z1210,Z1210⟩,(R u44 Z1801 44),Z2656⟩,⟨⟨(R u7 Z700 7),Z3820,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1412,(R u71 Z2004 71),(R u120 Z2838 120)⟩,⟨⟨Z894,Z3930,Z894,Z894⟩,Z1531,(R Z2324 u105 105),(R u125 Z3251 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u120 Z3308 120),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z933,Z3956,Z933,Z933⟩,Z1555,Z2358⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3501,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u54 (R u6 Z1077 6) 54),Z4050,(R u54 (R u6 Z1077 6) 54),(R u54 (R u6 Z1077 6) 54)⟩,(R u65 Z1673 65),(R u57 Z2502 57)⟩,⟨⟨(R (R u76 Z579 76) u108 108),Z3697,(R (R u76 Z579 76) u108 108),(R (R u76 Z579 76) u108 108)⟩,⟨(R (R Z1317 u89 89) u122 122),Z4135,(R (R Z1317 u89 89) u122 122),(R (R Z1317 u89 89) u122 122)⟩,Z1869,Z2688⟩,⟨⟨(R Z761 u12 12),Z3868,(R Z761 u12 12),(R Z761 u12 12)⟩,(R Z1450 u61 61),(R Z2086 u43 43),(R u120 Z2910 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3337,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z966,Z3977,Z966,Z966⟩,Z1581,Z2382⟩,⟨⟨(R u1 Z386 1),Z3548,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u7 Z1127 7),Z4069,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1727,(R (R Z2591 u113 113) u122 122)⟩,⟨⟨(R Z628 u69 69),Z3742,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨(R (R Z1370 u89 89) u123 123),Z4155,(R (R Z1370 u89 89) u123 123),(R (R Z1370 u89 89) u123 123)⟩,(R u54 (R u6 Z1921 6) 54),Z2719⟩,⟨⟨(R u1 Z808 1),Z3897,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1492,(R (R Z2168 u105 105) u122 122),(R u125 (R u121 Z3132 121) 125)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3388,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z992,Z3997,Z992,Z992⟩,Z1615,Z2418⟩,⟨⟨Z453,Z3585,Z453,Z453⟩,⟨Z1174,Z4088,Z1174,Z1174⟩,(R Z1770 u43 43),Z2630⟩,⟨⟨(R u70 Z670 70),Z3786,(R u70 Z670 70),(R u70 Z670 70)⟩,(R Z1398 u12 12),(R u7 Z1976 7),Z2819⟩,⟨⟨Z871,Z3916,Z871,Z871⟩,Z1516,Z2281,(R u125 Z3194 125)⟩⟩,⟨⟨⟨(R u7 Z293 7),Z3454,(R u7 Z293 7),(R u7 Z293 7)⟩,⟨Z1035,Z4032,Z1035,Z1035⟩,Z1634,Z2469⟩,⟨⟨(R u107 (R u76 Z510 76) 107),Z3616,(R u107 (R u76 Z510 76) 107),(R u107 (R u76 Z510 76) 107)⟩,⟨(R u57 Z1226 57),Z4107,(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z1822,Z2663⟩,⟨⟨(R u7 Z706 7),Z3830,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1416,(R Z2034 u56 56),Z2844⟩,⟨⟨Z898,Z3936,Z898,Z898⟩,Z1535,Z2332,(R Z3262 u123 123)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3317,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z942,Z3962,Z942,Z942⟩,Z1563,Z2362⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3509,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u70 Z1095 70),Z4055,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1696,Z2511⟩,⟨⟨Z592,Z3708,Z592,Z592⟩,⟨(R Z1321 u122 122),Z4140,(R Z1321 u122 122),(R Z1321 u122 122)⟩,Z1880,(R u120 Z2692 120)⟩,⟨⟨Z775,Z3876,Z775,Z775⟩,(R Z1454 u61 61),(R u44 Z2121 44),(R u57 Z2928 57)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3353,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z975,Z3983,Z975,Z975⟩,Z1585,Z2390⟩,⟨⟨(R u65 Z405 65),Z3563,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u71 Z1142 71),Z4074,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1736,Z2595⟩,⟨⟨(R u6 Z641 6),Z3757,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨(R (R Z1374 u89 89) u123 123),Z4160,(R (R Z1374 u89 89) u123 123),(R (R Z1374 u89 89) u123 123)⟩,(R u70 Z1938 70),(R u54 Z2759 54)⟩,⟨⟨(R u65 Z824 65),Z3902,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1497,(R (R (R u107 (R Z2219 u105 105) 107) u108 108) u123 123),(R u125 (R u121 Z3142 121) 125)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3412,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z1000,Z4001,Z1000,Z1000⟩,Z1619,(R u107 Z2425 107)⟩,⟨⟨(R u76 Z460 76),Z3594,(R u76 Z460 76),(R u76 Z460 76)⟩,⟨(R u120 Z1193 120),Z4093,(R u120 Z1193 120),(R u120 Z1193 120)⟩,(R u107 Z1777 107),(R (R Z2644 u113 113) u123 123)⟩,⟨⟨(R u70 Z677 70),Z3803,(R u70 Z677 70),(R u70 Z677 70)⟩,(R u76 Z1404 76),(R u71 Z1988 71),Z2824⟩,⟨⟨Z876,Z3922,Z876,Z876⟩,Z1520,Z2294,(R (R (R Z3232 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3472,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R Z1053 u69 69),Z4036,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1638,Z2477⟩,⟨⟨(R u107 Z519 107),Z3629,(R u107 Z519 107),(R u107 Z519 107)⟩,⟨(R u57 Z1234 57),Z4112,(R u57 Z1234 57),(R u57 Z1234 57)⟩,Z1835,Z2676⟩,⟨⟨(R u71 Z721 71),Z3839,(R u71 Z721 71),(R u71 Z721 71)⟩,(R u76 Z1420 76),(R u120 Z2043 120),Z2858⟩,⟨⟨Z905,Z3940,Z905,Z905⟩,Z1539,Z2336,Z3296⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R u120 Z3301 120),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z921,Z3948,Z921,Z921⟩,Z1545,Z2345⟩,⟨⟨(R u71 Z308 71),Z3486,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u6 Z1065 6),Z4042,(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R u1 Z1649 1),(R Z2486 u108 108)⟩,⟨⟨(R u76 Z564 76),Z3656,(R u76 Z564 76),(R u76 Z564 76)⟩,⟨(R Z1291 u58 58),Z4118,(R Z1291 u58 58),(R Z1291 u58 58)⟩,Z1848,Z2681⟩,⟨⟨(R u71 Z730 71),Z3859,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1431,(R u120 Z2054 120),(R u120 Z2902 120)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3323,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z951,Z3968,Z951,Z951⟩,Z1569,Z2371⟩,⟨⟨(R u1 Z370 1),Z3519,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u7 Z1113 7),Z4061,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1710,(R u54 Z2554 54)⟩,⟨⟨Z607,Z3729,Z607,Z607⟩,⟨(R Z1344 u59 59),Z4146,(R Z1344 u59 59),(R Z1344 u59 59)⟩,(R Z1901 u69 69),(R u54 Z2703 54)⟩,⟨⟨Z789,Z3881,Z789,Z789⟩,Z1484,(R u44 Z2132 44),Z3096⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3376,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z981,Z3988,Z981,Z981⟩,Z1601,(R u107 Z2409 107)⟩,⟨⟨Z440,Z3570,Z440,Z440⟩,⟨(R u71 Z1152 71),Z4079,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1745,(R Z2615 u59 59)⟩,⟨⟨(R u6 Z650 6),Z3774,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1380,(R Z1952 u118 118),(R u54 Z2771 54)⟩,⟨⟨Z849,Z3909,Z849,Z849⟩,Z1508,(R u44 Z2235 44),(R u125 (R u121 Z3150 121) 125)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3424,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1013,Z4006,Z1013,Z1013⟩,Z1624,Z2439⟩,⟨⟨Z486,Z3602,Z486,Z486⟩,⟨(R u120 Z1202 120),Z4099,(R u120 Z1202 120),(R u120 Z1202 120)⟩,(R u107 Z1789 107),Z2650⟩,⟨⟨(R u7 Z694 7),Z3811,(R u7 Z694 7),(R u7 Z694 7)⟩,(R u76 Z1409 76),(R u71 Z1999 71),(R u120 Z2835 120)⟩,⟨⟨Z886,Z3927,Z886,Z886⟩,Z1528,(R Z2302 u61 61),(R u125 Z3240 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u120 Z3305 120),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z928,Z3953,Z928,Z928⟩,Z1550,Z2355⟩,⟨⟨(R u71 Z313 71),Z3495,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u54 (R u6 Z1073 6) 54),Z4047,(R u54 (R u6 Z1073 6) 54),(R u54 (R u6 Z1073 6) 54)⟩,(R u1 Z1659 1),(R u57 Z2496 57)⟩,⟨⟨(R (R u76 Z576 76) u108 108),Z3680,(R (R u76 Z576 76) u108 108),(R (R u76 Z576 76) u108 108)⟩,⟨(R Z1295 u58 58),Z4132,(R Z1295 u58 58),(R Z1295 u58 58)⟩,Z1852,(R u120 Z2685 120)⟩,⟨⟨Z749,Z3863,Z749,Z749⟩,Z1440,(R u57 Z2074 57),(R u120 (R Z2907 u118 118) 120)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3331,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z958,Z3974,Z958,Z958⟩,Z1573,Z2379⟩,⟨⟨(R u1 Z379 1),Z3545,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u7 Z1122 7),Z4065,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1722,(R (R (R Z2588 u113 113) u118 118) u122 122)⟩,⟨⟨Z618,Z3737,Z618,Z618⟩,⟨(R Z1348 u59 59),Z4151,(R Z1348 u59 59),(R Z1348 u59 59)⟩,(R u6 Z1909 6),(R u54 Z2710 54)⟩,⟨⟨(R u1 Z802 1),Z3885,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1488,(R (R (R Z2164 u105 105) u108 108) u122 122),(R (R (R Z3102 u108 108) u122 122) u123 123)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3384,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z986,Z3992,Z986,Z986⟩,(R Z1612 u64 64),(R u107 Z2414 107)⟩,⟨⟨(R u76 Z448 76),Z3577,(R u76 Z448 76),(R u76 Z448 76)⟩,⟨Z1158,Z4084,Z1158,Z1158⟩,Z1752,(R Z2620 u59 59)⟩,⟨⟨(R u70 Z661 70),Z3780,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1388,(R u7 Z1968 7),Z2806⟩,⟨⟨Z863,Z3913,Z863,Z863⟩,Z1512,Z2276,(R (R (R Z3181 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3443,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R Z1027 u5 5),Z4012,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1628,(R Z2459 u64 64)⟩,⟨⟨(R u107 (R u76 Z504 76) 107),Z3613,(R u107 (R u76 Z504 76) 107),(R u107 (R u76 Z504 76) 107)⟩,⟨(R u57 Z1220 57),Z4104,(R u57 Z1220 57),(R u57 Z1220 57)⟩,Z1803,Z2657⟩,⟨⟨(R u7 Z701 7),Z3823,(R u7 Z701 7),(R u7 Z701 7)⟩,(R u76 Z1413 76),Z2005,(R u120 Z2839 120)⟩,⟨⟨Z895,Z3933,Z895,Z895⟩,Z1532,Z2329,(R u125 Z3252 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3309,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z935,Z3957,Z935,Z935⟩,Z1558,Z2359⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3505,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u70 Z1086 70),Z4051,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R u65 Z1679 65),(R u57 Z2503 57)⟩,⟨⟨Z580,Z3701,Z580,Z580⟩,⟨(R (R Z1318 u89 89) u122 122),Z4137,(R (R Z1318 u89 89) u122 122),(R (R Z1318 u89 89) u122 122)⟩,(R Z1874 u5 5),Z2689⟩,⟨⟨Z769,Z3873,Z769,Z769⟩,(R Z1451 u61 61),Z2117,(R u120 (R Z2911 u118 118) 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3339,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z972,Z3978,Z972,Z972⟩,Z1582,Z2384⟩,⟨⟨Z391,Z3550,Z391,Z391⟩,⟨(R u7 Z1129 7),Z4070,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1730,(R (R (R Z2592 u113 113) u118 118) u122 122)⟩,⟨⟨Z633,Z3746,Z633,Z633⟩,⟨(R (R Z1371 u89 89) u123 123),Z4156,(R (R Z1371 u89 89) u123 123),(R (R Z1371 u89 89) u123 123)⟩,(R u54 (R u6 Z1924 6) 54),(R Z2726 u61 61)⟩,⟨⟨(R u1 Z811 1),Z3899,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1493,(R (R Z2169 u108 108) u122 122),(R u125 (R u121 Z3136 121) 125)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3390,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z995,Z3998,Z995,Z995⟩,Z1616,(R u107 Z2419 107)⟩,⟨⟨Z454,Z3589,Z454,Z454⟩,⟨(R Z1186 u56 56),Z4089,(R Z1186 u56 56),(R Z1186 u56 56)⟩,(R Z1771 u43 43),Z2639⟩,⟨⟨(R u70 Z673 70),Z3787,(R u70 Z673 70),(R u70 Z673 70)⟩,(R Z1400 u12 12),(R u7 Z1977 7),Z2820⟩,⟨⟨Z872,Z3917,Z872,Z872⟩,Z1517,Z2283,(R (R Z3210 u118 118) u122 122)⟩⟩,⟨⟨⟨(R u7 Z294 7),Z3469,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨Z1037,Z4033,Z1037,Z1037⟩,Z1635,Z2470⟩,⟨⟨Z512,Z3619,Z512,Z512⟩,⟨(R u57 Z1229 57),Z4108,(R u57 Z1229 57),(R u57 Z1229 57)⟩,Z1826,Z2667⟩,⟨⟨(R u71 Z714 71),Z3833,(R u71 Z714 71),(R u71 Z714 71)⟩,(R u76 Z1417 76),Z2038,Z2845⟩,⟨⟨Z900,Z3937,Z900,Z900⟩,Z1536,Z2333,Z3291⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3318,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z945,Z3963,Z945,Z945⟩,Z1564,Z2366⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3510,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u70 Z1097 70),Z4056,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1699,Z2541⟩,⟨⟨Z596,Z3710,Z596,Z596⟩,⟨Z1322,Z4141,Z1322,Z1322⟩,Z1883,Z2693⟩,⟨⟨(R u76 Z777 76),Z3877,(R u76 Z777 76),(R u76 Z777 76)⟩,(R u125 Z1458 125),Z2124,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3357,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z976,Z3984,Z976,Z976⟩,Z1586,Z2392⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3564,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R u71 Z1144 71),Z4075,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1741,Z2598⟩,⟨⟨(R u6 Z642 6),Z3762,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨Z1375,Z4161,Z1375,Z1375⟩,(R u70 Z1940 70),(R u54 Z2760 54)⟩,⟨⟨(R u65 Z830 65),Z3905,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1499,(R (R (R u107 (R Z2220 u105 105) 107) u108 108) u123 123),(R u125 (R u121 Z3143 121) 125)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3413,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z1001,Z4002,Z1001,Z1001⟩,Z1620,(R u107 Z2427 107)⟩,⟨⟨(R u76 Z463 76),Z3595,(R u76 Z463 76),(R u76 Z463 76)⟩,⟨Z1194,Z4094,Z1194,Z1194⟩,Z1778,(R Z2645 u123 123)⟩,⟨⟨(R u70 Z679 70),Z3805,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1405,(R u71 Z1991 71),(R Z2829 u56 56)⟩,⟨⟨Z878,Z3923,Z878,Z878⟩,Z1522,(R Z2297 u61 61),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3477,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R Z1056 u69 69),Z4037,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1639,(R Z2482 u108 108)⟩,⟨⟨(R u76 Z554 76),Z3633,(R u76 Z554 76),(R u76 Z554 76)⟩,⟨(R u57 Z1235 57),Z4114,(R u57 Z1235 57),(R u57 Z1235 57)⟩,Z1837,Z2677⟩,⟨⟨(R u71 Z723 71),Z3840,(R u71 Z723 71),(R u71 Z723 71)⟩,(R u76 Z1421 76),(R u120 Z2045 120),(R u120 Z2890 120)⟩,⟨⟨Z907,Z3942,Z907,Z907⟩,Z1540,Z2337,Z3297⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2458782 ok2458782)
